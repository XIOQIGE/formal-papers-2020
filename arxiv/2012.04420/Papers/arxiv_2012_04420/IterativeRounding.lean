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

public import Papers.arxiv_2012_04420.MultipleKnapsack

/-!
# Iterative Rounding Foundations and the Rounding Lemma for MKPC

This module formalizes the first part of Section 5.2 of Guido Schäfer and Bernard G. Zweers,
*Maximum Coverage with Cluster Constraints: An LP-Based Approximation Technique*
(`arXiv:2012.04420v1`), covering cluster item sets, disentangled instances, isolated clusters,
elementary single-cluster candidates, and the Rounding Lemma (Lemma 7, Equation (5)). The
iterative rounding scheme (Algorithm 3), residual LP decoupling (Equations (6a)--(6b)), Lemma 8,
and Theorem 5 are formalized in `Papers.arxiv_2012_04420.IterativeRoundingAlgorithm`, and
interleaved-capacity counterexamples plus non-vacuity witnesses are formalized in
`Papers.arxiv_2012_04420.IterativeRoundingCounterexamples`.

## Main declarations

* `Papers.arxiv_2012_04420.MKPCInstance.unsplitItemsOfKnapsack`,
  `Papers.arxiv_2012_04420.MKPCInstance.unsplitItemsOfCluster`,
  `Papers.arxiv_2012_04420.MKPCInstance.splitItemsOfCluster`,
  `Papers.arxiv_2012_04420.MKPCInstance.assignedItemsOfCluster`: Per-knapsack unsplit items
  $\mathcal{US}(k)$ and cluster item sets $\mathcal{US}(l)$, $\mathcal{SS}(l)$, $\mathcal{A}(l)$.
* `Papers.arxiv_2012_04420.MKPCInstance.IsDisentangled`,
  `Papers.arxiv_2012_04420.MKPCInstance.IsIsolatedCluster`,
  `Papers.arxiv_2012_04420.MKPCInstance.HasIsolatedCluster`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_isolatedCluster_of_isDisentangled`: Disentangled
  cluster structure and existence of an isolated cluster.
* `Papers.arxiv_2012_04420.MKPCInstance.clusterCand1X`,
  `Papers.arxiv_2012_04420.MKPCInstance.clusterCand2X`,
  `Papers.arxiv_2012_04420.MKPCInstance.clusterCand3X`,
  `Papers.arxiv_2012_04420.MKPCInstance.clusterCand4X`,
  `Papers.arxiv_2012_04420.MKPCInstance.bestClusterCandidateX`,
  `Papers.arxiv_2012_04420.MKPCInstance.disentangledClusterCandidateX`: The four elementary
  candidate assignments on a cluster $l \in \mathcal{C}$ and their selections.
* `Papers.arxiv_2012_04420.MKPCInstance.roundingLemma_full_chain_of_isDisentangled`,
  `Papers.arxiv_2012_04420.MKPCInstance.roundingLemma_full_chain_of_cand4_feasible`,
  `Papers.arxiv_2012_04420.MKPCInstance.roundingLemma_full_chain_of_critSplit_in_cluster`,
  `Papers.arxiv_2012_04420.MKPCInstance.roundingLemma_exists_assignment`: Lemma 7 (the Rounding
  Lemma), proving the full three-term inequality chain of Equation (5) unconditionally for every
  disentangled instance and whenever `clusterCand4X` is cluster-feasible, and proving the
  unconditional first and outer $\frac{1}{2}$-recovery inequalities for every isolated cluster.

## Source correspondence

* Section 5.2 (`ss:non-overlappingclusters`, Lemma 7 `th:halfClusterQMKPC`, Equation (5)
  `eq:profitInequialityClusterQ`): `MKPCInstance.unsplitItemsOfKnapsack`,
  `MKPCInstance.biUnion_unsplitItemsOfKnapsack`, `MKPCInstance.unsplitItemsOfCluster`,
  `MKPCInstance.splitItemsOfCluster`, `MKPCInstance.assignedItemsOfCluster`,
  `MKPCInstance.IsDisentangled`, `MKPCInstance.IsIsolatedCluster`,
  `MKPCInstance.HasIsolatedCluster`, `MKPCInstance.exists_isolatedCluster_of_isDisentangled`,
  `MKPCInstance.roundingLemma_full_chain_of_isDisentangled`,
  `MKPCInstance.roundingLemma_full_chain_of_cand4_feasible`,
  `MKPCInstance.roundingLemma_full_chain_of_critSplit_in_cluster`,
  `MKPCInstance.roundingLemma_exists_assignment`.

## Formalization notes

* In Section 5.2 (`arXiv:2012.04420v1`, Lemma 7 `th:halfClusterQMKPC`, Equation (5)
  `eq:profitInequialityClusterQ`), the full three-term chain of Equation (5) holds unconditionally
  for every disentangled instance (`roundingLemma_full_chain_of_isDisentangled`) and whenever
  `clusterCand4X ι` is cluster-feasible (`roundingLemma_full_chain_of_cand4_feasible`), whereas
  its intermediate inequality can fail for every feasible cluster assignment when knapsack
  capacities are interleaved across clusters (`interleavedCounterexampleInst`,
  `counterexample_roundingLemma_middle_ineq` in `IterativeRoundingCounterexamples`). See
  `Papers/arxiv_2012_04420/README.md` (`## Formalization Notes` and `## Refuted Key Results`).
-/

@[expose] public section

namespace Papers.arxiv_2012_04420

open Finset

namespace MKPCInstance

variable {S K C : Type*} [Fintype S] [LinearOrder S] [Fintype K] [LinearOrder K] [DecidableEq C]
  (inst : MKPCInstance S K C)

/-! ### Section 5.2: Cluster Item Sets, Disentangled Instances, and the Isolation Property -/

/-- The set $\mathcal{SS}(l)$ of split items of knapsacks belonging to cluster $l \in \mathcal{C}$:
$\mathcal{SS}(l) = \{j \in \mathcal{SS} \mid \exists k \in \mathcal{K}(l),\,
  j \text{ is a split item of } k\}$. -/
noncomputable def splitItemsOfCluster (l : C) : Finset S :=
  univ.filter (fun j ↦ ∃ k ∈ inst.knapsacksInCluster l, (j, k) ∈ inst.greedyMatching)

@[simp]
lemma mem_splitItemsOfCluster {l : C} {j : S} :
    j ∈ inst.splitItemsOfCluster l ↔
      ∃ k ∈ inst.knapsacksInCluster l, inst.IsSplitItemOfKnapsack k j := by
  simp [splitItemsOfCluster]

lemma splitItemsOfCluster_subset_splitItems (l : C) :
    inst.splitItemsOfCluster l ⊆ inst.splitItems := fun _ hj ↦ by
  rcases inst.mem_splitItemsOfCluster.mp hj with ⟨_, _, hsplit⟩; exact hsplit.1

/-- The set $\mathcal{US}(k) = \{j \in \mathcal{S} \mid x^*_{jk} = 1\}$ of unsplit items assigned
to knapsack $k \in \mathcal{K}$ under $\textsc{greedy}$. -/
noncomputable def unsplitItemsOfKnapsack (k : K) : Finset S :=
  univ.filter (fun j ↦ inst.greedyX j k = 1)

@[simp]
lemma mem_unsplitItemsOfKnapsack {k : K} {j : S} :
    j ∈ inst.unsplitItemsOfKnapsack k ↔ inst.greedyX j k = 1 := by simp [unsplitItemsOfKnapsack]

lemma disjoint_unsplitItemsOfKnapsack {k₁ k₂ : K} (hne : k₁ ≠ k₂) :
    Disjoint (inst.unsplitItemsOfKnapsack k₁) (inst.unsplitItemsOfKnapsack k₂) := by
  rw [disjoint_left]; intro j hj₁ hj₂; rw [mem_unsplitItemsOfKnapsack] at hj₁ hj₂
  linarith [inst.greedyX_eq_zero_of_eq_one hj₁ hne.symm]

lemma sum_cost_unsplitItemsOfKnapsack_le_reducedBudget (k : K) :
    ∑ j ∈ inst.unsplitItemsOfKnapsack k, inst.cost j ≤ inst.reducedBudget k := by
  rw [unsplitItemsOfKnapsack, sum_filter]
  refine (sum_le_sum (fun j _ ↦ ?_)).trans (inst.sum_cost_mul_greedyX_le_reducedBudget k)
  split_ifs with h1
  · rw [h1, mul_one]
  · exact mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k)

/-- The set $\mathcal{US}(l)$ of unsplit items assigned to knapsacks in cluster $l \in \mathcal{C}$:
$\mathcal{US}(l) = \bigcup_{k \in \mathcal{K}(l)} \mathcal{US}(k)$. -/
noncomputable def unsplitItemsOfCluster (l : C) : Finset S :=
  univ.filter (fun j ↦ ∃ k ∈ inst.knapsacksInCluster l, inst.greedyX j k = 1)

@[simp]
lemma mem_unsplitItemsOfCluster {l : C} {j : S} :
    j ∈ inst.unsplitItemsOfCluster l ↔
      ∃ k ∈ inst.knapsacksInCluster l, inst.greedyX j k = 1 := by simp [unsplitItemsOfCluster]

lemma biUnion_unsplitItemsOfKnapsack (l : C) :
    (inst.knapsacksInCluster l).biUnion inst.unsplitItemsOfKnapsack =
      inst.unsplitItemsOfCluster l := by ext j; simp [unsplitItemsOfKnapsack, unsplitItemsOfCluster]

lemma sum_unsplitItemsOfCluster (l : C) (f : S → ℝ) :
    ∑ j ∈ inst.unsplitItemsOfCluster l, f j =
      ∑ k ∈ inst.knapsacksInCluster l, ∑ j ∈ inst.unsplitItemsOfKnapsack k, f j := by
  rw [← inst.biUnion_unsplitItemsOfKnapsack l, sum_biUnion]
  intro k₁ _ k₂ _ hne; exact inst.disjoint_unsplitItemsOfKnapsack hne

lemma unsplitItemsOfCluster_subset_unsplitItems (l : C) :
    inst.unsplitItemsOfCluster l ⊆ inst.unsplitItems := fun _ hj ↦ by
  rcases inst.mem_unsplitItemsOfCluster.mp hj with ⟨k, _, hk⟩
  exact inst.mem_unsplitItems.mpr ⟨k, hk⟩

lemma disjoint_unsplitItemsOfCluster_splitItemsOfCluster (l₁ l₂ : C) :
    Disjoint (inst.unsplitItemsOfCluster l₁) (inst.splitItemsOfCluster l₂) := by
  rw [disjoint_left]; intro j hj₁ hj₂
  exact disjoint_left.mp inst.disjoint_unsplitItems_splitItems
    (inst.unsplitItemsOfCluster_subset_unsplitItems l₁ hj₁)
    (inst.splitItemsOfCluster_subset_splitItems l₂ hj₂)

lemma disjoint_splitItemsOfCluster {l₁ l₂ : C} (hne : l₁ ≠ l₂) :
    Disjoint (inst.splitItemsOfCluster l₁) (inst.splitItemsOfCluster l₂) := by
  rw [disjoint_left]; intro j hj₁ hj₂
  rcases inst.mem_splitItemsOfCluster.mp hj₁ with ⟨k₁, hk₁_cl, hk₁⟩
  rcases inst.mem_splitItemsOfCluster.mp hj₂ with ⟨k₂, hk₂_cl, hk₂⟩
  obtain rfl : k₁ = k₂ := inst.isSplitItemOfKnapsack_knapsack_unique hk₁ hk₂
  exact hne ((inst.mem_knapsacksInCluster.mp hk₁_cl).symm.trans
    (inst.mem_knapsacksInCluster.mp hk₂_cl))

lemma disjoint_unsplitItemsOfCluster {l₁ l₂ : C} (hne : l₁ ≠ l₂) :
    Disjoint (inst.unsplitItemsOfCluster l₁) (inst.unsplitItemsOfCluster l₂) := by
  rw [disjoint_left]; intro j hj₁ hj₂
  rcases inst.mem_unsplitItemsOfCluster.mp hj₁ with ⟨k₁, hk₁_cl, hk₁⟩
  rcases inst.mem_unsplitItemsOfCluster.mp hj₂ with ⟨k₂, hk₂_cl, hk₂⟩
  by_cases hkeq : k₂ = k₁
  · subst hkeq; exact hne ((inst.mem_knapsacksInCluster.mp hk₁_cl).symm.trans
      (inst.mem_knapsacksInCluster.mp hk₂_cl))
  · linarith [inst.greedyX_eq_zero_of_eq_one hk₁ hkeq]

lemma disjoint_union_unsplitItemsOfCluster_splitItemsOfCluster {l₁ l₂ : C} (hne : l₁ ≠ l₂) :
    Disjoint (inst.unsplitItemsOfCluster l₁ ∪ inst.splitItemsOfCluster l₁)
      (inst.unsplitItemsOfCluster l₂ ∪ inst.splitItemsOfCluster l₂) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨inst.disjoint_unsplitItemsOfCluster hne,
    inst.disjoint_unsplitItemsOfCluster_splitItemsOfCluster l₁ l₂⟩,
    ⟨(inst.disjoint_unsplitItemsOfCluster_splitItemsOfCluster l₂ l₁).symm,
    inst.disjoint_splitItemsOfCluster hne⟩⟩

/-- The set
$\mathcal{A}(l) = \{j \in \mathcal{S} \mid \exists k \in \mathcal{K}(l),\, x^*_{jk} > 0\}$
of items (partially or fully) assigned to at least one knapsack in cluster $l \in \mathcal{C}$. -/
noncomputable def assignedItemsOfCluster (l : C) : Finset S :=
  univ.filter (fun j ↦ ∃ k ∈ inst.knapsacksInCluster l, 0 < inst.greedyX j k)

@[simp]
lemma mem_assignedItemsOfCluster {l : C} {j : S} :
    j ∈ inst.assignedItemsOfCluster l ↔
      ∃ k ∈ inst.knapsacksInCluster l, 0 < inst.greedyX j k := by simp [assignedItemsOfCluster]

lemma disjoint_unsplitItemsOfCluster_assignedItemsOfCluster {l ι : C} (hne : l ≠ ι) :
    Disjoint (inst.unsplitItemsOfCluster l) (inst.assignedItemsOfCluster ι) := by
  rw [disjoint_left]; intro j hjl hjι
  rcases inst.mem_unsplitItemsOfCluster.mp hjl with ⟨k₁, hk₁_cl, hk₁⟩
  rcases inst.mem_assignedItemsOfCluster.mp hjι with ⟨k₂, hk₂_cl, _⟩
  have hkne : k₂ ≠ k₁ := fun heq ↦
    hne ((inst.mem_knapsacksInCluster.mp hk₁_cl).symm.trans
      (heq ▸ inst.mem_knapsacksInCluster.mp hk₂_cl))
  linarith [inst.greedyX_eq_zero_of_eq_one hk₁ hkne]

/-- An MKPC instance is *disentangled* if for every cluster $l \in \mathcal{C}$, the knapsacks
$\mathcal{K}(l)$ form a contiguous interval in the knapsack ordering: whenever
$k_1, k_2 \in \mathcal{K}(l)$ and $k_1 \le k' \le k_2$, we have $k' \in \mathcal{K}(l)$. -/
def IsDisentangled : Prop :=
  ∀ ⦃l : C⦄ ⦃k₁ k₂ k' : K⦄,
    k₁ ∈ inst.knapsacksInCluster l → k₂ ∈ inst.knapsacksInCluster l →
    k₁ ≤ k' → k' ≤ k₂ → k' ∈ inst.knapsacksInCluster l

/-- A cluster $\iota \in \mathcal{C}$ satisfies the *isolation property* if no split item of any
other cluster $l \in \mathcal{C} \setminus \{\iota\}$ is assigned to any knapsack in
$\mathcal{K}(\iota)$: $\mathcal{SS}(l) \cap \mathcal{A}(\iota) = \emptyset$ (equivalently,
$(\mathcal{US}(l) \cup \mathcal{SS}(l)) \cap \mathcal{A}(\iota) = \emptyset$). -/
def IsIsolatedCluster (ι : C) : Prop :=
  ∀ l : C, l ≠ ι → Disjoint (inst.splitItemsOfCluster l) (inst.assignedItemsOfCluster ι)

lemma isIsolatedCluster_iff (ι : C) :
    inst.IsIsolatedCluster ι ↔
      ∀ l : C, l ≠ ι →
        Disjoint (inst.unsplitItemsOfCluster l ∪ inst.splitItemsOfCluster l)
          (inst.assignedItemsOfCluster ι) :=
  ⟨fun hiso l hne ↦ disjoint_union_left.mpr
    ⟨inst.disjoint_unsplitItemsOfCluster_assignedItemsOfCluster hne, hiso l hne⟩,
    fun h l hne ↦ (disjoint_union_left.mp (h l hne)).2⟩

/-- An MKPC instance has at least one isolated cluster $\iota \in \mathcal{C}$ with respect to its
current $\textsc{greedy}$ LP solution. The full hereditary isolation property (persistence after
removing arbitrary clusters) is formalized in `IterativeRoundingLP`. -/
def HasIsolatedCluster : Prop := ∃ ι : C, inst.IsIsolatedCluster ι

/-- Whenever $x^*_{jk} > 0$, knapsack $k$ has index at most the critical knapsack
$\kappa(\mathcal{C}(k))$ of its cluster. -/
lemma le_criticalKnapsack_of_greedyX_pos {j : S} {k : K} (hpos : 0 < inst.greedyX j k) :
    k ≤ inst.criticalKnapsack (inst.clusterOf k) := by
  by_contra hgt; push Not at hgt
  have hB0 : inst.reducedBudget k = 0 := inst.reducedBudget_of_gt_criticalKnapsack hgt
  have hpos_cost : 0 < inst.cost j * inst.greedyX j k := mul_pos (inst.cost_pos j) hpos
  have hle := (single_le_sum
    (fun j' _ ↦ mul_nonneg (inst.cost_nonneg j') (inst.greedyX_nonneg j' k))
    (mem_univ j)).trans (inst.sum_cost_mul_greedyX_le_reducedBudget k)
  linarith

/-- If $j_1$ is the split item of $k_1$ and $x^*_{j_2, k_1} > 0$, then $j_2 \le j_1$. -/
lemma le_of_isSplitItemOfKnapsack_of_pos {k₁ : K} {j₁ j₂ : S}
    (hsplit₁ : inst.IsSplitItemOfKnapsack k₁ j₁) (hpos : 0 < inst.greedyX j₂ k₁) : j₂ ≤ j₁ := by
  by_contra hgt; push Not at hgt
  linarith [inst.greedyX_eq_zero_of_isSplitItemOfKnapsack_of_lt hsplit₁ hgt]

/-- If $j_2 \in \mathcal{SS}$ is the split item of $k_2$ and $x^*_{j_2, k_1} > 0$, then
$k_1 \le k_2$ (since $k_2$ is the largest-index knapsack to which $j_2$ is positively assigned). -/
lemma le_knapsack_of_isSplitItemOfKnapsack_of_pos {k₁ k₂ : K} {j₂ : S}
    (hsplit₂ : inst.IsSplitItemOfKnapsack k₂ j₂) (hpos : 0 < inst.greedyX j₂ k₁) : k₁ ≤ k₂ := by
  by_contra hgt; push Not at hgt; linarith [hsplit₂.2.2 k₁ hgt]

/-- Every non-empty disentangled instance of MKPC admits an isolated cluster. -/
theorem exists_isolatedCluster_of_isDisentangled [Nonempty C] (hdis : inst.IsDisentangled) :
    inst.HasIsolatedCluster := by
  classical
  by_cases hSS : inst.splitItems.Nonempty
  · let SplitK := univ.filter (fun k : K ↦ ∃ j : S, (j, k) ∈ inst.greedyMatching)
    have hSplitK_ne : SplitK.Nonempty := by
      rcases hSS with ⟨j₀, hj₀⟩
      rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems hj₀ with ⟨k₀, hk₀⟩
      exact ⟨k₀, mem_filter.mpr ⟨mem_univ k₀, j₀, inst.mem_greedyMatching.mpr hk₀⟩⟩
    let k_max := SplitK.max' hSplitK_ne
    refine ⟨inst.clusterOf k_max, fun l hne ↦ disjoint_left.mpr (fun j hj_l hj_ι ↦ ?_)⟩
    rcases inst.mem_splitItemsOfCluster.mp hj_l with ⟨k_l, hk_l_cl, hsplit_l⟩
    rcases inst.mem_assignedItemsOfCluster.mp hj_ι with ⟨k_ι, hk_ι_cl, hpos_ι⟩
    have hk_l_mem : k_l ∈ SplitK :=
      mem_filter.mpr ⟨mem_univ k_l, j, inst.mem_greedyMatching.mpr hsplit_l⟩
    have hk_l_in_ι : k_l ∈ inst.knapsacksInCluster (inst.clusterOf k_max) :=
      hdis hk_ι_cl (inst.mem_knapsacksInCluster.mpr rfl)
        (inst.le_knapsack_of_isSplitItemOfKnapsack_of_pos hsplit_l hpos_ι)
        (le_max' SplitK k_l hk_l_mem)
    exact hne ((inst.mem_knapsacksInCluster.mp hk_l_cl).symm.trans
      (inst.mem_knapsacksInCluster.mp hk_l_in_ι))
  · refine ⟨Classical.arbitrary C, fun l _ ↦ ?_⟩
    rw [not_nonempty_iff_eq_empty] at hSS
    have hempty : inst.splitItemsOfCluster l = ∅ :=
      subset_empty.mp (hSS ▸ inst.splitItemsOfCluster_subset_splitItems l)
    rw [hempty]; exact disjoint_bot_left

/-! ### Section 5.2: Elementary Cluster Candidates and the Rounding Lemma (Lemma 7) -/

/-- For an isolated cluster $\iota \in \mathcal{C}$, every item $j \in \mathcal{A}(\iota)$ belongs
to $\mathcal{US}(\iota) \cup \mathcal{SS}(\iota)$. -/
lemma assignedItemsOfCluster_subset_union_of_isIsolatedCluster {ι : C}
    (hiso : inst.IsIsolatedCluster ι) :
    inst.assignedItemsOfCluster ι ⊆
      inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι := by
  intro j hj; rw [mem_union]
  rcases inst.mem_assignedItemsOfCluster.mp hj with ⟨k, hk_cl, hpos⟩
  rcases lt_or_eq_of_le (inst.greedyX_le_one j k) with hlt1 | heq1
  · rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems
      (inst.mem_splitItems.mpr ⟨k, hpos, hlt1⟩) with ⟨k', hk'⟩
    have hj_l : j ∈ inst.splitItemsOfCluster (inst.clusterOf k') :=
      inst.mem_splitItemsOfCluster.mpr ⟨k', inst.mem_knapsacksInCluster.mpr rfl, hk'⟩
    by_cases hne : inst.clusterOf k' = ι
    · exact Or.inr (hne ▸ hj_l)
    · exact False.elim (disjoint_left.mp (hiso _ hne) hj_l hj)
  · exact Or.inl (inst.mem_unsplitItemsOfCluster.mpr ⟨k, hk_cl, heq1⟩)

/-- Envelope indicator of items assigned to knapsack $k \in \mathcal{K}(l)$ either as an unsplit
item ($x^*_{jk} = 1$) or as the split item $\varsigma_k$ ($(j, k) \in M$). -/
noncomputable def clusterEnvelopeX (l : C) (j : S) (k : K) : ℝ :=
  if k ∈ inst.knapsacksInCluster l ∧
      (inst.greedyX j k = 1 ∨ (j, k) ∈ inst.greedyMatching) then 1 else 0

lemma clusterEnvelopeX_nonneg (l : C) (j : S) (k : K) : 0 ≤ inst.clusterEnvelopeX l j k := by
  unfold clusterEnvelopeX; split_ifs <;> norm_num

lemma clusterEnvelopeX_eq_zero_of_notMem {l : C} {k : K}
    (hk : k ∉ inst.knapsacksInCluster l) (j : S) : inst.clusterEnvelopeX l j k = 0 := by
  unfold clusterEnvelopeX; simp [hk]

lemma clusterEnvelopeX_eq_zero_of_notMem_union {l : C} {j : S}
    (hj : j ∉ inst.unsplitItemsOfCluster l ∪ inst.splitItemsOfCluster l) (k : K) :
    inst.clusterEnvelopeX l j k = 0 := by
  rw [mem_union, not_or] at hj; unfold clusterEnvelopeX
  split_ifs with h
  · rcases h.2 with h1 | hm
    · exact False.elim (hj.1 (inst.mem_unsplitItemsOfCluster.mpr ⟨k, h.1, h1⟩))
    · exact False.elim (hj.2 (inst.mem_splitItemsOfCluster.mpr
        ⟨k, h.1, inst.mem_greedyMatching.mp hm⟩))
  · rfl

lemma clusterEnvelopeX_of_budget_lt_cost (l : C) {j : S} {k : K}
    (hlt : inst.budget k < inst.cost j) : inst.clusterEnvelopeX l j k = 0 := by
  have h0 : inst.greedyX j k = 0 := inst.greedyX_of_budget_lt_cost hlt
  have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦ by
    linarith [(inst.mem_greedyMatching.mp hm).2.1]
  unfold clusterEnvelopeX; simp [h0, hnotm]

lemma sum_clusterEnvelopeX_knapsacksInCluster (l : C) (j : S) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.clusterEnvelopeX l j k =
      if j ∈ inst.unsplitItemsOfCluster l ∪ inst.splitItemsOfCluster l then 1 else 0 := by
  by_cases hj : j ∈ inst.unsplitItemsOfCluster l ∪ inst.splitItemsOfCluster l
  · simp only [hj, ↓reduceIte]
    rcases mem_union.mp hj with hunspl | hspl
    · rcases inst.mem_unsplitItemsOfCluster.mp hunspl with ⟨k₀, hk₀_cl, hk₀_eq⟩
      rw [← sum_subset (singleton_subset_iff.mpr hk₀_cl), sum_singleton]
      · unfold clusterEnvelopeX; simp [hk₀_cl, hk₀_eq]
      · intro k _ hkne; rw [mem_singleton] at hkne
        have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦ by
          linarith [inst.greedyX_lt_one_of_mem_splitItems (inst.mem_greedyMatching.mp hm).1 k₀]
        unfold clusterEnvelopeX; simp [inst.greedyX_eq_zero_of_eq_one hk₀_eq hkne, hnotm]
    · rcases inst.mem_splitItemsOfCluster.mp hspl with ⟨k₀, hk₀_cl, hk₀_split⟩
      have hk₀_m : (j, k₀) ∈ inst.greedyMatching := inst.mem_greedyMatching.mpr hk₀_split
      rw [← sum_subset (singleton_subset_iff.mpr hk₀_cl), sum_singleton]
      · unfold clusterEnvelopeX; simp [hk₀_cl, hk₀_m]
      · intro k _ hkne; rw [mem_singleton] at hkne
        have hne1 : inst.greedyX j k ≠ 1 := fun h1 ↦ by
          linarith [inst.greedyX_lt_one_of_mem_splitItems hk₀_split.1 k]
        have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦
          hkne (inst.isSplitItemOfKnapsack_knapsack_unique
            (inst.mem_greedyMatching.mp hm) hk₀_split)
        unfold clusterEnvelopeX; simp [hne1, hnotm]
  · simp only [hj, ↓reduceIte]
    exact sum_eq_zero (fun k _ ↦ inst.clusterEnvelopeX_eq_zero_of_notMem_union hj k)

lemma sum_clusterEnvelopeX_clusterOf_le_one (j : S) :
    ∑ k, inst.clusterEnvelopeX (inst.clusterOf k) j k ≤ 1 := by
  by_cases hunspl : j ∈ inst.unsplitItems
  · rcases inst.mem_unsplitItems.mp hunspl with ⟨k₀, hk₀⟩
    rw [← sum_subset (subset_univ ({k₀} : Finset K)), sum_singleton]
    · unfold clusterEnvelopeX; split_ifs <;> norm_num
    · intro k _ hkne; rw [mem_singleton] at hkne
      have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦ by
        linarith [inst.greedyX_lt_one_of_mem_splitItems (inst.mem_greedyMatching.mp hm).1 k₀]
      unfold clusterEnvelopeX; simp [inst.greedyX_eq_zero_of_eq_one hk₀ hkne, hnotm]
  · by_cases hspl : j ∈ inst.splitItems
    · rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems hspl with ⟨k₀, hk₀⟩
      rw [← sum_subset (subset_univ ({k₀} : Finset K)), sum_singleton]
      · unfold clusterEnvelopeX; split_ifs <;> norm_num
      · intro k _ hkne; rw [mem_singleton] at hkne
        have hne1 : inst.greedyX j k ≠ 1 := fun h1 ↦ hunspl (inst.mem_unsplitItems.mpr ⟨k, h1⟩)
        have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦
          hkne (inst.isSplitItemOfKnapsack_knapsack_unique (inst.mem_greedyMatching.mp hm) hk₀)
        unfold clusterEnvelopeX; simp [hne1, hnotm]
    · refine (le_of_eq (sum_eq_zero (fun k _ ↦ ?_))).trans zero_le_one
      have hne1 : inst.greedyX j k ≠ 1 := fun h1 ↦ hunspl (inst.mem_unsplitItems.mpr ⟨k, h1⟩)
      have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦ hspl (inst.mem_greedyMatching.mp hm).1
      unfold clusterEnvelopeX; simp [hne1, hnotm]

/-- First elementary candidate assignment matrix $\sigma_1$ on cluster $l \in \mathcal{C}$:
assigns $\mathcal{US}(k)$ to $k$ for every knapsack $k \in \mathcal{K}(l)$. -/
noncomputable def clusterCand1X (l : C) (j : S) (k : K) : ℝ :=
  if k ∈ inst.knapsacksInCluster l ∧ inst.greedyX j k = 1 then 1 else 0

/-- Second elementary candidate assignment matrix $\sigma_2$ on cluster $l \in \mathcal{C}$:
assigns the split item $\varsigma_k$ to $k$ for each $k \in \mathcal{K}(l)$ with $k < \kappa(l)$,
and assigns $\mathcal{US}(\kappa(l))$ to $\kappa(l)$. -/
noncomputable def clusterCand2X (l : C) (j : S) (k : K) : ℝ :=
  if k ∈ inst.knapsacksInCluster l then
    if (k < inst.criticalKnapsack l ∧ (j, k) ∈ inst.greedyMatching) ∨
        (k = inst.criticalKnapsack l ∧ inst.greedyX j k = 1) then 1 else 0
  else 0

/-- Third elementary candidate assignment matrix $\sigma_3$ on cluster $l \in \mathcal{C}$:
assigns the split item $\varsigma_{\kappa(l)}$ of the critical knapsack $\kappa(l)$ to
$\kappa(l)$. -/
noncomputable def clusterCand3X (l : C) (j : S) (k : K) : ℝ :=
  if k = inst.criticalKnapsack l ∧ (j, k) ∈ inst.greedyMatching then 1 else 0

/-- Fourth elementary candidate assignment matrix $\sigma_4$ on cluster $l \in \mathcal{C}$:
assigns $\mathcal{US}(k)$ to $k$ for each $k \in \mathcal{K}(l)$ with $k < \kappa(l)$, and
assigns the split item $\varsigma_{\kappa(l)}$ to $\kappa(l)$. -/
noncomputable def clusterCand4X (l : C) (j : S) (k : K) : ℝ :=
  if k ∈ inst.knapsacksInCluster l then
    if (k < inst.criticalKnapsack l ∧ inst.greedyX j k = 1) ∨
        (k = inst.criticalKnapsack l ∧ (j, k) ∈ inst.greedyMatching) then 1 else 0
  else 0

/-- The fourth elementary candidate $\sigma_4$ on cluster $l \in \mathcal{C}$ is cluster-feasible
if its total cost on $\mathcal{K}(l)$ is at most the cluster capacity $U_l$. -/
def IsClusterCand4Feasible (l : C) : Prop :=
  ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * inst.clusterCand4X l j k ≤
    inst.clusterCap l

lemma isIntegral_clusterCand1X (l : C) : IsIntegral (inst.clusterCand1X l) := fun _ _ ↦ by
  unfold clusterCand1X; split_ifs <;> simp

lemma isIntegral_clusterCand2X (l : C) : IsIntegral (inst.clusterCand2X l) := fun _ _ ↦ by
  unfold clusterCand2X; split_ifs <;> simp

lemma isIntegral_clusterCand3X (l : C) : IsIntegral (inst.clusterCand3X l) := fun _ _ ↦ by
  unfold clusterCand3X; split_ifs <;> simp

lemma isIntegral_clusterCand4X (l : C) : IsIntegral (inst.clusterCand4X l) := fun _ _ ↦ by
  unfold clusterCand4X; split_ifs <;> simp

lemma clusterCand1X_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.clusterCand1X l j k ≤ inst.clusterEnvelopeX l j k := by
  unfold clusterCand1X clusterEnvelopeX
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1, Or.inl h1.2⟩)
  · exact zero_le_one
  · exact le_rfl

lemma clusterCand3X_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.clusterCand3X l j k ≤ inst.clusterEnvelopeX l j k := by
  unfold clusterCand3X clusterEnvelopeX
  have hcrit := inst.criticalKnapsack_mem_knapsacksInCluster l
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨h1.1 ▸ hcrit, Or.inr h1.2⟩)
  · exact zero_le_one
  · exact le_rfl

lemma clusterCand4X_add_clusterCand2X (l : C) (j : S) (k : K) :
    inst.clusterCand4X l j k + inst.clusterCand2X l j k = inst.clusterEnvelopeX l j k := by
  by_cases hk : k ∈ inst.knapsacksInCluster l
  · have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    unfold clusterCand4X clusterCand2X clusterEnvelopeX
    simp only [hk, ↓reduceIte, true_and]
    by_cases h1 : inst.greedyX j k = 1
    · have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦ by
        linarith [inst.greedyX_lt_one_of_mem_splitItems (inst.mem_greedyMatching.mp hm).1 k]
      have hle : k ≤ inst.criticalKnapsack l :=
        hk_cl ▸ inst.le_criticalKnapsack_of_greedyX_pos (by linarith : 0 < inst.greedyX j k)
      rcases lt_or_eq_of_le hle with hlt | rfl
      · simp [h1, hnotm, hlt, ne_of_lt hlt]
      · simp [h1, hnotm]
    · by_cases hm : (j, k) ∈ inst.greedyMatching
      · have hle : k ≤ inst.criticalKnapsack l :=
          hk_cl ▸ inst.le_criticalKnapsack_of_greedyX_pos (inst.mem_greedyMatching.mp hm).2.1
        rcases lt_or_eq_of_le hle with hlt | rfl
        · simp [h1, hm, hlt, ne_of_lt hlt]
        · simp [h1, hm]
      · simp [h1, hm]
  · unfold clusterCand4X clusterCand2X clusterEnvelopeX; simp [hk]

lemma clusterCand2X_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.clusterCand2X l j k ≤ inst.clusterEnvelopeX l j k := by
  linarith [inst.clusterCand4X_add_clusterCand2X l j k,
    (inst.isIntegral_clusterCand4X l).nonneg j k]

lemma clusterCand4X_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.clusterCand4X l j k ≤ inst.clusterEnvelopeX l j k := by
  linarith [inst.clusterCand4X_add_clusterCand2X l j k,
    (inst.isIntegral_clusterCand2X l).nonneg j k]

lemma sum_clusterCand1X_knapsacksInCluster (l : C) (j : S) :
    ∑ k ∈ inst.knapsacksInCluster l, inst.clusterCand1X l j k =
      if j ∈ inst.unsplitItemsOfCluster l then 1 else 0 := by
  by_cases hj : j ∈ inst.unsplitItemsOfCluster l
  · simp only [hj, ↓reduceIte]
    rcases inst.mem_unsplitItemsOfCluster.mp hj with ⟨k₀, hk₀_cl, hk₀_eq⟩
    rw [← sum_subset (singleton_subset_iff.mpr hk₀_cl), sum_singleton]
    · unfold clusterCand1X; simp [hk₀_cl, hk₀_eq]
    · intro k _ hkne; rw [mem_singleton] at hkne
      unfold clusterCand1X; simp [inst.greedyX_eq_zero_of_eq_one hk₀_eq hkne]
  · simp only [hj, ↓reduceIte]
    refine sum_eq_zero (fun k hk ↦ ?_)
    have hne1 : inst.greedyX j k ≠ 1 :=
      fun h1 ↦ hj (inst.mem_unsplitItemsOfCluster.mpr ⟨k, hk, h1⟩)
    unfold clusterCand1X; simp [hne1]

lemma sum_cost_mul_clusterCand1X_eq (l : C) {k : K} (hk : k ∈ inst.knapsacksInCluster l) :
    ∑ j, inst.cost j * inst.clusterCand1X l j k =
      ∑ j ∈ inst.unsplitItemsOfKnapsack k, inst.cost j := by
  rw [unsplitItemsOfKnapsack, sum_filter]
  refine sum_congr rfl (fun j _ ↦ ?_)
  unfold clusterCand1X; by_cases h1 : inst.greedyX j k = 1 <;> simp [hk, h1]

lemma sum_cost_mul_clusterCand1X_le_reducedBudget (l : C) (k : K) :
    ∑ j, inst.cost j * inst.clusterCand1X l j k ≤ inst.reducedBudget k := by
  by_cases hk : k ∈ inst.knapsacksInCluster l
  · rw [inst.sum_cost_mul_clusterCand1X_eq l hk]
    exact inst.sum_cost_unsplitItemsOfKnapsack_le_reducedBudget k
  · rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand1X; simp [hk])]
    exact inst.reducedBudget_nonneg k

lemma sum_cost_mul_clusterCand2X_le_reducedBudget (l : C) (k : K) :
    ∑ j, inst.cost j * inst.clusterCand2X l j k ≤ inst.reducedBudget k := by
  by_cases hk : k ∈ inst.knapsacksInCluster l
  · have hk_cl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    rcases lt_trichotomy k (inst.criticalKnapsack l) with hlt | rfl | hgt
    · rw [inst.reducedBudget_of_lt_criticalKnapsack (by simpa [hk_cl] using hlt)]
      by_cases hex : ∃ j, (j, k) ∈ inst.greedyMatching
      · rcases hex with ⟨j₀, hj₀⟩
        rw [← sum_subset (subset_univ ({j₀} : Finset S)), sum_singleton]
        · unfold clusterCand2X; simp only [hk, hlt, hj₀, true_and, true_or, ↓reduceIte, mul_one]
          exact inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
            (inst.mem_greedyMatching.mp hj₀).2.1
        · intro j _ hjne; rw [mem_singleton] at hjne
          have hnotm : (j, k) ∉ inst.greedyMatching := fun hm ↦
            hjne (inst.isSplitItemOfKnapsack_unique
              (inst.mem_greedyMatching.mp hm) (inst.mem_greedyMatching.mp hj₀))
          unfold clusterCand2X; simp [hk, ne_of_lt hlt, hnotm]
      · push Not at hex
        rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand2X; simp [hk, ne_of_lt hlt, hex j])]
        exact inst.budget_nonneg k
    · have heq : ∑ j, inst.cost j * inst.clusterCand2X l j (inst.criticalKnapsack l) =
          ∑ j ∈ inst.unsplitItemsOfKnapsack (inst.criticalKnapsack l), inst.cost j := by
        rw [unsplitItemsOfKnapsack, sum_filter]; refine sum_congr rfl (fun j _ ↦ ?_)
        unfold clusterCand2X
        by_cases h1 : inst.greedyX j (inst.criticalKnapsack l) = 1 <;> simp [hk, h1]
      rw [heq]
      exact inst.sum_cost_unsplitItemsOfKnapsack_le_reducedBudget (inst.criticalKnapsack l)
    · rw [sum_eq_zero (fun j _ ↦ by
          unfold clusterCand2X; simp [hk, not_lt_of_gt hgt, ne_of_gt hgt])]
      exact inst.reducedBudget_nonneg k
  · rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand2X; simp [hk])]
    exact inst.reducedBudget_nonneg k

lemma sum_cost_mul_clusterCand3X_crit_eq (l : C) {j₀ : S}
    (hj₀ : (j₀, inst.criticalKnapsack l) ∈ inst.greedyMatching) :
    ∑ j, inst.cost j * inst.clusterCand3X l j (inst.criticalKnapsack l) = inst.cost j₀ := by
  rw [← sum_subset (subset_univ ({j₀} : Finset S)), sum_singleton]
  · unfold clusterCand3X; simp [hj₀]
  · intro j _ hjne; rw [mem_singleton] at hjne
    have hnotm : (j, inst.criticalKnapsack l) ∉ inst.greedyMatching := fun hm ↦
      hjne (inst.isSplitItemOfKnapsack_unique
        (inst.mem_greedyMatching.mp hm) (inst.mem_greedyMatching.mp hj₀))
    unfold clusterCand3X; simp [hnotm]

lemma sum_cost_mul_clusterCand3X_le (l : C) (k : K) :
    ∑ j, inst.cost j * inst.clusterCand3X l j k ≤
      if k = inst.criticalKnapsack l then inst.budget k else 0 := by
  by_cases hcrit : k = inst.criticalKnapsack l
  · subst hcrit; simp only [↓reduceIte]
    by_cases hex : ∃ j, (j, inst.criticalKnapsack l) ∈ inst.greedyMatching
    · rcases hex with ⟨j₀, hj₀⟩
      rw [inst.sum_cost_mul_clusterCand3X_crit_eq l hj₀]
      exact inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
        (inst.mem_greedyMatching.mp hj₀).2.1
    · push Not at hex
      rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand3X; simp [hex j])]
      exact inst.budget_nonneg _
  · simp only [hcrit, ↓reduceIte]
    exact le_of_eq (sum_eq_zero (fun j _ ↦ by unfold clusterCand3X; simp [hcrit]))

lemma sum_cost_mul_clusterCand4X_eq (l : C) {k : K} (hk : k ∈ inst.knapsacksInCluster l) :
    ∑ j, inst.cost j * inst.clusterCand4X l j k =
      if k < inst.criticalKnapsack l then ∑ j ∈ inst.unsplitItemsOfKnapsack k, inst.cost j
      else if k = inst.criticalKnapsack l then ∑ j, inst.cost j * inst.clusterCand3X l j k
      else 0 := by
  rcases lt_trichotomy k (inst.criticalKnapsack l) with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]; rw [unsplitItemsOfKnapsack, sum_filter]
    refine sum_congr rfl (fun j _ ↦ ?_); unfold clusterCand4X
    by_cases h1 : inst.greedyX j k = 1 <;> simp [hk, hlt, ne_of_lt hlt, h1]
  · simp only [lt_irrefl, ↓reduceIte]; refine sum_congr rfl (fun j _ ↦ ?_)
    unfold clusterCand4X clusterCand3X
    by_cases hm : (j, inst.criticalKnapsack l) ∈ inst.greedyMatching <;> simp [hk, hm]
  · simp only [not_lt_of_gt hgt, ne_of_gt hgt, ↓reduceIte]
    exact sum_eq_zero (fun j _ ↦ by
      unfold clusterCand4X; simp [hk, not_lt_of_gt hgt, ne_of_gt hgt])

lemma sum_cost_mul_clusterCand4X_le_budget (l : C) (k : K) :
    ∑ j, inst.cost j * inst.clusterCand4X l j k ≤ inst.budget k := by
  by_cases hk : k ∈ inst.knapsacksInCluster l
  · rw [inst.sum_cost_mul_clusterCand4X_eq l hk]; split_ifs with hlt heq
    · exact (inst.sum_cost_unsplitItemsOfKnapsack_le_reducedBudget k).trans
        (inst.reducedBudget_le_budget k)
    · refine (inst.sum_cost_mul_clusterCand3X_le l k).trans ?_; simp [heq]
    · exact inst.budget_nonneg k
  · rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand4X; simp [hk])]; exact inst.budget_nonneg k

lemma isClusterCand4Feasible_of_no_critSplit {l : C}
    (hno : ∀ j : S, (j, inst.criticalKnapsack l) ∉ inst.greedyMatching) :
    inst.IsClusterCand4Feasible l := by
  unfold IsClusterCand4Feasible; rw [← inst.sum_reducedBudget_knapsacksInCluster l]
  refine sum_le_sum (fun k hk ↦ ?_); rw [inst.sum_cost_mul_clusterCand4X_eq l hk]
  split_ifs with hlt heq
  · exact inst.sum_cost_unsplitItemsOfKnapsack_le_reducedBudget k
  · subst heq; rw [sum_eq_zero (fun j _ ↦ by unfold clusterCand3X; simp [hno j])]
    exact inst.reducedBudget_nonneg _
  · exact inst.reducedBudget_nonneg k

lemma sum_cost_mul_clusterCand4X_le_unsplit_add_crit (l : C) {j₀ : S}
    (hj₀ : (j₀, inst.criticalKnapsack l) ∈ inst.greedyMatching) :
    ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * inst.clusterCand4X l j k ≤
      (∑ j ∈ inst.unsplitItemsOfCluster l, ∑ k ∈ inst.knapsacksInCluster l,
        inst.cost j * inst.greedyX j k) + inst.cost j₀ := by
  have hκ_cl := inst.criticalKnapsack_mem_knapsacksInCluster l
  rw [← sum_erase_add _ _ hκ_cl, inst.sum_cost_mul_clusterCand4X_eq l hκ_cl]
  simp only [lt_irrefl, ↓reduceIte, inst.sum_cost_mul_clusterCand3X_crit_eq l hj₀]
  refine add_le_add_left ?_ _; rw [inst.sum_unsplitItemsOfCluster]
  refine (sum_le_sum (fun k hk ↦ ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun k _ _ ↦ sum_nonneg (fun j _ ↦ sum_nonneg (fun k' _ ↦
        mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k')))))
  have hkne : k ≠ inst.criticalKnapsack l := (mem_erase.mp hk).1
  have hk_cl : k ∈ inst.knapsacksInCluster l := (mem_erase.mp hk).2
  rw [inst.sum_cost_mul_clusterCand4X_eq l hk_cl]; simp only [hkne, ↓reduceIte]
  split_ifs with hlt
  · refine sum_le_sum (fun j hj ↦ ?_)
    have h1 : inst.greedyX j k = 1 := inst.mem_unsplitItemsOfKnapsack.mp hj
    calc
      inst.cost j = inst.cost j * inst.greedyX j k := by rw [h1, mul_one]
      _ ≤ ∑ k' ∈ inst.knapsacksInCluster l, inst.cost j * inst.greedyX j k' :=
        single_le_sum
          (fun k' _ ↦ mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k')) hk_cl
  · exact sum_nonneg (fun j _ ↦ sum_nonneg (fun k' _ ↦
      mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k')))

lemma sum_unsplit_add_split_cost_le_clusterCap (l : C) :
    (∑ j ∈ inst.unsplitItemsOfCluster l, ∑ k ∈ inst.knapsacksInCluster l,
      inst.cost j * inst.greedyX j k) +
    (∑ j ∈ inst.splitItemsOfCluster l, ∑ k ∈ inst.knapsacksInCluster l,
      inst.cost j * inst.greedyX j k) ≤ inst.clusterCap l := by
  rw [← sum_union (inst.disjoint_unsplitItemsOfCluster_splitItemsOfCluster l l),
      ← inst.sum_reducedBudget_knapsacksInCluster l]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ ↦ sum_nonneg (fun k _ ↦
      mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k)))).trans ?_
  rw [sum_comm]; exact sum_le_sum (fun k _ ↦ inst.sum_cost_mul_greedyX_le_reducedBudget k)

lemma isClusterCand4Feasible_of_critSplit_sum_eq_one {l : C}
    (hcrit : ∀ j : S, inst.IsSplitItemOfKnapsack (inst.criticalKnapsack l) j →
      ∑ k ∈ inst.knapsacksInCluster l, inst.greedyX j k = 1) :
    inst.IsClusterCand4Feasible l := by
  by_cases hex : ∃ j, (j, inst.criticalKnapsack l) ∈ inst.greedyMatching
  · rcases hex with ⟨j₀, hj₀⟩
    have hsplit₀ := inst.mem_greedyMatching.mp hj₀
    have hj₀_SS : j₀ ∈ inst.splitItemsOfCluster l := inst.mem_splitItemsOfCluster.mpr
      ⟨inst.criticalKnapsack l, inst.criticalKnapsack_mem_knapsacksInCluster l, hsplit₀⟩
    have hc₀ : inst.cost j₀ ≤
        ∑ j ∈ inst.splitItemsOfCluster l, ∑ k ∈ inst.knapsacksInCluster l,
          inst.cost j * inst.greedyX j k := by
      have h1 : inst.cost j₀ =
          ∑ k ∈ inst.knapsacksInCluster l, inst.cost j₀ * inst.greedyX j₀ k := by
        rw [← mul_sum, hcrit j₀ hsplit₀, mul_one]
      rw [h1]
      exact single_le_sum (fun j _ ↦ sum_nonneg (fun k _ ↦
        mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k))) hj₀_SS
    unfold IsClusterCand4Feasible
    linarith [inst.sum_cost_mul_clusterCand4X_le_unsplit_add_crit l hj₀,
      inst.sum_unsplit_add_split_cost_le_clusterCap l]
  · push Not at hex; exact inst.isClusterCand4Feasible_of_no_critSplit hex

/-- The profit $\sum_{j \in \mathcal{S}} \sum_{k \in \mathcal{K}(l)} p_j x_{jk}$ achieved on
cluster $l \in \mathcal{C}$ by an assignment matrix $x$. -/
noncomputable def clusterCandidateProfit (l : C) (x : S → K → ℝ) : ℝ :=
  ∑ j, ∑ k ∈ inst.knapsacksInCluster l, inst.profit j * x j k

/-- The fractional LP profit
$\sum_{j \in \mathcal{S}} \left(\sum_{k \in \mathcal{K}(l)} x_{jk}\right)
  \left(\sum_{k' \in \mathcal{K}(l)} p_j x^*_{jk'}\right)$
covered on cluster $l \in \mathcal{C}$ by an assignment matrix $x$ (the intermediate term of
the single-cluster rounding inequality chain). -/
noncomputable def clusterCandidateLPWeight (l : C) (x : S → K → ℝ) : ℝ :=
  ∑ j, (∑ k ∈ inst.knapsacksInCluster l, x j k) *
    (∑ k' ∈ inst.knapsacksInCluster l, inst.profit j * inst.greedyX j k')

/-- Best elementary candidate assignment matrix on cluster $l \in \mathcal{C}$: when
`clusterCand4X l` is cluster-feasible, selects whichever of `clusterCand4X l` and
`clusterCand2X l` covers the larger fractional LP profit on $\mathcal{K}(l)$; otherwise, selects
whichever of `clusterCand1X l`, `clusterCand2X l`, and `clusterCand3X l` achieves the maximum
integral profit on $\mathcal{K}(l)$. -/
noncomputable def bestClusterCandidateX (l : C) : S → K → ℝ := by
  classical
  exact
    if inst.IsClusterCand4Feasible l then
      if inst.clusterCandidateLPWeight l (inst.clusterCand2X l) ≤
          inst.clusterCandidateLPWeight l (inst.clusterCand4X l) then
        inst.clusterCand4X l else inst.clusterCand2X l
    else if inst.clusterCandidateProfit l (inst.clusterCand2X l) ≤
        inst.clusterCandidateProfit l (inst.clusterCand1X l) ∧
        inst.clusterCandidateProfit l (inst.clusterCand3X l) ≤
        inst.clusterCandidateProfit l (inst.clusterCand1X l) then
      inst.clusterCand1X l
    else if inst.clusterCandidateProfit l (inst.clusterCand3X l) ≤
        inst.clusterCandidateProfit l (inst.clusterCand2X l) then
      inst.clusterCand2X l else inst.clusterCand3X l

lemma bestClusterCandidateX_choice (l : C) :
    (inst.IsClusterCand4Feasible l ∧ inst.bestClusterCandidateX l = inst.clusterCand4X l) ∨
    (inst.bestClusterCandidateX l = inst.clusterCand1X l) ∨
    (inst.bestClusterCandidateX l = inst.clusterCand2X l) ∨
    (inst.bestClusterCandidateX l = inst.clusterCand3X l) := by
  unfold bestClusterCandidateX; split_ifs with h4
  · exact Or.inl ⟨h4, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma isIntegral_bestClusterCandidateX (l : C) : IsIntegral (inst.bestClusterCandidateX l) := by
  rcases inst.bestClusterCandidateX_choice l with ⟨_, h⟩ | h | h | h <;> rw [h]
  · exact inst.isIntegral_clusterCand4X l
  · exact inst.isIntegral_clusterCand1X l
  · exact inst.isIntegral_clusterCand2X l
  · exact inst.isIntegral_clusterCand3X l

lemma bestClusterCandidateX_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.bestClusterCandidateX l j k ≤ inst.clusterEnvelopeX l j k := by
  rcases inst.bestClusterCandidateX_choice l with ⟨_, h⟩ | h | h | h <;> rw [h]
  · exact inst.clusterCand4X_le_clusterEnvelopeX l j k
  · exact inst.clusterCand1X_le_clusterEnvelopeX l j k
  · exact inst.clusterCand2X_le_clusterEnvelopeX l j k
  · exact inst.clusterCand3X_le_clusterEnvelopeX l j k

lemma sum_cost_mul_bestClusterCandidateX_le_budget (l : C) (k : K) :
    ∑ j, inst.cost j * inst.bestClusterCandidateX l j k ≤ inst.budget k := by
  rcases inst.bestClusterCandidateX_choice l with ⟨_, h⟩ | h | h | h <;> rw [h]
  · exact inst.sum_cost_mul_clusterCand4X_le_budget l k
  · exact (inst.sum_cost_mul_clusterCand1X_le_reducedBudget l k).trans
      (inst.reducedBudget_le_budget k)
  · exact (inst.sum_cost_mul_clusterCand2X_le_reducedBudget l k).trans
      (inst.reducedBudget_le_budget k)
  · refine (inst.sum_cost_mul_clusterCand3X_le l k).trans ?_
    split_ifs; · exact le_rfl
    · exact inst.budget_nonneg k

lemma sum_cost_mul_bestClusterCandidateX_le_clusterCap (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * inst.bestClusterCandidateX l j k ≤
      inst.clusterCap l := by
  rcases inst.bestClusterCandidateX_choice l with ⟨h4, h⟩ | h | h | h <;> rw [h]
  · exact h4
  · rw [← inst.sum_reducedBudget_knapsacksInCluster l]
    exact sum_le_sum (fun k _ ↦ inst.sum_cost_mul_clusterCand1X_le_reducedBudget l k)
  · rw [← inst.sum_reducedBudget_knapsacksInCluster l]
    exact sum_le_sum (fun k _ ↦ inst.sum_cost_mul_clusterCand2X_le_reducedBudget l k)
  · calc
      ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * inst.clusterCand3X l j k
        ≤ ∑ k ∈ inst.knapsacksInCluster l,
            (if k = inst.criticalKnapsack l then inst.budget k else 0) :=
          sum_le_sum (fun k _ ↦ inst.sum_cost_mul_clusterCand3X_le l k)
      _ = inst.budget (inst.criticalKnapsack l) := by
          rw [← sum_subset (singleton_subset_iff.mpr
              (inst.criticalKnapsack_mem_knapsacksInCluster l)), sum_singleton,
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
          intro k _ hkne; rw [mem_singleton] at hkne; simp [hkne]
      _ ≤ inst.clusterCap l :=
          inst.toMCPCInstance.budget_le_clusterCap_of_mem
            (inst.criticalKnapsack_mem_knapsacksInCluster l)

lemma sum_greedyX_eq_sum_union_of_isIsolatedCluster {ι : C}
    (hiso : inst.IsIsolatedCluster ι) (f : S → K → ℝ)
    (hf0 : ∀ j k, inst.greedyX j k = 0 → f j k = 0) :
    ∑ j, ∑ k ∈ inst.knapsacksInCluster ι, f j k =
      (∑ j ∈ inst.unsplitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι, f j k) +
        (∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι, f j k) := by
  rw [← sum_union (inst.disjoint_unsplitItemsOfCluster_splitItemsOfCluster ι ι),
      ← sum_subset (subset_univ (inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι))]
  intro j _ hjnot; refine sum_eq_zero (fun k hk ↦ ?_)
  have hnotA : j ∉ inst.assignedItemsOfCluster ι :=
    fun hA ↦ hjnot (inst.assignedItemsOfCluster_subset_union_of_isIsolatedCluster hiso hA)
  have hle0 : inst.greedyX j k ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact hnotA (inst.mem_assignedItemsOfCluster.mpr ⟨k, hk, hpos⟩)
  exact hf0 j k (le_antisymm hle0 (inst.greedyX_nonneg j k))

lemma clusterCandidateLPWeight_clusterCand4X_add_clusterCand2X {ι : C}
    (hiso : inst.IsIsolatedCluster ι) :
    inst.clusterCandidateLPWeight ι (inst.clusterCand4X ι) +
      inst.clusterCandidateLPWeight ι (inst.clusterCand2X ι) =
      ∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k := by
  unfold clusterCandidateLPWeight; rw [← sum_add_distrib]
  have hrew :
      (∑ j, ((∑ k ∈ inst.knapsacksInCluster ι, inst.clusterCand4X ι j k) *
          (∑ k' ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k') +
        (∑ k ∈ inst.knapsacksInCluster ι, inst.clusterCand2X ι j k) *
          (∑ k' ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k'))) =
      ∑ j ∈ inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι,
        ∑ k' ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k' := by
    rw [← sum_subset (subset_univ (inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι))]
    · refine sum_congr rfl (fun j hj ↦ ?_); rw [← add_mul, ← sum_add_distrib]
      have hsum1 : ∑ k ∈ inst.knapsacksInCluster ι,
          (inst.clusterCand4X ι j k + inst.clusterCand2X ι j k) = 1 := by
        simp_rw [inst.clusterCand4X_add_clusterCand2X]
        rw [inst.sum_clusterEnvelopeX_knapsacksInCluster]; simp [hj]
      rw [hsum1, one_mul]
    · intro j _ hjnot; rw [← add_mul, ← sum_add_distrib]
      have hsum0 : ∑ k ∈ inst.knapsacksInCluster ι,
          (inst.clusterCand4X ι j k + inst.clusterCand2X ι j k) = 0 := by
        simp_rw [inst.clusterCand4X_add_clusterCand2X]
        rw [inst.sum_clusterEnvelopeX_knapsacksInCluster]; simp [hjnot]
      rw [hsum0, zero_mul]
  rw [hrew, sum_union (inst.disjoint_unsplitItemsOfCluster_splitItemsOfCluster ι ι)]
  exact (inst.sum_greedyX_eq_sum_union_of_isIsolatedCluster hiso
    (fun j k ↦ inst.profit j * inst.greedyX j k) (fun _ _ h0 ↦ by rw [h0, mul_zero])).symm

lemma clusterCandidateLPWeight_le_clusterCandidateProfit (l : C) {x : S → K → ℝ}
    (hx_nn : ∀ j k, 0 ≤ x j k) :
    inst.clusterCandidateLPWeight l x ≤ inst.clusterCandidateProfit l x := by
  unfold clusterCandidateLPWeight clusterCandidateProfit
  refine sum_le_sum (fun j _ ↦ ?_); conv_rhs => rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg (fun k _ ↦ hx_nn j k)); rw [← mul_sum]
  exact mul_le_of_le_one_right (inst.profit_nonneg j)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ ↦ inst.greedyX_nonneg j k)).trans (inst.sum_greedyX_le_one j))

lemma sum_unsplitItemsOfCluster_profit_mul_greedyX_le_clusterCand1X (l : C) :
    ∑ j ∈ inst.unsplitItemsOfCluster l,
        ∑ k ∈ inst.knapsacksInCluster l, inst.profit j * inst.greedyX j k ≤
      inst.clusterCandidateProfit l (inst.clusterCand1X l) := by
  unfold clusterCandidateProfit
  rw [← sum_subset (subset_univ (inst.unsplitItemsOfCluster l))]
  · refine sum_le_sum (fun j hj ↦ ?_)
    rw [← mul_sum, ← mul_sum, inst.sum_clusterCand1X_knapsacksInCluster]
    simp only [hj, ↓reduceIte, mul_one]
    exact mul_le_of_le_one_right (inst.profit_nonneg j)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ ↦ inst.greedyX_nonneg j k)).trans (inst.sum_greedyX_le_one j))
  · intro j _ hjnot; rw [← mul_sum, inst.sum_clusterCand1X_knapsacksInCluster]; simp [hjnot]

lemma half_sum_greedyX_le_bestClusterCandidateX_of_cand4_feasible {ι : C}
    (hiso : inst.IsIsolatedCluster ι) (h4 : inst.IsClusterCand4Feasible ι) :
    (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
      inst.clusterCandidateLPWeight ι (inst.bestClusterCandidateX ι) := by
  have hsum := inst.clusterCandidateLPWeight_clusterCand4X_add_clusterCand2X hiso
  unfold bestClusterCandidateX; simp only [h4, ↓reduceIte]; split_ifs with hle <;> linarith

lemma half_sum_greedyX_le_bestClusterCandidateX_of_not_cand4_feasible
    (heff_ord : inst.IsEfficiencyOrdered) {ι : C} (hiso : inst.IsIsolatedCluster ι)
    (hnot4 : ¬inst.IsClusterCand4Feasible ι) :
    (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
      inst.clusterCandidateProfit ι (inst.bestClusterCandidateX ι) := by
  have hex_star : ∃ j_star, (j_star, inst.criticalKnapsack ι) ∈ inst.greedyMatching := by
    by_contra hno; push Not at hno
    exact hnot4 (inst.isClusterCand4Feasible_of_no_critSplit hno)
  rcases hex_star with ⟨j_star, hj_star_m⟩
  have hsplit_star := inst.mem_greedyMatching.mp hj_star_m
  have hκ_cl := inst.criticalKnapsack_mem_knapsacksInCluster ι
  have hj_star_SS : j_star ∈ inst.splitItemsOfCluster ι :=
    inst.mem_splitItemsOfCluster.mpr ⟨inst.criticalKnapsack ι, hκ_cl, hsplit_star⟩
  have hU_lt : inst.clusterCap ι <
      ∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.cost j * inst.clusterCand4X ι j k := by
    unfold IsClusterCand4Feasible at hnot4; linarith
  have hSS_cost_lt :
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
        inst.cost j * inst.greedyX j k < inst.cost j_star := by
    linarith [inst.sum_cost_mul_clusterCand4X_le_unsplit_add_crit ι hj_star_m,
      inst.sum_unsplit_add_split_cost_le_clusterCap ι]
  have hSS_ne : (inst.splitItemsOfCluster ι).Nonempty := ⟨j_star, hj_star_SS⟩
  set j_min := (inst.splitItemsOfCluster ι).min' hSS_ne
  have hj_min_SS : j_min ∈ inst.splitItemsOfCluster ι := min'_mem _ hSS_ne
  have hSS_profit_le :
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
        inst.profit j * inst.greedyX j k ≤
      inst.efficiencyRatio j_min * inst.cost j_star := by
    calc
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
          inst.profit j * inst.greedyX j k
        ≤ ∑ j ∈ inst.splitItemsOfCluster ι,
            inst.efficiencyRatio j_min *
              (∑ k ∈ inst.knapsacksInCluster ι, inst.cost j * inst.greedyX j k) := by
          refine sum_le_sum (fun j hj ↦ ?_)
          have hrew : ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k =
              inst.efficiencyRatio j *
                (∑ k ∈ inst.knapsacksInCluster ι, inst.cost j * inst.greedyX j k) := by
            rw [mul_sum]; refine sum_congr rfl (fun k _ ↦ ?_)
            rw [← mul_assoc, inst.efficiencyRatio_mul_cost j]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right
            (heff_ord (min'_le (inst.splitItemsOfCluster ι) j hj))
            (sum_nonneg (fun k _ ↦ mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k)))
      _ = inst.efficiencyRatio j_min *
            (∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
              inst.cost j * inst.greedyX j k) := by rw [← mul_sum]
      _ ≤ inst.efficiencyRatio j_min * inst.cost j_star :=
          mul_le_mul_of_nonneg_left hSS_cost_lt.le (inst.efficiencyRatio_nonneg j_min)
  have hP1 := inst.sum_unsplitItemsOfCluster_profit_mul_greedyX_le_clusterCand1X ι
  have hW_decomp := inst.sum_greedyX_eq_sum_union_of_isIsolatedCluster hiso
    (fun j k ↦ inst.profit j * inst.greedyX j k) (fun _ _ h0 ↦ by rw [h0, mul_zero])
  have hbest_ge :
      inst.clusterCandidateProfit ι (inst.clusterCand1X ι) ≤
        inst.clusterCandidateProfit ι (inst.bestClusterCandidateX ι) ∧
      inst.clusterCandidateProfit ι (inst.clusterCand2X ι) ≤
        inst.clusterCandidateProfit ι (inst.bestClusterCandidateX ι) ∧
      inst.clusterCandidateProfit ι (inst.clusterCand3X ι) ≤
        inst.clusterCandidateProfit ι (inst.bestClusterCandidateX ι) := by
    unfold bestClusterCandidateX; simp only [hnot4, ↓reduceIte]
    split_ifs with h1 h2
    · exact ⟨le_rfl, h1.1, h1.2⟩
    · push Not at h1
      by_cases h21 : inst.clusterCandidateProfit ι (inst.clusterCand2X ι) ≤
          inst.clusterCandidateProfit ι (inst.clusterCand1X ι)
      · exact False.elim (not_lt_of_ge (h2.trans h21) (h1 h21))
      · push Not at h21; exact ⟨h21.le, le_rfl, h2⟩
    · push Not at h1 h2
      by_cases h21 : inst.clusterCandidateProfit ι (inst.clusterCand2X ι) ≤
          inst.clusterCandidateProfit ι (inst.clusterCand1X ι)
      · exact ⟨(h1 h21).le, h2.le, le_rfl⟩
      · push Not at h21; exact ⟨(h21.trans h2).le, h2.le, le_rfl⟩
  have hmin_le_star : j_min ≤ j_star := min'_le (inst.splitItemsOfCluster ι) j_star hj_star_SS
  rcases eq_or_lt_of_le hmin_le_star with heq | hlt
  · have hP3 : inst.efficiencyRatio j_min * inst.cost j_star ≤
        inst.clusterCandidateProfit ι (inst.clusterCand3X ι) := by
      rw [heq, inst.efficiencyRatio_mul_cost j_star]; unfold clusterCandidateProfit
      have h1 : inst.profit j_star =
          inst.profit j_star * inst.clusterCand3X ι j_star (inst.criticalKnapsack ι) := by
        unfold clusterCand3X; simp [hj_star_m]
      rw [h1]
      exact (single_le_sum (fun k _ ↦ mul_nonneg (inst.profit_nonneg j_star)
        ((inst.isIntegral_clusterCand3X ι).nonneg j_star k)) hκ_cl).trans
        (single_le_sum (fun j _ ↦ sum_nonneg (fun k _ ↦ mul_nonneg (inst.profit_nonneg j)
          ((inst.isIntegral_clusterCand3X ι).nonneg j k))) (mem_univ j_star))
    linarith [hbest_ge.1, hbest_ge.2.2]
  · rcases inst.mem_splitItemsOfCluster.mp hj_min_SS with ⟨k₀, hk₀_cl, hsplit₀⟩
    have hk₀_le : k₀ ≤ inst.criticalKnapsack ι :=
      (inst.mem_knapsacksInCluster.mp hk₀_cl) ▸
        inst.le_criticalKnapsack_of_greedyX_pos hsplit₀.2.1
    have hk₀_ne : k₀ ≠ inst.criticalKnapsack ι := fun hk₀_eq ↦
      ne_of_lt hlt (inst.isSplitItemOfKnapsack_unique (hk₀_eq ▸ hsplit₀) hsplit_star)
    have hk₀_lt : k₀ < inst.criticalKnapsack ι := lt_of_le_of_ne hk₀_le hk₀_ne
    have hB_lt_cmin : inst.budget (inst.criticalKnapsack ι) < inst.cost j_min := by
      by_contra hcb; push Not at hcb
      rcases inst.greedyX_dichotomy hcb with hsum1 | hexh
      · have hsum0 :
            ∑ k' ∈ univ.filter (inst.criticalKnapsack ι ≤ ·), inst.greedyX j_min k' = 0 :=
          sum_eq_zero (fun k' hk' ↦
            hsplit₀.2.2 k' (lt_of_lt_of_le hk₀_lt (mem_filter.mp hk').2))
        linarith
      · linarith [inst.greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget hexh hlt,
          hsplit_star.2.1]
    have hcstar_le : inst.cost j_star ≤ inst.cost j_min :=
      (inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
        hsplit_star.2.1).trans hB_lt_cmin.le
    have hP2 : inst.efficiencyRatio j_min * inst.cost j_star ≤
        inst.clusterCandidateProfit ι (inst.clusterCand2X ι) := by
      have hk₀_m : (j_min, k₀) ∈ inst.greedyMatching := inst.mem_greedyMatching.mpr hsplit₀
      calc
        inst.efficiencyRatio j_min * inst.cost j_star
          ≤ inst.efficiencyRatio j_min * inst.cost j_min :=
            mul_le_mul_of_nonneg_left hcstar_le (inst.efficiencyRatio_nonneg j_min)
        _ = inst.profit j_min := inst.efficiencyRatio_mul_cost j_min
        _ = inst.profit j_min * inst.clusterCand2X ι j_min k₀ := by
            unfold clusterCand2X; simp [hk₀_cl, hk₀_lt, hk₀_m]
        _ ≤ ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j_min * inst.clusterCand2X ι j_min k :=
            single_le_sum (fun k _ ↦ mul_nonneg (inst.profit_nonneg j_min)
              ((inst.isIntegral_clusterCand2X ι).nonneg j_min k)) hk₀_cl
        _ ≤ inst.clusterCandidateProfit ι (inst.clusterCand2X ι) :=
            single_le_sum (fun j _ ↦ sum_nonneg (fun k _ ↦ mul_nonneg (inst.profit_nonneg j)
              ((inst.isIntegral_clusterCand2X ι).nonneg j k))) (mem_univ j_min)
    linarith [hbest_ge.1, hbest_ge.2.1]

lemma half_sum_greedyX_le_clusterCandidateProfit_bestClusterCandidateX
    (heff_ord : inst.IsEfficiencyOrdered) {ι : C} (hiso : inst.IsIsolatedCluster ι) :
    (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
      inst.clusterCandidateProfit ι (inst.bestClusterCandidateX ι) := by
  by_cases h4 : inst.IsClusterCand4Feasible ι
  · exact (inst.half_sum_greedyX_le_bestClusterCandidateX_of_cand4_feasible hiso h4).trans
      (inst.clusterCandidateLPWeight_le_clusterCandidateProfit ι
        (inst.isIntegral_bestClusterCandidateX ι).nonneg)
  · exact inst.half_sum_greedyX_le_bestClusterCandidateX_of_not_cand4_feasible heff_ord hiso h4

lemma bestClusterCandidateX_eq_zero_of_notMem {l : C} {k : K}
    (hk : k ∉ inst.knapsacksInCluster l) (j : S) : inst.bestClusterCandidateX l j k = 0 :=
  le_antisymm
    ((inst.bestClusterCandidateX_le_clusterEnvelopeX l j k).trans
      (le_of_eq (inst.clusterEnvelopeX_eq_zero_of_notMem hk j)))
    ((inst.isIntegral_bestClusterCandidateX l).nonneg j k)

/-- Candidate assignment matrix for disentangled instances on cluster $l \in \mathcal{C}$:
uses `bestClusterCandidateX l` (which selects $\arg\max_{x \in \{\sigma_2, \sigma_4\}} W_l(x)$)
when `clusterCand4X l` is cluster-feasible, and `clusterCand1X l` otherwise. -/
noncomputable def disentangledClusterCandidateX (l : C) : S → K → ℝ := by
  classical
  exact if inst.IsClusterCand4Feasible l then inst.bestClusterCandidateX l else inst.clusterCand1X l

lemma isIntegral_disentangledClusterCandidateX (l : C) :
    IsIntegral (inst.disentangledClusterCandidateX l) := by
  unfold disentangledClusterCandidateX; split_ifs
  · exact inst.isIntegral_bestClusterCandidateX l
  · exact inst.isIntegral_clusterCand1X l

lemma disentangledClusterCandidateX_le_clusterEnvelopeX (l : C) (j : S) (k : K) :
    inst.disentangledClusterCandidateX l j k ≤ inst.clusterEnvelopeX l j k := by
  unfold disentangledClusterCandidateX; split_ifs
  · exact inst.bestClusterCandidateX_le_clusterEnvelopeX l j k
  · exact inst.clusterCand1X_le_clusterEnvelopeX l j k

lemma sum_cost_mul_disentangledClusterCandidateX_le_budget (l : C) (k : K) :
    ∑ j, inst.cost j * inst.disentangledClusterCandidateX l j k ≤ inst.budget k := by
  unfold disentangledClusterCandidateX; split_ifs
  · exact inst.sum_cost_mul_bestClusterCandidateX_le_budget l k
  · exact (inst.sum_cost_mul_clusterCand1X_le_reducedBudget l k).trans
      (inst.reducedBudget_le_budget k)

lemma sum_cost_mul_disentangledClusterCandidateX_le_clusterCap (l : C) :
    ∑ k ∈ inst.knapsacksInCluster l, ∑ j,
        inst.cost j * inst.disentangledClusterCandidateX l j k ≤
      inst.clusterCap l := by
  unfold disentangledClusterCandidateX; split_ifs
  · exact inst.sum_cost_mul_bestClusterCandidateX_le_clusterCap l
  · rw [← inst.sum_reducedBudget_knapsacksInCluster l]
    exact sum_le_sum (fun k _ ↦ inst.sum_cost_mul_clusterCand1X_le_reducedBudget l k)

lemma clusterCandidateLPWeight_clusterCand1X (l : C) :
    inst.clusterCandidateLPWeight l (inst.clusterCand1X l) =
      ∑ j ∈ inst.unsplitItemsOfCluster l,
        ∑ k ∈ inst.knapsacksInCluster l, inst.profit j * inst.greedyX j k := by
  unfold clusterCandidateLPWeight
  rw [← sum_subset (subset_univ (inst.unsplitItemsOfCluster l))]
  · refine sum_congr rfl (fun j hj ↦ ?_)
    rw [inst.sum_clusterCand1X_knapsacksInCluster]; simp [hj]
  · intro j _ hjnot; rw [inst.sum_clusterCand1X_knapsacksInCluster]; simp [hjnot]

lemma half_sum_greedyX_le_clusterCand1X_of_isDisentangled_not_cand4
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hdis : inst.IsDisentangled) {ι : C} (hiso : inst.IsIsolatedCluster ι)
    (hnot4 : ¬inst.IsClusterCand4Feasible ι) :
    (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
      inst.clusterCandidateLPWeight ι (inst.clusterCand1X ι) := by
  classical
  have hex_star : ∃ j_star, (j_star, inst.criticalKnapsack ι) ∈ inst.greedyMatching := by
    by_contra hno; push Not at hno; exact hnot4 (inst.isClusterCand4Feasible_of_no_critSplit hno)
  rcases hex_star with ⟨j_star, hj_star_m⟩
  have hsplit_star := inst.mem_greedyMatching.mp hj_star_m
  have hκ_cl := inst.criticalKnapsack_mem_knapsacksInCluster ι
  have hsum_lt_one : ∑ k ∈ inst.knapsacksInCluster ι, inst.greedyX j_star k < 1 := by
    refine lt_of_le_of_ne ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ ↦ inst.greedyX_nonneg j_star k)).trans (inst.sum_greedyX_le_one j_star))
      (fun heq ↦ hnot4 (inst.isClusterCand4Feasible_of_critSplit_sum_eq_one (fun j hsp ↦ ?_)))
    rwa [inst.isSplitItemOfKnapsack_unique hsp hsplit_star]
  have hU_lt : inst.clusterCap ι <
      ∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.cost j * inst.clusterCand4X ι j k := by
    unfold IsClusterCand4Feasible at hnot4; linarith
  have hSS_cost_lt :
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
        inst.cost j * inst.greedyX j k < inst.cost j_star := by
    linarith [inst.sum_cost_mul_clusterCand4X_le_unsplit_add_crit ι hj_star_m,
      inst.sum_unsplit_add_split_cost_le_clusterCap ι]
  have hsat_lt : ∀ k ∈ inst.knapsacksInCluster ι, k < inst.criticalKnapsack ι →
      ∑ j ∈ univ.filter (· ≤ j_star), inst.cost j * inst.greedyX j k = inst.reducedBudget k := by
    intro k hk_cl hlt
    have hcb : inst.cost j_star ≤ inst.budget k :=
      (inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
        hsplit_star.2.1).trans (hk_ord hlt.le)
    rcases inst.greedyX_dichotomy hcb with hsum1 | hexh
    · exfalso
      have hle_cl : ∑ k' ∈ univ.filter (k ≤ ·), inst.greedyX j_star k' ≤
          ∑ k' ∈ inst.knapsacksInCluster ι, inst.greedyX j_star k' := by
        rw [← sum_subset (s₁ := (univ.filter (k ≤ ·)).filter (· ≤ inst.criticalKnapsack ι))
            (filter_subset _ _)]
        · refine sum_le_sum_of_subset_of_nonneg (fun k' hk' ↦ ?_)
            (fun k' _ _ ↦ inst.greedyX_nonneg j_star k')
          rw [mem_filter, mem_filter] at hk'
          exact hdis hk_cl hκ_cl hk'.1.2 hk'.2
        · intro k' hk' hnot; rw [mem_filter] at hk'
          have hgt : inst.criticalKnapsack ι < k' :=
            lt_of_not_ge (fun hle ↦ hnot (mem_filter.mpr ⟨mem_filter.mpr hk', hle⟩))
          exact hsplit_star.2.2 k' hgt
      linarith
    · exact hexh
  have hex_unsplit_lt : ∃ j_u : S, ∃ k_u ∈ inst.knapsacksInCluster ι,
      k_u < inst.criticalKnapsack ι ∧ inst.greedyX j_u k_u = 1 := by
    by_contra hno; push Not at hno
    have hle : ∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.cost j * inst.clusterCand4X ι j k ≤
        inst.clusterCap ι := by
      rw [← sum_erase_add _ _ hκ_cl, inst.sum_cost_mul_clusterCand4X_eq ι hκ_cl]
      simp only [lt_irrefl, ↓reduceIte, inst.sum_cost_mul_clusterCand3X_crit_eq ι hj_star_m]
      have hzero : ∑ k ∈ (inst.knapsacksInCluster ι).erase (inst.criticalKnapsack ι),
          ∑ j, inst.cost j * inst.clusterCand4X ι j k = 0 := by
        refine sum_eq_zero (fun k hk ↦ ?_)
        have hk_cl : k ∈ inst.knapsacksInCluster ι := (mem_erase.mp hk).2
        have hkne : k ≠ inst.criticalKnapsack ι := (mem_erase.mp hk).1
        rw [inst.sum_cost_mul_clusterCand4X_eq ι hk_cl]; simp only [hkne, ↓reduceIte]
        split_ifs with hlt
        · exact sum_eq_zero (fun j hj ↦
            False.elim (hno j k hk_cl hlt (inst.mem_unsplitItemsOfKnapsack.mp hj)))
        · rfl
      rw [hzero, zero_add]
      exact (inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
        hsplit_star.2.1).trans (inst.toMCPCInstance.budget_le_clusterCap_of_mem hκ_cl)
    linarith
  rcases hex_unsplit_lt with ⟨j_u, k_u, hk_u_cl, hk_u_lt, hju1⟩
  let S_lt : Finset S := univ.filter (fun j ↦
    ∃ k ∈ inst.knapsacksInCluster ι, k < inst.criticalKnapsack ι ∧ 0 < inst.greedyX j k)
  have hj_u_Slt : j_u ∈ S_lt :=
    mem_filter.mpr ⟨mem_univ j_u, k_u, hk_u_cl, hk_u_lt, by linarith⟩
  have hSlt_ne : S_lt.Nonempty := ⟨j_u, hj_u_Slt⟩
  set j₀ := S_lt.min' hSlt_ne
  have hj₀_Slt : j₀ ∈ S_lt := min'_mem S_lt hSlt_ne
  have hj₀_lt_star : j₀ < j_star := by
    have hju_le : j_u ≤ j_star := by
      by_contra hgt; push Not at hgt
      have h0 := inst.greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget
        (hsat_lt k_u hk_u_cl hk_u_lt) hgt
      linarith
    have hju_ne : j_u ≠ j_star := fun heq ↦ by
      subst heq; linarith [inst.greedyX_lt_one_of_mem_splitItems hsplit_star.1 k_u]
    exact lt_of_le_of_lt (min'_le S_lt j_u hj_u_Slt) (lt_of_le_of_ne hju_le hju_ne)
  let K₀ : Finset K := (inst.knapsacksInCluster ι).filter (fun k ↦
    k < inst.criticalKnapsack ι ∧ 0 < inst.greedyX j₀ k)
  have hK₀_ne : K₀.Nonempty := by
    rcases (mem_filter.mp hj₀_Slt).2 with ⟨k, hk_cl, hlt, hpos⟩
    exact ⟨k, mem_filter.mpr ⟨hk_cl, hlt, hpos⟩⟩
  set k₁ := K₀.max' hK₀_ne
  have hk₁_mem : k₁ ∈ K₀ := max'_mem K₀ hK₀_ne
  have hk₁_cl : k₁ ∈ inst.knapsacksInCluster ι := (mem_filter.mp hk₁_mem).1
  have hk₁_lt : k₁ < inst.criticalKnapsack ι := (mem_filter.mp hk₁_mem).2.1
  have hk₁_pos : 0 < inst.greedyX j₀ k₁ := (mem_filter.mp hk₁_mem).2.2
  have hj₀_k₁_eq_one : inst.greedyX j₀ k₁ = 1 := by
    have hcb : inst.cost j₀ ≤ inst.budget k₁ :=
      inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos hk₁_pos
    have hprev_j : ∑ j ∈ univ.filter (· < j₀), inst.cost j * inst.greedyX j k₁ = 0 := by
      refine sum_eq_zero (fun j hj ↦ ?_)
      have hle0 : inst.greedyX j k₁ ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact not_le_of_gt (mem_filter.mp hj).2
          (min'_le S_lt j (mem_filter.mpr ⟨mem_univ j, k₁, hk₁_cl, hk₁_lt, hpos⟩))
      rw [le_antisymm hle0 (inst.greedyX_nonneg j k₁), mul_zero]
    have hprev_k : ∑ k' ∈ univ.filter (k₁ < ·), inst.greedyX j₀ k' = 0 := by
      refine sum_eq_zero (fun k' hk' ↦ ?_)
      have hk₁_lt' : k₁ < k' := (mem_filter.mp hk').2
      have hle0 : inst.greedyX j₀ k' ≤ 0 := by
        by_contra hpos; push Not at hpos
        by_cases hk'_cl : k' ∈ inst.knapsacksInCluster ι
        · have hk'_le : k' ≤ inst.criticalKnapsack ι :=
            (inst.mem_knapsacksInCluster.mp hk'_cl) ▸ inst.le_criticalKnapsack_of_greedyX_pos hpos
          rcases lt_or_eq_of_le hk'_le with hlt' | heq'
          · exact not_le_of_gt hk₁_lt' (le_max' K₀ k' (mem_filter.mpr ⟨hk'_cl, hlt', hpos⟩))
          · subst heq'
            have hcbκ : inst.cost j₀ ≤ inst.budget (inst.criticalKnapsack ι) :=
              inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos hpos
            rcases inst.greedyX_dichotomy hcbκ with hsum1 | hexh
            · have hle_sub : ∑ k'' ∈ univ.filter (inst.criticalKnapsack ι ≤ ·),
                  inst.greedyX j₀ k'' + inst.greedyX j₀ k₁ ≤ ∑ k'', inst.greedyX j₀ k'' := by
                have hnot : k₁ ∉ univ.filter (inst.criticalKnapsack ι ≤ ·) := by
                  simp [not_le_of_gt hk₁_lt]
                rw [add_comm, ← sum_insert hnot]
                exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  (fun k'' _ _ ↦ inst.greedyX_nonneg j₀ k'')
              linarith [inst.sum_greedyX_le_one j₀]
            · linarith [inst.greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget hexh
                hj₀_lt_star, hsplit_star.2.1]
        · have hj₀_lt1 : inst.greedyX j₀ k₁ < 1 := by
            have hsum2 : inst.greedyX j₀ k₁ + inst.greedyX j₀ k' ≤ ∑ k'', inst.greedyX j₀ k'' := by
              rw [← sum_pair (ne_of_lt hk₁_lt')]
              exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun k'' _ _ ↦ inst.greedyX_nonneg j₀ k'')
            linarith [inst.sum_greedyX_le_one j₀]
          rcases inst.exists_isSplitItemOfKnapsack_of_mem_splitItems
              (inst.mem_splitItems.mpr ⟨k₁, hk₁_pos, hj₀_lt1⟩) with ⟨k_m, hk_m⟩
          have hk'_le_m : k' ≤ k_m := inst.le_knapsack_of_isSplitItemOfKnapsack_of_pos hk_m hpos
          have hkm_not : k_m ∉ inst.knapsacksInCluster ι := fun hkm_cl ↦
            hk'_cl (hdis hk₁_cl hkm_cl hk₁_lt'.le hk'_le_m)
          have hne_cl : inst.clusterOf k_m ≠ ι := fun heq ↦
            hkm_not (inst.mem_knapsacksInCluster.mpr heq)
          exact disjoint_left.mp (hiso (inst.clusterOf k_m) hne_cl)
            (inst.mem_splitItemsOfCluster.mpr ⟨k_m, inst.mem_knapsacksInCluster.mpr rfl, hk_m⟩)
            (inst.mem_assignedItemsOfCluster.mpr ⟨k₁, hk₁_cl, hk₁_pos⟩)
      exact le_antisymm hle0 (inst.greedyX_nonneg j₀ k')
    have hred : inst.reducedBudget k₁ = inst.budget k₁ :=
      inst.reducedBudget_of_lt_criticalKnapsack
        (by simpa [inst.mem_knapsacksInCluster.mp hk₁_cl] using hk₁_lt)
    rw [inst.greedyX_eq j₀ k₁, hprev_k, hprev_j, hred]; simp only [hcb, ↓reduceIte, sub_zero]
    exact min_eq_left ((one_le_div (inst.cost_pos j₀)).mpr hcb)
  have hB_lt_c0 : inst.budget (inst.criticalKnapsack ι) < inst.cost j₀ := by
    by_contra hcb; push Not at hcb
    rcases inst.greedyX_dichotomy hcb with hsum1 | hexh
    · have hsum0 :
          ∑ k' ∈ univ.filter (inst.criticalKnapsack ι ≤ ·), inst.greedyX j₀ k' = 0 :=
        sum_eq_zero (fun k' hk' ↦ inst.greedyX_eq_zero_of_eq_one hj₀_k₁_eq_one
          (ne_of_gt (lt_of_lt_of_le hk₁_lt (mem_filter.mp hk').2)))
      linarith
    · linarith [inst.greedyX_eq_zero_of_sum_cost_filter_le_eq_reducedBudget hexh hj₀_lt_star,
        hsplit_star.2.1]
  have hcstar_le : inst.cost j_star ≤ inst.cost j₀ :=
    (inst.isFeasibleMCPCLP_greedyX.toIsFeasibleLP.cost_le_budget_of_pos
      hsplit_star.2.1).trans hB_lt_c0.le
  have hj₀_le_SS : ∀ j ∈ inst.splitItemsOfCluster ι, j₀ ≤ j := by
    intro j hj; rcases inst.mem_splitItemsOfCluster.mp hj with ⟨k, hk_cl, hsp⟩
    have hk_le : k ≤ inst.criticalKnapsack ι :=
      (inst.mem_knapsacksInCluster.mp hk_cl) ▸ inst.le_criticalKnapsack_of_greedyX_pos hsp.2.1
    rcases lt_or_eq_of_le hk_le with hlt | heq
    · exact min'_le S_lt j (mem_filter.mpr ⟨mem_univ j, k, hk_cl, hlt, hsp.2.1⟩)
    · have hjeq : j = j_star := inst.isSplitItemOfKnapsack_unique (heq ▸ hsp) hsplit_star
      exact hjeq ▸ hj₀_lt_star.le
  have hSS_le_p0 :
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
        inst.profit j * inst.greedyX j k ≤ inst.profit j₀ := by
    calc
      ∑ j ∈ inst.splitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
          inst.profit j * inst.greedyX j k
        ≤ ∑ j ∈ inst.splitItemsOfCluster ι, inst.efficiencyRatio j₀ *
            (∑ k ∈ inst.knapsacksInCluster ι, inst.cost j * inst.greedyX j k) := by
          refine sum_le_sum (fun j hj ↦ ?_)
          have hrew : ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k =
              inst.efficiencyRatio j *
                (∑ k ∈ inst.knapsacksInCluster ι, inst.cost j * inst.greedyX j k) := by
            rw [mul_sum]; refine sum_congr rfl (fun k _ ↦ by
              rw [← mul_assoc, inst.efficiencyRatio_mul_cost j])
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (heff_ord (hj₀_le_SS j hj))
            (sum_nonneg (fun k _ ↦ mul_nonneg (inst.cost_nonneg j) (inst.greedyX_nonneg j k)))
      _ = inst.efficiencyRatio j₀ * (∑ j ∈ inst.splitItemsOfCluster ι,
            ∑ k ∈ inst.knapsacksInCluster ι, inst.cost j * inst.greedyX j k) := by rw [← mul_sum]
      _ ≤ inst.efficiencyRatio j₀ * inst.cost j_star :=
          mul_le_mul_of_nonneg_left hSS_cost_lt.le (inst.efficiencyRatio_nonneg j₀)
      _ ≤ inst.efficiencyRatio j₀ * inst.cost j₀ :=
          mul_le_mul_of_nonneg_left hcstar_le (inst.efficiencyRatio_nonneg j₀)
      _ = inst.profit j₀ := inst.efficiencyRatio_mul_cost j₀
  have hp0_le_US : inst.profit j₀ ≤
      ∑ j ∈ inst.unsplitItemsOfCluster ι, ∑ k ∈ inst.knapsacksInCluster ι,
        inst.profit j * inst.greedyX j k := by
    have hj₀_US : j₀ ∈ inst.unsplitItemsOfCluster ι :=
      inst.mem_unsplitItemsOfCluster.mpr ⟨k₁, hk₁_cl, hj₀_k₁_eq_one⟩
    have h1 : inst.profit j₀ = inst.profit j₀ * inst.greedyX j₀ k₁ := by rw [hj₀_k₁_eq_one, mul_one]
    rw [h1]
    exact (single_le_sum (fun k _ ↦ mul_nonneg (inst.profit_nonneg j₀) (inst.greedyX_nonneg j₀ k))
      hk₁_cl).trans (single_le_sum (fun j _ ↦ sum_nonneg (fun k _ ↦
        mul_nonneg (inst.profit_nonneg j) (inst.greedyX_nonneg j k))) hj₀_US)
  have hW_decomp := inst.sum_greedyX_eq_sum_union_of_isIsolatedCluster hiso
    (fun j k ↦ inst.profit j * inst.greedyX j k) (fun _ _ h0 ↦ by rw [h0, mul_zero])
  rw [inst.clusterCandidateLPWeight_clusterCand1X ι]; linarith

lemma half_sum_greedyX_le_disentangledClusterCandidateX
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hdis : inst.IsDisentangled) {ι : C} (hiso : inst.IsIsolatedCluster ι) :
    (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
      inst.clusterCandidateLPWeight ι (inst.disentangledClusterCandidateX ι) := by
  unfold disentangledClusterCandidateX; split_ifs with h4
  · exact inst.half_sum_greedyX_le_bestClusterCandidateX_of_cand4_feasible hiso h4
  · exact inst.half_sum_greedyX_le_clusterCand1X_of_isDisentangled_not_cand4 hk_ord heff_ord hdis
      hiso h4

/-! ### Section 5.2: Turning Single-Cluster Candidate Matrices into Feasible Assignments -/

omit [LinearOrder S] [Fintype K] [LinearOrder K] in
lemma sum_assignedSubsets (σ : S → Option K) (f : S → ℝ) :
    ∑ j ∈ assignedSubsets σ, f j = ∑ j : S, if (σ j).isSome then f j else 0 :=
  sum_filter _ _

private lemma sum_le_one_of_le_clusterEnvelopeX {l : C} {x : S → K → ℝ}
    (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k) (j : S) : ∑ k, x j k ≤ 1 := by
  refine (sum_le_sum (fun k _ ↦ ?_)).trans (inst.sum_clusterEnvelopeX_clusterOf_le_one j)
  by_cases hk : k ∈ inst.knapsacksInCluster l
  · rw [inst.mem_knapsacksInCluster.mp hk]; exact hle j k
  · exact (hle j k).trans (by
      rw [inst.clusterEnvelopeX_eq_zero_of_notMem hk j]; exact inst.clusterEnvelopeX_nonneg _ _ _)

private lemma isFeasibleLP_of_singleClusterCandidate {l : C} {x : S → K → ℝ}
    (hint : IsIntegral x) (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k)
    (hbud : ∀ k, ∑ j, inst.cost j * x j k ≤ inst.budget k) :
    inst.toMCPCInstance.toMCPKInstance.IsFeasibleLP x where
  nonneg := hint.nonneg
  le_one j k := by rcases hint j k with h0 | h1 <;> linarith
  budget_le := hbud
  sum_le_one := inst.sum_le_one_of_le_clusterEnvelopeX hle
  zero_of_budget_lt_cost j k hlt := le_antisymm
    ((hle j k).trans (le_of_eq (inst.clusterEnvelopeX_of_budget_lt_cost l hlt))) (hint.nonneg j k)

private lemma isFeasibleMCPCAssignment_lpToAssignment_of_singleCluster {l : C} {x : S → K → ℝ}
    (hint : IsIntegral x) (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k)
    (hbud : ∀ k, ∑ j, inst.cost j * x j k ≤ inst.budget k)
    (hcap : ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.cost j * x j k ≤ inst.clusterCap l) :
    inst.toMCPCInstance.IsFeasibleMCPCAssignment (MCPKInstance.lpToAssignment x) := by
  have hLP := inst.isFeasibleLP_of_singleClusterCandidate hint hle hbud
  refine ⟨inst.toMCPCInstance.toMCPKInstance.isFeasibleMCPKAssignment_lpToAssignment hLP hint,
    fun l' ↦ ?_⟩
  change ∑ k ∈ inst.knapsacksInCluster l',
      inst.toMCPCInstance.knapsackLoad (MCPKInstance.lpToAssignment x) k ≤ inst.clusterCap l'
  have hload_eq : ∀ k ∈ inst.knapsacksInCluster l',
      inst.toMCPCInstance.knapsackLoad (MCPKInstance.lpToAssignment x) k =
        ∑ j, inst.cost j * x j k := fun k _ ↦ by
    rw [← inst.toMCPCInstance.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad,
        MCPKInstance.assignmentToLP_lpToAssignment hint hLP.sum_le_one]; rfl
  rw [sum_congr rfl hload_eq]
  by_cases hll : l' = l
  · subst hll; exact hcap
  · refine (le_of_eq (sum_eq_zero (fun k hk ↦ sum_eq_zero (fun j _ ↦ ?_)))).trans
      (inst.clusterCap_nonneg l')
    have hnot : k ∉ inst.knapsacksInCluster l := fun hkl ↦
      hll ((inst.mem_knapsacksInCluster.mp hk).symm.trans (inst.mem_knapsacksInCluster.mp hkl))
    have hx0 : x j k = 0 := le_antisymm
      ((hle j k).trans (le_of_eq (inst.clusterEnvelopeX_eq_zero_of_notMem hnot j)))
      (hint.nonneg j k)
    rw [hx0, mul_zero]

private lemma sum_assignedSubsets_lpToAssignment_of_singleCluster {l : C} {x : S → K → ℝ}
    (hint : IsIntegral x) (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k) (f : S → ℝ) :
    ∑ j ∈ assignedSubsets (MCPKInstance.lpToAssignment x), f j =
      ∑ j, ∑ k ∈ inst.knapsacksInCluster l, f j * x j k := by
  have hsum := inst.sum_le_one_of_le_clusterEnvelopeX hle
  rw [sum_assignedSubsets]; refine sum_congr rfl (fun j _ ↦ ?_)
  have h1 : (if (MCPKInstance.lpToAssignment x j).isSome then f j else 0) = ∑ k, f j * x j k := by
    conv_rhs =>
      rw [← mul_sum, ← MCPKInstance.assignmentToLP_lpToAssignment hint hsum,
          MCPKInstance.sum_assignmentToLP_eq]
    split_ifs <;> ring
  rw [h1, ← sum_subset (subset_univ (inst.knapsacksInCluster l))]
  intro k _ hknot
  have hx0 : x j k = 0 := le_antisymm
    ((hle j k).trans (le_of_eq (inst.clusterEnvelopeX_eq_zero_of_notMem hknot j))) (hint.nonneg j k)
  rw [hx0, mul_zero]

private lemma sum_lpWeight_assignedSubsets_of_singleCluster {l : C} {x : S → K → ℝ}
    (hint : IsIntegral x) (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k) :
    ∑ j ∈ assignedSubsets (MCPKInstance.lpToAssignment x),
        ∑ k ∈ inst.knapsacksInCluster l, inst.profit j * inst.greedyX j k =
      inst.clusterCandidateLPWeight l x := by
  rw [inst.sum_assignedSubsets_lpToAssignment_of_singleCluster hint hle]
  exact sum_congr rfl (fun j _ ↦ by rw [← mul_sum, mul_comm])

private lemma lpToAssignment_support_of_singleCluster {l : C} {x : S → K → ℝ}
    (hint : IsIntegral x) (hle : ∀ j k, x j k ≤ inst.clusterEnvelopeX l j k) {j : S} {k : K}
    (hjk : MCPKInstance.lpToAssignment x j = some k) :
    j ∈ inst.unsplitItemsOfCluster l ∪ inst.splitItemsOfCluster l ∧
      k ∈ inst.knapsacksInCluster l := by
  have h1 : x j k = 1 :=
    (MCPKInstance.lpToAssignment_eq_some_iff hint (inst.sum_le_one_of_le_clusterEnvelopeX hle)).mp
      hjk
  have henv : 1 ≤ inst.clusterEnvelopeX l j k := h1 ▸ hle j k
  refine ⟨?_, ?_⟩
  · by_contra hj; rw [inst.clusterEnvelopeX_eq_zero_of_notMem_union hj k] at henv; linarith
  · by_contra hk; rw [inst.clusterEnvelopeX_eq_zero_of_notMem hk j] at henv; linarith

/-- **Lemma 7 (Rounding Lemma) on disentangled instances**: for every disentangled MKPC instance
(ordered by non-increasing capacities and efficiency ratios) and every isolated cluster
$\iota \in \mathcal{C}$, there exists a feasible assignment $\sigma$ supported on
$\mathcal{US}(\iota) \cup \mathcal{SS}(\iota) \to \mathcal{K}(\iota)$ satisfying the full
three-term inequality chain of Equation (5) unconditionally. -/
theorem roundingLemma_full_chain_of_isDisentangled
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hdis : inst.IsDisentangled) {ι : C} (hiso : inst.IsIsolatedCluster ι) :
    ∃ σ : S → Option K, inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (∀ j k, σ j = some k →
        j ∈ inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι ∧
          k ∈ inst.knapsacksInCluster ι) ∧
      (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ∧
      ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ≤
        ∑ j ∈ assignedSubsets σ, inst.profit j := by
  have hint := inst.isIntegral_disentangledClusterCandidateX ι
  have hle := inst.disentangledClusterCandidateX_le_clusterEnvelopeX ι
  refine ⟨MCPKInstance.lpToAssignment (inst.disentangledClusterCandidateX ι),
    inst.isFeasibleMCPCAssignment_lpToAssignment_of_singleCluster hint hle
      (inst.sum_cost_mul_disentangledClusterCandidateX_le_budget ι)
      (inst.sum_cost_mul_disentangledClusterCandidateX_le_clusterCap ι),
    fun _ _ hjk ↦ inst.lpToAssignment_support_of_singleCluster hint hle hjk, ?_, ?_⟩
  · rw [inst.sum_lpWeight_assignedSubsets_of_singleCluster hint hle]
    exact inst.half_sum_greedyX_le_disentangledClusterCandidateX hk_ord heff_ord hdis hiso
  · rw [inst.sum_lpWeight_assignedSubsets_of_singleCluster hint hle,
        inst.sum_assignedSubsets_lpToAssignment_of_singleCluster hint hle inst.profit]
    exact inst.clusterCandidateLPWeight_le_clusterCandidateProfit ι hint.nonneg

/-- For any isolated cluster $\iota \in \mathcal{C}$ on which the fourth elementary candidate
`clusterCand4X ι` is cluster-feasible, there exists a feasible assignment $\sigma$ supported on
$\mathcal{US}(\iota) \cup \mathcal{SS}(\iota) \to \mathcal{K}(\iota)$ satisfying the full
three-term single-cluster rounding inequality chain of Equation (5). -/
theorem roundingLemma_full_chain_of_cand4_feasible {ι : C}
    (hiso : inst.IsIsolatedCluster ι) (h4 : inst.IsClusterCand4Feasible ι) :
    ∃ σ : S → Option K, inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (∀ j k, σ j = some k →
        j ∈ inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι ∧
          k ∈ inst.knapsacksInCluster ι) ∧
      (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ∧
      ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ≤
        ∑ j ∈ assignedSubsets σ, inst.profit j := by
  have hint := inst.isIntegral_bestClusterCandidateX ι
  have hle := inst.bestClusterCandidateX_le_clusterEnvelopeX ι
  refine ⟨MCPKInstance.lpToAssignment (inst.bestClusterCandidateX ι),
    inst.isFeasibleMCPCAssignment_lpToAssignment_of_singleCluster hint hle
      (inst.sum_cost_mul_bestClusterCandidateX_le_budget ι)
      (inst.sum_cost_mul_bestClusterCandidateX_le_clusterCap ι),
    fun _ _ hjk ↦ inst.lpToAssignment_support_of_singleCluster hint hle hjk, ?_, ?_⟩
  · rw [inst.sum_lpWeight_assignedSubsets_of_singleCluster hint hle]
    exact inst.half_sum_greedyX_le_bestClusterCandidateX_of_cand4_feasible hiso h4
  · rw [inst.sum_lpWeight_assignedSubsets_of_singleCluster hint hle,
        inst.sum_assignedSubsets_lpToAssignment_of_singleCluster hint hle inst.profit]
    exact inst.clusterCandidateLPWeight_le_clusterCandidateProfit ι hint.nonneg

/-- Whenever every split item of the critical knapsack $\kappa(\iota)$ of an isolated cluster
$\iota \in \mathcal{C}$ is fully assigned within $\mathcal{K}(\iota)$ (including when
$\kappa(\iota)$ has no split item), there exists a feasible assignment $\sigma$ supported on
$\mathcal{US}(\iota) \cup \mathcal{SS}(\iota) \to \mathcal{K}(\iota)$ satisfying the full
three-term single-cluster rounding inequality chain of Equation (5). -/
theorem roundingLemma_full_chain_of_critSplit_in_cluster {ι : C} (hiso : inst.IsIsolatedCluster ι)
    (hcrit : ∀ j : S, inst.IsSplitItemOfKnapsack (inst.criticalKnapsack ι) j →
      ∑ k ∈ inst.knapsacksInCluster ι, inst.greedyX j k = 1) :
    ∃ σ : S → Option K, inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (∀ j k, σ j = some k →
        j ∈ inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι ∧
          k ∈ inst.knapsacksInCluster ι) ∧
      (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ∧
      ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ≤
        ∑ j ∈ assignedSubsets σ, inst.profit j :=
  inst.roundingLemma_full_chain_of_cand4_feasible hiso
    (inst.isClusterCand4Feasible_of_critSplit_sum_eq_one hcrit)

/-- Unconditional single-cluster rounding guarantee: for any isolated cluster
$\iota \in \mathcal{C}$ (possibly with interleaved knapsack capacities), when items are ordered by
non-increasing efficiency ratios, there exists a feasible assignment
$\sigma : \mathcal{S} \to \mathcal{K} \cup \{0\}$ assigning only items from
$\mathcal{US}(\iota) \cup \mathcal{SS}(\iota)$ to knapsacks in $\mathcal{K}(\iota)$ such that both
the first inequality and the outer $\frac{1}{2}$-recovery bound of Equation (5) hold. -/
theorem roundingLemma_exists_assignment (heff_ord : inst.IsEfficiencyOrdered)
    {ι : C} (hiso : inst.IsIsolatedCluster ι) :
    ∃ σ : S → Option K, inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (∀ j k, σ j = some k →
        j ∈ inst.unsplitItemsOfCluster ι ∪ inst.splitItemsOfCluster ι ∧
          k ∈ inst.knapsacksInCluster ι) ∧
      ∑ j ∈ assignedSubsets σ, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k ≤
        ∑ j ∈ assignedSubsets σ, inst.profit j ∧
      (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * inst.greedyX j k) ≤
        ∑ j ∈ assignedSubsets σ, inst.profit j := by
  have hint := inst.isIntegral_bestClusterCandidateX ι
  have hle := inst.bestClusterCandidateX_le_clusterEnvelopeX ι
  refine ⟨MCPKInstance.lpToAssignment (inst.bestClusterCandidateX ι),
    inst.isFeasibleMCPCAssignment_lpToAssignment_of_singleCluster hint hle
      (inst.sum_cost_mul_bestClusterCandidateX_le_budget ι)
      (inst.sum_cost_mul_bestClusterCandidateX_le_clusterCap ι),
    fun _ _ hjk ↦ inst.lpToAssignment_support_of_singleCluster hint hle hjk, ?_, ?_⟩
  · rw [inst.sum_lpWeight_assignedSubsets_of_singleCluster hint hle,
        inst.sum_assignedSubsets_lpToAssignment_of_singleCluster hint hle inst.profit]
    exact inst.clusterCandidateLPWeight_le_clusterCandidateProfit ι hint.nonneg
  · rw [inst.sum_assignedSubsets_lpToAssignment_of_singleCluster hint hle inst.profit]
    exact inst.half_sum_greedyX_le_clusterCandidateProfit_bestClusterCandidateX heff_ord hiso

end MKPCInstance

end Papers.arxiv_2012_04420
