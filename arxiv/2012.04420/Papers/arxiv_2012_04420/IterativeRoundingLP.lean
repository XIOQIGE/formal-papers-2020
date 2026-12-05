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

public import Papers.arxiv_2012_04420.IterativeRounding

/-!
# Residual Sub-Instances, Iterative LP Relaxation, and Greedy $L^1$-Contraction

This module formalizes the structural LP foundations for Algorithm 3 in Section 5.2 of Guido
Schäfer and Bernard G. Zweers, *Maximum Coverage with Cluster Constraints: An LP-Based
Approximation Technique* (`arXiv:2012.04420v1`), covering sub-instance restriction, the isolation
and hereditary isolation properties, residual iterative LP relaxations (Equations (6a)--(6b)),
and one-step $L^1$-contraction plus discrete Abel summation for $\textsc{greedy}$. All proofs
rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04420.MKPCInstance.restrict`,
  `Papers.arxiv_2012_04420.MKPCInstance.restrictGreedyX`: Restriction of an MKPC instance to
  subsets of clusters and items and the ambient zero-extended $\textsc{greedy}$ LP solution.
* `Papers.arxiv_2012_04420.MKPCInstance.SatisfiesIsolationProperty`,
  `Papers.arxiv_2012_04420.MKPCInstance.SatisfiesHereditaryIsolation`,
  `Papers.arxiv_2012_04420.MKPCInstance.satisfiesHereditaryIsolation_of_isDisentangled`:
  Cluster-removal and hereditary isolation properties and their satisfaction by disentangled
  instances.
* `Papers.arxiv_2012_04420.MKPCInstance.IsFeasibleIterativeLP`,
  `Papers.arxiv_2012_04420.MKPCInstance.iterativeLPX`,
  `Papers.arxiv_2012_04420.MKPCInstance.iterativeLPZ`,
  `Papers.arxiv_2012_04420.MKPCInstance.isFeasibleIterativeLP_iterativeLPX`,
  `Papers.arxiv_2012_04420.MKPCInstance.mkpcLPObj_le_iterativeLPX`: Residual iterative LP
  relaxations $\mathrm{LP}^{(i+1)}$ (Equations (6a)--(6b)) and exact optimality of the residual
  $\textsc{greedy}$ solution.
* `Papers.arxiv_2012_04420.MKPCInstance.sum_max_prefix_cost_sub_le`,
  `Papers.arxiv_2012_04420.MKPCInstance.sum_mul_le_sum_mul_of_antitone_nonneg`,
  `Papers.arxiv_2012_04420.MKPCInstance.sum_knapsack_profit_sub_le_restrict`: One-step
  $L^1$-contraction for $\textsc{greedy}$ under cluster and item removal, discrete Abel summation,
  and the resulting one-step LP profit loss bound.

## Source correspondence

* Section 5.2 (`ss:non-overlappingclusters`, Isolation Property, Equations (6a)--(6b)
  `eq:iterativeRounding1`--`eq:itererattiveRounding0`): `MKPCInstance.restrict`,
  `MKPCInstance.SatisfiesIsolationProperty`, `MKPCInstance.SatisfiesHereditaryIsolation`,
  `MKPCInstance.satisfiesHereditaryIsolation_of_isDisentangled`,
  `MKPCInstance.IsFeasibleIterativeLP`, `MKPCInstance.iterativeLPX`,
  `MKPCInstance.iterativeLPZ`, `MKPCInstance.isFeasibleIterativeLP_iterativeLPX`,
  `MKPCInstance.mkpcLPObj_le_iterativeLPX`, `MKPCInstance.sum_knapsack_profit_sub_le_restrict`.

## Formalization notes

* None in the LP decoupling and $L^1$-contraction analysis; see
  `Papers/arxiv_2012_04420/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
  for Section 5.2 interleaved-capacity notes.
-/

public section

namespace Papers.arxiv_2012_04420

open Finset

namespace MKPCInstance

variable {S K C : Type*} [Fintype K] [DecidableEq C] (inst : MKPCInstance S K C)

/-! ### Part 1: Sub-Instance Restriction and Ambient Residual $\textsc{greedy}$ -/

/-- Restriction of an MKPC instance to a subset of clusters `C'` and a subset of items `S'`. -/
@[expose] def restrict (C' : Finset C) (S' : Finset S) :
    MKPCInstance {j : S // j ∈ S'} {k : K // inst.clusterOf k ∈ C'} {l : C // l ∈ C'} where
  profit j := inst.profit j.1
  profit_pos j := inst.profit_pos j.1
  cost j := inst.cost j.1
  cost_pos j := inst.cost_pos j.1
  budget k := inst.budget k.1
  budget_pos k := inst.budget_pos k.1
  clusterCap l := inst.clusterCap l.1
  clusterCap_pos l := inst.clusterCap_pos l.1
  clusterOf k := ⟨inst.clusterOf k.1, k.2⟩
  budget_le_clusterCap k := inst.budget_le_clusterCap k.1
  clusterCap_lt_sum_budget l := by
    have hsum :
        ∑ k ∈ univ.filter (fun k : {k : K // inst.clusterOf k ∈ C'} ↦
            (⟨inst.clusterOf k.1, k.2⟩ : {l : C // l ∈ C'}) = l), inst.budget k.1 =
          ∑ k ∈ univ.filter (fun k : K ↦ inst.clusterOf k = l.1), inst.budget k := by
      refine sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        exact congrArg Subtype.val hk
      · intro k₁ _ k₂ _ h; exact Subtype.ext h
      · intro k hk
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hk
        refine ⟨⟨k, hk ▸ l.2⟩, ?_, rfl⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        exact Subtype.ext hk
    rw [hsum]
    exact inst.clusterCap_lt_sum_budget l.1

@[simp] lemma restrict_profit (C' : Finset C) (S' : Finset S) (j : {j : S // j ∈ S'}) :
    (inst.restrict C' S').profit j = inst.profit j.1 := rfl

@[simp] lemma restrict_cost (C' : Finset C) (S' : Finset S) (j : {j : S // j ∈ S'}) :
    (inst.restrict C' S').cost j = inst.cost j.1 := rfl

@[simp] lemma restrict_budget (C' : Finset C) (S' : Finset S)
    (k : {k : K // inst.clusterOf k ∈ C'}) :
    (inst.restrict C' S').budget k = inst.budget k.1 := rfl

@[simp] lemma restrict_clusterCap (C' : Finset C) (S' : Finset S) (l : {l : C // l ∈ C'}) :
    (inst.restrict C' S').clusterCap l = inst.clusterCap l.1 := rfl

@[simp] lemma restrict_clusterOf (C' : Finset C) (S' : Finset S)
    (k : {k : K // inst.clusterOf k ∈ C'}) :
    ((inst.restrict C' S').clusterOf k).1 = inst.clusterOf k.1 := rfl

lemma mem_knapsacksInCluster_restrict (C' : Finset C) (S' : Finset S)
    (l : {l : C // l ∈ C'}) (k : {k : K // inst.clusterOf k ∈ C'}) :
    k ∈ (inst.restrict C' S').knapsacksInCluster l ↔ k.1 ∈ inst.knapsacksInCluster l.1 := by
  simp [MKPCInstance.mem_knapsacksInCluster, Subtype.ext_iff]

lemma isKnapsackOrdered_restrict [LinearOrder K] (hk_ord : inst.IsKnapsackOrdered)
    (C' : Finset C) (S' : Finset S) : (inst.restrict C' S').IsKnapsackOrdered :=
  fun _ _ hle ↦ hk_ord hle

lemma isEfficiencyOrdered_restrict [LinearOrder S] (heff_ord : inst.IsEfficiencyOrdered)
    (C' : Finset C) (S' : Finset S) : (inst.restrict C' S').IsEfficiencyOrdered :=
  fun _ _ hle ↦ heff_ord hle

lemma isDisentangled_restrict [LinearOrder K] (hdis : inst.IsDisentangled)
    (C' : Finset C) (S' : Finset S) :
    (inst.restrict C' S').IsDisentangled := by
  intro l k₁ k₂ k' hk₁ hk₂ h₁ h₂
  rw [inst.mem_knapsacksInCluster_restrict] at hk₁ hk₂ ⊢
  exact hdis hk₁ hk₂ h₁ h₂

private lemma sum_knapsacksInCluster_restrict_filter (C' : Finset C) (S' : Finset S)
    (l : {l : C // l ∈ C'}) (P : K → Prop) [DecidablePred P] (f : K → ℝ) :
    ∑ k ∈ ((inst.restrict C' S').knapsacksInCluster l).filter (fun k ↦ P k.1), f k.1 =
      ∑ k ∈ (inst.knapsacksInCluster l.1).filter P, f k := by
  refine sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [mem_filter, inst.mem_knapsacksInCluster_restrict] at hk
    exact mem_filter.mpr hk
  · intro k₁ _ k₂ _ h; exact Subtype.ext h
  · intro k hk
    rw [mem_coe, mem_filter] at hk
    have hcl : inst.clusterOf k ∈ C' :=
      (inst.mem_knapsacksInCluster.mp hk.1) ▸ l.2
    refine ⟨⟨k, hcl⟩, ?_, rfl⟩
    rw [mem_coe, mem_filter, inst.mem_knapsacksInCluster_restrict]
    exact hk

private lemma sum_knapsacksInCluster_restrict (C' : Finset C) (S' : Finset S)
    (l : {l : C // l ∈ C'}) (f : K → ℝ) :
    ∑ k ∈ (inst.restrict C' S').knapsacksInCluster l, f k.1 =
      ∑ k ∈ inst.knapsacksInCluster l.1, f k := by
  simpa using inst.sum_knapsacksInCluster_restrict_filter C' S' l (fun _ ↦ True) f

lemma criticalKnapsack_restrict [LinearOrder K] (C' : Finset C) (S' : Finset S)
    (l : {l : C // l ∈ C'}) :
    ((inst.restrict C' S').criticalKnapsack l).1 = inst.criticalKnapsack l.1 := by
  have hsum_eq : ∀ k : {k : K // inst.clusterOf k ∈ C'},
      ∑ t ∈ ((inst.restrict C' S').knapsacksInCluster l).filter (· ≤ k),
          (inst.restrict C' S').budget t =
        ∑ t ∈ (inst.knapsacksInCluster l.1).filter (· ≤ k.1), inst.budget t := fun k ↦ by
    have hfilt :
        ((inst.restrict C' S').knapsacksInCluster l).filter (· ≤ k) =
          ((inst.restrict C' S').knapsacksInCluster l).filter (fun t ↦ t.1 ≤ k.1) := by
      ext t; simp [mem_filter]
    rw [hfilt]
    exact inst.sum_knapsacksInCluster_restrict_filter C' S' l (· ≤ k.1) inst.budget
  have hmem₁ : ((inst.restrict C' S').criticalKnapsack l).1 ∈ inst.knapsacksInCluster l.1 :=
    (inst.mem_knapsacksInCluster_restrict C' S' l _).mp
      ((inst.restrict C' S').criticalKnapsack_mem_knapsacksInCluster l)
  have hcl : inst.clusterOf (inst.criticalKnapsack l.1) ∈ C' := by
    rw [inst.clusterOf_criticalKnapsack l.1]; exact l.2
  let κ' : {k : K // inst.clusterOf k ∈ C'} := ⟨inst.criticalKnapsack l.1, hcl⟩
  have hmem₂ : κ' ∈ (inst.restrict C' S').knapsacksInCluster l :=
    (inst.mem_knapsacksInCluster_restrict C' S' l κ').mpr
      (inst.criticalKnapsack_mem_knapsacksInCluster l.1)
  rcases lt_trichotomy ((inst.restrict C' S').criticalKnapsack l).1 (inst.criticalKnapsack l.1)
      with hlt | heq | hgt
  · exfalso
    have h1 := inst.sum_le_clusterCap_of_lt_criticalKnapsack hmem₁ hlt
    have h2 := (inst.restrict C' S').clusterCap_lt_sum_le_criticalKnapsack l
    rw [restrict_clusterCap, hsum_eq] at h2
    linarith
  · exact heq
  · exfalso
    have hlt' : κ' < (inst.restrict C' S').criticalKnapsack l := hgt
    have h1 := (inst.restrict C' S').sum_le_clusterCap_of_lt_criticalKnapsack hmem₂ hlt'
    have h2 := inst.clusterCap_lt_sum_le_criticalKnapsack l.1
    rw [restrict_clusterCap, hsum_eq] at h1
    linarith

lemma reducedBudget_restrict [LinearOrder K] (C' : Finset C) (S' : Finset S)
    (k : {k : K // inst.clusterOf k ∈ C'}) :
    (inst.restrict C' S').reducedBudget k = inst.reducedBudget k.1 := by
  have hκ : ((inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k)).1 =
      inst.criticalKnapsack (inst.clusterOf k.1) :=
    inst.criticalKnapsack_restrict C' S' ((inst.restrict C' S').clusterOf k)
  have hsum :
      ∑ t ∈ ((inst.restrict C' S').knapsacksInCluster ((inst.restrict C' S').clusterOf k)).filter
          (· < (inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k)),
          (inst.restrict C' S').budget t =
        ∑ t ∈ (inst.knapsacksInCluster (inst.clusterOf k.1)).filter
            (· < inst.criticalKnapsack (inst.clusterOf k.1)),
          inst.budget t := by
    have hfilt :
        ((inst.restrict C' S').knapsacksInCluster ((inst.restrict C' S').clusterOf k)).filter
            (· < (inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k)) =
          ((inst.restrict C' S').knapsacksInCluster ((inst.restrict C' S').clusterOf k)).filter
            (fun t ↦ t.1 < inst.criticalKnapsack (inst.clusterOf k.1)) := by
      ext t
      simp only [mem_filter, and_congr_right_iff]
      intro _
      change t.1 < ((inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k)).1 ↔
        t.1 < inst.criticalKnapsack (inst.clusterOf k.1)
      rw [hκ]
    rw [hfilt]
    exact inst.sum_knapsacksInCluster_restrict_filter C' S' ((inst.restrict C' S').clusterOf k)
      (· < inst.criticalKnapsack (inst.clusterOf k.1)) inst.budget
  have hlt : k < (inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k) ↔
      k.1 < inst.criticalKnapsack (inst.clusterOf k.1) := by
    change k.1 < ((inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k)).1 ↔
      k.1 < inst.criticalKnapsack (inst.clusterOf k.1)
    rw [hκ]
  have heq : k = (inst.restrict C' S').criticalKnapsack ((inst.restrict C' S').clusterOf k) ↔
      k.1 = inst.criticalKnapsack (inst.clusterOf k.1) := by
    simp [Subtype.ext_iff, hκ]
  rw [(inst.restrict C' S').reducedBudget_eq k, inst.reducedBudget_eq k.1, hsum]
  simp only [hlt, heq, restrict_budget, restrict_clusterCap, restrict_clusterOf]

lemma optimalZ_restrict [LinearOrder K] (C' : Finset C) (S' : Finset S)
    (k : {k : K // inst.clusterOf k ∈ C'}) (l : {l : C // l ∈ C'}) :
    (inst.restrict C' S').optimalZ k l = inst.optimalZ k.1 l.1 := by
  apply mul_left_cancel₀ (ne_of_gt (inst.clusterCap_pos l.1))
  have h1 := (inst.restrict C' S').clusterCap_mul_optimalZ k l
  have h2 := inst.clusterCap_mul_optimalZ k.1 l.1
  rw [restrict_clusterCap] at h1
  rw [h1, h2]
  have hcl : (inst.restrict C' S').clusterOf k = l ↔ inst.clusterOf k.1 = l.1 := by
    simp [Subtype.ext_iff]
  simp only [hcl, inst.reducedBudget_restrict C' S' k]

section Ordered

variable [LinearOrder S] [LinearOrder K]

/-- The cluster-removal isolation property: after removing any subset of clusters (leaving a
non-empty subset `C'`), there exists an isolated cluster in the restricted instance. -/
@[expose] def SatisfiesIsolationProperty [Fintype S] : Prop :=
  ∀ C' : Finset C, C'.Nonempty → (inst.restrict C' univ).HasIsolatedCluster

lemma satisfiesIsolationProperty_iff [Fintype S] :
    inst.SatisfiesIsolationProperty ↔
      ∀ C' : Finset C, C'.Nonempty → (inst.restrict C' univ).HasIsolatedCluster :=
  Iff.rfl

/-- The hereditary isolation property: after removing any subset of clusters (leaving a non-empty
subset `C'`) and any subset of items (leaving `S'`), there exists an isolated cluster. -/
@[expose] def SatisfiesHereditaryIsolation : Prop :=
  ∀ (C' : Finset C) (S' : Finset S), C'.Nonempty → (inst.restrict C' S').HasIsolatedCluster

lemma satisfiesHereditaryIsolation_iff :
    inst.SatisfiesHereditaryIsolation ↔
      ∀ (C' : Finset C) (S' : Finset S), C'.Nonempty → (inst.restrict C' S').HasIsolatedCluster :=
  Iff.rfl

/-- Every disentangled MKPC instance satisfies the hereditary isolation property. -/
theorem satisfiesHereditaryIsolation_of_isDisentangled (hdis : inst.IsDisentangled) :
    inst.SatisfiesHereditaryIsolation := by
  intro C' S' hne
  have : Nonempty {l : C // l ∈ C'} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  exact (inst.restrict C' S').exists_isolatedCluster_of_isDisentangled
    (inst.isDisentangled_restrict hdis C' S')

/-- Every disentangled MKPC instance satisfies the cluster-removal isolation property. -/
theorem satisfiesIsolationProperty_of_isDisentangled [Fintype S] (hdis : inst.IsDisentangled) :
    inst.SatisfiesIsolationProperty :=
  fun C' hne ↦ inst.satisfiesHereditaryIsolation_of_isDisentangled hdis C' univ hne

/-- The ambient zero-extended $\textsc{greedy}$ fractional assignment on the sub-instance
restricted to cluster subset `C'` and item subset `S'`. -/
noncomputable def restrictGreedyX (C' : Finset C) (S' : Finset S) (j : S) (k : K) : ℝ :=
  if hj : j ∈ S' then
    if hk : inst.clusterOf k ∈ C' then
      (inst.restrict C' S').greedyX ⟨j, hj⟩ ⟨k, hk⟩
    else 0
  else 0

lemma restrictGreedyX_def (C' : Finset C) (S' : Finset S) :
    inst.restrictGreedyX C' S' = fun j k ↦
      if hj : j ∈ S' then
        if hk : inst.clusterOf k ∈ C' then
          (inst.restrict C' S').greedyX ⟨j, hj⟩ ⟨k, hk⟩
        else 0
      else 0 := by
  rfl

@[simp] lemma restrictGreedyX_apply_of_mem {C' : Finset C} {S' : Finset S} {j : S} {k : K}
    (hj : j ∈ S') (hk : inst.clusterOf k ∈ C') :
    inst.restrictGreedyX C' S' j k = (inst.restrict C' S').greedyX ⟨j, hj⟩ ⟨k, hk⟩ := by
  rw [restrictGreedyX_def]; simp [hj, hk]

lemma restrictGreedyX_eq_zero_of_notMem_items {C' : Finset C} {S' : Finset S} {j : S}
    (hj : j ∉ S') (k : K) : inst.restrictGreedyX C' S' j k = 0 := by
  rw [restrictGreedyX_def]; simp [hj]

lemma restrictGreedyX_eq_zero_of_notMem_clusters {C' : Finset C} {S' : Finset S} (j : S)
    {k : K} (hk : inst.clusterOf k ∉ C') : inst.restrictGreedyX C' S' j k = 0 := by
  rw [restrictGreedyX_def]; simp [hk]

lemma restrictGreedyX_nonneg (C' : Finset C) (S' : Finset S) (j : S) (k : K) :
    0 ≤ inst.restrictGreedyX C' S' j k := by
  rw [restrictGreedyX_def]; dsimp only; split_ifs
  · exact (inst.restrict C' S').greedyX_nonneg _ _
  · exact le_rfl
  · exact le_rfl

lemma restrictGreedyX_le_one (C' : Finset C) (S' : Finset S) (j : S) (k : K) :
    inst.restrictGreedyX C' S' j k ≤ 1 := by
  rw [restrictGreedyX_def]; dsimp only; split_ifs
  · exact (inst.restrict C' S').greedyX_le_one _ _
  · exact zero_le_one
  · exact zero_le_one

lemma restrictGreedyX_of_budget_lt_cost (C' : Finset C) (S' : Finset S) {j : S} {k : K}
    (hlt : inst.budget k < inst.cost j) : inst.restrictGreedyX C' S' j k = 0 := by
  rw [restrictGreedyX_def]; dsimp only; split_ifs
  · exact (inst.restrict C' S').greedyX_of_budget_lt_cost hlt
  · rfl
  · rfl

private lemma sum_knapsacks_restrictGreedyX_filter (C' : Finset C) (S' : Finset S)
    {j : S} (hj : j ∈ S') (P : K → Prop) [DecidablePred P] :
    ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C' ∧ P k),
        inst.restrictGreedyX C' S' j k =
      ∑ k ∈ univ.filter (fun k : {k : K // inst.clusterOf k ∈ C'} ↦ P k.1),
        (inst.restrict C' S').greedyX ⟨j, hj⟩ k := by
  symm
  refine sum_nbij Subtype.val ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter] at hk
    exact mem_filter.mpr ⟨mem_univ k.1, k.2, hk.2⟩
  · intro k₁ _ k₂ _ h; exact Subtype.ext h
  · intro k hk
    rw [mem_coe, mem_filter] at hk
    exact ⟨⟨k, hk.2.1⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hk.2.2⟩), rfl⟩
  · intro k _; exact (inst.restrictGreedyX_apply_of_mem hj k.2).symm

private lemma sum_items_restrictGreedyX_filter (C' : Finset C) (S' : Finset S)
    {k : K} (hk : inst.clusterOf k ∈ C') (P : S → Prop) [DecidablePred P] (f : S → ℝ) :
    ∑ j ∈ S'.filter P, f j * inst.restrictGreedyX C' S' j k =
      ∑ j ∈ univ.filter (fun j : {j : S // j ∈ S'} ↦ P j.1),
        f j.1 * (inst.restrict C' S').greedyX j ⟨k, hk⟩ := by
  symm
  refine sum_nbij Subtype.val ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_filter] at hj
    exact mem_filter.mpr ⟨j.2, hj.2⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro j hj
    rw [mem_coe, mem_filter] at hj
    exact ⟨⟨j, hj.1⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hj.2⟩), rfl⟩
  · intro j _; rw [inst.restrictGreedyX_apply_of_mem j.2 hk]

lemma sum_restrictGreedyX_le_one (C' : Finset C) (S' : Finset S) (j : S) :
    ∑ k, inst.restrictGreedyX C' S' j k ≤ 1 := by
  by_cases hj : j ∈ S'
  · have hsub : ∑ k, inst.restrictGreedyX C' S' j k =
        ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C' ∧ True),
          inst.restrictGreedyX C' S' j k := by
      symm
      refine sum_subset (subset_univ _) (fun k _ hk ↦ ?_)
      simp only [mem_filter, mem_univ, true_and, and_true] at hk
      exact inst.restrictGreedyX_eq_zero_of_notMem_clusters j hk
    rw [hsub, inst.sum_knapsacks_restrictGreedyX_filter C' S' hj (fun _ ↦ True)]
    simpa using (inst.restrict C' S').sum_greedyX_le_one ⟨j, hj⟩
  · rw [sum_eq_zero (fun k _ ↦ inst.restrictGreedyX_eq_zero_of_notMem_items hj k)]
    exact zero_le_one

lemma sum_cost_mul_restrictGreedyX_le_reducedBudget [Fintype S] (C' : Finset C) (S' : Finset S)
    (k : K) :
    ∑ j, inst.cost j * inst.restrictGreedyX C' S' j k ≤ inst.reducedBudget k := by
  by_cases hk : inst.clusterOf k ∈ C'
  · have hsub : ∑ j, inst.cost j * inst.restrictGreedyX C' S' j k =
        ∑ j ∈ S'.filter (fun _ ↦ True), inst.cost j * inst.restrictGreedyX C' S' j k := by
      symm
      refine sum_subset (subset_univ _) (fun j _ hj ↦ ?_)
      simp only [mem_filter, and_true] at hj
      rw [inst.restrictGreedyX_eq_zero_of_notMem_items hj k, mul_zero]
    rw [hsub, inst.sum_items_restrictGreedyX_filter C' S' hk (fun _ ↦ True) inst.cost]
    simpa [inst.reducedBudget_restrict C' S' ⟨k, hk⟩] using
      (inst.restrict C' S').sum_cost_mul_greedyX_le_reducedBudget ⟨k, hk⟩
  · rw [sum_eq_zero (fun j _ ↦ by
      rw [inst.restrictGreedyX_eq_zero_of_notMem_clusters j hk, mul_zero])]
    exact inst.reducedBudget_nonneg k

/-- Defining recurrence for the ambient restricted $\textsc{greedy}$ solution. -/
theorem restrictGreedyX_eq (C' : Finset C) (S' : Finset S) {j : S} {k : K}
    (hj : j ∈ S') (hk : inst.clusterOf k ∈ C') :
    inst.restrictGreedyX C' S' j k =
      if inst.cost j ≤ inst.budget k then
        min (1 - ∑ k' ∈ univ.filter (fun k' ↦ inst.clusterOf k' ∈ C' ∧ k < k'),
              inst.restrictGreedyX C' S' j k')
            ((inst.reducedBudget k - ∑ j' ∈ S'.filter (· < j),
              inst.cost j' * inst.restrictGreedyX C' S' j' k) / inst.cost j)
      else 0 := by
  rw [inst.restrictGreedyX_apply_of_mem hj hk,
      (inst.restrict C' S').greedyX_eq ⟨j, hj⟩ ⟨k, hk⟩,
      inst.reducedBudget_restrict C' S' ⟨k, hk⟩]
  have hsum_k :
      ∑ k' ∈ univ.filter (fun k' : {k : K // inst.clusterOf k ∈ C'} ↦ ⟨k, hk⟩ < k'),
          (inst.restrict C' S').greedyX ⟨j, hj⟩ k' =
        ∑ k' ∈ univ.filter (fun k' ↦ inst.clusterOf k' ∈ C' ∧ k < k'),
          inst.restrictGreedyX C' S' j k' := by
    rw [inst.sum_knapsacks_restrictGreedyX_filter C' S' hj (k < ·)]
    rfl
  have hsum_j :
      ∑ j' ∈ univ.filter (fun j' : {j : S // j ∈ S'} ↦ j' < ⟨j, hj⟩),
          inst.cost j'.1 * (inst.restrict C' S').greedyX j' ⟨k, hk⟩ =
        ∑ j' ∈ S'.filter (· < j),
          inst.cost j' * inst.restrictGreedyX C' S' j' k := by
    rw [inst.sum_items_restrictGreedyX_filter C' S' hk (· < j) inst.cost]
    rfl
  simp only [restrict_cost, restrict_budget, hsum_k, hsum_j]

end Ordered

section AmbientRank

variable [Fintype S] [LinearOrder S] [LinearOrder K]

private def ambientGreedyRank (j : S) (k : K) : ℕ :=
  (univ.filter (· < j)).card * Fintype.card K + (univ.filter (k < ·)).card

private lemma ambientGreedyRank_lt_of_gt {k k' : K} (j : S) (hkk' : k < k') :
    ambientGreedyRank (S := S) (K := K) j k' < ambientGreedyRank (S := S) (K := K) j k := by
  unfold ambientGreedyRank; apply Nat.add_lt_add_left
  refine card_lt_card ⟨fun t ht ↦ mem_filter.mpr ⟨mem_univ t, lt_trans hkk' (mem_filter.mp ht).2⟩,
    fun hsub ↦ ?_⟩
  exact lt_irrefl k' (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ k', hkk'⟩))).2

private lemma ambientGreedyRank_lt_of_lt {j j' : S} (k : K) (hjj' : j' < j) :
    ambientGreedyRank (S := S) (K := K) j' k < ambientGreedyRank (S := S) (K := K) j k := by
  have hk : (univ.filter (k < ·)).card < Fintype.card K := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun hsub ↦ lt_irrefl k (mem_filter.mp (hsub (mem_univ k))).2⟩
  have hj : (univ.filter (· < j')).card + 1 ≤ (univ.filter (· < j)).card := by
    refine card_lt_card ⟨fun t ht ↦ mem_filter.mpr ⟨mem_univ t, lt_trans (mem_filter.mp ht).2 hjj'⟩,
      fun hsub ↦ ?_⟩
    exact lt_irrefl j' (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ j', hjj'⟩))).2
  calc
    ambientGreedyRank j' k
      < (univ.filter (· < j')).card * Fintype.card K + Fintype.card K :=
        Nat.add_lt_add_left hk _
    _ = ((univ.filter (· < j')).card + 1) * Fintype.card K := by ring
    _ ≤ (univ.filter (· < j)).card * Fintype.card K := Nat.mul_le_mul_right _ hj
    _ ≤ ambientGreedyRank j k := Nat.le_add_right _ _

/-- Restricting to all clusters and all items reproduces the original $\textsc{greedy}$ LP
solution. -/
theorem restrictGreedyX_univ_univ [Fintype C] (j : S) (k : K) :
    inst.restrictGreedyX univ univ j k = inst.greedyX j k := by
  suffices h : ∀ (m : ℕ) (j : S) (k : K),
      ambientGreedyRank j k = m → inst.restrictGreedyX univ univ j k = inst.greedyX j k from
    h (ambientGreedyRank j k) j k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j k hm; subst hm
    rw [inst.restrictGreedyX_eq univ univ (mem_univ j) (mem_univ (inst.clusterOf k)),
        inst.greedyX_eq j k]
    have hsum_k :
        ∑ k' ∈ univ.filter (fun k' ↦ inst.clusterOf k' ∈ (univ : Finset C) ∧ k < k'),
            inst.restrictGreedyX univ univ j k' =
          ∑ k' ∈ univ.filter (k < ·), inst.greedyX j k' := by
      have hfilt : univ.filter (fun k' ↦ inst.clusterOf k' ∈ (univ : Finset C) ∧ k < k') =
          univ.filter (k < ·) := by ext k'; simp
      rw [hfilt]
      exact sum_congr rfl (fun k' hk' ↦
        ih _ (ambientGreedyRank_lt_of_gt j (mem_filter.mp hk').2) j k' rfl)
    have hsum_j :
        ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.restrictGreedyX univ univ j' k =
          ∑ j' ∈ univ.filter (· < j), inst.cost j' * inst.greedyX j' k := by
      refine sum_congr rfl (fun j' hj' ↦ ?_)
      rw [ih _ (ambientGreedyRank_lt_of_lt k (mem_filter.mp hj').2) j' k rfl]
    rw [hsum_k, hsum_j]

end AmbientRank

/-! ### Part 2: Residual Iterative LP Relaxations and Exact Optimality -/

/-- Feasibility of a fractional solution `(x, z)` for the iterative LP relaxation with fixed
assignment `σ` on the cluster set `F`. -/
@[expose] def IsFeasibleIterativeLP [Fintype S] (F : Finset C) (σ : S → Option K)
    (x : S → K → ℝ) (z : K → C → ℝ) : Prop :=
  inst.toMCPCInstance.IsFeasibleMCPCLP x z ∧
    (∀ l ∈ F, ∀ k ∈ inst.knapsacksInCluster l, ∀ j, σ j = some k → x j k = 1) ∧
    (∀ l ∈ F, ∀ k ∈ inst.knapsacksInCluster l, ∀ j, σ j ≠ some k → x j k = 0)

lemma isFeasibleIterativeLP_iff [Fintype S] (F : Finset C) (σ : S → Option K)
    (x : S → K → ℝ) (z : K → C → ℝ) :
    inst.IsFeasibleIterativeLP F σ x z ↔
      inst.toMCPCInstance.IsFeasibleMCPCLP x z ∧
      (∀ l ∈ F, ∀ k ∈ inst.knapsacksInCluster l, ∀ j, σ j = some k → x j k = 1) ∧
      (∀ l ∈ F, ∀ k ∈ inst.knapsacksInCluster l, ∀ j, σ j ≠ some k → x j k = 0) :=
  Iff.rfl

/-- Explicit assignment matrix for the residual iterative LP relaxation combining the fixed integral
assignment `σ` on clusters `F` with the restricted $\textsc{greedy}$ solution on the remaining
clusters and items. -/
noncomputable def iterativeLPX [Fintype S] [LinearOrder S] [LinearOrder K] [Fintype C]
    (F : Finset C) (σ : S → Option K) (j : S) (k : K) : ℝ :=
  if inst.clusterOf k ∈ F then
    if σ j = some k then 1 else 0
  else
    inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k

lemma iterativeLPX_def [Fintype S] [LinearOrder S] [LinearOrder K] [Fintype C]
    (F : Finset C) (σ : S → Option K) :
    inst.iterativeLPX F σ = fun j k ↦
      if inst.clusterOf k ∈ F then
        if σ j = some k then 1 else 0
      else
        inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k := by
  rfl

@[simp] lemma iterativeLPX_apply [Fintype S] [LinearOrder S] [LinearOrder K] [Fintype C]
    (F : Finset C) (σ : S → Option K) (j : S) (k : K) :
    inst.iterativeLPX F σ j k =
      if inst.clusterOf k ∈ F then
        if σ j = some k then 1 else 0
      else
        inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k := by
  rfl

/-- Explicit cluster share matrix for the residual iterative LP relaxation combining the induced
cluster shares of `σ` on `F` with `optimalZ` on remaining clusters. -/
noncomputable def iterativeLPZ [Fintype S] [LinearOrder K] (F : Finset C) (σ : S → Option K)
    (k : K) (l : C) : ℝ :=
  if l ∈ F then
    if inst.clusterOf k = l then
      (∑ j ∈ univ.filter (fun j ↦ σ j = some k), inst.cost j) / inst.clusterCap l
    else 0
  else
    inst.optimalZ k l

lemma iterativeLPZ_def [Fintype S] [LinearOrder K] (F : Finset C) (σ : S → Option K) :
    inst.iterativeLPZ F σ = fun k l ↦
      if l ∈ F then
        if inst.clusterOf k = l then
          (∑ j ∈ univ.filter (fun j ↦ σ j = some k), inst.cost j) / inst.clusterCap l
        else 0
      else
        inst.optimalZ k l := by
  rfl

@[simp] lemma iterativeLPZ_apply [Fintype S] [LinearOrder K] (F : Finset C) (σ : S → Option K)
    (k : K) (l : C) :
    inst.iterativeLPZ F σ k l =
      if l ∈ F then
        if inst.clusterOf k = l then
          (∑ j ∈ univ.filter (fun j ↦ σ j = some k), inst.cost j) / inst.clusterCap l
        else 0
      else
        inst.optimalZ k l := by
  rfl

section IterativeLPOpt

variable [Fintype S] [LinearOrder S] [LinearOrder K]

/-- The explicit pair `(iterativeLPX F σ, iterativeLPZ F σ)` is feasible for the residual iterative
LP relaxation whenever `σ` is a feasible integral assignment supported on clusters `F`. -/
theorem isFeasibleIterativeLP_iterativeLPX [Fintype C] {F : Finset C} {σ : S → Option K}
    (hσ : inst.toMCPCInstance.IsFeasibleMCPCAssignment σ)
    (hsupp : ∀ j k, σ j = some k → inst.clusterOf k ∈ F) :
    inst.IsFeasibleIterativeLP F σ (inst.iterativeLPX F σ) (inst.iterativeLPZ F σ) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j k; rw [iterativeLPX_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact inst.restrictGreedyX_nonneg _ _ j k
  · intro j k; rw [iterativeLPX_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact inst.restrictGreedyX_le_one _ _ j k
  · intro k
    change ∑ j, inst.cost j * inst.iterativeLPX F σ j k ≤ inst.budget k
    by_cases hk : inst.clusterOf k ∈ F
    · have hsum : ∑ j, inst.cost j * inst.iterativeLPX F σ j k =
          inst.toMCPCInstance.knapsackLoad σ k := by
        rw [← inst.toMCPCInstance.toMCPKInstance.sum_cost_mul_assignmentToLP_eq_knapsackLoad σ k]
        refine sum_congr rfl (fun j _ ↦ ?_)
        simp only [iterativeLPX_apply, hk, ↓reduceIte, MCPKInstance.assignmentToLP_apply]
        rfl
      rw [hsum]; exact hσ.1 k
    · have hsum : ∑ j, inst.cost j * inst.iterativeLPX F σ j k =
          ∑ j, inst.cost j * inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k :=
        sum_congr rfl (fun j _ ↦ by simp [iterativeLPX_apply, hk])
      rw [hsum]
      exact (inst.sum_cost_mul_restrictGreedyX_le_reducedBudget _ _ k).trans
        (inst.reducedBudget_le_budget k)
  · intro j
    by_cases hj : j ∈ assignedSubsets σ
    · rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj) with ⟨k₀, hk₀⟩
      have hk₀F : inst.clusterOf k₀ ∈ F := hsupp j k₀ hk₀
      have hsum : ∑ k, inst.iterativeLPX F σ j k = 1 := by
        rw [← sum_subset (subset_univ ({k₀} : Finset K)), sum_singleton]
        · simp [iterativeLPX_apply, hk₀F, hk₀]
        · intro k _ hkne
          rw [mem_singleton] at hkne
          rw [iterativeLPX_apply]
          split_ifs with hkF hσk
          · exact False.elim (hkne (Option.some.inj (hσk.symm.trans hk₀)))
          · rfl
          · exact inst.restrictGreedyX_eq_zero_of_notMem_items
              (by simp [hj]) k
      exact le_of_eq hsum
    · have hnone : ∀ k, σ j ≠ some k := fun k hk ↦ hj (mem_assignedSubsets.mpr (by simp [hk]))
      have hle : ∑ k, inst.iterativeLPX F σ j k ≤
          ∑ k, inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k := by
        refine sum_le_sum (fun k _ ↦ ?_)
        rw [iterativeLPX_apply]
        split_ifs with hkF hσk
        · exact False.elim (hnone k hσk)
        · exact inst.restrictGreedyX_nonneg _ _ j k
        · exact le_rfl
      exact hle.trans (inst.sum_restrictGreedyX_le_one _ _ j)
  · intro j k hlt
    rw [iterativeLPX_apply]
    split_ifs with hkF hσk
    · exfalso
      exact not_le_of_gt hlt
        (inst.toMCPCInstance.toMCPKInstance.cost_le_budget_of_isFeasibleMCPKAssignment hσ.1 hσk)
    · rfl
    · exact inst.restrictGreedyX_of_budget_lt_cost _ _ hlt
  · intro l k hk
    have hcl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    by_cases hl : l ∈ F
    · have hsum : ∑ j, inst.cost j * inst.iterativeLPX F σ j k =
          ∑ j ∈ univ.filter (fun j ↦ σ j = some k), inst.cost j := by
        simp only [iterativeLPX_apply, hcl, hl, ↓reduceIte, sum_filter]
        refine sum_congr rfl (fun j _ ↦ ?_)
        split_ifs <;> simp
      change ∑ j, inst.cost j * inst.iterativeLPX F σ j k ≤
        inst.clusterCap l * inst.iterativeLPZ F σ k l
      rw [hsum, iterativeLPZ_apply]; simp only [hl, hcl, ↓reduceIte]
      rw [mul_div_cancel₀ _ (ne_of_gt (inst.clusterCap_pos l))]
    · have hsum : ∑ j, inst.cost j * inst.iterativeLPX F σ j k =
          ∑ j, inst.cost j * inst.restrictGreedyX (univ \ F) (univ \ assignedSubsets σ) j k :=
        sum_congr rfl (fun j _ ↦ by simp [iterativeLPX_apply, hcl, hl])
      change ∑ j, inst.cost j * inst.iterativeLPX F σ j k ≤
        inst.clusterCap l * inst.iterativeLPZ F σ k l
      rw [hsum, iterativeLPZ_apply]; simp only [hl, ↓reduceIte]
      rw [inst.clusterCap_mul_optimalZ]; simp only [hcl, ↓reduceIte]
      exact inst.sum_cost_mul_restrictGreedyX_le_reducedBudget _ _ k
  · intro l
    by_cases hl : l ∈ F
    · have hsum : ∑ k ∈ inst.knapsacksInCluster l, inst.iterativeLPZ F σ k l =
          inst.toMCPCInstance.clusterLoad σ l / inst.clusterCap l := by
        change ∑ k ∈ inst.knapsacksInCluster l, inst.iterativeLPZ F σ k l =
          (∑ k ∈ inst.knapsacksInCluster l, inst.toMCPCInstance.knapsackLoad σ k) /
            inst.clusterCap l
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl (fun k hk ↦ ?_)
        have hcl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
        simp only [iterativeLPZ_apply, hl, hcl, ↓reduceIte, div_eq_mul_inv]
        rfl
      change ∑ k ∈ inst.knapsacksInCluster l, inst.iterativeLPZ F σ k l ≤ 1
      rw [hsum, div_le_iff₀ (inst.clusterCap_pos l), one_mul]
      exact hσ.2 l
    · change ∑ k ∈ inst.knapsacksInCluster l, inst.iterativeLPZ F σ k l ≤ 1
      have hsum : ∑ k ∈ inst.knapsacksInCluster l, inst.iterativeLPZ F σ k l =
          ∑ k ∈ inst.knapsacksInCluster l, inst.optimalZ k l :=
        sum_congr rfl (fun k _ ↦ by simp [iterativeLPZ_apply, hl])
      rw [hsum, inst.sum_optimalZ_knapsacksInCluster l]
  · intro k l; rw [iterativeLPZ_apply]
    split_ifs
    · exact div_nonneg (sum_nonneg (fun j _ ↦ inst.cost_nonneg j)) (inst.clusterCap_nonneg l)
    · exact le_rfl
    · exact inst.optimalZ_nonneg k l
  · intro l hl k hk j hσj
    have hcl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    simp [iterativeLPX_apply, hcl, hl, hσj]
  · intro l hl k hk j hσj
    have hcl : inst.clusterOf k = l := inst.mem_knapsacksInCluster.mp hk
    simp [iterativeLPX_apply, hcl, hl, hσj]

/-- Exact LP optimality of `(iterativeLPX F σ, iterativeLPZ F σ)` among all feasible solutions of
the residual iterative LP relaxation. -/
theorem mkpcLPObj_le_iterativeLPX [Fintype C] (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) {F : Finset C} {σ : S → Option K}
    (hsupp : ∀ j k, σ j = some k → inst.clusterOf k ∈ F)
    {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.IsFeasibleIterativeLP F σ x z) :
    inst.mkpcLPObj x ≤ inst.mkpcLPObj (inst.iterativeLPX F σ) := by
  let C' : Finset C := univ \ F
  let S' : Finset S := univ \ assignedSubsets σ
  have hfixed : ∀ j k, inst.clusterOf k ∈ F → x j k = inst.iterativeLPX F σ j k := by
    intro j k hkF
    rw [iterativeLPX_apply]; simp only [hkF, ↓reduceIte]
    split_ifs with hσk
    · exact hxz.2.1 (inst.clusterOf k) hkF k (inst.mem_knapsacksInCluster.mpr rfl) j hσk
    · exact hxz.2.2 (inst.clusterOf k) hkF k (inst.mem_knapsacksInCluster.mpr rfl) j hσk
  have hzero_assigned : ∀ j ∈ assignedSubsets σ, ∀ k, inst.clusterOf k ∉ F → x j k = 0 := by
    intro j hj k hkF
    rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj) with ⟨k₀, hk₀⟩
    have hk₀F : inst.clusterOf k₀ ∈ F := hsupp j k₀ hk₀
    have hx1 : x j k₀ = 1 :=
      hxz.2.1 (inst.clusterOf k₀) hk₀F k₀ (inst.mem_knapsacksInCluster.mpr rfl) j hk₀
    have hkne : k ≠ k₀ := fun h ↦ hkF (h ▸ hk₀F)
    have hpair : ∑ t ∈ ({k₀, k} : Finset K), x j t ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun t _ _ ↦ hxz.1.toIsFeasibleLP.nonneg j t)).trans (hxz.1.toIsFeasibleLP.sum_le_one j)
    rw [sum_pair hkne.symm, hx1] at hpair
    linarith [hxz.1.toIsFeasibleLP.nonneg j k]
  let x' : {j : S // j ∈ S'} → {k : K // inst.clusterOf k ∈ C'} → ℝ := fun j k ↦ x j.1 k.1
  let z' : {k : K // inst.clusterOf k ∈ C'} → {l : C // l ∈ C'} → ℝ := fun k l ↦ z k.1 l.1
  have hxz' : (inst.restrict C' S').toMCPCInstance.IsFeasibleMCPCLP x' z' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro j k; exact hxz.1.toIsFeasibleLP.nonneg j.1 k.1
    · intro j k; exact hxz.1.toIsFeasibleLP.le_one j.1 k.1
    · intro k
      have hle : ∑ j : {j : S // j ∈ S'}, inst.cost j.1 * x j.1 k.1 ≤
          ∑ j : S, inst.cost j * x j k.1 := by
        have hbij : ∑ j : {j : S // j ∈ S'}, inst.cost j.1 * x j.1 k.1 =
            ∑ j ∈ S', inst.cost j * x j k.1 := by
          refine sum_nbij Subtype.val (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, hj⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [hbij]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ S')
          (fun j _ _ ↦ mul_nonneg (inst.cost_nonneg j) (hxz.1.toIsFeasibleLP.nonneg j k.1))
      exact hle.trans (hxz.1.toIsFeasibleLP.budget_le k.1)
    · intro j
      have hbij : ∑ k : {k : K // inst.clusterOf k ∈ C'}, x j.1 k.1 =
          ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'), x j.1 k := by
        refine sum_nbij Subtype.val
          (fun k _ ↦ mem_filter.mpr ⟨mem_univ k.1, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      change ∑ k : {k : K // inst.clusterOf k ∈ C'}, x j.1 k.1 ≤ 1
      rw [hbij]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ ↦ hxz.1.toIsFeasibleLP.nonneg j.1 k)).trans
        (hxz.1.toIsFeasibleLP.sum_le_one j.1)
    · intro j k hlt; exact hxz.1.toIsFeasibleLP.zero_of_budget_lt_cost j.1 k.1 hlt
    · intro l k hk
      have hbij : ∑ j : {j : S // j ∈ S'}, inst.cost j.1 * x j.1 k.1 =
          ∑ j ∈ S', inst.cost j * x j k.1 :=
        sum_nbij Subtype.val (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      change ∑ j : {j : S // j ∈ S'}, inst.cost j.1 * x j.1 k.1 ≤
        inst.clusterCap l.1 * z k.1 l.1
      rw [hbij]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ S')
        (fun j _ _ ↦ mul_nonneg (inst.cost_nonneg j) (hxz.1.toIsFeasibleLP.nonneg j k.1))).trans
        (hxz.1.cluster_budget_le l.1 k.1 ((inst.mem_knapsacksInCluster_restrict C' S' l k).mp hk))
    · intro l
      change ∑ k ∈ (inst.restrict C' S').knapsacksInCluster l, z k.1 l.1 ≤ 1
      rw [inst.sum_knapsacksInCluster_restrict C' S' l (fun k ↦ z k l.1)]
      exact hxz.1.sum_z_le_one l.1
    · intro k l; exact hxz.1.z_nonneg k.1 l.1
  have hopt := (inst.restrict C' S').mkpcLPObj_le_greedyX
    (inst.isKnapsackOrdered_restrict hk_ord C' S')
    (inst.isEfficiencyOrdered_restrict heff_ord C' S') hxz'
  have hsplit_obj : ∀ y : S → K → ℝ,
      inst.mkpcLPObj y =
        (∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ F), inst.profit j * y j k) +
        (∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'), inst.profit j * y j k) := by
    intro y
    rw [mkpcLPObj_def, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ ↦ ?_)
    have hdisj : Disjoint (univ.filter (fun k ↦ inst.clusterOf k ∈ F))
        (univ.filter (fun k ↦ inst.clusterOf k ∈ C')) :=
      disjoint_filter.mpr (fun _ _ h1 h2 ↦ (mem_sdiff.mp h2).2 h1)
    have hunion : univ.filter (fun k ↦ inst.clusterOf k ∈ F) ∪
        univ.filter (fun k ↦ inst.clusterOf k ∈ C') = univ := by
      ext k; simp only [C', mem_union, mem_filter, mem_univ, mem_sdiff, true_and, iff_true]
      exact em (inst.clusterOf k ∈ F)
    rw [← sum_union hdisj, hunion]
  have heq_F :
      ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ F), inst.profit j * x j k =
        ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ F),
          inst.profit j * inst.iterativeLPX F σ j k :=
    sum_congr rfl (fun j _ ↦ sum_congr rfl (fun k hk ↦ by
      rw [hfixed j k (mem_filter.mp hk).2]))
  have hlhs :
      ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'), inst.profit j * x j k =
        (inst.restrict C' S').mkpcLPObj x' := by
    have hsub_j :
        ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'), inst.profit j * x j k =
          ∑ j ∈ S', ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'), inst.profit j * x j k := by
      symm
      refine sum_subset (subset_univ S') (fun j _ hj ↦ sum_eq_zero (fun k hk ↦ ?_))
      have hj_ass : j ∈ assignedSubsets σ := by
        by_contra hnot; exact hj (mem_sdiff.mpr ⟨mem_univ j, hnot⟩)
      have hkF : inst.clusterOf k ∉ F := (mem_sdiff.mp (mem_filter.mp hk).2).2
      rw [hzero_assigned j hj_ass k hkF, mul_zero]
    rw [hsub_j, mkpcLPObj_def]
    symm
    refine sum_nbij Subtype.val (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, hj⟩, mem_univ _, rfl⟩) (fun j _ ↦ ?_)
    refine sum_nbij Subtype.val
      (fun k _ ↦ mem_filter.mpr ⟨mem_univ k.1, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hrhs :
      ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'),
          inst.profit j * inst.iterativeLPX F σ j k =
        (inst.restrict C' S').mkpcLPObj (inst.restrict C' S').greedyX := by
    have hsub_j :
        ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'),
            inst.profit j * inst.iterativeLPX F σ j k =
          ∑ j ∈ S', ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'),
            inst.profit j * inst.restrictGreedyX C' S' j k := by
      have hstep1 :
          ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'),
              inst.profit j * inst.iterativeLPX F σ j k =
            ∑ j, ∑ k ∈ univ.filter (fun k ↦ inst.clusterOf k ∈ C'),
              inst.profit j * inst.restrictGreedyX C' S' j k :=
        sum_congr rfl (fun j _ ↦ sum_congr rfl (fun k hk ↦ by
          have hkF : inst.clusterOf k ∉ F := (mem_sdiff.mp (mem_filter.mp hk).2).2
          simp [iterativeLPX_apply, hkF, C', S']))
      rw [hstep1]
      symm
      refine sum_subset (subset_univ S') (fun j _ hj ↦ sum_eq_zero (fun k _ ↦ ?_))
      rw [inst.restrictGreedyX_eq_zero_of_notMem_items hj k, mul_zero]
    rw [hsub_j, mkpcLPObj_def]
    symm
    refine sum_nbij Subtype.val (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, hj⟩, mem_univ _, rfl⟩) (fun j _ ↦ ?_)
    refine sum_nbij Subtype.val
      (fun k _ ↦ mem_filter.mpr ⟨mem_univ k.1, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [inst.restrictGreedyX_apply_of_mem j.2 k.2])
  rw [hsplit_obj x, hsplit_obj (inst.iterativeLPX F σ), heq_F, hlhs, hrhs]
  exact add_le_add le_rfl hopt

/-! ### Part 3: One-Step $L^1$-Contraction and Discrete Abel Summation -/

private lemma max_sub_max_add_max_sub_max_le (D₁ D₂ r₁ r₂ : ℝ) :
    max 0 (max 0 (D₁ - r₁) - max 0 (D₂ - r₂)) +
      max 0 (max 0 (r₂ - D₂) - max 0 (r₁ - D₁)) ≤
      max 0 (D₁ - D₂) + max 0 (r₂ - r₁) := by
  have hD : D₁ - D₂ ≤ max 0 (D₁ - D₂) := le_max_right _ _
  have hD0 : 0 ≤ max 0 (D₁ - D₂) := le_max_left _ _
  have hr : r₂ - r₁ ≤ max 0 (r₂ - r₁) := le_max_right _ _
  have hr0 : 0 ≤ max 0 (r₂ - r₁) := le_max_left _ _
  rcases le_total D₁ r₁ with h1 | h1 <;> rcases le_total D₂ r₂ with h2 | h2
  · rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2), sub_self, max_self,
        zero_add, max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr h1)]
    exact max_le (by linarith) (by linarith)
  · rw [max_eq_left (sub_nonpos.mpr h1), max_eq_right (sub_nonneg.mpr h2),
        max_eq_left (by linarith), max_eq_left (sub_nonpos.mpr h2),
        max_eq_right (sub_nonneg.mpr h1), max_eq_left (by linarith), add_zero]
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h1), max_eq_left (sub_nonpos.mpr h2), sub_zero,
        max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2),
        max_eq_left (sub_nonpos.mpr h1), sub_zero, max_eq_right (sub_nonneg.mpr h2)]
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2),
        max_eq_left (sub_nonpos.mpr h2), max_eq_left (sub_nonpos.mpr h1), sub_self, max_self,
        add_zero]
    exact max_le (by linarith) (by linarith)

private lemma sub_min_eq_max_sub (a b : ℝ) : a - min a b = max 0 (a - b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

private lemma one_item_l1_contraction {C₁ C₂ : Finset C} (hC : C₂ ⊆ C₁) {S₁ S₂ : Finset S}
    (hS : S₂ ⊆ S₁) {j : S} (hj₂ : j ∈ S₂) :
    let x₁ := inst.restrictGreedyX C₁ S₁
    let x₂ := inst.restrictGreedyX C₂ S₂
    let R := univ.filter (fun k ↦ inst.clusterOf k ∈ C₂)
    let I_prev := univ.filter (· < j)
    let I_next := univ.filter (· ≤ j)
    ∑ k ∈ R, max 0 (∑ j' ∈ I_next, inst.cost j' * x₁ j' k -
        ∑ j' ∈ I_next, inst.cost j' * x₂ j' k) ≤
      ∑ k ∈ R, max 0 (∑ j' ∈ I_prev, inst.cost j' * x₁ j' k -
        ∑ j' ∈ I_prev, inst.cost j' * x₂ j' k) := by
  intro x₁ x₂ R I_prev I_next
  have hj₁ : j ∈ S₁ := hS hj₂
  let F₁old : K → ℝ := fun k ↦ ∑ j' ∈ I_prev, inst.cost j' * x₁ j' k
  let F₂old : K → ℝ := fun k ↦ ∑ j' ∈ I_prev, inst.cost j' * x₂ j' k
  let F₁new : K → ℝ := fun k ↦ ∑ j' ∈ I_next, inst.cost j' * x₁ j' k
  let F₂new : K → ℝ := fun k ↦ ∑ j' ∈ I_next, inst.cost j' * x₂ j' k
  have hI_next : I_next = insert j I_prev := by
    ext j'; simp only [I_next, I_prev, mem_filter, mem_univ, true_and, mem_insert]
    exact le_iff_lt_or_eq.trans or_comm
  have hj_not_prev : j ∉ I_prev := by simp [I_prev]
  have hF₁_step : ∀ k, F₁new k = F₁old k + inst.cost j * x₁ j k := fun k ↦ by
    dsimp [F₁new, F₁old]; rw [hI_next, sum_insert hj_not_prev, add_comm]
  have hF₂_step : ∀ k, F₂new k = F₂old k + inst.cost j * x₂ j k := fun k ↦ by
    dsimp [F₂new, F₂old]; rw [hI_next, sum_insert hj_not_prev, add_comm]
  let D₁ : Finset K → ℝ := fun U ↦ inst.cost j * (1 - ∑ k' ∈ U, x₁ j k')
  let D₂ : Finset K → ℝ := fun U ↦ inst.cost j * (1 - ∑ k' ∈ U, x₂ j k')
  let Φ : Finset K → ℝ := fun U ↦
    max 0 (D₁ U - D₂ U) +
      (∑ k' ∈ R ∩ U, max 0 (F₁new k' - F₂new k')) +
      (∑ k' ∈ R \ U, max 0 (F₁old k' - F₂old k'))
  have hΦ_mono : ∀ (m : ℕ) (U : Finset K),
      U.card = m →
      (∀ ⦃k₁ k₂ : K⦄, k₁ ∈ U → k₁ ≤ k₂ → k₂ ∈ U) →
      Φ U ≤ Φ ∅ := by
    intro m
    induction m with
    | zero =>
      intro U hm _
      rw [card_eq_zero.mp hm]
    | succ m ih =>
      intro U hm hup
      have hUne : U.Nonempty := card_pos.mp (by omega)
      let k := U.min' hUne
      have hkU : k ∈ U := min'_mem U hUne
      let U' := U.erase k
      have hk_notU' : k ∉ U' := notMem_erase k U
      have hU_eq : U = insert k U' := (insert_erase hkU).symm
      have hU'_card : U'.card = m := (card_erase_of_mem hkU).trans (by omega)
      have hU'_eq : U' = univ.filter (k < ·) := by
        ext t; simp only [U', mem_erase, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hne, htU⟩
          exact lt_of_le_of_ne (min'_le U t htU) (Ne.symm hne)
        · intro hlt
          exact ⟨ne_of_gt hlt, hup hkU hlt.le⟩
      have hU'_up : ∀ ⦃k₁ k₂ : K⦄, k₁ ∈ U' → k₁ ≤ k₂ → k₂ ∈ U' := by
        intro k₁ k₂ hk₁ hle
        rw [hU'_eq, mem_filter] at hk₁ ⊢
        exact ⟨mem_univ k₂, lt_of_lt_of_le hk₁.2 hle⟩
      have hD₁_step : D₁ U = D₁ U' - inst.cost j * x₁ j k := by
        dsimp [D₁]; rw [hU_eq, sum_insert hk_notU']; ring
      have hD₂_step : D₂ U = D₂ U' - inst.cost j * x₂ j k := by
        dsimp [D₂]; rw [hU_eq, sum_insert hk_notU']; ring
      have hstep : Φ U ≤ Φ U' := by
        by_cases hkR : k ∈ R
        · have hRU_eq : R ∩ U = insert k (R ∩ U') := by
            ext t; simp only [mem_inter, mem_insert, hU_eq]
            constructor
            · rintro ⟨htR, rfl | htU'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨htR, htU'⟩
            · rintro (rfl | ⟨htR, htU'⟩)
              · exact ⟨hkR, Or.inl rfl⟩
              · exact ⟨htR, Or.inr htU'⟩
          have hk_notRU' : k ∉ R ∩ U' := fun h ↦ hk_notU' (mem_inter.mp h).2
          have hRsdiff_eq : R \ U' = insert k (R \ U) := by
            ext t; simp only [mem_sdiff, mem_insert, hU_eq]
            constructor
            · rintro ⟨htR, htU'⟩
              by_cases htk : t = k
              · exact Or.inl htk
              · exact Or.inr ⟨htR, by simp [htk, htU']⟩
            · rintro (rfl | ⟨htR, htU⟩)
              · exact ⟨hkR, hk_notU'⟩
              · exact ⟨htR, fun h ↦ htU (Or.inr h)⟩
          have hk_notRsdiff : k ∉ R \ U := fun h ↦ (mem_sdiff.mp h).2 hkU
          have hdiff :
              Φ U - Φ U' =
                (max 0 (D₁ U - D₂ U) + max 0 (F₁new k - F₂new k)) -
                (max 0 (D₁ U' - D₂ U') + max 0 (F₁old k - F₂old k)) := by
            dsimp [Φ]
            rw [hRU_eq, sum_insert hk_notRU', hRsdiff_eq, sum_insert hk_notRsdiff]
            ring
          have hbound :
              max 0 (D₁ U - D₂ U) + max 0 (F₁new k - F₂new k) ≤
                max 0 (D₁ U' - D₂ U') + max 0 (F₁old k - F₂old k) := by
            by_cases hcb : inst.cost j ≤ inst.budget k
            · have hkC₂ : inst.clusterOf k ∈ C₂ := (mem_filter.mp hkR).2
              have hkC₁ : inst.clusterOf k ∈ C₁ := hC hkC₂
              have hsum_k₁ :
                  ∑ k' ∈ univ.filter (fun k' ↦ inst.clusterOf k' ∈ C₁ ∧ k < k'), x₁ j k' =
                    ∑ k' ∈ U', x₁ j k' := by
                rw [hU'_eq]
                refine sum_subset
                  (fun k' hk' ↦ mem_filter.mpr ⟨mem_univ k', (mem_filter.mp hk').2.2⟩)
                  (fun k' hk' hnot ↦ ?_)
                have hnotC₁ : inst.clusterOf k' ∉ C₁ := fun h ↦
                  hnot (mem_filter.mpr ⟨mem_univ k', h, (mem_filter.mp hk').2⟩)
                exact inst.restrictGreedyX_eq_zero_of_notMem_clusters j hnotC₁
              have hsum_k₂ :
                  ∑ k' ∈ univ.filter (fun k' ↦ inst.clusterOf k' ∈ C₂ ∧ k < k'), x₂ j k' =
                    ∑ k' ∈ U', x₂ j k' := by
                rw [hU'_eq]
                refine sum_subset
                  (fun k' hk' ↦ mem_filter.mpr ⟨mem_univ k', (mem_filter.mp hk').2.2⟩)
                  (fun k' hk' hnot ↦ ?_)
                have hnotC₂ : inst.clusterOf k' ∉ C₂ := fun h ↦
                  hnot (mem_filter.mpr ⟨mem_univ k', h, (mem_filter.mp hk').2⟩)
                exact inst.restrictGreedyX_eq_zero_of_notMem_clusters j hnotC₂
              have hsum_j₁ :
                  ∑ j' ∈ S₁.filter (· < j), inst.cost j' * x₁ j' k = F₁old k := by
                dsimp [F₁old, I_prev]
                refine sum_subset
                  (fun j' hj' ↦ mem_filter.mpr ⟨mem_univ j', (mem_filter.mp hj').2⟩)
                  (fun j' hj' hnot ↦ ?_)
                have hnotS₁ : j' ∉ S₁ := fun h ↦
                  hnot (mem_filter.mpr ⟨h, (mem_filter.mp hj').2⟩)
                dsimp only [x₁]
                rw [inst.restrictGreedyX_eq_zero_of_notMem_items hnotS₁ k, mul_zero]
              have hsum_j₂ :
                  ∑ j' ∈ S₂.filter (· < j), inst.cost j' * x₂ j' k = F₂old k := by
                dsimp [F₂old, I_prev]
                refine sum_subset
                  (fun j' hj' ↦ mem_filter.mpr ⟨mem_univ j', (mem_filter.mp hj').2⟩)
                  (fun j' hj' hnot ↦ ?_)
                have hnotS₂ : j' ∉ S₂ := fun h ↦
                  hnot (mem_filter.mpr ⟨h, (mem_filter.mp hj').2⟩)
                dsimp only [x₂]
                rw [inst.restrictGreedyX_eq_zero_of_notMem_items hnotS₂ k, mul_zero]
              let r₁ := inst.reducedBudget k - F₁old k
              let r₂ := inst.reducedBudget k - F₂old k
              have hcx₁ : inst.cost j * x₁ j k = min (D₁ U') r₁ := by
                dsimp [x₁, D₁, r₁]
                rw [inst.restrictGreedyX_eq C₁ S₁ hj₁ hkC₁]; simp only [hcb, ↓reduceIte]
                rw [hsum_k₁, hsum_j₁, mul_min_of_nonneg _ _ (inst.cost_nonneg j),
                    mul_div_cancel₀ _ (ne_of_gt (inst.cost_pos j))]
              have hcx₂ : inst.cost j * x₂ j k = min (D₂ U') r₂ := by
                dsimp [x₂, D₂, r₂]
                rw [inst.restrictGreedyX_eq C₂ S₂ hj₂ hkC₂]; simp only [hcb, ↓reduceIte]
                rw [hsum_k₂, hsum_j₂, mul_min_of_nonneg _ _ (inst.cost_nonneg j),
                    mul_div_cancel₀ _ (ne_of_gt (inst.cost_pos j))]
              have hD₁_eq : D₁ U = max 0 (D₁ U' - r₁) := by
                rw [hD₁_step, hcx₁, sub_min_eq_max_sub]
              have hD₂_eq : D₂ U = max 0 (D₂ U' - r₂) := by
                rw [hD₂_step, hcx₂, sub_min_eq_max_sub]
              have hF_diff : F₁new k - F₂new k =
                  max 0 (r₂ - D₂ U') - max 0 (r₁ - D₁ U') := by
                have hr₁' : inst.reducedBudget k - F₁new k = max 0 (r₁ - D₁ U') := by
                  rw [hF₁_step k, hcx₁, min_comm]
                  have : inst.reducedBudget k - (F₁old k + min r₁ (D₁ U')) =
                      r₁ - min r₁ (D₁ U') := by dsimp [r₁]; ring
                  rw [this, sub_min_eq_max_sub]
                have hr₂' : inst.reducedBudget k - F₂new k = max 0 (r₂ - D₂ U') := by
                  rw [hF₂_step k, hcx₂, min_comm]
                  have : inst.reducedBudget k - (F₂old k + min r₂ (D₂ U')) =
                      r₂ - min r₂ (D₂ U') := by dsimp [r₂]; ring
                  rw [this, sub_min_eq_max_sub]
                linarith
              have hr_diff : r₂ - r₁ = F₁old k - F₂old k := by dsimp [r₁, r₂]; ring
              rw [hD₁_eq, hD₂_eq, hF_diff, ← hr_diff]
              exact max_sub_max_add_max_sub_max_le (D₁ U') (D₂ U') r₁ r₂
            · push Not at hcb
              have hx₁0 : x₁ j k = 0 := inst.restrictGreedyX_of_budget_lt_cost C₁ S₁ hcb
              have hx₂0 : x₂ j k = 0 := inst.restrictGreedyX_of_budget_lt_cost C₂ S₂ hcb
              rw [hD₁_step, hD₂_step, hF₁_step k, hF₂_step k, hx₁0, hx₂0]
              simp
          linarith
        · have hkC₂ : inst.clusterOf k ∉ C₂ := fun h ↦ hkR (mem_filter.mpr ⟨mem_univ k, h⟩)
          have hx₂0 : x₂ j k = 0 := inst.restrictGreedyX_eq_zero_of_notMem_clusters j hkC₂
          have hRU_eq : R ∩ U = R ∩ U' := by
            ext t; simp only [mem_inter, hU_eq, mem_insert]
            constructor
            · rintro ⟨htR, rfl | htU'⟩
              · exact False.elim (hkR htR)
              · exact ⟨htR, htU'⟩
            · rintro ⟨htR, htU'⟩; exact ⟨htR, Or.inr htU'⟩
          have hRsdiff_eq : R \ U = R \ U' := by
            ext t; simp only [mem_sdiff, hU_eq, mem_insert, not_or]
            constructor
            · rintro ⟨htR, _, htU'⟩; exact ⟨htR, htU'⟩
            · rintro ⟨htR, htU'⟩; exact ⟨htR, fun h ↦ hkR (h ▸ htR), htU'⟩
          dsimp [Φ]
          rw [hRU_eq, hRsdiff_eq]
          have hD_le : D₁ U - D₂ U ≤ D₁ U' - D₂ U' := by
            rw [hD₁_step, hD₂_step, hx₂0, mul_zero, sub_zero]
            have hnn : 0 ≤ inst.cost j * x₁ j k :=
              mul_nonneg (inst.cost_nonneg j) (inst.restrictGreedyX_nonneg C₁ S₁ j k)
            linarith
          have hmax_le : max 0 (D₁ U - D₂ U) ≤ max 0 (D₁ U' - D₂ U') :=
            max_le_max_left 0 hD_le
          linarith
      exact hstep.trans (ih U' hU'_card hU'_up)
  have hfinal := hΦ_mono (univ : Finset K).card univ rfl (fun _ _ _ _ ↦ mem_univ _)
  have hΦ_empty : Φ ∅ = ∑ k' ∈ R, max 0 (F₁old k' - F₂old k') := by
    dsimp [Φ, D₁, D₂]; simp
  have hΦ_univ_ge : ∑ k' ∈ R, max 0 (F₁new k' - F₂new k') ≤ Φ univ := by
    dsimp [Φ]
    have h1 : R ∩ univ = R := inter_univ R
    have h2 : R \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ R)
    rw [h1, h2, sum_empty, add_zero]
    linarith [le_max_left 0 (D₁ univ - D₂ univ)]
  exact hΦ_univ_ge.trans (hfinal.trans (le_of_eq hΦ_empty))

end IterativeLPOpt

/-- One-step prefix $L^1$-contraction for $\textsc{greedy}$ under removing clusters and a subset
of items `S_step`: for every down-closed item prefix `I`, the positive part of the packed-cost
drop across remaining knapsacks `R` is bounded by the total packed cost of items in `I ∩ S_step`
inside `R`. -/
theorem sum_max_prefix_cost_sub_le [Finite S] [LinearOrder S] [LinearOrder K]
    (C₁ : Finset C) {C₂ : Finset C} (hC : C₂ ⊆ C₁)
    (S₁ S_step : Finset S) (I : Finset S)
    (hdown : ∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I → j₁ ≤ j₂ → j₁ ∈ I) :
    let x₁ := inst.restrictGreedyX C₁ S₁
    let x₂ := inst.restrictGreedyX C₂ (S₁ \ S_step)
    let R := univ.filter (fun k ↦ inst.clusterOf k ∈ C₂)
    ∑ k ∈ R, max 0 (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k) ≤
      ∑ j ∈ I ∩ S_step, inst.cost j * ∑ k ∈ R, x₁ j k := by
  have : Fintype S := Fintype.ofFinite S
  intro x₁ x₂ R
  suffices h : ∀ (m : ℕ) (I : Finset S),
      I.card = m → (∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I → j₁ ≤ j₂ → j₁ ∈ I) →
      ∑ k ∈ R, max 0 (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k) ≤
        ∑ j ∈ I ∩ S_step, inst.cost j * ∑ k ∈ R, x₁ j k from
    h I.card I rfl hdown
  intro m
  induction m with
  | zero =>
    intro I hm _
    rw [card_eq_zero.mp hm]; simp
  | succ m ih =>
    intro I hm hdown
    have hIne : I.Nonempty := card_pos.mp (by omega)
    let j := I.max' hIne
    have hjI : j ∈ I := max'_mem I hIne
    let I' := I.erase j
    have hj_notI' : j ∉ I' := notMem_erase j I
    have hI_eq : I = insert j I' := (insert_erase hjI).symm
    have hI'_card : I'.card = m := (card_erase_of_mem hjI).trans (by omega)
    have hI_filt : I = univ.filter (· ≤ j) := by
      ext t; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ht ↦ le_max' I t ht, fun hle ↦ hdown hjI hle⟩
    have hI'_filt : I' = univ.filter (· < j) := by
      ext t; simp only [I', mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hne, ht⟩ ↦ lt_of_le_of_ne (le_max' I t ht) hne,
        fun hlt ↦ ⟨ne_of_lt hlt, hdown hjI hlt.le⟩⟩
    have hI'_down : ∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I' → j₁ ≤ j₂ → j₁ ∈ I' := by
      intro j₁ j₂ hj₂ hle
      rw [hI'_filt, mem_filter] at hj₂ ⊢
      exact ⟨mem_univ j₁, lt_of_le_of_lt hle hj₂.2⟩
    have hih := ih I' hI'_card hI'_down
    by_cases hjS : j ∈ S_step
    · have hInter : I ∩ S_step = insert j (I' ∩ S_step) := by
        ext t; simp only [mem_inter, mem_insert, hI_eq]
        constructor
        · rintro ⟨rfl | htI', htS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨htI', htS⟩
        · rintro (rfl | ⟨htI', htS⟩)
          · exact ⟨Or.inl rfl, hjS⟩
          · exact ⟨Or.inr htI', htS⟩
      have hj_notInter : j ∉ I' ∩ S_step := fun h ↦ hj_notI' (mem_inter.mp h).1
      rw [hInter, sum_insert hj_notInter]
      have hx₂0 : ∀ k, x₂ j k = 0 := fun k ↦
        inst.restrictGreedyX_eq_zero_of_notMem_items (by simp [hjS]) k
      have hterm : ∀ k ∈ R,
          max 0 (∑ j' ∈ I, inst.cost j' * x₁ j' k - ∑ j' ∈ I, inst.cost j' * x₂ j' k) ≤
            max 0 (∑ j' ∈ I', inst.cost j' * x₁ j' k - ∑ j' ∈ I', inst.cost j' * x₂ j' k) +
              inst.cost j * x₁ j k := by
        intro k _
        rw [hI_eq, sum_insert hj_notI', sum_insert hj_notI', hx₂0 k, mul_zero, zero_add]
        have hnn : 0 ≤ inst.cost j * x₁ j k :=
          mul_nonneg (inst.cost_nonneg j) (inst.restrictGreedyX_nonneg C₁ S₁ j k)
        have hrew :
            inst.cost j * x₁ j k + ∑ x ∈ I', inst.cost x * x₁ x k -
                ∑ x ∈ I', inst.cost x * x₂ x k =
              (∑ x ∈ I', inst.cost x * x₁ x k - ∑ x ∈ I', inst.cost x * x₂ x k) +
                inst.cost j * x₁ j k := by ring
        rw [hrew]
        exact max_le (add_nonneg (le_max_left _ _) hnn) (add_le_add (le_max_right _ _) le_rfl)
      calc
        ∑ k ∈ R, max 0 (∑ j' ∈ I, inst.cost j' * x₁ j' k - ∑ j' ∈ I, inst.cost j' * x₂ j' k)
          ≤ ∑ k ∈ R, (max 0 (∑ j' ∈ I', inst.cost j' * x₁ j' k -
              ∑ j' ∈ I', inst.cost j' * x₂ j' k) + inst.cost j * x₁ j k) := sum_le_sum hterm
        _ = (∑ k ∈ R, max 0 (∑ j' ∈ I', inst.cost j' * x₁ j' k -
              ∑ j' ∈ I', inst.cost j' * x₂ j' k)) + inst.cost j * ∑ k ∈ R, x₁ j k := by
            rw [sum_add_distrib, mul_sum]
        _ ≤ inst.cost j * ∑ k ∈ R, x₁ j k +
              ∑ j' ∈ I' ∩ S_step, inst.cost j' * ∑ k ∈ R, x₁ j' k := by linarith
    · have hInter : I ∩ S_step = I' ∩ S_step := by
        ext t; simp only [mem_inter, hI_eq, mem_insert]
        constructor
        · rintro ⟨rfl | htI', htS⟩
          · exact False.elim (hjS htS)
          · exact ⟨htI', htS⟩
        · rintro ⟨htI', htS⟩; exact ⟨Or.inr htI', htS⟩
      rw [hInter]
      by_cases hjS₁ : j ∈ S₁
      · have hjS₂ : j ∈ S₁ \ S_step := mem_sdiff.mpr ⟨hjS₁, hjS⟩
        have hcontr := inst.one_item_l1_contraction hC sdiff_subset hjS₂
        dsimp only at hcontr
        rw [← hI_filt, ← hI'_filt] at hcontr
        exact hcontr.trans hih
      · have hx₁0 : ∀ k, x₁ j k = 0 := fun k ↦
          inst.restrictGreedyX_eq_zero_of_notMem_items hjS₁ k
        have hx₂0 : ∀ k, x₂ j k = 0 := fun k ↦
          inst.restrictGreedyX_eq_zero_of_notMem_items (fun h ↦ hjS₁ (mem_sdiff.mp h).1) k
        have heq :
            ∑ k ∈ R, max 0 (∑ j' ∈ I, inst.cost j' * x₁ j' k - ∑ j' ∈ I, inst.cost j' * x₂ j' k) =
              ∑ k ∈ R, max 0 (∑ j' ∈ I', inst.cost j' * x₁ j' k -
                ∑ j' ∈ I', inst.cost j' * x₂ j' k) :=
          sum_congr rfl (fun k _ ↦ by
            rw [hI_eq, sum_insert hj_notI', sum_insert hj_notI', hx₁0 k, hx₂0 k]
            simp)
        rw [heq]; exact hih

/-- Discrete Abel summation: if `e` is antitone and nonnegative and every prefix sum of `d` is at
most the corresponding prefix sum of `g`, then `∑ j, e j * d j ≤ ∑ j, e j * g j`. -/
theorem sum_mul_le_sum_mul_of_antitone_nonneg [Fintype S] [LinearOrder S] {e d g : S → ℝ}
    (hanti : ∀ ⦃j₁ j₂ : S⦄, j₁ ≤ j₂ → e j₂ ≤ e j₁)
    (hnn : ∀ j, 0 ≤ e j)
    (hpref : ∀ t : S, ∑ j ∈ univ.filter (· ≤ t), d j ≤ ∑ j ∈ univ.filter (· ≤ t), g j) :
    ∑ j, e j * d j ≤ ∑ j, e j * g j := by
  suffices h : ∀ (m : ℕ) (I : Finset S),
      I.card = m → (∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I → j₁ ≤ j₂ → j₁ ∈ I) →
      ∀ (ρ : S → ℝ), (∀ ⦃j₁ j₂ : S⦄, j₁ ≤ j₂ → ρ j₂ ≤ ρ j₁) → (∀ j ∈ I, 0 ≤ ρ j) →
        ∑ j ∈ I, ρ j * d j ≤ ∑ j ∈ I, ρ j * g j from
    h (univ : Finset S).card univ rfl (fun _ _ _ _ ↦ mem_univ _) e hanti (fun j _ ↦ hnn j)
  intro m
  induction m with
  | zero =>
    intro I hm _ _ _ _
    rw [card_eq_zero.mp hm]; simp
  | succ m ih =>
    intro I hm hdown ρ hantiρ hnnρ
    have hIne : I.Nonempty := card_pos.mp (by omega)
    let r := I.max' hIne
    have hrI : r ∈ I := max'_mem I hIne
    let I' := I.erase r
    have hI'_card : I'.card = m := (card_erase_of_mem hrI).trans (by omega)
    have hI_eq : I = univ.filter (· ≤ r) := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hj ↦ le_max' I j hj, fun hle ↦ hdown hrI hle⟩
    have hI'_down : ∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I' → j₁ ≤ j₂ → j₁ ∈ I' := by
      intro j₁ j₂ hj₂ hle
      rw [mem_erase] at hj₂ ⊢
      have hj₂_lt : j₂ < r := lt_of_le_of_ne (le_max' I j₂ hj₂.2) hj₂.1
      exact ⟨ne_of_lt (lt_of_le_of_lt hle hj₂_lt), hdown hj₂.2 hle⟩
    let ρ' : S → ℝ := fun j ↦ ρ j - ρ r
    have hanti' : ∀ ⦃j₁ j₂ : S⦄, j₁ ≤ j₂ → ρ' j₂ ≤ ρ' j₁ := fun _ _ hle ↦ by
      dsimp [ρ']; linarith [hantiρ hle]
    have hnn' : ∀ j ∈ I', 0 ≤ ρ' j := fun j hj ↦ by
      dsimp [ρ']; linarith [hantiρ (le_max' I j (mem_erase.mp hj).2)]
    have hih := ih I' hI'_card hI'_down ρ' hanti' hnn'
    have hdecomp : ∀ f : S → ℝ,
        ∑ j ∈ I, ρ j * f j = ρ r * (∑ j ∈ I, f j) + ∑ j ∈ I', ρ' j * f j := fun f ↦ by
      rw [← insert_erase hrI, sum_insert (notMem_erase r I), sum_insert (notMem_erase r I)]
      dsimp [I', ρ']
      rw [mul_add, add_assoc, mul_sum, ← sum_add_distrib]
      congr 1; refine sum_congr rfl (fun j _ ↦ by ring)
    rw [hdecomp d, hdecomp g]
    refine add_le_add ?_ hih
    rw [hI_eq]
    exact mul_le_mul_of_nonneg_left (hpref r) (hnnρ r hrI)

/-- One-step LP profit loss bound: removing cluster `ι` (or any cluster subset leaving `C₂ ⊆ C₁`)
and removing item subset `S_step` decreases the $\textsc{greedy}$ LP profit on any subset of
remaining knapsacks `K_sub ⊆ R` by at most the LP profit that `S_step` held inside `R`. -/
theorem sum_knapsack_profit_sub_le_restrict [Fintype S] [LinearOrder S] [LinearOrder K]
    (heff_ord : inst.IsEfficiencyOrdered)
    (C₁ : Finset C) {C₂ : Finset C} (hC : C₂ ⊆ C₁) (S₁ S_step : Finset S)
    {K_sub : Finset K} (hK : K_sub ⊆ univ.filter (fun k ↦ inst.clusterOf k ∈ C₂)) :
    let x₁ := inst.restrictGreedyX C₁ S₁
    let x₂ := inst.restrictGreedyX C₂ (S₁ \ S_step)
    let R := univ.filter (fun k ↦ inst.clusterOf k ∈ C₂)
    (∑ k ∈ K_sub, ∑ j, inst.profit j * x₁ j k) -
      (∑ k ∈ K_sub, ∑ j, inst.profit j * x₂ j k) ≤
      ∑ j ∈ S_step, inst.profit j * ∑ k ∈ R, x₁ j k := by
  intro x₁ x₂ R
  let d : S → ℝ := fun j ↦ inst.cost j * ∑ k ∈ K_sub, (x₁ j k - x₂ j k)
  let g : S → ℝ := fun j ↦ if j ∈ S_step then inst.cost j * ∑ k ∈ R, x₁ j k else 0
  have hlhs :
      (∑ k ∈ K_sub, ∑ j, inst.profit j * x₁ j k) -
        (∑ k ∈ K_sub, ∑ j, inst.profit j * x₂ j k) =
        ∑ j, inst.efficiencyRatio j * d j := by
    rw [← sum_sub_distrib]
    trans ∑ k ∈ K_sub, ∑ j, (inst.profit j * x₁ j k - inst.profit j * x₂ j k)
    · exact sum_congr rfl (fun k _ ↦ (sum_sub_distrib _ _).symm)
    · rw [sum_comm]
      refine sum_congr rfl (fun j _ ↦ ?_)
      dsimp [d]
      rw [← mul_assoc, inst.efficiencyRatio_mul_cost j, mul_sum]
      exact sum_congr rfl (fun k _ ↦ by ring)
  have hrhs :
      ∑ j ∈ S_step, inst.profit j * ∑ k ∈ R, x₁ j k =
        ∑ j, inst.efficiencyRatio j * g j := by
    trans ∑ j, if j ∈ S_step then inst.profit j * ∑ k ∈ R, x₁ j k else 0
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · refine sum_congr rfl (fun j _ ↦ ?_)
      dsimp [g]
      split_ifs
      · rw [← mul_assoc, inst.efficiencyRatio_mul_cost j]
      · rw [mul_zero]
  rw [hlhs, hrhs]
  refine sum_mul_le_sum_mul_of_antitone_nonneg heff_ord inst.efficiencyRatio_nonneg
    (fun t ↦ ?_)
  let I := univ.filter (· ≤ t)
  have hdown : ∀ ⦃j₁ j₂ : S⦄, j₂ ∈ I → j₁ ≤ j₂ → j₁ ∈ I := fun j₁ j₂ hj₂ hle ↦
    mem_filter.mpr ⟨mem_univ j₁, hle.trans (mem_filter.mp hj₂).2⟩
  have hd_eq :
      ∑ j ∈ I, d j =
        ∑ k ∈ K_sub, (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k) := by
    dsimp [d]
    trans ∑ j ∈ I, ∑ k ∈ K_sub, (inst.cost j * x₁ j k - inst.cost j * x₂ j k)
    · refine sum_congr rfl (fun j _ ↦ ?_)
      rw [mul_sum]; exact sum_congr rfl (fun k _ ↦ by ring)
    · rw [sum_comm]
      exact sum_congr rfl (fun k _ ↦ sum_sub_distrib _ _)
  have hg_eq : ∑ j ∈ I, g j = ∑ j ∈ I ∩ S_step, inst.cost j * ∑ k ∈ R, x₁ j k := by
    dsimp [g]; rw [← sum_filter, filter_mem_eq_inter]
  rw [hd_eq, hg_eq]
  calc
    ∑ k ∈ K_sub, (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k)
      ≤ ∑ k ∈ K_sub, max 0 (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k) :=
        sum_le_sum (fun k _ ↦ le_max_right _ _)
    _ ≤ ∑ k ∈ R, max 0 (∑ j ∈ I, inst.cost j * x₁ j k - ∑ j ∈ I, inst.cost j * x₂ j k) :=
        sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ ↦ le_max_left _ _)
    _ ≤ ∑ j ∈ I ∩ S_step, inst.cost j * ∑ k ∈ R, x₁ j k :=
        inst.sum_max_prefix_cost_sub_le C₁ hC S₁ S_step I hdown

end MKPCInstance

end Papers.arxiv_2012_04420
