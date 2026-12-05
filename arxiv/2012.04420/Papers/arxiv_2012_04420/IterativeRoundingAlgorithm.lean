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

public import Papers.arxiv_2012_04420.IterativeRoundingLP
import Mathlib.Order.Prod.Lex.Basic

/-!
# Iterative Rounding Algorithm, Half-Recovery, and Half-Approximation for MKPC

This module formalizes Algorithm 3, Lemma 8, and Theorem 5 (`ApxThmMKPC`) in Section 5.2 of
Guido Schäfer
and Bernard G. Zweers, *Maximum Coverage with Cluster Constraints: An LP-Based Approximation
Technique* (`arXiv:2012.04420v1`), built on top of `IterativeRoundingLP`. All proofs rely only on
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04420.MKPCInstance.Alg3Execution`: Faithful `n`-step execution trace of
  Algorithm 3 tracking fixed/remaining clusters and items, residual isolation, step feasibility,
  and the single-cluster rounding inequality (Equation (5)).
* `Papers.arxiv_2012_04420.MKPCInstance.Alg3Execution.isFeasibleMCPCAssignment_combinedAssign`,
  `Papers.arxiv_2012_04420.MKPCInstance.Alg3Execution.isFeasibleIterativeLP_step`,
  `Papers.arxiv_2012_04420.MKPCInstance.Alg3Execution.mkpcLPObj_le_step`: Feasibility of
  combined integral assignments and optimality of the step-$t$ residual $\textsc{greedy}$ LP
  solution in $\mathrm{LP}^{(t+1)}$.
* `MKPCInstance.Alg3Execution.half_recovery`: Lemma 8, proving per-iteration
  $\frac{1}{2}$-recovery for all
  $0 \le i \le n$.
* `Papers.arxiv_2012_04420.MKPCInstance.Alg3Execution.half_approx_optMCPC`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_alg3Execution_of_isDisentangled`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_half_approx_mkpc_of_isDisentangled`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_alg3Execution_of_hereditary_eq5`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_half_approx_mkpc_of_hereditary_eq5`: Theorem 5
  (`ApxThmMKPC`) and unconditional existence of a complete Algorithm 3 execution and
  $\frac{1}{2}$-approximation for every disentangled MKPC instance.
* `Papers.arxiv_2012_04420.MKPCInstance.HasDisentangledClusterOrder`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_half_approx_mkpc_of_disentangledClusterOrder`,
  `Papers.arxiv_2012_04420.MKPCInstance.exists_half_approx_mkpc_of_uniform_budget`: Literal
  cluster-ordering disentanglement ($\min_{k \in \mathcal{K}(l)} B_k \ge
  \max_{k \in \mathcal{K}(l')} B_k$ for $l < l'$), equivalence with reordered contiguous knapsack
  disentanglement, order-free $\frac{1}{2}$-approximation for cluster-disentangled instances, and
  the standardized uniform-capacity container corollary.

## Source correspondence

* Section 5.2 (`ss:non-overlappingclusters`, Algorithm 3 `alg:alg-mkpc`, Lemma 8
  `th:iterativeRounding`, Theorem 5 `ApxThmMKPC`): `MKPCInstance.Alg3Execution`,
  `MKPCInstance.Alg3Execution.isFeasibleIterativeLP_step`,
  `MKPCInstance.Alg3Execution.mkpcLPObj_le_step`, `MKPCInstance.Alg3Execution.half_recovery`,
  `MKPCInstance.Alg3Execution.half_approx_optMCPC`,
  `MKPCInstance.exists_alg3Execution_of_isDisentangled`,
  `MKPCInstance.exists_half_approx_mkpc_of_isDisentangled`,
  `MKPCInstance.exists_alg3Execution_of_hereditary_eq5`,
  `MKPCInstance.exists_half_approx_mkpc_of_hereditary_eq5`.
* Section 5.2 (`ss:non-overlappingclusters`, cluster-ordering disentanglement and
  standardized-container corollary): `MKPCInstance.HasDisentangledClusterOrder`,
  `MKPCInstance.hasDisentangledClusterOrder_iff_min_ge_max`,
  `MKPCInstance.hasDisentangledClusterOrder_of_isDisentangled`,
  `MKPCInstance.isDisentangled_of_strict_clusterOrder`,
  `MKPCInstance.exists_linearOrder_isDisentangled_of_hasDisentangledClusterOrder`,
  `MKPCInstance.exists_half_approx_mkpc_of_disentangledClusterOrder`,
  `MKPCInstance.exists_half_approx_mkpc_of_uniform_budget`.

## Formalization notes

* Algorithm 3 requires at each iteration the full three-term inequality chain of Equation (5)
  (specifically the middle inequality / $P + W \ge L_\iota$ condition), which holds
  unconditionally for every disentangled instance (`exists_half_approx_mkpc_of_isDisentangled`,
  `exists_half_approx_mkpc_of_disentangledClusterOrder`) but can fail under interleaved knapsack
  capacities even when the hereditary isolation property holds
  (`interleavedAlg3CounterexampleInst`, `counterexample_iterative_rounding_outer_only` in
  `IterativeRoundingCounterexamples`). See `Papers/arxiv_2012_04420/README.md`
  (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2012_04420

open Finset

namespace MKPCInstance

/-! ### Part 4: Iterative Rounding Execution, Half-Recovery, and Half-Approximation -/

section IndexHelpers

/-- The set of clusters fixed during the first `t` iterations of an iterative rounding run. -/
def fixedClustersOf {C : Type*} [DecidableEq C] {n : ℕ} (cluster : Fin n → C) (t : ℕ) : Finset C :=
  (univ.filter (fun s : Fin n ↦ s.val < t)).image cluster

lemma fixedClustersOf_def {C : Type*} [DecidableEq C] {n : ℕ} (cluster : Fin n → C) (t : ℕ) :
    fixedClustersOf cluster t = (univ.filter (fun s : Fin n ↦ s.val < t)).image cluster := by
  rfl

@[simp] lemma mem_fixedClustersOf {C : Type*} [DecidableEq C] {n : ℕ} {cluster : Fin n → C}
    {t : ℕ} {l : C} :
    l ∈ fixedClustersOf cluster t ↔ ∃ s : Fin n, s.val < t ∧ cluster s = l := by
  simp [fixedClustersOf]

/-- The set of remaining (unfixed) clusters after the first `t` iterations. -/
def remClustersOf {C : Type*} [DecidableEq C] [Fintype C] {n : ℕ} (cluster : Fin n → C)
    (t : ℕ) : Finset C :=
  univ \ fixedClustersOf cluster t

lemma remClustersOf_def {C : Type*} [DecidableEq C] [Fintype C] {n : ℕ} (cluster : Fin n → C)
    (t : ℕ) :
    remClustersOf cluster t = univ \ fixedClustersOf cluster t := by
  rfl

@[simp] lemma mem_remClustersOf {C : Type*} [DecidableEq C] [Fintype C] {n : ℕ}
    {cluster : Fin n → C} {t : ℕ} {l : C} :
    l ∈ remClustersOf cluster t ↔ l ∉ fixedClustersOf cluster t := by
  simp [remClustersOf]

lemma mem_remClustersOf_of_injective {C : Type*} [DecidableEq C] [Fintype C] {n : ℕ}
    {cluster : Fin n → C} (hinj : Function.Injective cluster) (t : Fin n) :
    cluster t ∈ remClustersOf cluster t.val := by
  rw [mem_remClustersOf, mem_fixedClustersOf]
  rintro ⟨s, hlt, heq⟩
  have hst : s = t := hinj heq
  subst hst; exact lt_irrefl _ hlt

/-- The set of items assigned during the first `t` iterations of an iterative rounding run. -/
def fixedItemsOf {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (stepAssign : Fin n → S → Option K) (t : ℕ) : Finset S :=
  (univ.filter (fun s : Fin n ↦ s.val < t)).biUnion (fun s ↦ assignedSubsets (stepAssign s))

lemma fixedItemsOf_def {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (stepAssign : Fin n → S → Option K) (t : ℕ) :
    fixedItemsOf stepAssign t =
      (univ.filter (fun s : Fin n ↦ s.val < t)).biUnion
        (fun s ↦ assignedSubsets (stepAssign s)) := by
  rfl

@[simp] lemma mem_fixedItemsOf {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    {stepAssign : Fin n → S → Option K} {t : ℕ} {j : S} :
    j ∈ fixedItemsOf stepAssign t ↔ ∃ s : Fin n, s.val < t ∧ (stepAssign s j).isSome := by
  simp [fixedItemsOf]

/-- The set of remaining (unassigned) items after the first `t` iterations. -/
def remItemsOf {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (stepAssign : Fin n → S → Option K) (t : ℕ) : Finset S :=
  univ \ fixedItemsOf stepAssign t

lemma remItemsOf_def {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (stepAssign : Fin n → S → Option K) (t : ℕ) :
    remItemsOf stepAssign t = univ \ fixedItemsOf stepAssign t := by
  rfl

@[simp] lemma mem_remItemsOf {S K : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    {stepAssign : Fin n → S → Option K} {t : ℕ} {j : S} :
    j ∈ remItemsOf stepAssign t ↔ j ∉ fixedItemsOf stepAssign t := by
  simp [remItemsOf]

/-- The combined integral assignment formed from the first `t` step assignments. -/
noncomputable def combinedAssignOf {S K : Type*} {n : ℕ} (stepAssign : Fin n → S → Option K)
    (t : ℕ) (j : S) : Option K := by
  classical
  exact if h : ∃ s : Fin n, s.val < t ∧ (stepAssign s j).isSome then
    stepAssign h.choose j
  else none

end IndexHelpers

/-- A faithful `n`-step execution of the iterative rounding algorithm for MKPC: at each step `t`,
the algorithm picks an isolated cluster `cluster t` of the residual sub-instance and a feasible
single-cluster assignment `stepAssign t` supported on remaining items and knapsacks of `cluster t`
satisfying the half-recovery inequality on the residual $\textsc{greedy}$ LP solution. -/
structure Alg3Execution {S K C : Type*} [Fintype S] [LinearOrder S] [Fintype K] [LinearOrder K]
    [DecidableEq C] [Fintype C] (inst : MKPCInstance S K C) (n : ℕ) where
  /-- The sequence of distinct clusters processed by the algorithm. -/
  cluster : Fin n → C
  /-- Each cluster is processed at most once. -/
  cluster_injective : Function.Injective cluster
  /-- The single-cluster feasible assignment chosen at each iteration. -/
  stepAssign : Fin n → S → Option K
  /-- At iteration `t`, `cluster t` is isolated in the residual sub-instance. -/
  isolated : ∀ t : Fin n,
    (inst.restrict (remClustersOf cluster t.val) (remItemsOf stepAssign t.val)).IsIsolatedCluster
      ⟨cluster t, mem_remClustersOf_of_injective cluster_injective t⟩
  /-- Each step assignment is a feasible integral MKPC assignment. -/
  step_feasible : ∀ t : Fin n, inst.toMCPCInstance.IsFeasibleMCPCAssignment (stepAssign t)
  /-- Each step assignment only assigns remaining items to knapsacks in `cluster t`. -/
  step_support : ∀ (t : Fin n) (j : S) (k : K),
    stepAssign t j = some k → j ∈ remItemsOf stepAssign t.val ∧ inst.clusterOf k = cluster t
  /-- At each iteration `t`, the assigned items recover at least half of the residual LP profit
  of `cluster t`. -/
  step_half_eq5 : ∀ t : Fin n,
    (1 / 2 : ℝ) *
        (∑ j, ∑ k ∈ inst.knapsacksInCluster (cluster t),
          inst.profit j *
            inst.restrictGreedyX (remClustersOf cluster t.val)
              (remItemsOf stepAssign t.val) j k) ≤
      ∑ j ∈ assignedSubsets (stepAssign t), ∑ k ∈ inst.knapsacksInCluster (cluster t),
        inst.profit j *
          inst.restrictGreedyX (remClustersOf cluster t.val)
            (remItemsOf stepAssign t.val) j k

namespace Alg3Execution

variable {S K C : Type*} [Fintype S] [LinearOrder S] [Fintype K] [LinearOrder K]
  [DecidableEq C] [Fintype C] {inst : MKPCInstance S K C} {n : ℕ}
  (exec : inst.Alg3Execution n)

/-- The set of clusters fixed during the first `t` iterations of `exec`. -/
def fixedClusters (t : ℕ) : Finset C := fixedClustersOf exec.cluster t

lemma fixedClusters_def (t : ℕ) :
    exec.fixedClusters t = fixedClustersOf exec.cluster t := by
  rfl

@[simp] lemma mem_fixedClusters {t : ℕ} {l : C} :
    l ∈ exec.fixedClusters t ↔ ∃ s : Fin n, s.val < t ∧ exec.cluster s = l := by
  exact mem_fixedClustersOf

/-- The set of remaining clusters after the first `t` iterations of `exec`. -/
def remClusters (t : ℕ) : Finset C := remClustersOf exec.cluster t

lemma remClusters_def (t : ℕ) :
    exec.remClusters t = remClustersOf exec.cluster t := by
  rfl

@[simp] lemma mem_remClusters {t : ℕ} {l : C} :
    l ∈ exec.remClusters t ↔ l ∉ exec.fixedClusters t := by
  exact mem_remClustersOf

/-- The set of items assigned during the first `t` iterations of `exec`. -/
def fixedItems (t : ℕ) : Finset S := fixedItemsOf exec.stepAssign t

lemma fixedItems_def (t : ℕ) :
    exec.fixedItems t = fixedItemsOf exec.stepAssign t := by
  rfl

@[simp] lemma mem_fixedItems {t : ℕ} {j : S} :
    j ∈ exec.fixedItems t ↔ ∃ s : Fin n, s.val < t ∧ (exec.stepAssign s j).isSome := by
  exact mem_fixedItemsOf

/-- The set of remaining items after the first `t` iterations of `exec`. -/
def remItems (t : ℕ) : Finset S := remItemsOf exec.stepAssign t

lemma remItems_def (t : ℕ) :
    exec.remItems t = remItemsOf exec.stepAssign t := by
  rfl

@[simp] lemma mem_remItems {t : ℕ} {j : S} :
    j ∈ exec.remItems t ↔ j ∉ exec.fixedItems t := by
  exact mem_remItemsOf

/-- The combined integral assignment at the end of iteration `t`. -/
noncomputable def combinedAssign (t : ℕ) : S → Option K :=
  combinedAssignOf exec.stepAssign t

lemma combinedAssign_def (t : ℕ) :
    exec.combinedAssign t = combinedAssignOf exec.stepAssign t := by
  rfl

lemma disjoint_assignedSubsets_stepAssign {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂) :
    Disjoint (assignedSubsets (exec.stepAssign s₁)) (assignedSubsets (exec.stepAssign s₂)) := by
  rw [disjoint_left]
  intro j hj₁ hj₂
  rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj₁) with ⟨k₁, hk₁⟩
  rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj₂) with ⟨k₂, hk₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hrem := (exec.step_support s₂ j k₂ hk₂).1
    rw [mem_remItemsOf, mem_fixedItemsOf] at hrem
    exact hrem ⟨s₁, hlt, by simp [hk₁]⟩
  · have hrem := (exec.step_support s₁ j k₁ hk₁).1
    rw [mem_remItemsOf, mem_fixedItemsOf] at hrem
    exact hrem ⟨s₂, hgt, by simp [hk₂]⟩

lemma combinedAssign_eq_some_iff {t : ℕ} {j : S} {k : K} :
    exec.combinedAssign t j = some k ↔ ∃ s : Fin n, s.val < t ∧ exec.stepAssign s j = some k := by
  classical
  rw [combinedAssign_def]; unfold combinedAssignOf
  constructor
  · intro h
    split_ifs at h with hex
    exact ⟨hex.choose, hex.choose_spec.1, h⟩
  · rintro ⟨s, hst, hsjk⟩
    have hex : ∃ s' : Fin n, s'.val < t ∧ (exec.stepAssign s' j).isSome :=
      ⟨s, hst, by simp [hsjk]⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = s := by
      by_contra hne
      exact disjoint_left.mp (exec.disjoint_assignedSubsets_stepAssign hne)
        (mem_assignedSubsets.mpr hex.choose_spec.2)
        (mem_assignedSubsets.mpr (by simp [hsjk]))
    rw [heq, hsjk]

@[simp] lemma assignedSubsets_combinedAssign (t : ℕ) :
    assignedSubsets (exec.combinedAssign t) = exec.fixedItems t := by
  ext j
  rw [mem_assignedSubsets, Option.isSome_iff_exists, mem_fixedItems]
  constructor
  · rintro ⟨k, hk⟩
    rcases exec.combinedAssign_eq_some_iff.mp hk with ⟨s, hst, hsjk⟩
    exact ⟨s, hst, by simp [hsjk]⟩
  · rintro ⟨s, hst, hsome⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨k, hk⟩
    exact ⟨k, exec.combinedAssign_eq_some_iff.mpr ⟨s, hst, hk⟩⟩

lemma combinedAssign_support {t : ℕ} {j : S} {k : K}
    (hjk : exec.combinedAssign t j = some k) :
    inst.clusterOf k ∈ exec.fixedClusters t := by
  rcases exec.combinedAssign_eq_some_iff.mp hjk with ⟨s, hst, hsjk⟩
  exact exec.mem_fixedClusters.mpr ⟨s, hst, (exec.step_support s j k hsjk).2.symm⟩

private lemma assignedTo_combinedAssign_eq_stepAssign {t : ℕ} {s : Fin n} (hst : s.val < t)
    {k : K} (hk : inst.clusterOf k = exec.cluster s) :
    assignedTo (exec.combinedAssign t) k = assignedTo (exec.stepAssign s) k := by
  ext j
  rw [mem_assignedTo, mem_assignedTo, exec.combinedAssign_eq_some_iff]
  constructor
  · rintro ⟨s', _, hs'jk⟩
    have hcl : exec.cluster s' = exec.cluster s :=
      (exec.step_support s' j k hs'jk).2.symm.trans hk
    rw [exec.cluster_injective hcl] at hs'jk
    exact hs'jk
  · intro hsjk; exact ⟨s, hst, hsjk⟩

private lemma assignedTo_combinedAssign_eq_empty {t : ℕ} {k : K}
    (hk : inst.clusterOf k ∉ exec.fixedClusters t) :
    assignedTo (exec.combinedAssign t) k = ∅ := by
  ext j
  simp only [mem_assignedTo, notMem_empty, iff_false]
  intro hjk
  exact hk (exec.combinedAssign_support hjk)

/-- After any number of iterations `t`, the combined assignment is a feasible integral MKPC
assignment. -/
theorem isFeasibleMCPCAssignment_combinedAssign (t : ℕ) :
    inst.toMCPCInstance.IsFeasibleMCPCAssignment (exec.combinedAssign t) := by
  refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
  · by_cases hk : inst.clusterOf k ∈ exec.fixedClusters t
    · rcases exec.mem_fixedClusters.mp hk with ⟨s, hst, hscl⟩
      have hload : inst.toMCPCInstance.knapsackLoad (exec.combinedAssign t) k =
          inst.toMCPCInstance.knapsackLoad (exec.stepAssign s) k := by
        change ∑ j ∈ assignedTo (exec.combinedAssign t) k, inst.cost j =
          ∑ j ∈ assignedTo (exec.stepAssign s) k, inst.cost j
        rw [exec.assignedTo_combinedAssign_eq_stepAssign hst hscl.symm]
      rw [hload]; exact (exec.step_feasible s).1 k
    · have hload : inst.toMCPCInstance.knapsackLoad (exec.combinedAssign t) k = 0 := by
        change ∑ j ∈ assignedTo (exec.combinedAssign t) k, inst.cost j = 0
        rw [exec.assignedTo_combinedAssign_eq_empty hk, sum_empty]
      rw [hload]; exact inst.budget_nonneg k
  · by_cases hl : l ∈ exec.fixedClusters t
    · rcases exec.mem_fixedClusters.mp hl with ⟨s, hst, hscl⟩
      have hload : inst.toMCPCInstance.clusterLoad (exec.combinedAssign t) l =
          inst.toMCPCInstance.clusterLoad (exec.stepAssign s) l := by
        change ∑ k ∈ inst.knapsacksInCluster l,
            inst.toMCPCInstance.knapsackLoad (exec.combinedAssign t) k =
          ∑ k ∈ inst.knapsacksInCluster l,
            inst.toMCPCInstance.knapsackLoad (exec.stepAssign s) k
        refine sum_congr rfl (fun k hk ↦ ?_)
        have hkcl : inst.clusterOf k = exec.cluster s :=
          (inst.mem_knapsacksInCluster.mp hk).trans hscl.symm
        change ∑ j ∈ assignedTo (exec.combinedAssign t) k, inst.cost j =
          ∑ j ∈ assignedTo (exec.stepAssign s) k, inst.cost j
        rw [exec.assignedTo_combinedAssign_eq_stepAssign hst hkcl]
      rw [hload]; exact (exec.step_feasible s).2 l
    · have hload : inst.toMCPCInstance.clusterLoad (exec.combinedAssign t) l = 0 := by
        change ∑ k ∈ inst.knapsacksInCluster l,
            inst.toMCPCInstance.knapsackLoad (exec.combinedAssign t) k = 0
        refine sum_eq_zero (fun k hk ↦ ?_)
        have hkcl : inst.clusterOf k ∉ exec.fixedClusters t := by
          rw [inst.mem_knapsacksInCluster.mp hk]; exact hl
        change ∑ j ∈ assignedTo (exec.combinedAssign t) k, inst.cost j = 0
        rw [exec.assignedTo_combinedAssign_eq_empty hkcl, sum_empty]
      rw [hload]; exact inst.clusterCap_nonneg l

/-- At step `t`, the explicit residual $\textsc{greedy}$ LP pair is feasible for the iterative LP
relaxation fixing `combinedAssign t` on `fixedClusters t`. -/
theorem isFeasibleIterativeLP_step (t : ℕ) :
    inst.IsFeasibleIterativeLP (exec.fixedClusters t) (exec.combinedAssign t)
      (inst.iterativeLPX (exec.fixedClusters t) (exec.combinedAssign t))
      (inst.iterativeLPZ (exec.fixedClusters t) (exec.combinedAssign t)) :=
  inst.isFeasibleIterativeLP_iterativeLPX
    (exec.isFeasibleMCPCAssignment_combinedAssign t)
    (fun _ _ hjk ↦ exec.combinedAssign_support hjk)

/-- At step `t`, the explicit residual $\textsc{greedy}$ LP solution is optimal for the iterative
LP relaxation fixing `combinedAssign t` on `fixedClusters t`. -/
theorem mkpcLPObj_le_step (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered) (t : ℕ)
    {x : S → K → ℝ} {z : K → C → ℝ}
    (hxz : inst.IsFeasibleIterativeLP (exec.fixedClusters t) (exec.combinedAssign t) x z) :
    inst.mkpcLPObj x ≤
      inst.mkpcLPObj (inst.iterativeLPX (exec.fixedClusters t) (exec.combinedAssign t)) :=
  inst.mkpcLPObj_le_iterativeLPX hk_ord heff_ord
    (fun _ _ hjk ↦ exec.combinedAssign_support hjk) hxz

private lemma fixedClusters_zero : exec.fixedClusters 0 = ∅ := by
  ext l; simp

private lemma fixedItems_zero : exec.fixedItems 0 = ∅ := by
  ext j; simp

private lemma fixedClusters_succ {s : ℕ} (hs : s < n) :
    exec.fixedClusters (s + 1) = insert (exec.cluster ⟨s, hs⟩) (exec.fixedClusters s) := by
  ext l
  simp only [mem_fixedClusters, mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
    · exact Or.inr ⟨t, hlt, rfl⟩
    · exact Or.inl (congrArg exec.cluster (Fin.ext heq))
  · rintro (rfl | ⟨t, hlt, rfl⟩)
    · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, rfl⟩
    · exact ⟨t, Nat.lt_succ_of_lt hlt, rfl⟩

private lemma remClusters_succ {s : ℕ} (hs : s < n) :
    exec.remClusters (s + 1) = (exec.remClusters s).erase (exec.cluster ⟨s, hs⟩) := by
  ext l
  simp only [mem_remClusters, mem_erase, exec.fixedClusters_succ hs, mem_insert, not_or]

private lemma fixedItems_succ {s : ℕ} (hs : s < n) :
    exec.fixedItems (s + 1) = exec.fixedItems s ∪ assignedSubsets (exec.stepAssign ⟨s, hs⟩) := by
  ext j
  simp only [mem_fixedItems, mem_union, mem_assignedSubsets]
  constructor
  · rintro ⟨t, ht, hsome⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
    · exact Or.inl ⟨t, hlt, hsome⟩
    · have hteq : t = ⟨s, hs⟩ := Fin.ext heq
      exact Or.inr (hteq ▸ hsome)
  · rintro (⟨t, hlt, hsome⟩ | hsome)
    · exact ⟨t, Nat.lt_succ_of_lt hlt, hsome⟩
    · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, hsome⟩

private lemma remItems_succ {s : ℕ} (hs : s < n) :
    exec.remItems (s + 1) = exec.remItems s \ assignedSubsets (exec.stepAssign ⟨s, hs⟩) := by
  ext j
  simp only [mem_remItems, mem_sdiff, exec.fixedItems_succ hs, mem_union, not_or]

private lemma fixedClusters_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    exec.fixedClusters t₁ ⊆ exec.fixedClusters t₂ := by
  intro l hl
  rcases exec.mem_fixedClusters.mp hl with ⟨s, hlt, rfl⟩
  exact exec.mem_fixedClusters.mpr ⟨s, lt_of_lt_of_le hlt h, rfl⟩

/-- Per-iteration half-recovery guarantee: for every `i ≤ n`, when items are ordered by
non-increasing efficiency ratios, the combined assignment after `i` iterations recovers at least
half of the original $\textsc{greedy}$ LP profit on the first `i` processed clusters. -/
theorem half_recovery (heff_ord : inst.IsEfficiencyOrdered) {i : ℕ} (hi : i ≤ n) :
    (1 / 2 : ℝ) * (∑ l ∈ exec.fixedClusters i, ∑ k ∈ inst.knapsacksInCluster l,
        ∑ j, inst.profit j * inst.greedyX j k) ≤
      ∑ j ∈ assignedSubsets (exec.combinedAssign i), inst.profit j := by
  let W : ℕ → ℝ := fun t ↦
    ∑ l ∈ exec.fixedClusters i \ exec.fixedClusters t, ∑ k ∈ inst.knapsacksInCluster l,
      ∑ j, inst.profit j * inst.restrictGreedyX (exec.remClusters t) (exec.remItems t) j k
  have hstep : ∀ s : ℕ, (hs : s < i) →
      W s - W (s + 1) ≤
        2 * ∑ j ∈ assignedSubsets (exec.stepAssign ⟨s, lt_of_lt_of_le hs hi⟩), inst.profit j := by
    intro s hs
    have hsn : s < n := lt_of_lt_of_le hs hi
    let ι : C := exec.cluster ⟨s, hsn⟩
    let S_step : Finset S := assignedSubsets (exec.stepAssign ⟨s, hsn⟩)
    let C₁ : Finset C := exec.remClusters s
    let C₂ : Finset C := exec.remClusters (s + 1)
    let S₁ : Finset S := exec.remItems s
    let x₁ := inst.restrictGreedyX C₁ S₁
    let x₂ := inst.restrictGreedyX C₂ (S₁ \ S_step)
    let R : Finset K := univ.filter (fun k ↦ inst.clusterOf k ∈ C₂)
    have hC₂_eq : C₂ = C₁.erase ι := exec.remClusters_succ hsn
    have hC_sub : C₂ ⊆ C₁ := hC₂_eq ▸ erase_subset ι C₁
    have hS₂_eq : exec.remItems (s + 1) = S₁ \ S_step := exec.remItems_succ hsn
    have hι_mem : ι ∈ exec.fixedClusters i \ exec.fixedClusters s := by
      rw [mem_sdiff, exec.mem_fixedClusters, exec.mem_fixedClusters]
      refine ⟨⟨⟨s, hsn⟩, hs, rfl⟩, ?_⟩
      rintro ⟨t, hts, heq⟩
      have hteq : t = ⟨s, hsn⟩ := exec.cluster_injective heq
      subst hteq; exact lt_irrefl _ hts
    have hsdiff_eq :
        exec.fixedClusters i \ exec.fixedClusters s =
          insert ι (exec.fixedClusters i \ exec.fixedClusters (s + 1)) := by
      ext l
      simp only [mem_sdiff, mem_insert, exec.fixedClusters_succ hsn, not_or]
      constructor
      · rintro ⟨hli, hls⟩
        by_cases hlι : l = ι
        · exact Or.inl hlι
        · exact Or.inr ⟨hli, hlι, hls⟩
      · rintro (rfl | ⟨hli, _, hls⟩)
        · exact mem_sdiff.mp hι_mem
        · exact ⟨hli, hls⟩
    have hι_not : ι ∉ exec.fixedClusters i \ exec.fixedClusters (s + 1) := by
      rw [mem_sdiff, exec.fixedClusters_succ hsn]; simp [ι]
    let F_rem : Finset C := exec.fixedClusters i \ exec.fixedClusters (s + 1)
    let K_sub : Finset K := F_rem.biUnion inst.knapsacksInCluster
    have hdisj_K : ∀ l₁ ∈ F_rem, ∀ l₂ ∈ F_rem, l₁ ≠ l₂ →
        Disjoint (inst.knapsacksInCluster l₁) (inst.knapsacksInCluster l₂) :=
      fun _ _ _ _ hne ↦ inst.toMCPCInstance.disjoint_knapsacksInCluster hne
    have hK_sub_R : K_sub ⊆ R := by
      intro k hk
      rcases mem_biUnion.mp hk with ⟨l, hlF, hkl⟩
      rw [mem_filter]
      refine ⟨mem_univ k, ?_⟩
      rw [inst.mem_knapsacksInCluster.mp hkl, exec.mem_remClusters]
      exact (mem_sdiff.mp hlF).2
    have hW_diff :
        W s - W (s + 1) =
          (∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.profit j * x₁ j k) +
          ((∑ k ∈ K_sub, ∑ j, inst.profit j * x₁ j k) -
            (∑ k ∈ K_sub, ∑ j, inst.profit j * x₂ j k)) := by
      dsimp [W]
      rw [hsdiff_eq, sum_insert hι_not]
      have hbi₁ : ∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.profit j * x₁ j k =
          ∑ k ∈ K_sub, ∑ j, inst.profit j * x₁ j k := (sum_biUnion hdisj_K).symm
      have hbi₂ : ∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.profit j * x₂ j k =
          ∑ k ∈ K_sub, ∑ j, inst.profit j * x₂ j k := (sum_biUnion hdisj_K).symm
      have hrew₂ :
          ∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l,
              ∑ j, inst.profit j * inst.restrictGreedyX (exec.remClusters (s + 1))
                (exec.remItems (s + 1)) j k =
            ∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.profit j * x₂ j k := by
        simp only [x₂, C₂, hS₂_eq]
      rw [hrew₂]
      change (∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.profit j * x₁ j k) +
          (∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.profit j * x₁ j k) -
          (∑ l ∈ F_rem, ∑ k ∈ inst.knapsacksInCluster l, ∑ j, inst.profit j * x₂ j k) = _
      rw [hbi₁, hbi₂]; ring
    have hterm1 :
        ∑ k ∈ inst.knapsacksInCluster ι, ∑ j, inst.profit j * x₁ j k ≤
          2 * ∑ j ∈ S_step, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * x₁ j k := by
      have h5 : (1 / 2 : ℝ) * (∑ j, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * x₁ j k) ≤
          ∑ j ∈ S_step, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * x₁ j k :=
        exec.step_half_eq5 ⟨s, hsn⟩
      rw [sum_comm]
      linarith
    have hterm2 :
        (∑ k ∈ K_sub, ∑ j, inst.profit j * x₁ j k) -
          (∑ k ∈ K_sub, ∑ j, inst.profit j * x₂ j k) ≤
          ∑ j ∈ S_step, inst.profit j * ∑ k ∈ R, x₁ j k :=
      inst.sum_knapsack_profit_sub_le_restrict heff_ord C₁ hC_sub S₁ S_step hK_sub_R
    have hR_nonneg : 0 ≤ ∑ j ∈ S_step, inst.profit j * ∑ k ∈ R, x₁ j k :=
      sum_nonneg (fun j _ ↦ mul_nonneg (inst.profit_nonneg j)
        (sum_nonneg (fun k _ ↦ inst.restrictGreedyX_nonneg _ _ j k)))
    have hdisj_ιR : Disjoint (inst.knapsacksInCluster ι) R := by
      rw [disjoint_left]; intro k hkι hkR
      have hcl : inst.clusterOf k = ι := inst.mem_knapsacksInCluster.mp hkι
      have hmemC₂ : ι ∈ C₂ := hcl ▸ (mem_filter.mp hkR).2
      rw [hC₂_eq] at hmemC₂
      exact (mem_erase.mp hmemC₂).1 rfl
    have hcombine :
        (∑ j ∈ S_step, ∑ k ∈ inst.knapsacksInCluster ι, inst.profit j * x₁ j k) +
          (∑ j ∈ S_step, inst.profit j * ∑ k ∈ R, x₁ j k) ≤
          ∑ j ∈ S_step, inst.profit j := by
      rw [← sum_add_distrib]
      refine sum_le_sum (fun j _ ↦ ?_)
      rw [← mul_sum, ← mul_add, ← sum_union hdisj_ιR]
      have hsum_le : ∑ k ∈ inst.knapsacksInCluster ι ∪ R, x₁ j k ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun k _ _ ↦ inst.restrictGreedyX_nonneg _ _ j k)).trans
          (inst.sum_restrictGreedyX_le_one C₁ S₁ j)
      simpa using mul_le_mul_of_nonneg_left hsum_le (inst.profit_nonneg j)
    linarith
  have htelesc : ∀ t : ℕ, t ≤ i →
      W 0 - W t ≤ 2 * ∑ j ∈ exec.fixedItems t, inst.profit j := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [sub_self, exec.fixedItems_zero, sum_empty, mul_zero]
    | succ t ih =>
      intro ht
      have hlt : t < i := Nat.lt_of_succ_le ht
      have htn : t < n := lt_of_lt_of_le hlt hi
      have hih := ih (Nat.le_of_succ_le ht)
      have hst := hstep t hlt
      have hdisj_items :
          Disjoint (exec.fixedItems t) (assignedSubsets (exec.stepAssign ⟨t, htn⟩)) := by
        rw [disjoint_left]; intro j hj₁ hj₂
        rcases Option.isSome_iff_exists.mp (mem_assignedSubsets.mp hj₂) with ⟨k, hk⟩
        have hrem := (exec.step_support ⟨t, htn⟩ j k hk).1
        rw [mem_remItemsOf] at hrem
        exact hrem hj₁
      rw [exec.fixedItems_succ htn, sum_union hdisj_items]
      linarith
  have hW_end : W i = 0 := by
    dsimp [W]; rw [sdiff_self, bot_eq_empty, sum_empty]
  have hW_zero :
      W 0 = ∑ l ∈ exec.fixedClusters i, ∑ k ∈ inst.knapsacksInCluster l,
        ∑ j, inst.profit j * inst.greedyX j k := by
    dsimp [W]
    rw [exec.fixedClusters_zero, sdiff_empty]
    have hremC0 : exec.remClusters 0 = univ := by
      rw [remClusters_def, remClustersOf_def, ← fixedClusters_def, exec.fixedClusters_zero,
          sdiff_empty]
    have hremS0 : exec.remItems 0 = univ := by
      rw [remItems_def, remItemsOf_def, ← fixedItems_def, exec.fixedItems_zero, sdiff_empty]
    rw [hremC0, hremS0]
    refine sum_congr rfl (fun l _ ↦ sum_congr rfl (fun k _ ↦ sum_congr rfl (fun j _ ↦ ?_)))
    rw [inst.restrictGreedyX_univ_univ j k]
  have hmain := htelesc i le_rfl
  rw [hW_zero, hW_end, sub_zero, ← exec.assignedSubsets_combinedAssign i] at hmain
  linarith

/-- Half-approximation guarantee of a complete iterative rounding execution covering all
`Fintype.card C` clusters. -/
theorem half_approx_optMCPC (hk_ord : inst.IsKnapsackOrdered)
    (heff_ord : inst.IsEfficiencyOrdered)
    (exec : inst.Alg3Execution (Fintype.card C)) :
    (1 / 2 : ℝ) * inst.toMCPCInstance.optMCPC ≤ (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ∧
      (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ≤
        inst.toMCPCInstance.assignmentProfit (exec.combinedAssign (Fintype.card C)) := by
  constructor
  · linarith [inst.optMCPC_le_mkpcLPObj_greedyX hk_ord heff_ord]
  · have hfull : exec.fixedClusters (Fintype.card C) = univ := by
      have hcard : (exec.fixedClusters (Fintype.card C)).card = Fintype.card C := by
        rw [fixedClusters_def, fixedClustersOf_def,
          card_image_of_injective _ exec.cluster_injective]
        have hfilt : univ.filter (fun s : Fin (Fintype.card C) ↦ s.val < Fintype.card C) = univ :=
          filter_true_of_mem (fun s _ ↦ s.isLt)
        rw [hfilt, card_univ, Fintype.card_fin]
      exact eq_univ_of_card _ hcard
    have hobj :
        ∑ l ∈ exec.fixedClusters (Fintype.card C), ∑ k ∈ inst.knapsacksInCluster l,
            ∑ j, inst.profit j * inst.greedyX j k =
          inst.mkpcLPObj inst.greedyX := by
      have hdisj : ∀ l₁ ∈ (univ : Finset C), ∀ l₂ ∈ (univ : Finset C), l₁ ≠ l₂ →
          Disjoint (inst.knapsacksInCluster l₁) (inst.knapsacksInCluster l₂) :=
        fun _ _ _ _ hne ↦ inst.toMCPCInstance.disjoint_knapsacksInCluster hne
      have hbi : (univ : Finset C).biUnion inst.knapsacksInCluster = univ :=
        inst.toMCPCInstance.biUnion_knapsacksInCluster
      rw [hfull, ← sum_biUnion hdisj, hbi, sum_comm]
      rfl
    rw [inst.assignmentProfit_toMCPCInstance_eq, ← hobj]
    exact exec.half_recovery heff_ord le_rfl

end Alg3Execution

/-! ### Part 4b: Unconditional Existence of Complete Executions and Half-Approximation -/

section Existence

variable {S K C : Type*} [Fintype S] [LinearOrder S] [Fintype K] [LinearOrder K] [DecidableEq C]
  (inst : MKPCInstance S K C)

private def liftRestrictAssign (C' : Finset C) (S' : Finset S)
    (σ' : {j : S // j ∈ S'} → Option {k : K // inst.clusterOf k ∈ C'}) (j : S) : Option K :=
  if hj : j ∈ S' then (σ' ⟨j, hj⟩).map Subtype.val else none

omit [Fintype S] [LinearOrder K] in
private lemma liftRestrictAssign_eq_some_iff (C' : Finset C) (S' : Finset S)
    (σ' : {j : S // j ∈ S'} → Option {k : K // inst.clusterOf k ∈ C'}) (j : S) (k : K) :
    inst.liftRestrictAssign C' S' σ' j = some k ↔
      ∃ (hj : j ∈ S') (hk : inst.clusterOf k ∈ C'), σ' ⟨j, hj⟩ = some ⟨k, hk⟩ := by
  unfold liftRestrictAssign
  constructor
  · intro h
    split_ifs at h with hj
    rcases Option.map_eq_some_iff.mp h with ⟨⟨k', hk'⟩, hσ', rfl⟩
    exact ⟨hj, hk', hσ'⟩
  · rintro ⟨hj, hk, hσ'⟩
    simp [hj, hσ']

omit [Fintype S] in
private lemma isIsolatedCluster_restrict_cast {C₁ C₂ : Finset C} {S₁ S₂ : Finset S}
    {c₁ c₂ : C} (hC : C₁ = C₂) (hS : S₁ = S₂) (hc : c₁ = c₂)
    {hc₁ : c₁ ∈ C₁} {hc₂ : c₂ ∈ C₂}
    (h : (inst.restrict C₁ S₁).IsIsolatedCluster ⟨c₁, hc₁⟩) :
    (inst.restrict C₂ S₂).IsIsolatedCluster ⟨c₂, hc₂⟩ := by
  subst hC hS hc; exact h

private lemma isFeasibleMCPCAssignment_liftRestrictAssign {C' : Finset C} {S' : Finset S}
    {σ' : {j : S // j ∈ S'} → Option {k : K // inst.clusterOf k ∈ C'}}
    (hσ' : (inst.restrict C' S').toMCPCInstance.IsFeasibleMCPCAssignment σ') :
    inst.toMCPCInstance.IsFeasibleMCPCAssignment (inst.liftRestrictAssign C' S' σ') := by
  have hload_mem : ∀ (k : K) (hk : inst.clusterOf k ∈ C'),
      inst.toMCPCInstance.knapsackLoad (inst.liftRestrictAssign C' S' σ') k =
        (inst.restrict C' S').toMCPCInstance.knapsackLoad σ' ⟨k, hk⟩ := by
    intro k hk
    change ∑ j ∈ assignedTo (inst.liftRestrictAssign C' S' σ') k, inst.cost j =
      ∑ j ∈ assignedTo σ' ⟨k, hk⟩, inst.cost j.1
    symm
    refine sum_nbij Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [mem_assignedTo] at hj ⊢
      exact (inst.liftRestrictAssign_eq_some_iff C' S' σ' j.1 k).mpr ⟨j.2, hk, hj⟩
    · intro j hj
      rw [mem_coe, mem_assignedTo, inst.liftRestrictAssign_eq_some_iff] at hj
      rcases hj with ⟨hjS', hk', hσj⟩
      exact ⟨⟨j, hjS'⟩, mem_coe.mpr (mem_assignedTo.mpr hσj), rfl⟩
  have hload_notMem : ∀ k : K, inst.clusterOf k ∉ C' →
      inst.toMCPCInstance.knapsackLoad (inst.liftRestrictAssign C' S' σ') k = 0 := by
    intro k hk
    change ∑ j ∈ assignedTo (inst.liftRestrictAssign C' S' σ') k, inst.cost j = 0
    refine sum_eq_zero (fun j hj ↦ ?_)
    rw [mem_assignedTo, inst.liftRestrictAssign_eq_some_iff] at hj
    rcases hj with ⟨_, hk', _⟩
    exact False.elim (hk hk')
  refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
  · by_cases hk : inst.clusterOf k ∈ C'
    · rw [hload_mem k hk]; exact hσ'.1 ⟨k, hk⟩
    · rw [hload_notMem k hk]; exact inst.budget_nonneg k
  · by_cases hl : l ∈ C'
    · have hcl : inst.toMCPCInstance.clusterLoad (inst.liftRestrictAssign C' S' σ') l =
          (inst.restrict C' S').toMCPCInstance.clusterLoad σ' ⟨l, hl⟩ := by
        change ∑ k ∈ inst.knapsacksInCluster l,
            inst.toMCPCInstance.knapsackLoad (inst.liftRestrictAssign C' S' σ') k =
          ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ⟨l, hl⟩,
            (inst.restrict C' S').toMCPCInstance.knapsackLoad σ' k
        symm
        refine sum_nbij Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
        · intro k hk
          exact (inst.mem_knapsacksInCluster_restrict C' S' ⟨l, hl⟩ k).mp hk
        · intro k hk
          have hkC' : inst.clusterOf k ∈ C' := (inst.mem_knapsacksInCluster.mp hk) ▸ hl
          exact ⟨⟨k, hkC'⟩,
            (inst.mem_knapsacksInCluster_restrict C' S' ⟨l, hl⟩ ⟨k, hkC'⟩).mpr hk, rfl⟩
        · intro k _; exact (hload_mem k.1 k.2).symm
      rw [hcl]; exact hσ'.2 ⟨l, hl⟩
    · change ∑ k ∈ inst.toMCPCInstance.knapsacksInCluster l,
        inst.toMCPCInstance.knapsackLoad (inst.liftRestrictAssign C' S' σ') k ≤ inst.clusterCap l
      have h0 : ∑ k ∈ inst.toMCPCInstance.knapsacksInCluster l,
          inst.toMCPCInstance.knapsackLoad (inst.liftRestrictAssign C' S' σ') k = 0 :=
        sum_eq_zero (fun k hk ↦ hload_notMem k ((inst.mem_knapsacksInCluster.mp hk) ▸ hl))
      rw [h0]
      exact inst.clusterCap_nonneg l

/-- General existence of a complete iterative rounding execution whenever every non-empty cluster
and item restriction admits an isolated cluster and a feasible single-cluster assignment recovering
at least half of its residual LP profit. -/
theorem exists_alg3Execution_of_hereditary_eq5 [Fintype C]
    (hstep : ∀ (C' : Finset C) (S' : Finset S), C'.Nonempty →
      ∃ (ι : {l : C // l ∈ C'})
        (σ' : {j : S // j ∈ S'} → Option {k : K // inst.clusterOf k ∈ C'}),
        (inst.restrict C' S').IsIsolatedCluster ι ∧
        (inst.restrict C' S').toMCPCInstance.IsFeasibleMCPCAssignment σ' ∧
        (∀ j k, σ' j = some k → k ∈ (inst.restrict C' S').knapsacksInCluster ι) ∧
        (1 / 2 : ℝ) *
            (∑ j, ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
              (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k) ≤
          ∑ j ∈ assignedSubsets σ', ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
            (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k) :
    Nonempty (inst.Alg3Execution (Fintype.card C)) := by
  suffices h : ∀ m : ℕ, m ≤ Fintype.card C → Nonempty (inst.Alg3Execution m) from
    h (Fintype.card C) le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨{
      cluster := Fin.elim0
      cluster_injective := fun s ↦ Fin.elim0 s
      stepAssign := Fin.elim0
      isolated := fun t ↦ Fin.elim0 t
      step_feasible := fun t ↦ Fin.elim0 t
      step_support := fun t ↦ Fin.elim0 t
      step_half_eq5 := fun t ↦ Fin.elim0 t
    }⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨exec⟩
    let C' := exec.remClusters m
    let S' := exec.remItems m
    have hC'_ne : C'.Nonempty := by
      have hcard_fixed : (exec.fixedClusters m).card = m := by
        rw [Alg3Execution.fixedClusters_def, fixedClustersOf_def,
            card_image_of_injective _ exec.cluster_injective]
        have hfilt : univ.filter (fun s : Fin m ↦ s.val < m) = univ :=
          filter_true_of_mem (fun s _ ↦ s.isLt)
        rw [hfilt, card_univ, Fintype.card_fin]
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have huniv : exec.fixedClusters m = univ := by
        ext l; simp only [mem_univ, iff_true]
        by_contra hl
        have hmem : l ∈ C' := exec.mem_remClusters.mpr hl
        rw [hempty] at hmem; exact notMem_empty l hmem
      have hcard_eq : m = Fintype.card C := by
        rw [← hcard_fixed, huniv, card_univ]
      omega
    rcases hstep C' S' hC'_ne with ⟨ι, σ', hiso, hfeas', hsupp', hhalf'⟩
    let σ_new : S → Option K := inst.liftRestrictAssign C' S' σ'
    let cluster' : Fin (m + 1) → C := fun s ↦
      if h : s.val < m then exec.cluster ⟨s.val, h⟩ else ι.1
    let stepAssign' : Fin (m + 1) → S → Option K := fun s ↦
      if h : s.val < m then exec.stepAssign ⟨s.val, h⟩ else σ_new
    have hι_not_fixed : ι.1 ∉ exec.fixedClusters m := exec.mem_remClusters.mp ι.2
    have hcluster'_inj : Function.Injective cluster' := by
      intro s₁ s₂ heq
      dsimp [cluster'] at heq
      by_cases h₁ : s₁.val < m <;> by_cases h₂ : s₂.val < m <;>
        simp only [h₁, h₂, ↓reduceDIte] at heq
      · have hv : (⟨s₁.val, h₁⟩ : Fin m) = ⟨s₂.val, h₂⟩ := exec.cluster_injective heq
        exact Fin.ext (Fin.mk.inj hv)
      · exact False.elim (hι_not_fixed (exec.mem_fixedClusters.mpr ⟨⟨s₁.val, h₁⟩, h₁, heq⟩))
      · exact False.elim (hι_not_fixed (exec.mem_fixedClusters.mpr ⟨⟨s₂.val, h₂⟩, h₂, heq.symm⟩))
      · exact Fin.ext (by omega)
    have hfixedC_eq : ∀ t ≤ m, fixedClustersOf cluster' t = exec.fixedClusters t := by
      intro t ht
      ext l; simp only [mem_fixedClustersOf, Alg3Execution.mem_fixedClusters]
      constructor
      · rintro ⟨s, hst, rfl⟩
        have hsm : s.val < m := lt_of_lt_of_le hst ht
        refine ⟨⟨s.val, hsm⟩, hst, ?_⟩
        simp [cluster', hsm]
      · rintro ⟨s, hst, rfl⟩
        refine ⟨⟨s.val, Nat.lt_succ_of_lt s.isLt⟩, hst, ?_⟩
        simp [cluster', s.isLt]
    have hremC_eq : ∀ t ≤ m, remClustersOf cluster' t = exec.remClusters t := by
      intro t ht
      rw [remClustersOf_def, Alg3Execution.remClusters_def, remClustersOf_def, hfixedC_eq t ht]; rfl
    have hfixedI_eq : ∀ t ≤ m, fixedItemsOf stepAssign' t = exec.fixedItems t := by
      intro t ht
      ext j; simp only [mem_fixedItemsOf, Alg3Execution.mem_fixedItems]
      constructor
      · rintro ⟨s, hst, hsome⟩
        have hsm : s.val < m := lt_of_lt_of_le hst ht
        refine ⟨⟨s.val, hsm⟩, hst, ?_⟩
        simpa [stepAssign', hsm] using hsome
      · rintro ⟨s, hst, hsome⟩
        refine ⟨⟨s.val, Nat.lt_succ_of_lt s.isLt⟩, hst, ?_⟩
        simpa [stepAssign', s.isLt] using hsome
    have hremI_eq : ∀ t ≤ m, remItemsOf stepAssign' t = exec.remItems t := by
      intro t ht
      rw [remItemsOf_def, Alg3Execution.remItems_def, remItemsOf_def, hfixedI_eq t ht]; rfl
    have hLHS_eq :
        ∑ j, ∑ k ∈ inst.knapsacksInCluster ι.1, inst.profit j * inst.restrictGreedyX C' S' j k =
          ∑ j, ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
            (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k := by
      have hsub_j :
          ∑ j, ∑ k ∈ inst.knapsacksInCluster ι.1, inst.profit j * inst.restrictGreedyX C' S' j k =
            ∑ j ∈ S', ∑ k ∈ inst.knapsacksInCluster ι.1,
              inst.profit j * inst.restrictGreedyX C' S' j k := by
        symm
        refine sum_subset (subset_univ S') (fun j _ hj ↦ sum_eq_zero (fun k _ ↦ ?_))
        rw [inst.restrictGreedyX_eq_zero_of_notMem_items hj k, mul_zero]
      rw [hsub_j]
      symm
      refine sum_nbij Subtype.val (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, hj⟩, mem_univ _, rfl⟩) (fun j _ ↦ ?_)
      refine sum_nbij Subtype.val
        (fun k hk ↦ (inst.mem_knapsacksInCluster_restrict C' S' ι k).mp hk)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (inst.mem_knapsacksInCluster.mp hk) ▸ ι.2⟩,
          (inst.mem_knapsacksInCluster_restrict C' S' ι _).mpr hk, rfl⟩)
        (fun k _ ↦ by simp [inst.restrictGreedyX_apply_of_mem j.2 k.2])
    have hRHS_eq :
        ∑ j ∈ assignedSubsets σ_new, ∑ k ∈ inst.knapsacksInCluster ι.1,
            inst.profit j * inst.restrictGreedyX C' S' j k =
          ∑ j ∈ assignedSubsets σ', ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
            (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k := by
      symm
      refine sum_nbij Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun j _ ↦ ?_)
      · intro j hj
        rw [mem_assignedSubsets, Option.isSome_iff_exists] at hj ⊢
        rcases hj with ⟨k, hk⟩
        exact ⟨k.1, (inst.liftRestrictAssign_eq_some_iff C' S' σ' j.1 k.1).mpr ⟨j.2, k.2, hk⟩⟩
      · intro j hj
        rw [mem_coe, mem_assignedSubsets, Option.isSome_iff_exists] at hj
        rcases hj with ⟨k, hk⟩
        rcases (inst.liftRestrictAssign_eq_some_iff C' S' σ' j k).mp hk with ⟨hjS', hkC', hσj⟩
        exact ⟨⟨j, hjS'⟩, mem_coe.mpr (mem_assignedSubsets.mpr (by simp [hσj])), rfl⟩
      · refine sum_nbij Subtype.val
          (fun k hk ↦ (inst.mem_knapsacksInCluster_restrict C' S' ι k).mp hk)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (inst.mem_knapsacksInCluster.mp hk) ▸ ι.2⟩,
            (inst.mem_knapsacksInCluster_restrict C' S' ι _).mpr hk, rfl⟩)
          (fun k _ ↦ by simp [inst.restrictGreedyX_apply_of_mem j.2 k.2])
    refine ⟨{
      cluster := cluster'
      cluster_injective := hcluster'_inj
      stepAssign := stepAssign'
      isolated := fun t ↦ by
        by_cases htm : t.val < m
        · exact inst.isIsolatedCluster_restrict_cast (hremC_eq t.val htm.le).symm
            (hremI_eq t.val htm.le).symm (by simp [cluster', htm]) (exec.isolated ⟨t.val, htm⟩)
        · have hteq : t.val = m := by omega
          exact inst.isIsolatedCluster_restrict_cast
            (by rw [hteq]; exact (hremC_eq m le_rfl).symm)
            (by rw [hteq]; exact (hremI_eq m le_rfl).symm)
            (by simp [cluster', htm]) hiso
      step_feasible := fun t ↦ by
        dsimp [stepAssign']
        split_ifs with htm
        · exact exec.step_feasible ⟨t.val, htm⟩
        · exact inst.isFeasibleMCPCAssignment_liftRestrictAssign hfeas'
      step_support := fun t j k hjk ↦ by
        by_cases htm : t.val < m
        · simp only [stepAssign', cluster', htm, ↓reduceDIte] at hjk ⊢
          rw [hremI_eq t.val htm.le]
          exact exec.step_support ⟨t.val, htm⟩ j k hjk
        · have hteq : t.val = m := by omega
          simp only [stepAssign', cluster', htm, ↓reduceDIte] at hjk ⊢
          rw [hteq, hremI_eq m le_rfl]
          rcases (inst.liftRestrictAssign_eq_some_iff C' S' σ' j k).mp hjk with ⟨hjS', hkC', hσj⟩
          have hkι := hsupp' ⟨j, hjS'⟩ ⟨k, hkC'⟩ hσj
          exact ⟨hjS', inst.mem_knapsacksInCluster.mp
            ((inst.mem_knapsacksInCluster_restrict C' S' ι ⟨k, hkC'⟩).mp hkι)⟩
      step_half_eq5 := fun t ↦ by
        by_cases htm : t.val < m
        · simp only [stepAssign', cluster', htm, ↓reduceDIte]
          rw [hremC_eq t.val htm.le, hremI_eq t.val htm.le]
          exact exec.step_half_eq5 ⟨t.val, htm⟩
        · have hteq : t.val = m := by omega
          simp only [stepAssign', cluster', htm, ↓reduceDIte]
          rw [hteq, hremC_eq m le_rfl, hremI_eq m le_rfl, hLHS_eq, hRHS_eq]
          exact hhalf'
    }⟩

/-- General $\frac{1}{2}$-approximation guarantee under the hereditary single-cluster rounding
condition. -/
theorem exists_half_approx_mkpc_of_hereditary_eq5 [Finite C]
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hstep : ∀ (C' : Finset C) (S' : Finset S), C'.Nonempty →
      ∃ (ι : {l : C // l ∈ C'})
        (σ' : {j : S // j ∈ S'} → Option {k : K // inst.clusterOf k ∈ C'}),
        (inst.restrict C' S').IsIsolatedCluster ι ∧
        (inst.restrict C' S').toMCPCInstance.IsFeasibleMCPCAssignment σ' ∧
        (∀ j k, σ' j = some k → k ∈ (inst.restrict C' S').knapsacksInCluster ι) ∧
        (1 / 2 : ℝ) *
            (∑ j, ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
              (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k) ≤
          ∑ j ∈ assignedSubsets σ', ∑ k ∈ (inst.restrict C' S').knapsacksInCluster ι,
            (inst.restrict C' S').profit j * (inst.restrict C' S').greedyX j k) :
    ∃ σ : S → Option K,
      inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * inst.toMCPCInstance.optMCPC ≤ (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ∧
      (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ≤ inst.toMCPCInstance.assignmentProfit σ := by
  have : Fintype C := Fintype.ofFinite C
  rcases inst.exists_alg3Execution_of_hereditary_eq5 hstep with ⟨exec⟩
  exact ⟨exec.combinedAssign (Fintype.card C),
    exec.isFeasibleMCPCAssignment_combinedAssign (Fintype.card C),
    exec.half_approx_optMCPC hk_ord heff_ord⟩

/-- Every disentangled MKPC instance (ordered by non-increasing capacities and efficiency ratios)
admits a complete iterative rounding execution over all clusters. -/
theorem exists_alg3Execution_of_isDisentangled [Fintype C]
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hdis : inst.IsDisentangled) :
    Nonempty (inst.Alg3Execution (Fintype.card C)) := by
  refine inst.exists_alg3Execution_of_hereditary_eq5 (fun C' S' hne ↦ ?_)
  have : Nonempty {l : C // l ∈ C'} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hdis' := inst.isDisentangled_restrict hdis C' S'
  rcases (inst.restrict C' S').exists_isolatedCluster_of_isDisentangled hdis' with ⟨ι, hiso⟩
  rcases (inst.restrict C' S').roundingLemma_full_chain_of_isDisentangled
      (inst.isKnapsackOrdered_restrict hk_ord C' S')
      (inst.isEfficiencyOrdered_restrict heff_ord C' S') hdis' hiso with
    ⟨σ', hfeas', hsupp', hhalf', _⟩
  refine ⟨ι, σ', hiso, ?_, fun j k hjk ↦ (hsupp' j k hjk).2, hhalf'⟩
  convert hfeas'

/-- Every disentangled MKPC instance (ordered by non-increasing capacities and efficiency ratios)
admits a feasible integral assignment achieving at least half of the $\textsc{greedy}$ LP optimum
and hence at least half of the integral optimum. -/
theorem exists_half_approx_mkpc_of_isDisentangled [Finite C]
    (hk_ord : inst.IsKnapsackOrdered) (heff_ord : inst.IsEfficiencyOrdered)
    (hdis : inst.IsDisentangled) :
    ∃ σ : S → Option K,
      inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * inst.toMCPCInstance.optMCPC ≤ (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ∧
      (1 / 2 : ℝ) * inst.mkpcLPObj inst.greedyX ≤ inst.toMCPCInstance.assignmentProfit σ := by
  have : Fintype C := Fintype.ofFinite C
  rcases inst.exists_alg3Execution_of_isDisentangled hk_ord heff_ord hdis with ⟨exec⟩
  exact ⟨exec.combinedAssign (Fintype.card C),
    exec.isFeasibleMCPCAssignment_combinedAssign (Fintype.card C),
    exec.half_approx_optMCPC hk_ord heff_ord⟩

end Existence

/-! ### Part 5: Cluster-Order Disentanglement and Standardized-Container Corollary -/

section ClusterOrderDisentanglement

variable {S K C : Type*} [Fintype K] [DecidableEq C] (inst : MKPCInstance S K C)

/-- An MKPC instance admits a *disentangled cluster order* if the clusters can be linearly
ordered so that for any two clusters $l < l'$, every knapsack in $\mathcal{K}(l)$ has capacity
at least every knapsack in $\mathcal{K}(l')$. -/
def HasDisentangledClusterOrder : Prop :=
  ∃ ordC : LinearOrder C,
    ∀ ⦃l l' : C⦄, ordC.lt l l' →
      ∀ k ∈ inst.knapsacksInCluster l, ∀ k' ∈ inst.knapsacksInCluster l',
        inst.budget k' ≤ inst.budget k

lemma hasDisentangledClusterOrder_def :
    inst.HasDisentangledClusterOrder ↔
      ∃ ordC : LinearOrder C,
        ∀ ⦃l l' : C⦄, ordC.lt l l' →
          ∀ k ∈ inst.knapsacksInCluster l, ∀ k' ∈ inst.knapsacksInCluster l',
            inst.budget k' ≤ inst.budget k :=
  Iff.rfl

/-- The finite set $\{B_k \mid k \in \mathcal{K}(l)\}$ of knapsack capacities in cluster $l$. -/
noncomputable def clusterBudgets (l : C) : Finset ℝ := by
  classical
  exact (inst.knapsacksInCluster l).image inst.budget

@[simp]
lemma mem_clusterBudgets {l : C} {b : ℝ} :
    b ∈ inst.clusterBudgets l ↔ ∃ k ∈ inst.knapsacksInCluster l, inst.budget k = b := by
  classical
  simp [clusterBudgets]

lemma clusterBudgets_nonempty (l : C) : (inst.clusterBudgets l).Nonempty := by
  classical
  exact (inst.knapsacksInCluster_nonempty l).image inst.budget

/-- Cluster-order disentanglement is equivalent to the existence of a linear order on clusters
such that $\min_{k \in \mathcal{K}(l)} B_k \ge \max_{k \in \mathcal{K}(l')} B_k$ whenever
$l < l'$. -/
theorem hasDisentangledClusterOrder_iff_min_ge_max :
    inst.HasDisentangledClusterOrder ↔
      ∃ ordC : LinearOrder C,
        ∀ ⦃l l' : C⦄, ordC.lt l l' →
          (inst.clusterBudgets l').max' (inst.clusterBudgets_nonempty l') ≤
            (inst.clusterBudgets l).min' (inst.clusterBudgets_nonempty l) := by
  constructor
  · rintro ⟨ordC, hordC⟩
    refine ⟨ordC, fun l l' hlt ↦ ?_⟩
    rw [max'_le_iff]
    intro b' hb'
    rw [le_min'_iff]
    intro b hb
    rcases inst.mem_clusterBudgets.mp hb' with ⟨k', hk', rfl⟩
    rcases inst.mem_clusterBudgets.mp hb with ⟨k, hk, rfl⟩
    exact hordC hlt k hk k' hk'
  · rintro ⟨ordC, hordC⟩
    refine ⟨ordC, fun l l' hlt k hk k' hk' ↦ ?_⟩
    have hle := hordC hlt
    have hk'_le : inst.budget k' ≤
        (inst.clusterBudgets l').max' (inst.clusterBudgets_nonempty l') :=
      le_max' _ _ (inst.mem_clusterBudgets.mpr ⟨k', hk', rfl⟩)
    have hmin_le :
        (inst.clusterBudgets l).min' (inst.clusterBudgets_nonempty l) ≤ inst.budget k :=
      min'_le _ _ (inst.mem_clusterBudgets.mpr ⟨k, hk, rfl⟩)
    exact (hk'_le.trans hle).trans hmin_le

/-- Every capacity-ordered disentangled MKPC instance admits a disentangled cluster order
(obtained by ordering clusters by their minimum-index knapsack). -/
theorem hasDisentangledClusterOrder_of_isDisentangled [LinearOrder K]
    (hk_ord : inst.IsKnapsackOrdered) (hdis : inst.IsDisentangled) :
    inst.HasDisentangledClusterOrder := by
  let f : C → K := fun l ↦
    (inst.knapsacksInCluster l).min' (inst.knapsacksInCluster_nonempty l)
  have hf_mem : ∀ l : C, f l ∈ inst.knapsacksInCluster l :=
    fun l ↦ min'_mem _ (inst.knapsacksInCluster_nonempty l)
  have hf_inj : Function.Injective f := by
    intro l₁ l₂ heq
    have h₁ := inst.mem_knapsacksInCluster.mp (hf_mem l₁)
    have h₂ := inst.mem_knapsacksInCluster.mp (hf_mem l₂)
    rw [← h₁, heq, h₂]
  refine ⟨LinearOrder.lift' f hf_inj, fun l l' hlt k hk k' hk' ↦ ?_⟩
  have hfl_lt : f l < f l' := hlt
  have hkk' : k ≤ k' := by
    by_contra hgt
    push Not at hgt
    have hle₁ : f l ≤ k' := le_trans hfl_lt.le (min'_le _ k' hk')
    have hk'_in_l : k' ∈ inst.knapsacksInCluster l := hdis (hf_mem l) hk hle₁ hgt.le
    have hll' : l = l' :=
      (inst.mem_knapsacksInCluster.mp hk'_in_l).symm.trans (inst.mem_knapsacksInCluster.mp hk')
    exact hfl_lt.ne (congrArg f hll')
  exact hk_ord hkk'

/-- If the clusters admit a linear order with strictly separated knapsack capacities
($B_{k'} < B_k$ for $l < l'$, $k \in \mathcal{K}(l)$, $k' \in \mathcal{K}(l')$), then every
non-increasing capacity ordering of the knapsacks is disentangled. -/
theorem isDisentangled_of_strict_clusterOrder [LinearOrder K]
    (hk_ord : inst.IsKnapsackOrdered)
    (hstrict : ∃ ordC : LinearOrder C,
      ∀ ⦃l l' : C⦄, ordC.lt l l' →
        ∀ k ∈ inst.knapsacksInCluster l, ∀ k' ∈ inst.knapsacksInCluster l',
          inst.budget k' < inst.budget k) :
    inst.IsDisentangled := by
  rcases hstrict with ⟨ordC, hordC⟩
  let _ : LinearOrder C := ordC
  intro l k₁ k₂ k' hk₁ hk₂ h₁ h₂
  rw [inst.mem_knapsacksInCluster]
  let l' := inst.clusterOf k'
  have hk' : k' ∈ inst.knapsacksInCluster l' := inst.mem_knapsacksInCluster.mpr rfl
  rcases lt_trichotomy l' l with hlt | heq | hgt
  · exfalso
    have hB_lt : inst.budget k₁ < inst.budget k' := hordC hlt k' hk' k₁ hk₁
    have hB_le : inst.budget k' ≤ inst.budget k₁ := hk_ord h₁
    linarith
  · exact heq
  · exfalso
    have hB_lt : inst.budget k' < inst.budget k₂ := hordC hgt k₂ hk₂ k' hk'
    have hB_le : inst.budget k₂ ≤ inst.budget k' := hk_ord h₂
    linarith

/-- Every MKPC instance admitting a disentangled cluster order can be equipped with a linear
order on knapsacks that is simultaneously non-increasing in capacity and disentangled. -/
theorem exists_linearOrder_isDisentangled_of_hasDisentangledClusterOrder
    (hdisC : inst.HasDisentangledClusterOrder) :
    ∃ ordK : LinearOrder K,
      let _ : LinearOrder K := ordK
      inst.IsKnapsackOrdered ∧ inst.IsDisentangled := by
  rcases hdisC with ⟨ordC, hordC⟩
  let _ : LinearOrder C := ordC
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let keyK : K → Lex (C × Lex (ℝᵒᵈ × Fin (Fintype.card K))) := fun k ↦
    toLex (inst.clusterOf k, toLex (OrderDual.toDual (inst.budget k), eK k))
  have hkeyK_inj : Function.Injective keyK := by
    intro k₁ k₂ h
    have h1 : (inst.clusterOf k₁, toLex (OrderDual.toDual (inst.budget k₁), eK k₁)) =
        (inst.clusterOf k₂, toLex (OrderDual.toDual (inst.budget k₂), eK k₂)) :=
      toLex.injective h
    have h2 : (OrderDual.toDual (inst.budget k₁), eK k₁) =
        (OrderDual.toDual (inst.budget k₂), eK k₂) :=
      toLex.injective (Prod.mk.inj h1).2
    exact eK.injective (Prod.mk.inj h2).2
  let ordK : LinearOrder K := LinearOrder.lift' keyK hkeyK_inj
  refine ⟨ordK, ?_, ?_⟩
  · intro k₁ k₂ hle
    have hlex : keyK k₁ ≤ keyK k₂ := hle
    rw [Prod.Lex.toLex_le_toLex] at hlex
    rcases hlex with hcl_lt | ⟨_, hrest⟩
    · exact hordC hcl_lt k₁ (inst.mem_knapsacksInCluster.mpr rfl)
        k₂ (inst.mem_knapsacksInCluster.mpr rfl)
    · rw [Prod.Lex.toLex_le_toLex] at hrest
      rcases hrest with hB_lt | ⟨hB_eq, _⟩
      · exact (OrderDual.toDual_lt_toDual.mp hB_lt).le
      · exact (OrderDual.toDual.injective hB_eq).ge
  · intro l k₁ k₂ k' hk₁ hk₂ h₁ h₂
    have hle₁ : inst.clusterOf k₁ ≤ inst.clusterOf k' :=
      Prod.Lex.monotone_fst (keyK k₁) (keyK k') h₁
    have hle₂ : inst.clusterOf k' ≤ inst.clusterOf k₂ :=
      Prod.Lex.monotone_fst (keyK k') (keyK k₂) h₂
    rw [inst.mem_knapsacksInCluster.mp hk₁] at hle₁
    rw [inst.mem_knapsacksInCluster.mp hk₂] at hle₂
    exact inst.mem_knapsacksInCluster.mpr (le_antisymm hle₂ hle₁)

/-- Order-free $\frac{1}{2}$-approximation for cluster-disentangled MKPC instances: without
requiring any pre-existing order on items or knapsacks, every MKPC instance admitting a
disentangled cluster order has a feasible integral assignment achieving at least $\frac{1}{2}$
of the integral optimum. -/
theorem exists_half_approx_mkpc_of_disentangledClusterOrder
    [Fintype S] [DecidableEq S] [DecidableEq K] [Finite C]
    (hdisC : inst.HasDisentangledClusterOrder) :
    ∃ σ : S → Option K,
      inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * inst.toMCPCInstance.optMCPC ≤ inst.toMCPCInstance.assignmentProfit σ := by
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let keyS : S → Lex (ℝᵒᵈ × Fin (Fintype.card S)) := fun j ↦
    toLex (OrderDual.toDual (inst.efficiencyRatio j), eS j)
  have hkeyS_inj : Function.Injective keyS := by
    intro j₁ j₂ h
    exact eS.injective (Prod.mk.inj (toLex.injective h)).2
  let ordS : LinearOrder S := LinearOrder.lift' keyS hkeyS_inj
  have heff_ord : @IsEfficiencyOrdered S K C _ _ inst ordS.toPreorder := by
    intro j₁ j₂ hle
    exact OrderDual.toDual_le_toDual.mp (Prod.Lex.monotone_fst (keyS j₁) (keyS j₂) hle)
  rcases inst.exists_linearOrder_isDisentangled_of_hasDisentangledClusterOrder hdisC with
    ⟨ordK, hk_ord, hdis⟩
  rcases @exists_half_approx_mkpc_of_isDisentangled S K C _ ordS _ ordK _ inst _
      hk_ord heff_ord hdis with
    ⟨σ, hfeas, hopt_lp, hlp_prof⟩
  refine ⟨σ, ?_, ?_⟩
  · convert hfeas
  · have hhalf : (1 / 2 : ℝ) * @MCPCInstance.optMCPC S S K C _ _ inst.toMCPCInstance _
        ordS.toDecidableEq ordK.toDecidableEq ≤
        @MCPKInstance.assignmentProfit S S K inst.toMCPCInstance.toMCPKInstance _
          ordS.toDecidableEq σ :=
      hopt_lp.trans hlp_prof
    convert hhalf

/-- Standardized-container corollary: every MKPC instance in which all knapsacks have the same
capacity ($B_{k_1} = B_{k_2}$ for all $k_1, k_2 \in \mathcal{K}$) admits a feasible integral
assignment achieving at least $\frac{1}{2}$ of the integral optimum. -/
theorem exists_half_approx_mkpc_of_uniform_budget
    [Fintype S] [DecidableEq S] [DecidableEq K] [Finite C]
    (hunif : ∀ k₁ k₂ : K, inst.budget k₁ = inst.budget k₂) :
    ∃ σ : S → Option K,
      inst.toMCPCInstance.IsFeasibleMCPCAssignment σ ∧
      (1 / 2 : ℝ) * inst.toMCPCInstance.optMCPC ≤ inst.toMCPCInstance.assignmentProfit σ := by
  have : Fintype C := Fintype.ofFinite C
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  have hdisC : inst.HasDisentangledClusterOrder :=
    ⟨LinearOrder.lift' eC eC.injective, fun _ _ _ k _ k' _ ↦ (hunif k' k).le⟩
  exact inst.exists_half_approx_mkpc_of_disentangledClusterOrder hdisC

end ClusterOrderDisentanglement

end MKPCInstance

end Papers.arxiv_2012_04420
