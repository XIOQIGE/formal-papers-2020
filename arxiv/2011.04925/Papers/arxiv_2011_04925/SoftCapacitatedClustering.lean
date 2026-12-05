module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04925.SoftCapacitatedFiltering

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Greedy Facility Clustering and Supply Rounding

This module formalizes the greedy facility clustering and supply rounding procedure from Appendix B
of El Housni, Goyal, and Shmoys (`arXiv:2011.04925v1`): given a feasible static solution
`(\bar{x}, \bar{y})` and client radii `g_j` such that `d(i, j) \le g_j` whenever `\bar{y}_{ij} > 0`,
it partitions facilities with `0 < \bar{x}_i < 1/2` into clusters around minimum-cost centers,
rounds cluster supplies up to even integers `xInt : F → ℕ` at most
`4 * firstStageCost cost \bar{x}`,
and constructs a normalized static assignment `yNorm : F → C → ℝ` with unit client coverage,
scenario capacity bounds `\sum_{j ∈ S} yNorm_{ij} ≤ xInt_i` for `|S| ≤ k`, and client assignment
costs at most `3 * g_j`.

## Main declarations

- `exists_rounded_fractional_of_g_close`: constructs integral first-stage capacities `xInt` and
  normalized static assignments `yNorm` from any `g`-close static solution.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Appendix B (lines 1031–1050): greedy clustering of facilities with `\bar{x}_i < 1/2`, doubling
    and ceiling supply rounding, and client assignment normalization.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section GreedyClusteringAndSupplyRounding

private structure RoundCluster (F C : Type*) where
  rep : F
  cluster : Finset F
  center : C

private noncomputable def geFacs {F : Type*} [Fintype F] (xbar : F → ℝ) : Finset F := by
  classical exact Finset.univ.filter (fun i : F => (1 / 2 : ℝ) ≤ xbar i)

private noncomputable def ltFacs {F : Type*} [Fintype F] (xbar : F → ℝ) : Finset F := by
  classical exact Finset.univ.filter (fun i : F => 0 < xbar i ∧ xbar i < (1 / 2 : ℝ))

private lemma mem_geFacs_iff {F : Type*} [Fintype F] {xbar : F → ℝ} {i : F} :
    i ∈ geFacs xbar ↔ (1 / 2 : ℝ) ≤ xbar i := by
  classical unfold geFacs; simp

private lemma mem_ltFacs_iff {F : Type*} [Fintype F] {xbar : F → ℝ} {i : F} :
    i ∈ ltFacs xbar ↔ 0 < xbar i ∧ xbar i < (1 / 2 : ℝ) := by
  classical unfold ltFacs; simp

private def clusterAt {F C : Type*} (clusters : List (RoundCluster F C)) (t : ℕ) : Finset F :=
  if h : t < clusters.length then clusters[t].cluster else ∅

private noncomputable def repAt {F C : Type*} [Nonempty F] (clusters : List (RoundCluster F C))
    (t : ℕ) : F :=
  if h : t < clusters.length then clusters[t].rep else Classical.arbitrary F

private def clusterPrefix {F C : Type*} [DecidableEq F] (clusters : List (RoundCluster F C))
    (t : ℕ) : Finset F :=
  (Finset.range t).biUnion (clusterAt clusters)

private lemma clusterAt_append_left {F C : Type*} (l₁ l₂ : List (RoundCluster F C)) {t : ℕ}
    (ht : t < l₁.length) :
    clusterAt (l₁ ++ l₂) t = clusterAt l₁ t := by
  have ht' : t < (l₁ ++ l₂).length := by simp only [List.length_append]; omega
  simp only [clusterAt, ht, ht', ↓reduceDIte]
  rw [List.getElem_append_left ht]

private lemma clusterPrefix_append_left {F C : Type*} [DecidableEq F]
    (l₁ l₂ : List (RoundCluster F C)) {t : ℕ} (ht : t ≤ l₁.length) :
    clusterPrefix (l₁ ++ l₂) t = clusterPrefix l₁ t := by
  refine Finset.biUnion_congr rfl fun s hs => ?_
  exact clusterAt_append_left l₁ l₂ (lt_of_lt_of_le (Finset.mem_range.1 hs) ht)

private lemma clusterPrefix_succ {F C : Type*} [DecidableEq F]
    (clusters : List (RoundCluster F C)) (t : ℕ) :
    clusterPrefix clusters (t + 1) = clusterPrefix clusters t ∪ clusterAt clusters t := by
  rw [clusterPrefix, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  rfl

private def IsValidClusterTrace {F C X : Type*} [Fintype F] [DecidableEq F]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (xbar : F → ℝ)
    (ybar : F → C → ℝ) (g : C → ℝ) (clusters : List (RoundCluster F C)) : Prop :=
  (∀ cl ∈ clusters, cl.cluster ⊆ ltFacs xbar) ∧
  clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.cluster c₂.cluster) ∧
  (∀ cl ∈ clusters, cl.rep ∈ cl.cluster) ∧
  (∀ cl ∈ clusters, (1 / 2 : ℝ) ≤ ∑ i ∈ cl.cluster, xbar i) ∧
  (∀ cl ∈ clusters, ∀ i ∈ cl.cluster, cost cl.rep ≤ cost i) ∧
  (∀ cl ∈ clusters, ∀ i ∈ cl.cluster, distFC locF locC i cl.center ≤ g cl.center) ∧
  (∀ (t : ℕ) (ht : t < clusters.length) (j : C),
    (1 / 2 : ℝ) ≤ ∑ i ∈ ltFacs xbar \ clusterPrefix clusters t, ybar i j →
      g clusters[t].center ≤ g j) ∧
  (∀ j : C, ∑ i ∈ ltFacs xbar \ clusterPrefix clusters clusters.length, ybar i j < 1 / 2)

private def clusterLoopInv {F C X : Type*} [Fintype F] [DecidableEq F]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (xbar : F → ℝ)
    (ybar : F → C → ℝ) (g : C → ℝ) (clusters : List (RoundCluster F C))
    (F_rem : Finset F) : Prop :=
  F_rem ⊆ ltFacs xbar ∧
  (∀ cl ∈ clusters, cl.cluster ⊆ ltFacs xbar ∧ Disjoint cl.cluster F_rem) ∧
  clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.cluster c₂.cluster) ∧
  ltFacs xbar = F_rem ∪ clusterPrefix clusters clusters.length ∧
  (∀ cl ∈ clusters,
    cl.rep ∈ cl.cluster ∧
    (1 / 2 : ℝ) ≤ ∑ i ∈ cl.cluster, xbar i ∧
    (∀ i ∈ cl.cluster, cost cl.rep ≤ cost i) ∧
    (∀ i ∈ cl.cluster, distFC locF locC i cl.center ≤ g cl.center)) ∧
  (∀ (t : ℕ) (ht : t < clusters.length) (j : C),
    (1 / 2 : ℝ) ≤ ∑ i ∈ ltFacs xbar \ clusterPrefix clusters t, ybar i j →
      g clusters[t].center ≤ g j)

private lemma exists_validClusterTrace {F C X : Type*} [Fintype F] [DecidableEq F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) {k : ℕ} (hk : 1 ≤ k)
    {xbar : F → ℝ} {ybar : F → C → ℝ} (hfeas : IsStaticSCRFLFeasible k xbar ybar)
    {g : C → ℝ} (hg_close : ∀ i j, 0 < ybar i j → distFC locF locC i j ≤ g j) :
    ∃ clusters : List (RoundCluster F C),
      IsValidClusterTrace cost locF locC xbar ybar g clusters := by
  classical
  rw [isStaticSCRFLFeasible_iff] at hfeas
  obtain ⟨_, hcap, _, hy_nn⟩ := hfeas
  have hy_le_x : ∀ i j, ybar i j ≤ xbar i := fun i j => by
    have hsing : ({j} : Finset C).card ≤ k := by simpa using hk
    simpa using le_trans (le_worstCaseScenarioValue (fun S => ∑ j' ∈ S, ybar i j') hsing) (hcap i)
  suffices hloop : ∀ (n : ℕ) (clusters : List (RoundCluster F C)) (F_rem : Finset F),
      F_rem.card = n → clusterLoopInv cost locF locC xbar ybar g clusters F_rem →
      ∃ out, IsValidClusterTrace cost locF locC xbar ybar g out by
    refine hloop (ltFacs xbar).card [] (ltFacs xbar) rfl ?_
    refine ⟨Finset.Subset.refl _, fun _ h => by simp at h, List.Pairwise.nil, ?_,
      fun _ h => by simp at h, fun _ ht => by simp at ht⟩
    unfold clusterPrefix
    simp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro clusters F_rem hcard hinv
    obtain ⟨hrem_sub, hcl_lt_disj, hpw, hunion, hcl_prop, hmin⟩ := hinv
    have hF_diff : ltFacs xbar \ clusterPrefix clusters clusters.length = F_rem := by
      ext i
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hi_lt, hi_not⟩
        have hi_u : i ∈ F_rem ∪ clusterPrefix clusters clusters.length := hunion ▸ hi_lt
        exact (Finset.mem_union.1 hi_u).resolve_right hi_not
      · intro hi_rem
        refine ⟨hrem_sub hi_rem, fun hi_pref => ?_⟩
        rw [clusterPrefix] at hi_pref
        obtain ⟨s, hs, hi_cl⟩ := Finset.mem_biUnion.1 hi_pref
        have hs_lt : s < clusters.length := Finset.mem_range.1 hs
        have hcl_mem : clusters[s] ∈ clusters := List.getElem_mem hs_lt
        have hcl_at : clusterAt clusters s = clusters[s].cluster := by
          simp only [clusterAt, hs_lt, ↓reduceDIte]
        rw [hcl_at] at hi_cl
        exact Finset.disjoint_left.1 (hcl_lt_disj _ hcl_mem).2 hi_cl hi_rem
    let C_rem : Finset C :=
      Finset.univ.filter (fun j : C => (1 / 2 : ℝ) ≤ ∑ i ∈ F_rem, ybar i j)
    rcases C_rem.eq_empty_or_nonempty with hC_empty | hC_ne
    · refine ⟨clusters, fun cl hcl => (hcl_lt_disj cl hcl).1, hpw,
        fun cl hcl => (hcl_prop cl hcl).1,
        fun cl hcl => (hcl_prop cl hcl).2.1,
        fun cl hcl => (hcl_prop cl hcl).2.2.1,
        fun cl hcl => (hcl_prop cl hcl).2.2.2,
        hmin, fun j => ?_⟩
      rw [hF_diff]
      have hj_not : j ∉ C_rem := hC_empty ▸ Finset.notMem_empty j
      simp only [C_rem, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
      exact hj_not
    · obtain ⟨j_t, hj_t_mem, hj_t_min⟩ := Finset.exists_min_image C_rem g hC_ne
      let V_t : Finset F := F_rem.filter (fun i => 0 < ybar i j_t)
      have hVt_ne : V_t.Nonempty := by
        by_contra hVt_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hVt_empty
        have hzero : ∀ i ∈ F_rem, ybar i j_t = 0 := fun i hi => by
          have hi_not : i ∉ V_t := hVt_empty ▸ Finset.notMem_empty i
          simp only [V_t, Finset.mem_filter, not_and, not_lt] at hi_not
          exact le_antisymm (hi_not hi) (hy_nn i j_t)
        have hsum0 : ∑ i ∈ F_rem, ybar i j_t = 0 := Finset.sum_eq_zero hzero
        have hj_ge := (Finset.mem_filter.1 hj_t_mem).2
        linarith
      obtain ⟨fc_t, hfc_t_mem, hfc_t_min⟩ := Finset.exists_min_image V_t cost hVt_ne
      let newCl : RoundCluster F C := ⟨fc_t, V_t, j_t⟩
      have hVt_sub : V_t ⊆ F_rem := Finset.filter_subset _ _
      have hcard_lt : (F_rem \ V_t).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun hsub => (Finset.mem_sdiff.1 (hsub (hVt_sub hfc_t_mem))).2
            hfc_t_mem⟩
      refine ih (F_rem \ V_t).card hcard_lt (clusters ++ [newCl]) (F_rem \ V_t) rfl ?_
      refine ⟨Finset.Subset.trans Finset.sdiff_subset hrem_sub, ?_, ?_, ?_, ?_, ?_⟩
      · intro cl hcl
        rcases List.mem_append.1 hcl with hcl' | hcl'
        · refine ⟨(hcl_lt_disj cl hcl').1, (hcl_lt_disj cl hcl').2.mono_right Finset.sdiff_subset⟩
        · rw [List.mem_singleton.1 hcl']
          exact ⟨Finset.Subset.trans hVt_sub hrem_sub, disjoint_sdiff_self_right⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun cl hcl cl' hcl' => ?_⟩
        rw [List.mem_singleton.1 hcl']
        exact (hcl_lt_disj cl hcl).2.mono_right hVt_sub
      · simp only [List.length_append, List.length_singleton]
        rw [clusterPrefix_succ, clusterPrefix_append_left _ _ le_rfl]
        have hlast : clusterAt (clusters ++ [newCl]) clusters.length = V_t := by
          have hlt : clusters.length < (clusters ++ [newCl]).length := by simp
          simp only [clusterAt, hlt, ↓reduceDIte]
          rw [List.getElem_append_right le_rfl]
          simp [newCl]
        rw [hlast]
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hi_lt
          have hi_u : i ∈ F_rem ∪ clusterPrefix clusters clusters.length := hunion ▸ hi_lt
          rcases Finset.mem_union.1 hi_u with hi_rem | hi_pref
          · by_cases hi_v : i ∈ V_t
            · exact Or.inr (Or.inr hi_v)
            · exact Or.inl ⟨hi_rem, hi_v⟩
          · exact Or.inr (Or.inl hi_pref)
        · rintro (⟨hi_rem, _⟩ | hi_pref | hi_v)
          · exact hrem_sub hi_rem
          · exact hunion ▸ Finset.mem_union_right _ hi_pref
          · exact hrem_sub (hVt_sub hi_v)
      · intro cl hcl
        rcases List.mem_append.1 hcl with hcl' | hcl'
        · exact hcl_prop cl hcl'
        · rw [List.mem_singleton.1 hcl']
          refine ⟨hfc_t_mem, ?_, hfc_t_min, fun i hi => hg_close i j_t (Finset.mem_filter.1 hi).2⟩
          calc (1 / 2 : ℝ) ≤ ∑ i ∈ F_rem, ybar i j_t := (Finset.mem_filter.1 hj_t_mem).2
            _ = ∑ i ∈ V_t, ybar i j_t := by
                rw [← Finset.sum_subset hVt_sub]
                intro i hi_rem hi_not
                simp only [V_t, Finset.mem_filter, not_and, not_lt] at hi_not
                exact le_antisymm (hi_not hi_rem) (hy_nn i j_t)
            _ ≤ ∑ i ∈ V_t, xbar i := Finset.sum_le_sum fun i _ => hy_le_x i j_t
      · intro t ht j hj_sum
        simp only [List.length_append, List.length_singleton] at ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht_lt | rfl
        · rw [List.getElem_append_left ht_lt]
          rw [clusterPrefix_append_left _ _ (le_of_lt ht_lt)] at hj_sum
          exact hmin t ht_lt j hj_sum
        · rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero, newCl]
          rw [clusterPrefix_append_left _ _ le_rfl, hF_diff] at hj_sum
          exact hj_t_min j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_sum⟩)

private lemma nat_ceil_le_two_mul {z : ℝ} (hz : (1 / 2 : ℝ) ≤ z) :
    (Nat.ceil z : ℝ) ≤ 2 * z := by
  rcases le_or_gt z 1 with hz1 | h1z
  · have hceil : Nat.ceil z ≤ 1 := Nat.ceil_le.2 (by simpa using hz1)
    have hceil' : (Nat.ceil z : ℝ) ≤ 1 := by exact_mod_cast hceil
    linarith
  · have hceil : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith

private lemma pairwise_clusterAt_disjoint {F C : Type*} {clusters : List (RoundCluster F C)}
    (hpw : clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.cluster c₂.cluster))
    {t₁ t₂ : ℕ} (ht₁ : t₁ < clusters.length) (ht₂ : t₂ < clusters.length) (hne : t₁ ≠ t₂) :
    Disjoint (clusterAt clusters t₁) (clusterAt clusters t₂) := by
  simp only [clusterAt, ht₁, ht₂, ↓reduceDIte]
  have hpw' := List.pairwise_iff_getElem.1 hpw
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hpw' t₁ t₂ ht₁ ht₂ hlt
  · exact absurd rfl hne
  · exact (hpw' t₂ t₁ ht₂ ht₁ hgt).symm

private lemma sum_compl_ite_repAt {F C : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    (clusters : List (RoundCluster F C)) (F_ge : Finset F)
    (hrep : ∀ {t : ℕ}, t < clusters.length → repAt clusters t ∉ F_ge)
    {m : ℕ} (hm : m ≤ clusters.length) (c : ℕ → ℝ) :
    ∑ i ∈ F_geᶜ, (∑ t ∈ Finset.range m, if i = repAt clusters t then c t else 0) =
      ∑ t ∈ Finset.range m, c t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_lt : t < clusters.length := lt_of_lt_of_le (Finset.mem_range.1 ht) hm
  rw [Finset.sum_eq_single (repAt clusters t)]
  · simp
  · intro i _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_compl.2 (hrep ht_lt)) hnot

/-- Greedy facility clustering and supply rounding: given a feasible `Static-SCRFL` solution
`(xbar, ybar)` and client radii `g` such that `distFC locF locC i j ≤ g j` whenever
`0 < ybar i j`, there exist integral first-stage capacities `xInt : F → ℕ` and normalized
static assignments `yNorm : F → C → ℝ` with
`intFirstStageCost cost xInt ≤ 4 * firstStageCost cost xbar`,
unit client coverage, scenario capacity feasibility for `|S| ≤ k`, and client assignment cost
at most `3 * g j`. -/
theorem exists_rounded_fractional_of_g_close {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 1 ≤ k) {xbar : F → ℝ} {ybar : F → C → ℝ}
    (hfeas : IsStaticSCRFLFeasible k xbar ybar) {g : C → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hg_close : ∀ i j, 0 < ybar i j → distFC locF locC i j ≤ g j) :
    ∃ (xInt : F → ℕ) (yNorm : F → C → ℝ),
      intFirstStageCost cost xInt ≤ 4 * firstStageCost cost xbar ∧
      (∀ i j, 0 ≤ yNorm i j) ∧
      (∀ j, ∑ i : F, yNorm i j = 1) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, yNorm i j ≤ (xInt i : ℝ)) ∧
      (∀ j : C, clientStaticCost locF locC yNorm j ≤ 3 * g j) := by
  classical
  obtain ⟨clusters, hcl_sub, hpw, hrep_mem, hsum_x, hcost_rep, hdist_cl, hmin_g, hrem_lt⟩ :=
    exists_validClusterTrace cost locF locC hk hfeas hg_close
  have hfeas' := hfeas
  rw [isStaticSCRFLFeasible_iff] at hfeas'
  obtain ⟨hy_cov, hcap, hx_nn, hy_nn⟩ := hfeas'
  have hy_eq_zero_of_x_zero : ∀ i j, xbar i = 0 → ybar i j = 0 := fun i j hx0 => by
    have hsing : ({j} : Finset C).card ≤ k := by simpa using hk
    have hle := le_trans (le_worstCaseScenarioValue (fun S => ∑ j' ∈ S, ybar i j') hsing) (hcap i)
    simp only [Finset.sum_singleton, hx0] at hle
    exact le_antisymm hle (hy_nn i j)
  let F_ge : Finset F := geFacs xbar
  let F_lt : Finset F := ltFacs xbar
  have hF_disj : Disjoint F_ge F_lt := Finset.disjoint_left.2 fun i h1 h2 => by
    have h1' := mem_geFacs_iff.1 h1
    have h2' := (mem_ltFacs_iff.1 h2).2
    linarith
  have hcl_sub_not_ge : ∀ t < clusters.length, clusterAt clusters t ⊆ F_geᶜ := fun t ht i hi => by
    have ht_mem : clusters[t] ∈ clusters := List.getElem_mem ht
    have hcl_at : clusterAt clusters t = clusters[t].cluster := by
      simp only [clusterAt, ht, ↓reduceDIte]
    rw [hcl_at] at hi
    exact Finset.mem_compl.2 (Finset.disjoint_right.1 hF_disj (hcl_sub _ ht_mem hi))
  have hrep_in_cl : ∀ {t : ℕ}, t < clusters.length →
      repAt clusters t ∈ clusterAt clusters t := fun {t} ht => by
    simp only [repAt, clusterAt, ht, ↓reduceDIte]
    exact hrep_mem _ (List.getElem_mem ht)
  have hrep_not_ge : ∀ {t : ℕ}, t < clusters.length → repAt clusters t ∉ F_ge := fun {t} ht =>
    Finset.mem_compl.1 (hcl_sub_not_ge t ht (hrep_in_cl ht))
  have htStop_ex : ∀ j : C, ∃ t : ℕ, t ≤ clusters.length ∧
      ∑ i ∈ F_lt \ clusterPrefix clusters t, ybar i j < 1 / 2 :=
    fun j => ⟨clusters.length, le_rfl, hrem_lt j⟩
  let tStop : C → ℕ := fun j => Nat.find (htStop_ex j)
  have htStop_le : ∀ j, tStop j ≤ clusters.length := fun j => (Nat.find_spec (htStop_ex j)).1
  have htStop_lt : ∀ j, ∑ i ∈ F_lt \ clusterPrefix clusters (tStop j), ybar i j < 1 / 2 :=
    fun j => (Nat.find_spec (htStop_ex j)).2
  have htStop_min : ∀ j t, t < tStop j →
      (1 / 2 : ℝ) ≤ ∑ i ∈ F_lt \ clusterPrefix clusters t, ybar i j := fun j t ht => by
    have hnot := Nat.find_min (htStop_ex j) ht
    by_contra hlt
    exact hnot ⟨le_trans (le_of_lt ht) (htStop_le j), not_le.1 hlt⟩
  let xInt : F → ℕ := fun i =>
    if i ∈ F_ge then 2 * Nat.ceil (xbar i)
    else ∑ t ∈ Finset.range clusters.length,
      if i = repAt clusters t then 2 * Nat.ceil (∑ i' ∈ clusterAt clusters t, xbar i') else 0
  let y'' : F → C → ℝ := fun i j =>
    if i ∈ F_ge then 2 * ybar i j
    else ∑ t ∈ Finset.range (tStop j),
      if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0
  have hy''_nn : ∀ i j, 0 ≤ y'' i j := fun i j => by
    dsimp [y'']
    split_ifs
    · exact mul_nonneg (by norm_num) (hy_nn i j)
    · exact Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i' _ => hy_nn i' j)
        · exact le_rfl
  have hxInt_cost : intFirstStageCost cost xInt ≤ 4 * firstStageCost cost xbar := by
    rw [intFirstStageCost_def, firstStageCost_def]
    rw [← Finset.sum_add_sum_compl F_ge (fun i => cost i * (xInt i : ℝ)),
      ← Finset.sum_add_sum_compl F_ge (fun i => cost i * xbar i)]
    have h1 : ∑ i ∈ F_ge, cost i * (xInt i : ℝ) ≤ 4 * ∑ i ∈ F_ge, cost i * xbar i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hxge : (1 / 2 : ℝ) ≤ xbar i := mem_geFacs_iff.1 hi
      have hceil := nat_ceil_le_two_mul hxge
      have hxint_eq : (xInt i : ℝ) = 2 * (Nat.ceil (xbar i) : ℝ) := by
        simp only [xInt, hi, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      rw [hxint_eq]
      calc cost i * (2 * (Nat.ceil (xbar i) : ℝ))
          ≤ cost i * (2 * (2 * xbar i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hceil (by norm_num)) (hcost i)
        _ = 4 * (cost i * xbar i) := by ring
    have h2 : ∑ i ∈ F_geᶜ, cost i * (xInt i : ℝ) ≤ 4 * ∑ i ∈ F_geᶜ, cost i * xbar i := by
      have hterm : ∀ i ∈ F_geᶜ, cost i * (xInt i : ℝ) =
          ∑ t ∈ Finset.range clusters.length,
            if i = repAt clusters t then
              cost (repAt clusters t) *
                (2 * (Nat.ceil (∑ i' ∈ clusterAt clusters t, xbar i') : ℝ))
            else 0 := fun i hi => by
        have hnot : i ∉ F_ge := Finset.mem_compl.1 hi
        simp only [xInt, hnot, ↓reduceIte, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with heq
        · simp [heq, Nat.cast_mul, Nat.cast_ofNat]
        · simp
      rw [Finset.sum_congr rfl hterm, sum_compl_ite_repAt clusters F_ge hrep_not_ge le_rfl _]
      calc ∑ t ∈ Finset.range clusters.length,
              cost (repAt clusters t) *
                (2 * (Nat.ceil (∑ i' ∈ clusterAt clusters t, xbar i') : ℝ))
          ≤ ∑ t ∈ Finset.range clusters.length,
              4 * ∑ i' ∈ clusterAt clusters t, cost i' * xbar i' := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : t < clusters.length := Finset.mem_range.1 ht
            have hcl_mem : clusters[t] ∈ clusters := List.getElem_mem ht_lt
            have hcl_at : clusterAt clusters t = clusters[t].cluster := by
              simp only [clusterAt, ht_lt, ↓reduceDIte]
            have hrep_eq : repAt clusters t = clusters[t].rep := by
              simp only [repAt, ht_lt, ↓reduceDIte]
            have hx_half : (1 / 2 : ℝ) ≤ ∑ i' ∈ clusterAt clusters t, xbar i' := by
              rw [hcl_at]; exact hsum_x _ hcl_mem
            have hceil := nat_ceil_le_two_mul hx_half
            have hrep_cost : ∀ i' ∈ clusterAt clusters t, cost (repAt clusters t) ≤ cost i' := by
              rw [hcl_at, hrep_eq]; exact hcost_rep _ hcl_mem
            calc cost (repAt clusters t) *
                  (2 * (Nat.ceil (∑ i' ∈ clusterAt clusters t, xbar i') : ℝ))
                ≤ cost (repAt clusters t) * (4 * ∑ i' ∈ clusterAt clusters t, xbar i') := by
                  refine mul_le_mul_of_nonneg_left ?_ (hcost _)
                  linarith
              _ = 4 * ∑ i' ∈ clusterAt clusters t, cost (repAt clusters t) * xbar i' := by
                  simp only [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i' _ => by ring
              _ ≤ 4 * ∑ i' ∈ clusterAt clusters t, cost i' * xbar i' := by
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun i' hi' => ?_) (by norm_num)
                  exact mul_le_mul_of_nonneg_right (hrep_cost i' hi') (hx_nn i')
        _ = 4 * ∑ i' ∈ clusterPrefix clusters clusters.length, cost i' * xbar i' := by
            rw [← Finset.mul_sum, clusterPrefix, Finset.sum_biUnion]
            intro t₁ ht₁ t₂ ht₂ hne
            exact pairwise_clusterAt_disjoint hpw
              (Finset.mem_range.1 ht₁) (Finset.mem_range.1 ht₂) hne
        _ ≤ 4 * ∑ i' ∈ F_geᶜ, cost i' * xbar i' := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
              (by norm_num)
            · intro i hi
              rw [clusterPrefix] at hi
              obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
              exact hcl_sub_not_ge t (Finset.mem_range.1 ht) hit
            · intro i _ _; exact mul_nonneg (hcost i) (hx_nn i)
    linarith
  have hy''_sum_gt_one : ∀ j : C, 1 < ∑ i : F, y'' i j := fun j => by
    have hsplit_y : ∑ i : F, ybar i j =
        (∑ i ∈ F_ge, ybar i j) + (∑ i ∈ F_lt, ybar i j) := by
      rw [← Finset.sum_add_sum_compl F_ge (fun i => ybar i j)]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_compl_iff_disjoint_left.2 hF_disj)]
      intro i hi_c hi_not
      have hnot_ge : ¬ (1 / 2 : ℝ) ≤ xbar i := fun h =>
        (Finset.mem_compl.1 hi_c) (mem_geFacs_iff.2 h)
      have hnot_lt : ¬ (0 < xbar i ∧ xbar i < (1 / 2 : ℝ)) := fun h =>
        hi_not (mem_ltFacs_iff.2 h)
      have hx0 : xbar i = 0 := le_antisymm (by
        by_contra hgt; push Not at hgt; exact hnot_lt ⟨hgt, not_le.1 hnot_ge⟩) (hx_nn i)
      exact hy_eq_zero_of_x_zero i j hx0
    have hpref_sub : clusterPrefix clusters (tStop j) ⊆ F_lt := fun i hi => by
      rw [clusterPrefix] at hi
      obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
      have ht_lt : t < clusters.length := lt_of_lt_of_le (Finset.mem_range.1 ht) (htStop_le j)
      have hcl_at : clusterAt clusters t = clusters[t].cluster := by
        simp only [clusterAt, ht_lt, ↓reduceDIte]
      rw [hcl_at] at hit
      exact hcl_sub _ (List.getElem_mem ht_lt) hit
    have hF_lt_split :
        ∑ i ∈ F_lt \ clusterPrefix clusters (tStop j), ybar i j +
          ∑ i ∈ clusterPrefix clusters (tStop j), ybar i j = ∑ i ∈ F_lt, ybar i j :=
      Finset.sum_sdiff hpref_sub
    have hhalf_lt : (1 / 2 : ℝ) <
        (∑ i ∈ F_ge, ybar i j) + ∑ i ∈ clusterPrefix clusters (tStop j), ybar i j := by
      linarith [hy_cov j, htStop_lt j]
    have hy''_eq : ∑ i : F, y'' i j =
        2 * ((∑ i ∈ F_ge, ybar i j) + ∑ i ∈ clusterPrefix clusters (tStop j), ybar i j) := by
      rw [← Finset.sum_add_sum_compl F_ge (fun i => y'' i j)]
      have hpart1 : ∑ i ∈ F_ge, y'' i j = 2 * ∑ i ∈ F_ge, ybar i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by simp [y'', hi]
      have hpart2 : ∑ i ∈ F_geᶜ, y'' i j =
          2 * ∑ i ∈ clusterPrefix clusters (tStop j), ybar i j := by
        have hterm : ∀ i ∈ F_geᶜ, y'' i j =
            ∑ t ∈ Finset.range (tStop j),
              if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0 :=
          fun i hi => by simp [y'', Finset.mem_compl.1 hi]
        rw [Finset.sum_congr rfl hterm,
          sum_compl_ite_repAt clusters F_ge hrep_not_ge (htStop_le j) _,
          ← Finset.mul_sum, clusterPrefix, Finset.sum_biUnion]
        intro t₁ ht₁ t₂ ht₂ hne
        exact pairwise_clusterAt_disjoint hpw
          (lt_of_lt_of_le (Finset.mem_range.1 ht₁) (htStop_le j))
          (lt_of_lt_of_le (Finset.mem_range.1 ht₂) (htStop_le j)) hne
      rw [hpart1, hpart2]; ring
    linarith
  have hy''_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y'' i j ≤ (xInt i : ℝ) := by
    intro S hS i
    by_cases hi : i ∈ F_ge
    · have hy_eq : ∀ j, y'' i j = 2 * ybar i j := fun j => by simp [y'', hi]
      have hx_eq : (xInt i : ℝ) = 2 * (Nat.ceil (xbar i) : ℝ) := by
        simp [xInt, hi, Nat.cast_mul, Nat.cast_ofNat]
      rw [Finset.sum_congr rfl fun j _ => hy_eq j, ← Finset.mul_sum, hx_eq]
      exact mul_le_mul_of_nonneg_left (le_trans (le_trans
        (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', ybar i j) hS) (hcap i))
        (Nat.le_ceil _)) (by norm_num)
    · have hy_le_sum : ∀ j, y'' i j ≤ ∑ t ∈ Finset.range clusters.length,
          if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0 := by
        intro j
        simp only [y'', hi, ↓reduceIte]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (htStop_le j)) fun t _ _ => by
            split_ifs
            · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i' _ => hy_nn i' j)
            · exact le_rfl
      calc ∑ j ∈ S, y'' i j
          ≤ ∑ j ∈ S, ∑ t ∈ Finset.range clusters.length,
              if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0 :=
            Finset.sum_le_sum fun j _ => hy_le_sum j
        _ = ∑ t ∈ Finset.range clusters.length, ∑ j ∈ S,
              if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0 :=
            Finset.sum_comm
        _ ≤ ∑ t ∈ Finset.range clusters.length,
              if i = repAt clusters t then
                2 * (Nat.ceil (∑ i' ∈ clusterAt clusters t, xbar i') : ℝ)
              else 0 := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs with heq
            · rw [← Finset.mul_sum, Finset.sum_comm]
              refine mul_le_mul_of_nonneg_left (le_trans ?_ (Nat.le_ceil _)) (by norm_num)
              exact Finset.sum_le_sum fun i' _ =>
                le_trans (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', ybar i' j) hS) (hcap i')
            · simp
        _ = (xInt i : ℝ) := by
            simp only [xInt, hi, ↓reduceIte, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs <;> simp
  have hy''_close : ∀ i j, 0 < y'' i j → distFC locF locC i j ≤ 3 * g j := by
    intro i j hpos
    by_cases hi : i ∈ F_ge
    · have hbar_pos : 0 < ybar i j := by
        have : y'' i j = 2 * ybar i j := by simp [y'', hi]
        linarith
      have hd := hg_close i j hbar_pos
      linarith [hg_nn j]
    · simp only [y'', hi, ↓reduceIte] at hpos
      have hex_t : ∃ t ∈ Finset.range (tStop j),
          0 < if i = repAt clusters t then 2 * ∑ i' ∈ clusterAt clusters t, ybar i' j else 0 := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ t ∈ Finset.range (tStop j),
            (if i = repAt clusters t then
              2 * ∑ i' ∈ clusterAt clusters t, ybar i' j
            else 0) ≤ 0 := Finset.sum_nonpos fun t ht => hnone t ht
        linarith
      obtain ⟨t, ht_mem, ht_pos⟩ := hex_t
      have ht_stop : t < tStop j := Finset.mem_range.1 ht_mem
      have ht_len : t < clusters.length := lt_of_lt_of_le ht_stop (htStop_le j)
      split_ifs at ht_pos with heq
      · have hsum_pos : 0 < ∑ i' ∈ clusterAt clusters t, ybar i' j := by linarith
        have hex_i' : ∃ i' ∈ clusterAt clusters t, 0 < ybar i' j := by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ i' ∈ clusterAt clusters t, ybar i' j ≤ 0 :=
            Finset.sum_nonpos fun i' hi' => hnone i' hi'
          linarith
        obtain ⟨i', hi'_mem, hi'_pos⟩ := hex_i'
        have hcl_mem : clusters[t] ∈ clusters := List.getElem_mem ht_len
        have hcl_at : clusterAt clusters t = clusters[t].cluster := by
          simp only [clusterAt, ht_len, ↓reduceDIte]
        have hrep_eq : repAt clusters t = clusters[t].rep := by
          simp only [repAt, ht_len, ↓reduceDIte]
        have hd_rep_center : distFC locF locC i clusters[t].center ≤ g clusters[t].center := by
          rw [heq, hrep_eq]
          exact hdist_cl _ hcl_mem _ (hrep_mem _ hcl_mem)
        have hd_i'_center : distFC locF locC i' clusters[t].center ≤ g clusters[t].center := by
          rw [hcl_at] at hi'_mem
          exact hdist_cl _ hcl_mem i' hi'_mem
        have hd_i'_j : distFC locF locC i' j ≤ g j := hg_close i' j hi'_pos
        have hg_le : g clusters[t].center ≤ g j := hmin_g t ht_len j (htStop_min j t ht_stop)
        have htri1 := distFC_le_distFC_add_distCC locF locC i j clusters[t].center
        have htri2 := distCC_le_distFC_add_distFC locF locC clusters[t].center j i'
        linarith
      · linarith
  let yNorm : F → C → ℝ := fun i j => y'' i j / ∑ i' : F, y'' i' j
  refine ⟨xInt, yNorm, hxInt_cost, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact div_nonneg (hy''_nn i j) (le_of_lt (lt_trans zero_lt_one (hy''_sum_gt_one j)))
  · intro j
    dsimp [yNorm]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one (hy''_sum_gt_one j)))]
  · intro S hS i
    calc ∑ j ∈ S, yNorm i j
        ≤ ∑ j ∈ S, y'' i j := Finset.sum_le_sum fun j _ =>
          div_le_self (hy''_nn i j) (le_of_lt (hy''_sum_gt_one j))
      _ ≤ (xInt i : ℝ) := hy''_cap S hS i
  · intro j
    rw [clientStaticCost_def]
    calc ∑ i : F, distFC locF locC i j * yNorm i j
        ≤ ∑ i : F, (3 * g j) * yNorm i j := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hy''_nn i j) with hy0 | hypos
          · have hyN0 : yNorm i j = 0 := by simp [yNorm, ← hy0]
            simp [hyN0]
          · exact mul_le_mul_of_nonneg_right (hy''_close i j hypos)
              (div_nonneg (hy''_nn i j) (le_of_lt (lt_trans zero_lt_one (hy''_sum_gt_one j))))
      _ = (3 * g j) * ∑ i : F, yNorm i j := (Finset.mul_sum _ _ _).symm
      _ = 3 * g j := by
          have hsum1 : ∑ i : F, yNorm i j = 1 := by
            dsimp [yNorm]
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul,
              mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one (hy''_sum_gt_one j)))]
          rw [hsum1, mul_one]

end GreedyClusteringAndSupplyRounding

end Papers.arxiv_2011_04925
end
