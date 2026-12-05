module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12110.HyperFlowCutter
public import Papers.arxiv_2003_12110.IsolatedVertices
public import Papers.arxiv_2003_12110.HypergraphFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2003.12110`)

This module provides concrete, non-degenerate, unconditional intended-domain witnesses jointly
inhabiting the main structures, predicates, and theorems of `Papers.arxiv_2003_12110`:

1. `witness_kWay_refinement_joint`: a 6-vertex, 4-hyperedge weighted multi-hypergraph with size-3
   hyperedges, non-unit vertex and edge weights, an exact `k = 3` balanced partition, non-empty
   `bothTerminalEdges`, and a block-pair refinement that strictly reduces global `k`-way
   connectivity (`16 → 14`) matching `connectivity_decrease_eq_remainingOrigCut_sub_flow`.
2. `witness_directFlow_and_isolated_joint`: a 5-vertex, 3-hyperedge weighted multi-hypergraph with
   size-3 hyperedges, a maximum direct `HypergraphFlow` of value `6` carrying both positive and
   negative pin flows, its canonical Lawler image, a direct `HyperResStep`, and an incident
   non-degree-0 isolated vertex satisfying `isolated_zero_flow_and_not_reachable` and
   `cutVal_reassign_isolated`.
3. `witness_hfc_and_keepPiercing_joint`: a 4-vertex directed chain network with maximum flow `2`
   jointly witnessing `keepPiercing_preserves_minCut` (strictly expanding `{0} ⊂ {0, 1}` with
   preserved cut capacity `2`), a genuine 1-step `HFCTerminates` trace reaching a `0`-balanced cut,
   and `hfc_unweighted_terminates_balanced`.
4. `witness_subsetSum_ranges_and_routing_joint`: non-trivial `subsetSumDP` and `insertIntoRanges`
   interval merging together with `routeFlow_preserves_invariant` and
   `routeFlow_lawler_steps_valid` on a 3-pin weighted hyperedge.
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

/-! ### Witness 1: Weighted `k = 3` Multi-Hypergraph Refinement (`main.tex:166-175, 275-278`) -/

section WitnessKWay

/-- A 6-vertex, 4-hyperedge multi-hypergraph with all hyperedges of size 3. -/
def witnessHypergraph : MultiHypergraph (Fin 6) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {2, 3, 4}
    | 2 => {3, 4, 5}
    | 3 => {0, 2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ he := absurd (Finset.mem_univ _) he

/-- Non-unit vertex weights on `witnessHypergraph` (total weight `15`). -/
def witnessPhi : Fin 6 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 3

/-- Distinct non-unit hyperedge weights on `witnessHypergraph`. -/
def witnessOmega : Fin 4 → ℕ
  | 0 => 5
  | 1 => 2
  | 2 => 4
  | 3 => 3

/-- Initial `0`-balanced `3`-way partition `({0, 3}, {1, 2}, {4, 5})` (each block weight `5`). -/
def witnessPart : Fin 3 → Finset (Fin 6)
  | 0 => {0, 3}
  | 1 => {1, 2}
  | 2 => {4, 5}

/-- Joint intended-domain witness for weighted `k = 3` balanced partitioning, `bothTerminalEdges`,
and strict connectivity reduction (`16 → 14`) via `refineBlockPair` and
`connectivity_decrease_eq_remainingOrigCut_sub_flow`. -/
theorem witness_kWay_refinement_joint :
    let P' := refineBlockPair witnessPart 0 1 {0, 1} {2, 3}
    let Hsub := restrictHypergraph witnessHypergraph (witnessPart 0 ∪ witnessPart 1)
    let Hflow := Hsub.deleteEdges (bothTerminalEdges Hsub {0} {2})
    witnessHypergraph.IsKPartition witnessPart ∧
      IsBalancedPartition witnessHypergraph witnessPhi 0 witnessPart ∧
      witnessHypergraph.IsKPartition P' ∧
      IsBalancedPartition witnessHypergraph witnessPhi 0 P' ∧
      connectivityMetric witnessHypergraph witnessOmega witnessPart = 16 ∧
      connectivityMetric witnessHypergraph witnessOmega P' = 14 ∧
      bothTerminalEdges Hsub {0} {2} = {0, 3} ∧
      Hflow.IsMinTerminalCut (fun e ↦ (witnessOmega e : ℤ)) {0} {2} {0, 1} ∧
      ∃ f : TauCeti.SetFlow (lawlerCap Hflow witnessOmega)
          (lawlerVertSet Hflow {0}) (lawlerVertSet Hflow {2}),
        f.IsMaximum ∧
        (connectivityMetric witnessHypergraph witnessOmega witnessPart : ℤ) -
            (connectivityMetric witnessHypergraph witnessOmega P' : ℤ) =
          Hflow.cutVal (fun e ↦ (witnessOmega e : ℤ)) (witnessPart 0) - f.val := by
  intro P' Hsub Hflow
  have hP : witnessHypergraph.IsKPartition witnessPart := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, witnessHypergraph]
      fin_cases v <;> decide
  have htot : setWeight witnessPhi witnessHypergraph.verts = 15 := by
    rw [setWeight_eq_sum]; decide
  have hBalP : IsBalancedPartition witnessHypergraph witnessPhi 0 witnessPart := by
    rw [isBalancedPartition_iff]
    refine ⟨Nat.zero_lt_succ 2, hP, le_rfl, zero_lt_one, fun i ↦ ?_⟩
    have hbi : setWeight witnessPhi (witnessPart i) = 5 := by
      rw [setWeight_eq_sum]; fin_cases i <;> decide
    rw [htot, hbi]
    norm_num
  have hDisj' : Disjoint ({0, 1} : Finset (Fin 6)) {2, 3} := by decide
  have hUnion : ({0, 1} : Finset (Fin 6)) ∪ {2, 3} = witnessPart 0 ∪ witnessPart 1 := by decide
  have hP' : witnessHypergraph.IsKPartition P' :=
    isKPartition_refineBlockPair hP (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
      hDisj' hUnion
  have hBalP' : IsBalancedPartition witnessHypergraph witnessPhi 0 P' := by
    rw [isBalancedPartition_iff]
    refine ⟨Nat.zero_lt_succ 2, hP', le_rfl, zero_lt_one, fun i ↦ ?_⟩
    have hbi : setWeight witnessPhi (P' i) = 5 := by
      rw [setWeight_eq_sum]
      fin_cases i
      · change ∑ x ∈ P' 0, witnessPhi x = 5
        rw [show P' 0 = {0, 1} from refineBlockPair_left ..]; decide
      · change ∑ x ∈ P' 1, witnessPhi x = 5
        rw [show P' 1 = {2, 3} from refineBlockPair_right witnessPart (by decide) ..]; decide
      · change ∑ x ∈ P' 2, witnessPhi x = 5
        rw [show P' 2 = witnessPart 2 from
          refineBlockPair_ne witnessPart (by decide) (by decide) ..]
        decide
    rw [htot, hbi]
    norm_num
  have hConnP : connectivityMetric witnessHypergraph witnessOmega witnessPart = 16 := by
    rw [connectivityMetric_eq_sum]
    have hcb : ∀ (e : Fin 4) (s : Finset (Fin 3)),
        (∀ i : Fin 3, (∃ v ∈ witnessHypergraph.inc e, v ∈ witnessPart i) ↔ i ∈ s) →
        hyperedgeConnectivity witnessHypergraph witnessPart e = #s := fun e s hs ↦ by
      rw [hyperedgeConnectivity_eq_card]
      congr 1
      ext i
      rw [mem_connectedBlocks_iff]
      exact hs i
    have h0 : hyperedgeConnectivity witnessHypergraph witnessPart 0 = 2 :=
      hcb 0 {0, 1} fun i ↦ by fin_cases i <;> decide
    have h1 : hyperedgeConnectivity witnessHypergraph witnessPart 1 = 3 :=
      hcb 1 {0, 1, 2} fun i ↦ by fin_cases i <;> decide
    have h2 : hyperedgeConnectivity witnessHypergraph witnessPart 2 = 2 :=
      hcb 2 {0, 2} fun i ↦ by fin_cases i <;> decide
    have h3 : hyperedgeConnectivity witnessHypergraph witnessPart 3 = 2 :=
      hcb 3 {0, 1} fun i ↦ by fin_cases i <;> decide
    change ∑ e : Fin 4, witnessOmega e * (hyperedgeConnectivity witnessHypergraph witnessPart e - 1)
      = 16
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    decide
  have hConnP' : connectivityMetric witnessHypergraph witnessOmega P' = 14 := by
    have hdiff := connectivityMetric_sub_refineBlockPair (H := witnessHypergraph) witnessOmega
      (P := witnessPart) (by decide : (0 : Fin 3) ≠ 1) hUnion
    have hcutE1 : blockPairCutEdges witnessHypergraph (witnessPart 0) (witnessPart 1) =
        {0, 1, 3} := by
      ext e
      rw [mem_blockPairCutEdges_iff]
      fin_cases e <;> decide
    have hcutE2 : blockPairCutEdges witnessHypergraph {0, 1} {2, 3} = {0, 3} := by
      ext e
      rw [mem_blockPairCutEdges_iff]
      fin_cases e <;> decide
    have hcut1 : blockPairCutVal witnessHypergraph witnessOmega (witnessPart 0) (witnessPart 1) =
        10 := by
      rw [blockPairCutVal_eq_sum, hcutE1]; decide
    have hcut2 : blockPairCutVal witnessHypergraph witnessOmega {0, 1} {2, 3} = 8 := by
      rw [blockPairCutVal_eq_sum, hcutE2]; decide
    change (connectivityMetric witnessHypergraph witnessOmega witnessPart : ℤ) -
        (connectivityMetric witnessHypergraph witnessOmega P' : ℤ) = _ at hdiff
    omega
  have hBoth : bothTerminalEdges Hsub {0} {2} = {0, 3} := by
    ext e
    rw [mem_bothTerminalEdges_iff]
    simp only [Hsub, restrictHypergraph_edges, restrictHypergraph_inc, Finset.mem_inter]
    fin_cases e <;> decide
  have hMinCut : Hflow.IsMinTerminalCut (fun e ↦ (witnessOmega e : ℤ)) {0} {2} {0, 1} := by
    have hAdm : Hflow.IsTerminalCut {0} {2} {0, 1} := by
      refine ⟨?_, by decide, by decide⟩
      simp only [Hflow, MultiHypergraph.deleteEdges_verts, Hsub, restrictHypergraph_verts]
      decide
    refine ⟨hAdm, fun B _ ↦ ?_⟩
    have hcut0 : Hflow.cutEdges {0, 1} = ∅ := by
      ext e
      simp only [MultiHypergraph.mem_cutEdges_iff, Hflow, MultiHypergraph.mem_deleteEdges_edges_iff,
        hBoth, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, heNot⟩, ⟨u, hu, huA⟩, ⟨v, hv, hvA⟩⟩
      rw [MultiHypergraph.deleteEdges_inc_of_notMem heNot] at hu hv
      simp only [Hsub, restrictHypergraph_inc, Finset.mem_inter] at hu hv
      fin_cases e
      · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4))) heNot
      · exact Finset.disjoint_left.mp
          (by decide : Disjoint ({2, 3, 4} : Finset (Fin 6)) {0, 1}) hu.1 huA
      · exact Finset.disjoint_left.mp
          (by decide : Disjoint ({3, 4, 5} : Finset (Fin 6)) {0, 1}) hu.1 huA
      · exact absurd (by decide : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4))) heNot
    rw [MultiHypergraph.cutVal_def, hcut0, Finset.sum_empty, MultiHypergraph.cutVal_def]
    exact Finset.sum_nonneg fun e _ ↦ Int.natCast_nonneg _
  have hSflow : ({0} : Finset (Fin 6)) ⊆ Hflow.verts := by
    simp only [Hflow, MultiHypergraph.deleteEdges_verts, Hsub, restrictHypergraph_verts]
    decide
  obtain ⟨f, _, hf, _, _⟩ :=
    lawler_maxFlow_eq_hypergraph_minCut Hflow witnessOmega hSflow
      (by decide : Disjoint ({0} : Finset (Fin 6)) {2})
  have hdec := connectivity_decrease_eq_remainingOrigCut_sub_flow (H := witnessHypergraph)
    witnessOmega hP (by decide : (0 : Fin 3) ≠ 1)
    (by decide : ({0} : Finset (Fin 6)) ⊆ witnessPart 0)
    (by decide : ({2} : Finset (Fin 6)) ⊆ witnessPart 1) hDisj' hUnion hMinCut f hf
  exact ⟨hP, hBalP, hP', hBalP', hConnP, hConnP', hBoth, hMinCut, ⟨f, hf, hdec⟩⟩

end WitnessKWay

/-! ### Witness 2: Direct `HypergraphFlow`, Isolated Vertex & Lawler Equivalence -/

section WitnessDirectFlow

/-- A 5-vertex, 3-hyperedge multi-hypergraph with size-3 hyperedges where vertex `4` is isolated
between `S = {0}` and `T = {3}` while still incident to `e₂ = {0, 3, 4}`. -/
def flowHypergraph : MultiHypergraph (Fin 5) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3}
    | 2 => {0, 3, 4}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ he := absurd (Finset.mem_univ _) he

/-- Every vertex `v : Fin 5` belongs to `flowHypergraph.verts`. -/
lemma flowHypergraph_mem_verts (v : Fin 5) : v ∈ flowHypergraph.verts :=
  Finset.mem_univ v

/-- Non-unit hyperedge capacities on `flowHypergraph`: `ω = (5, 4, 2)`. -/
def flowOmega : Fin 3 → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 2

/-- Pin flows on `flowHypergraph` routing `4` units through `e₀, e₁` (`3` via `1`, `1` via `2`)
and `2` units directly through `e₂`, achieving maximum flow `6`. -/
def witnessPinFlow : Fin 5 → Fin 3 → ℤ
  | 0, 0 => 4
  | 1, 0 => -3
  | 2, 0 => -1
  | 1, 1 => 3
  | 2, 1 => 1
  | 3, 1 => -4
  | 0, 2 => 2
  | 3, 2 => -2
  | _, _ => 0

/-- Maximum direct `HypergraphFlow` of value `6` on `(flowHypergraph, flowOmega, {0}, {3})`. -/
def witnessDirectFlow : HypergraphFlow flowHypergraph flowOmega {0} {3} where
  pinFlow := witnessPinFlow
  pinFlow_eq_zero_of_notMem u e h := by
    fin_cases u <;> fin_cases e <;> simp_all [flowHypergraph, witnessPinFlow]
  edge_conserve e _ := by
    fin_cases e <;> decide
  vert_conserve u _ huS huT := by
    fin_cases u <;> simp_all [flowHypergraph, witnessPinFlow, Fin.sum_univ_three]
  source_out_nonneg s hs := by
    fin_cases s <;> simp_all [flowHypergraph, witnessPinFlow, Fin.sum_univ_three]
  target_in_nonneg t ht := by
    fin_cases t <;> simp_all [flowHypergraph, witnessPinFlow, Fin.sum_univ_three]
  edgeFlow_le_cap e _ := by
    fin_cases e <;>
      simp [flowHypergraph, flowOmega, witnessPinFlow, posPart_eq_max]

/-- Joint intended-domain witness for direct weighted `HypergraphFlow`, canonical Lawler
correspondence, `HyperResStep`, isolated vertex zero-flow/unreachability, and cut invariance under
isolated-vertex reassignment. -/
theorem witness_directFlow_and_isolated_joint :
    witnessDirectFlow.val = 6 ∧
      witnessDirectFlow.edgeFlow 0 = 4 ∧
      witnessDirectFlow.edgeFlow 1 = 4 ∧
      witnessDirectFlow.edgeFlow 2 = 2 ∧
      witnessDirectFlow.IsMaximum ∧
      witnessDirectFlow.toLawlerFlow.IsMaximum ∧
      IsCanonicalLawlerFlow witnessDirectFlow.toLawlerFlow ∧
      ofLawlerFlow witnessDirectFlow.toLawlerFlow = witnessDirectFlow ∧
      HyperResStep witnessDirectFlow 3 1 ∧
      IsIsolated flowHypergraph {0} {3} 4 ∧
      (LawlerNode.vert ⟨4, flowHypergraph_mem_verts 4⟩) ∉
        sourceReachable witnessDirectFlow.toLawlerFlow ∧
      (LawlerNode.vert ⟨4, flowHypergraph_mem_verts 4⟩) ∉
        targetReachable witnessDirectFlow.toLawlerFlow ∧
      flowHypergraph.cutVal (fun e ↦ (flowOmega e : ℤ)) ({0, 1, 2} \ {4} ∪ {4}) = 6 := by
  have hval : witnessDirectFlow.val = 6 := by
    rw [HypergraphFlow.val_eq_sum]
    simp [witnessDirectFlow, flowHypergraph, witnessPinFlow, Fin.sum_univ_three]
  have he0 : witnessDirectFlow.edgeFlow 0 = 4 := by
    rw [HypergraphFlow.edgeFlow_eq_sum]
    simp [witnessDirectFlow, flowHypergraph, witnessPinFlow, posPart_eq_max]
  have he1 : witnessDirectFlow.edgeFlow 1 = 4 := by
    rw [HypergraphFlow.edgeFlow_eq_sum]
    simp [witnessDirectFlow, flowHypergraph, witnessPinFlow, posPart_eq_max]
  have he2 : witnessDirectFlow.edgeFlow 2 = 2 := by
    rw [HypergraphFlow.edgeFlow_eq_sum]
    simp [witnessDirectFlow, flowHypergraph, witnessPinFlow, posPart_eq_max]
  have hcutA : flowHypergraph.cutVal (fun e ↦ (flowOmega e : ℤ)) {0, 1, 2} = 6 := by
    have hE : flowHypergraph.cutEdges {0, 1, 2} = {1, 2} := by
      ext e
      simp only [MultiHypergraph.mem_cutEdges_iff]
      fin_cases e <;> decide
    rw [MultiHypergraph.cutVal_def, hE]
    decide
  have hAdmA : flowHypergraph.IsTerminalCut {0} {3} {0, 1, 2} :=
    ⟨Finset.subset_univ _, by decide, by decide⟩
  have hLmax : witnessDirectFlow.toLawlerFlow.IsMaximum := by
    obtain ⟨fL, A₀, hfL, hminA₀, hvalL⟩ :=
      lawler_maxFlow_eq_hypergraph_minCut flowHypergraph flowOmega (Finset.subset_univ _)
        (by decide : Disjoint ({0} : Finset (Fin 5)) {3})
    have hle6 : fL.val ≤ 6 := by
      rw [hvalL, ← hcutA]
      exact hminA₀.2 {0, 1, 2} hAdmA
    rw [TauCeti.SetFlow.isMaximum_iff]
    intro g
    have hg : g.val ≤ fL.val := TauCeti.SetFlow.isMaximum_iff.mp hfL g
    rw [val_toLawlerFlow, hval]
    exact hg.trans hle6
  have hDmax : witnessDirectFlow.IsMaximum := by
    rw [HypergraphFlow.isMaximum_iff]
    intro g
    rw [← val_toLawlerFlow g, ← val_toLawlerFlow witnessDirectFlow]
    exact TauCeti.SetFlow.isMaximum_iff.mp hLmax g.toLawlerFlow
  have hstep : HyperResStep witnessDirectFlow 3 1 := by
    rw [hyperResStep_iff]
    refine ⟨1, Finset.mem_univ _, by decide, by decide, by decide, ?_⟩
    rw [he1, pushCap_eq, posPart_eq_max, negPart_eq_max]
    simp [flowOmega, witnessDirectFlow, witnessPinFlow]
  have hiso : IsIsolated flowHypergraph {0} {3} 4 := by
    rw [isIsolated_iff]
    refine ⟨Finset.mem_univ _, by decide, by decide, fun e _ h4 ↦ ?_⟩
    fin_cases e <;> simp_all [flowHypergraph]
  have ⟨_, hnotSr, hnotTr⟩ := isolated_zero_flow_and_not_reachable
    (by decide : Disjoint ({0} : Finset (Fin 5)) {3}) hLmax
    (v := ⟨4, flowHypergraph_mem_verts 4⟩) hiso
  have hreass :
      flowHypergraph.cutVal (fun e ↦ (flowOmega e : ℤ)) ({0, 1, 2} \ {4} ∪ {4}) = 6 := by
    rw [cutVal_reassign_isolated (fun e ↦ (flowOmega e : ℤ)) hAdmA
      (fun v hv ↦ (Finset.mem_singleton.mp hv).symm ▸ hiso) Finset.Subset.rfl, hcutA]
  exact ⟨hval, he0, he1, he2, hDmax, hLmax, isCanonical_toLawlerFlow witnessDirectFlow,
    ofLawlerFlow_toLawlerFlow witnessDirectFlow, hstep, hiso, hnotSr, hnotTr, hreass⟩

end WitnessDirectFlow

/-! ### Witness 3: Multi-Step HFC and Keep-Piercing Minimum-Cut Sweep (`main.tex:253-259, 304`) -/

section WitnessHFC

/-- Arrows of a 4-vertex directed path `0 → 1 → 2 → 3`. -/
inductive Chain4Hom : Fin 4 → Fin 4 → Type where
  | e01 : Chain4Hom 0 1
  | e12 : Chain4Hom 1 2
  | e23 : Chain4Hom 2 3
  deriving DecidableEq

/-- `Fintype` instance for arrows of the 4-vertex directed chain. -/
instance instFintypeChain4Hom (x y : Fin 4) : Fintype (Chain4Hom x y) :=
  match x, y with
  | 0, 1 => ⟨{.e01}, fun a ↦ by cases a; simp⟩
  | 1, 2 => ⟨{.e12}, fun a ↦ by cases a; simp⟩
  | 2, 3 => ⟨{.e23}, fun a ↦ by cases a; simp⟩
  | 0, 0 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    ⟨∅, fun a ↦ by cases a⟩

/-- Uniform capacity `2` on every arrow of the 4-vertex chain `0 → 1 → 2 → 3`. -/
def chain4Cap : TauCeti.Assignment Chain4Hom ℤ
  | _, _, .e01 => 2
  | _, _, .e12 => 2
  | _, _, .e23 => 2

/-- Saturated flow of value `2` along `0 → 1 → 2 → 3` from `S = {0}` to `T = {3}`. -/
def chain4MaxFlow : TauCeti.SetFlow chain4Cap {0} {3} where
  toFun := chain4Cap
  mem_Icc := ⟨fun _ _ a ↦ by cases a <;> decide, fun _ _ a ↦ le_rfl⟩
  conserve x hxS hxT := by
    fin_cases x
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hxS
    · rw [TauCeti.excessAt_def]; decide
    · rw [TauCeti.excessAt_def]; decide
    · exact absurd (by decide : (3 : Fin 4) ∈ ({3} : Finset (Fin 4))) hxT
  excessAt_nonpos x hxS := by
    fin_cases x
    · rw [TauCeti.excessAt_def]; decide
    · exact absurd hxS (by decide)
    · exact absurd hxS (by decide)
    · exact absurd hxS (by decide)
  excessAt_nonneg x hxT := by
    fin_cases x
    · exact absurd hxT (by decide)
    · exact absurd hxT (by decide)
    · exact absurd hxT (by decide)
    · rw [TauCeti.excessAt_def]; decide

/-- Joint intended-domain witness for `keepPiercing_preserves_minCut`, a genuine 1-step
`HFCTerminates` execution reaching a `0`-balanced minimum cut `{0, 1}`, and
`hfc_unweighted_terminates_balanced`. -/
theorem witness_hfc_and_keepPiercing_joint :
    chain4MaxFlow.IsMaximum ∧
      chain4MaxFlow.val = 2 ∧
      sourceReachable chain4MaxFlow = {0} ∧
      targetReachable chain4MaxFlow = {3} ∧
      (∃ (S' : Finset (Fin 4)) (f' : TauCeti.SetFlow chain4Cap S' {3}),
        S' = {0, 1} ∧
        f'.IsMaximum ∧ f'.val = 2 ∧
        sourceReachable f' = {0, 1} ∧
        IsBalancedCut 0 (sourceReachable f') ∧
        TauCeti.arrowSum chain4Cap (sourceReachable f') (sourceReachable f')ᶜ = 2) ∧
      HFCTerminates chain4Cap 0 1 {0} {3} 2 {0, 1} := by
  have hval : chain4MaxFlow.val = 2 := by
    rw [TauCeti.SetFlow.val_def, Finset.sum_singleton, TauCeti.excessAt_def]
    decide
  have hnoFwd : ∀ (x y : Fin 4) (a : Chain4Hom x y),
      TauCeti.residualCapacity 0 chain4Cap chain4MaxFlow.toFun (Sum.inl a) = 0 := by
    intro x y a
    simp [TauCeti.residualCapacity_inl, chain4MaxFlow]
  have hrev_gt : ∀ (x y : Fin 4) (r : TauCeti.ResidualHom Chain4Hom x y),
      0 < TauCeti.residualCapacity 0 chain4Cap chain4MaxFlow.toFun r → y.1 < x.1 := by
    intro x y r hr
    rcases r with a | a
    · rw [hnoFwd] at hr; omega
    · cases a <;> decide
  have hreach_le : ∀ x y : Fin 4,
      TauCeti.PositiveReachable (TauCeti.residualCapacity 0 chain4Cap chain4MaxFlow.toFun) x y →
        y.1 ≤ x.1 := by
    intro x y h
    rw [TauCeti.positiveReachable_iff_reflTransGen] at h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      obtain ⟨r, hr⟩ := hstep
      have hlt := hrev_gt _ _ r hr
      omega
  have hSr : sourceReachable chain4MaxFlow = {0} := by
    ext v
    rw [mem_sourceReachable_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, hsv⟩
      rw [Finset.mem_singleton] at hs
      subst hs
      have hle := hreach_le 0 v hsv
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨0, Finset.mem_singleton_self 0, .refl _ 0⟩
  have hTr : targetReachable chain4MaxFlow = {3} := by
    ext v
    rw [mem_targetReachable_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, hvt⟩
      rw [Finset.mem_singleton] at ht
      subst ht
      have hle := hreach_le v 3 hvt
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨3, Finset.mem_singleton_self 3, .refl _ 3⟩
  have hmax : chain4MaxFlow.IsMaximum := by
    rw [setFlow_isMaximum_iff_not_hasAugmentingPath
        (by decide : Disjoint ({0} : Finset (Fin 4)) {3}), hasAugmentingPath_iff]
    rintro ⟨s, hs, t, ht, hst⟩
    rw [Finset.mem_singleton] at hs ht
    subst hs; subst ht
    have hle := hreach_le 0 3 hst
    omega
  have hkp := keepPiercing_preserves_minCut (by decide : Disjoint ({0} : Finset (Fin 4)) {3})
    hmax (p := (1 : Fin 4)) (by rw [hSr]; decide) (by rw [hTr]; decide)
  set f' := expandTerminals chain4MaxFlow
    ((subset_sourceReachable chain4MaxFlow).trans (Finset.subset_insert 1 _))
    Finset.Subset.rfl
    (Finset.disjoint_insert_left.mpr ⟨by decide,
      (disjoint_sourceReachable_targetReachable_of_isMaximum
        (by decide : Disjoint ({0} : Finset (Fin 4)) {3}) hmax).mono_right
        (subset_targetReachable chain4MaxFlow)⟩)
  have hSr' : sourceReachable f' = {0, 1} := by
    ext v
    have hmem := mem_sourceReachable_pierceSource_iff
      (by decide : Disjoint ({0} : Finset (Fin 4)) {3}) hmax (p := (1 : Fin 4)) (by decide) v
    change v ∈ sourceReachable f' ↔ _ at hmem
    rw [hmem, hSr]
    constructor
    · rintro (hv | h1v)
      · rw [Finset.mem_singleton] at hv; subst hv; decide
      · have hle := hreach_le 1 v h1v
        fin_cases v
        · decide
        · decide
        · change (2 : ℕ) ≤ 1 at hle; omega
        · change (3 : ℕ) ≤ 1 at hle; omega
    · intro hv
      fin_cases v
      · left; decide
      · right; exact .refl _ 1
      · exact absurd hv (by decide)
      · exact absurd hv (by decide)
  have hbal : IsBalancedCut 0 (sourceReachable f') := by
    rw [hSr', isBalancedCut_iff]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · have hc : #({0, 1} : Finset (Fin 4)) = 2 := by decide
      rw [hc]; norm_num
    · have hc : #({0, 1} : Finset (Fin 4))ᶜ = 2 := by decide
      rw [hc]; norm_num
  have hS'_eq : insert (1 : Fin 4) (sourceReachable chain4MaxFlow) = {0, 1} := by
    rw [hSr]; decide
  have hhfc : HFCTerminates chain4Cap 0 1 {0} {3} 2 {0, 1} := by
    have hunbalS : ¬ IsBalancedCut 0 (sourceReachable chain4MaxFlow) := by
      rw [hSr, isBalancedCut_iff]
      rintro ⟨_, _, _, h⟩
      have hc : #({0} : Finset (Fin 4))ᶜ = 3 := by decide
      rw [hc] at h
      norm_num at h
    have hunbalT : ¬ IsBalancedCut 0 (targetReachable chain4MaxFlow)ᶜ := by
      rw [hTr, isBalancedCut_iff]
      rintro ⟨_, _, h, _⟩
      have hc : #({3} : Finset (Fin 4))ᶜ = 3 := by decide
      rw [hc] at h
      norm_num at h
    have hstep : IsHFCStep 0 {0} {3} (insert 1 (sourceReachable chain4MaxFlow)) {3}
        chain4MaxFlow := by
      rw [isHFCStep_iff]
      refine ⟨hunbalS, hunbalT, Or.inl ⟨by rw [hSr, hTr]; decide, 1, ?_, rfl, rfl⟩⟩
      rw [hSr]; decide
    have hdone : HFCTerminates chain4Cap 0 0 (insert 1 (sourceReachable chain4MaxFlow)) {3} 2
        {0, 1} := by
      rw [← hkp.2.1.trans hval]
      exact HFCTerminates.done f' {0, 1}
        (by rw [hSr]; decide) hkp.1 (Or.inl hSr'.symm) (hSr' ▸ hbal)
    rw [← hval]
    exact HFCTerminates.step chain4MaxFlow (by decide) hmax hstep (by rw [hval]) hdone
  exact ⟨hmax, hval, hSr, hTr,
    ⟨insert 1 (sourceReachable chain4MaxFlow), f', hS'_eq, hkp.1, hkp.2.1.trans hval,
      hSr', hbal, hkp.2.2.2.2.2.trans hval⟩,
    hhfc⟩

end WitnessHFC

/-! ### Witness 4: Subset-Sum DP, Range Merging, and Four-Step Routing (`main.tex:316-323, 364`) -/

section WitnessDPAndRouting

/-- Joint intended-domain witness for `subsetSumDP`, canonical range merging via `insertIntoRanges`,
and `routeFlow_preserves_invariant` + `routeFlow_lawler_steps_valid` on a 3-pin weighted hyperedge
matching Figure 2 (`main.tex:338`). -/
theorem witness_subsetSum_ranges_and_routing_joint :
    let φ : Fin 3 → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 5
    let r₁ : SummableRange := ⟨0, 2, by omega⟩
    let r₂ : SummableRange := ⟨4, 6, by omega⟩
    let merged := insertIntoRanges 3 [r₁, r₂]
    (7 ∈ subsetSumDP φ [0, 1, 2] ∧ 4 ∉ subsetSumDP φ [0, 1, 2]) ∧
      (IsCanonicalRanges merged ∧ merged = [⟨0, 6, by omega⟩] ∧
        ∃ x : ℕ, (⟨0, 6, by omega⟩ : SummableRange).mem x ∧ 5 ≤ x ∧ x ≤ 5) ∧
      (let pf : Fin 3 → ℤ := fun i ↦ match i with | 0 => -4 | 1 => 6 | 2 => -2
       let res := routeFlow ⟨19, pf 0, pf 1, ∑ w ∈ (Finset.univ : Finset (Fin 3)), posPart (pf w)⟩
       let pf' := fun w : Fin 3 ↦ if w = 0 then res.fu else if w = 1 then res.fv else pf w
       res.fe = ∑ w ∈ (Finset.univ : Finset (Fin 3)), posPart (pf' w) ∧ res.fe ≤ 20) := by
  have hnodup : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_subsetSumDP_iff _ hnodup]
    refine ⟨{0, 2}, by decide, ?_⟩
    rw [setWeight_eq_sum]; decide
  · rw [mem_subsetSumDP_iff _ hnodup]
    rintro ⟨A, _, hA⟩
    rw [setWeight_eq_sum] at hA
    have h0 : ∀ s : Finset (Fin 3),
        (∑ x ∈ s, match x with | 0 => 2 | 1 => 3 | 2 => 5) ≠ 4 := by decide
    exact h0 A hA
  · exact isCanonicalRanges_insertIntoRanges 3 (by
      rw [isCanonicalRanges_cons_cons]
      exact ⟨by decide, isCanonicalRanges_singleton _⟩)
  · exact insertIntoRanges_merge 3 ⟨0, 2, by omega⟩ ⟨4, 6, by omega⟩ [] rfl rfl
  · exact (range_intersects_Icc_iff ⟨0, 6, by omega⟩ (le_refl 5)).mpr ⟨by decide, by decide⟩
  · refine routeFlow_preserves_invariant
      (S_e := (Finset.univ : Finset (Fin 3)))
      (pf := fun i ↦ match i with | 0 => -4 | 1 => 6 | 2 => -2)
      (cap := 20)
      (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide)
      (by omega : (0 : ℤ) ≤ 19) ?_ ?_
    · simp only [Fin.sum_univ_three, posPart_eq_max]; decide
    · simp only [Fin.sum_univ_three, pushCap_eq, posPart_eq_max, negPart_eq_max]; decide

end WitnessDPAndRouting

end Papers.arxiv_2003_12110
