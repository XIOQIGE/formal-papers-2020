module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang
   Zhang, Kian-Lee Tan, "Enhancing Balanced Graph Edge Partition with Effective Local Search",
   arXiv:2012.09451, https://arxiv.org/abs/2012.09451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_09451.Blocks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Greedy Local Search Algorithms `RA(C)` and `LS-G` (`arXiv:2012.09451`)

This module formalizes Algorithm 1 (`RA(C)`, `main.tex:306-326`) and Algorithm 2 (`LS-G`,
`main.tex:333-356`) from Section 4 of `arXiv:2012.09451`, establishing well-founded termination,
`α`-balance preservation, and strict/monotone improvement of the replication factor.

## Main definitions

* `Papers.arxiv_2012_09451.greedyMoveAdjList`: greedy movement of incident adjustable edges to
  reachable parts with slack under the balance bound (`main.tex:316-322`).
* `Papers.arxiv_2012_09451.greedyBlockAdjust`: Algorithm 1 (`RA(C)`, `main.tex:306-326`),
  with the repaired edge-count check `|E_j| + |E(C)| ≤ ⌈α |E| / k⌉` and full incident adjustable
  edge set `A_inc(C)`.
* `Papers.arxiv_2012_09451.orderedBlocksOfPart`, `Papers.arxiv_2012_09451.lsGScanBlocks`,
  `Papers.arxiv_2012_09451.lsGLoop`, and `Papers.arxiv_2012_09451.lsG`: Algorithm 2 (`LS-G`,
  `main.tex:333-356`), proved terminating via lexicographic descent on
  `(totalVertexCopies, marked.card)`.

## Main results

* `greedyBlockAdjust_isAlphaBalanced`: `RA(C)` preserves `α`-balance.
* `greedyBlockAdjust_totalVertexCopies_lt` and `greedyBlockAdjust_rf_lt`: every successful `RA(C)`
  strictly decreases total vertex copies and replication factor.
* `lsG_isAlphaBalanced` and `lsG_rf_le`: `LS-G` preserves `α`-balance and never increases `RF`.
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph

section GreedyAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Greedily move each edge in `es` from part `i` to a reachable part `j ≠ i` with strictly fewer
than `bound` edges, returning `none` if any edge cannot be moved (Algorithm 1 lines 7–13,
`main.tex:316-322`). -/
noncomputable def greedyMoveAdjList (i : Fin k) (bound : ℕ) :
    List G.edgeSet → EdgePartition G k → Option (EdgePartition G k)
  | [], Q => some Q
  | e :: rest, Q => by
    classical
    exact match (Finset.univ.filter fun j : Fin k ↦
        j ≠ i ∧ Q.Reachable j e ∧ (Q.partFinset j).card < bound).toList with
      | [] => none
      | j :: _ => greedyMoveAdjList i bound rest (Q.moveEdge e j)

private theorem greedyMoveAdjList_spec {i : Fin k} {bound : ℕ} {es : List G.edgeSet}
    {Q Q' : EdgePartition G k} (hrun : greedyMoveAdjList i bound es Q = some Q')
    (hsrc : ∀ e ∈ es, Q.assign e = i)
    (hnodup : es.Nodup) :
    (∀ l : Fin k, Q'.partVerts l ⊆ Q.partVerts l) ∧
    (∀ e ∈ es, Q'.assign e ≠ i) ∧
    (∀ e : G.edgeSet, e ∉ es → Q'.assign e = Q.assign e) ∧
    (∀ l : Fin k, (Q.partFinset l).card ≤ bound → (Q'.partFinset l).card ≤ bound) := by
  classical
  induction es generalizing Q with
  | nil =>
    simp only [greedyMoveAdjList, Option.some.injEq] at hrun
    subst hrun
    exact ⟨fun _ ↦ Set.Subset.rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ ↦ rfl, fun _ h ↦ h⟩
  | cons e rest ih =>
    simp only [greedyMoveAdjList] at hrun
    generalize hlist : (Finset.univ.filter fun j : Fin k ↦
      j ≠ i ∧ Q.Reachable j e ∧ (Q.partFinset j).card < bound).toList = js at hrun
    cases js with
    | nil => simp at hrun
    | cons j js' =>
      simp only at hrun
      have hj_mem : j ∈ Finset.univ.filter (fun j : Fin k ↦
          j ≠ i ∧ Q.Reachable j e ∧ (Q.partFinset j).card < bound) := by
        rw [← Finset.mem_toList, hlist]
        exact List.mem_cons_self
      rw [Finset.mem_filter] at hj_mem
      obtain ⟨_, hji, hreach, hj_lt⟩ := hj_mem
      obtain ⟨he_not_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
      have hQe : Q.assign e = i := hsrc e List.mem_cons_self
      have hsrc_rest : ∀ e' ∈ rest, (Q.moveEdge e j).assign e' = i := by
        intro e' he'
        have hne : e' ≠ e := fun h ↦ he_not_rest (h ▸ he')
        rw [Q.moveEdge_assign_ne hne j]
        exact hsrc e' (List.mem_cons_of_mem e he')
      obtain ⟨hverts_ih, hmoved_ih, hstay_ih, hbal_ih⟩ := ih hrun hsrc_rest hnodup_rest
      have hverts_step : ∀ l : Fin k, (Q.moveEdge e j).partVerts l ⊆ Q.partVerts l := by
        intro l
        by_cases hlj : l = j
        · subst hlj
          rw [Q.partVerts_moveEdge_eq_of_reachable e hreach]
        · by_cases hli : l = i
          · subst hli
            have := Q.partVerts_moveEdge_subset_source e (hQe.symm ▸ hji)
            rwa [hQe] at this
          · rw [EdgePartition.partVerts_eq_edgeVerts, Q.part_moveEdge_of_ne e (hQe.symm ▸ hli) hlj,
              ← EdgePartition.partVerts_eq_edgeVerts]
      have hbal_step : ∀ l : Fin k, (Q.partFinset l).card ≤ bound →
          ((Q.moveEdge e j).partFinset l).card ≤ bound := by
        intro l hl
        by_cases hlj : l = j
        · subst hlj
          have hsub : (Q.moveEdge e l).partFinset l ⊆ insert (e : Sym2 V) (Q.partFinset l) := by
            intro f hf
            rw [EdgePartition.mem_partFinset, Q.part_moveEdge_target e l] at hf
            rw [Finset.mem_insert, EdgePartition.mem_partFinset]
            exact hf
          calc
            ((Q.moveEdge e l).partFinset l).card ≤ (insert (e : Sym2 V) (Q.partFinset l)).card :=
              Finset.card_le_card hsub
            _ ≤ (Q.partFinset l).card + 1 := Finset.card_insert_le _ _
            _ ≤ bound := hj_lt
        · by_cases hli : l = i
          · subst hli
            have hsub : (Q.moveEdge e j).partFinset l ⊆ Q.partFinset l := by
              intro f hf
              rw [EdgePartition.mem_partFinset] at hf ⊢
              have hsrc_eq := Q.part_moveEdge_source e (hQe.symm ▸ hji)
              rw [hQe] at hsrc_eq
              exact (hsrc_eq ▸ hf).1
            exact le_trans (Finset.card_le_card hsub) hl
          · have heq : (Q.moveEdge e j).partFinset l = Q.partFinset l := by
              ext f
              simp only [EdgePartition.mem_partFinset]
              rw [Q.part_moveEdge_of_ne e (hQe.symm ▸ hli) hlj]
            rw [heq]
            exact hl
      refine ⟨fun l ↦ Set.Subset.trans (hverts_ih l) (hverts_step l), ?_, ?_,
        fun l hl ↦ hbal_ih l (hbal_step l hl)⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf_rest
        · rw [hstay_ih f he_not_rest, Q.moveEdge_assign_self]
          exact hji
        · exact hmoved_ih f hf_rest
      · intro f hf
        have hne : f ≠ e := fun h ↦ hf (h ▸ List.mem_cons_self)
        have hnot_rest : f ∉ rest := fun h ↦ hf (List.mem_cons_of_mem e h)
        rw [hstay_ih f hnot_rest, Q.moveEdge_assign_ne hne j]

/-- Algorithm 1 (`RA(C)`, `main.tex:306-326`): single-block greedy adjustment for a block `C` of
part `E_i` under balance parameter `α`. Uses the repaired edge-count check `|E_j| + |E(C)| ≤ B`
(correcting `|V(C)|` in line 309) and `A_inc(C)` (including chord adjustable edges, clarifying line
298), returning `some P'` on success (`yes`) or `none` on rollback (`no`). For vertex blocks
(`E(C) = ∅`), the block-move step is omitted per `main.tex:304`. -/
noncomputable def greedyBlockAdjust (P : EdgePartition G k) (α : ℝ) (i : Fin k)
    (C : G.Subgraph) : Option (EdgePartition G k) := by
  classical
  let bound := EdgePartition.balanceThreshold G k α
  let Cverts := EdgePartition.subgraphVertsFinset C
  let Cedges := EdgePartition.subgraphEdgesFinset C
  let adjList := (P.adjEdgesIncidentFinset i C).toList
  exact if Cedges = ∅ then
    greedyMoveAdjList i bound adjList P
  else
    let cands : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
      j ≠ i ∧ (P.partFinset j).card + Cedges.card ≤ bound ∧
      (P.partVertsFinset j ∩ Cverts).Nonempty
    if hc : cands.Nonempty then
      let j' := Classical.choose (Finset.exists_max_image cands
        (fun j ↦ (P.partVertsFinset j ∩ Cverts).card) hc)
      let P₁ := P.moveSubgraphEdges C j'
      greedyMoveAdjList i bound adjList P₁
    else
      none

omit [DecidableEq V] in
private theorem moveSubgraphEdges_assign_of_mem_adjList {P : EdgePartition G k} {i j' : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) {e : G.edgeSet}
    (he : e ∈ (P.adjEdgesIncidentFinset i C).toList) :
    (P.moveSubgraphEdges C j').assign e = i := by
  rw [Finset.mem_toList, EdgePartition.mem_adjEdgesIncidentFinset] at he
  have hnotC : (e : Sym2 V) ∉ C.edgeSet :=
    Set.disjoint_right.mp (P.disjoint_block_edgeSet_adjEdgesIncident hC) he
  rw [P.moveSubgraphEdges_assign_of_notMem j' hnotC]
  exact P.assign_eq_of_mem_part ((P.mem_adjEdgesIncident_iff).mp he).1

omit [DecidableEq V] in
private theorem card_partFinset_moveSubgraphEdges_le (P : EdgePartition G k) (C : G.Subgraph)
    (j' l : Fin k) :
    ((P.moveSubgraphEdges C j').partFinset l).card ≤
      (P.partFinset l).card + (EdgePartition.subgraphEdgesFinset C).card := by
  classical
  have hsub : (P.moveSubgraphEdges C j').partFinset l ⊆
      P.partFinset l ∪ (EdgePartition.subgraphEdgesFinset C).image Subtype.val := by
    intro f hf
    obtain ⟨hfG, hfP₁⟩ :=
      ((P.moveSubgraphEdges C j').mem_part_iff).mp
        (((P.moveSubgraphEdges C j').mem_partFinset).mp hf)
    rw [Finset.mem_union, EdgePartition.mem_partFinset, Finset.mem_image]
    by_cases hfC : f ∈ C.edgeSet
    · exact Or.inr ⟨⟨f, hfG⟩, (EdgePartition.mem_subgraphEdgesFinset).mpr hfC, rfl⟩
    · rw [P.moveSubgraphEdges_assign_of_notMem j' hfC] at hfP₁
      exact Or.inl ((P.mem_part_iff).mpr ⟨hfG, hfP₁⟩)
  calc
    ((P.moveSubgraphEdges C j').partFinset l).card
        ≤ (P.partFinset l ∪ (EdgePartition.subgraphEdgesFinset C).image Subtype.val).card :=
      Finset.card_le_card hsub
    _ ≤ (P.partFinset l).card + ((EdgePartition.subgraphEdgesFinset C).image Subtype.val).card :=
      Finset.card_union_le _ _
    _ ≤ (P.partFinset l).card + (EdgePartition.subgraphEdgesFinset C).card := by
      have := Finset.card_image_le (s := EdgePartition.subgraphEdgesFinset C) (f := Subtype.val)
      omega

/-- Algorithm 1 (`RA(C)`) preserves `α`-balance whenever it succeeds (`main.tex:306-326`). -/
theorem greedyBlockAdjust_isAlphaBalanced {P P' : EdgePartition G k} {α : ℝ} {i : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) (hbal : P.IsAlphaBalanced α)
    (hrun : greedyBlockAdjust P α i C = some P') :
    P'.IsAlphaBalanced α := by
  classical
  unfold greedyBlockAdjust at hrun
  dsimp only at hrun
  have hnodup := (P.adjEdgesIncidentFinset i C).nodup_toList
  rw [EdgePartition.isAlphaBalanced_iff] at hbal ⊢
  split_ifs at hrun with hempty hc
  · have hsrc : ∀ e ∈ (P.adjEdgesIncidentFinset i C).toList, P.assign e = i := fun e he ↦ by
      rw [Finset.mem_toList, EdgePartition.mem_adjEdgesIncidentFinset] at he
      exact P.assign_eq_of_mem_part ((P.mem_adjEdgesIncident_iff).mp he).1
    obtain ⟨_, _, _, hbal'⟩ := greedyMoveAdjList_spec hrun hsrc hnodup
    exact fun l ↦ hbal' l (hbal l)
  · set j' := Classical.choose (Finset.exists_max_image _
      (fun j ↦ (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).card) hc)
    have hj'_mem := (Classical.choose_spec (Finset.exists_max_image _
      (fun j ↦ (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).card) hc)).1
    rw [Finset.mem_filter] at hj'_mem
    obtain ⟨_, _, hj'_cap, _⟩ := hj'_mem
    have hP₁_bal : ∀ l : Fin k, ((P.moveSubgraphEdges C j').partFinset l).card ≤
        EdgePartition.balanceThreshold G k α := by
      intro l
      by_cases hlj : l = j'
      · subst l
        exact (card_partFinset_moveSubgraphEdges_le P C j' j').trans hj'_cap
      · have hsub : (P.moveSubgraphEdges C j').partFinset l ⊆ P.partFinset l := by
          intro f hf
          obtain ⟨hfG, hfP₁⟩ := ((P.moveSubgraphEdges C j').mem_part_iff).mp
            (((P.moveSubgraphEdges C j').mem_partFinset).mp hf)
          by_cases hfC : f ∈ C.edgeSet
          · rw [P.moveSubgraphEdges_assign_of_mem j' hfC] at hfP₁
            exact absurd hfP₁.symm hlj
          · rw [P.moveSubgraphEdges_assign_of_notMem j' hfC] at hfP₁
            exact (P.mem_partFinset).mpr ((P.mem_part_iff).mpr ⟨hfG, hfP₁⟩)
        exact le_trans (Finset.card_le_card hsub) (hbal l)
    obtain ⟨_, _, _, hbal'⟩ := greedyMoveAdjList_spec hrun
      (fun e he ↦ moveSubgraphEdges_assign_of_mem_adjList hC he) hnodup
    exact fun l ↦ hbal' l (hP₁_bal l)

/-- Algorithm 1 (`RA(C)`) strictly decreases `totalVertexCopies` whenever it succeeds
(`main.tex:264-265,306-326`). -/
theorem greedyBlockAdjust_totalVertexCopies_lt {P P' : EdgePartition G k} {α : ℝ} {i : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) (hrun : greedyBlockAdjust P α i C = some P') :
    P'.totalVertexCopies < P.totalVertexCopies := by
  classical
  unfold greedyBlockAdjust at hrun
  dsimp only at hrun
  have hnodup := (P.adjEdgesIncidentFinset i C).nodup_toList
  have hCsub : EdgePartition.subgraphVertsFinset C ⊆ P.partVertsFinset i := fun v hv ↦
    (P.mem_partVertsFinset).mpr (hC.verts_subset ((EdgePartition.mem_subgraphVertsFinset).mp hv))
  split_ifs at hrun with hempty hc
  · have hsrc : ∀ e ∈ (P.adjEdgesIncidentFinset i C).toList, P.assign e = i := fun e he ↦ by
      rw [Finset.mem_toList, EdgePartition.mem_adjEdgesIncidentFinset] at he
      exact P.assign_eq_of_mem_part ((P.mem_adjEdgesIncident_iff).mp he).1
    obtain ⟨hverts', hmoved', hstay', _⟩ := greedyMoveAdjList_spec hrun hsrc hnodup
    obtain ⟨v₀, hv₀⟩ := hC.verts_nonempty
    have hv₀_in : v₀ ∈ P.partVertsFinset i := (P.mem_partVertsFinset).mpr (hC.verts_subset hv₀)
    have hv₀_out : v₀ ∉ P'.partVertsFinset i := by
      intro hmem
      obtain ⟨f, hf, hvf⟩ := (P'.mem_partVerts_iff).mp ((P'.mem_partVertsFinset).mp hmem)
      have hfG := P'.mem_edgeSet_of_mem_part hf
      have hfP' := P'.assign_eq_of_mem_part hf
      have hnot_adj : (⟨f, hfG⟩ : G.edgeSet) ∉ (P.adjEdgesIncidentFinset i C).toList :=
        fun h ↦ hmoved' ⟨f, hfG⟩ h hfP'
      have hfP : f ∈ P.part i :=
        (P.mem_part_iff).mpr ⟨hfG, (hstay' ⟨f, hfG⟩ hnot_adj).symm.trans hfP'⟩
      have hor := (P.mem_part_incident_block_iff hC).mp ⟨hfP, v₀, hv₀, hvf⟩
      rcases hor with hfC | hfAdj
      · have hmemC : (⟨f, hfG⟩ : G.edgeSet) ∈ EdgePartition.subgraphEdgesFinset C :=
          (EdgePartition.mem_subgraphEdgesFinset).mpr hfC
        rw [hempty] at hmemC
        exact Finset.notMem_empty _ hmemC
      · exact hnot_adj (Finset.mem_toList.mpr ((P.mem_adjEdgesIncidentFinset i C).mpr hfAdj))
    have hsub_fin : ∀ l : Fin k, P'.partVertsFinset l ⊆ P.partVertsFinset l := fun l v hv ↦
      (P.mem_partVertsFinset).mpr (hverts' l ((P'.mem_partVertsFinset).mp hv))
    have hlt_i : (P'.partVertsFinset i).card < (P.partVertsFinset i).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_fin i, fun h ↦ hv₀_out (h ▸ hv₀_in)⟩)
    rw [EdgePartition.totalVertexCopies_eq_sum, EdgePartition.totalVertexCopies_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ l ∈ Finset.univ.erase i, (P'.partVertsFinset l).card ≤
        ∑ l ∈ Finset.univ.erase i, (P.partVertsFinset l).card :=
      Finset.sum_le_sum fun l _ ↦ Finset.card_le_card (hsub_fin l)
    omega
  · set j' := Classical.choose (Finset.exists_max_image _
      (fun j ↦ (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).card) hc)
    have hj'_mem := (Classical.choose_spec (Finset.exists_max_image _
      (fun j ↦ (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).card) hc)).1
    rw [Finset.mem_filter] at hj'_mem
    obtain ⟨_, hj'i, _, hj'_inter⟩ := hj'_mem
    set P₁ := P.moveSubgraphEdges C j'
    obtain ⟨hverts', hmoved', hstay', _⟩ := greedyMoveAdjList_spec hrun
      (fun e he ↦ moveSubgraphEdges_assign_of_mem_adjList hC he) hnodup
    have hP₁_j'_sub : P₁.partVertsFinset j' ⊆
        P.partVertsFinset j' ∪ EdgePartition.subgraphVertsFinset C := by
      intro v hv
      obtain ⟨f, hf, hvf⟩ := (P₁.mem_partVerts_iff).mp ((P₁.mem_partVertsFinset).mp hv)
      have hfG := P₁.mem_edgeSet_of_mem_part hf
      have hfP₁ := P₁.assign_eq_of_mem_part hf
      rw [Finset.mem_union, EdgePartition.mem_partVertsFinset,
        EdgePartition.mem_subgraphVertsFinset]
      by_cases hfC : f ∈ C.edgeSet
      · right
        rcases f with ⟨a, b⟩
        rw [Subgraph.mem_edgeSet] at hfC
        rw [Sym2.mem_iff] at hvf
        rcases hvf with rfl | rfl
        · exact C.edge_vert hfC
        · exact C.edge_vert hfC.symm
      · left
        rw [P.moveSubgraphEdges_assign_of_notMem j' hfC] at hfP₁
        exact (P.mem_partVerts_iff).mpr ⟨f, (P.mem_part_iff).mpr ⟨hfG, hfP₁⟩, hvf⟩
    have hP₁_other : ∀ l : Fin k, l ≠ j' → P₁.partVertsFinset l ⊆ P.partVertsFinset l := by
      intro l hlj v hv
      obtain ⟨f, hf, hvf⟩ := (P₁.mem_partVerts_iff).mp ((P₁.mem_partVertsFinset).mp hv)
      have hfG := P₁.mem_edgeSet_of_mem_part hf
      have hfP₁ := P₁.assign_eq_of_mem_part hf
      by_cases hfC : f ∈ C.edgeSet
      · rw [P.moveSubgraphEdges_assign_of_mem j' hfC] at hfP₁
        exact absurd hfP₁.symm hlj
      · rw [P.moveSubgraphEdges_assign_of_notMem j' hfC] at hfP₁
        exact (P.mem_partVertsFinset).mpr
          ((P.mem_partVerts_iff).mpr ⟨f, (P.mem_part_iff).mpr ⟨hfG, hfP₁⟩, hvf⟩)
    have hP'_i_sub : P'.partVertsFinset i ⊆
        P.partVertsFinset i \ EdgePartition.subgraphVertsFinset C := by
      intro v hv
      rw [Finset.mem_sdiff]
      refine ⟨hP₁_other i hj'i.symm ((P₁.mem_partVertsFinset).mpr
        (hverts' i ((P'.mem_partVertsFinset).mp hv))), fun hvC ↦ ?_⟩
      rw [EdgePartition.mem_subgraphVertsFinset] at hvC
      obtain ⟨f, hf, hvf⟩ := (P'.mem_partVerts_iff).mp ((P'.mem_partVertsFinset).mp hv)
      have hfG := P'.mem_edgeSet_of_mem_part hf
      have hfP' := P'.assign_eq_of_mem_part hf
      have hnot_adj : (⟨f, hfG⟩ : G.edgeSet) ∉ (P.adjEdgesIncidentFinset i C).toList :=
        fun h ↦ hmoved' ⟨f, hfG⟩ h hfP'
      have hfP₁ : P₁.assign ⟨f, hfG⟩ = i := (hstay' ⟨f, hfG⟩ hnot_adj).symm.trans hfP'
      by_cases hfC : f ∈ C.edgeSet
      · rw [P.moveSubgraphEdges_assign_of_mem j' hfC] at hfP₁
        exact hj'i hfP₁
      · rw [P.moveSubgraphEdges_assign_of_notMem j' hfC] at hfP₁
        have hfP : f ∈ P.part i := (P.mem_part_iff).mpr ⟨hfG, hfP₁⟩
        have hor := (P.mem_part_incident_block_iff hC).mp ⟨hfP, v, hvC, hvf⟩
        rcases hor with hmemC | hmemAdj
        · exact hfC hmemC
        · exact hnot_adj
            (Finset.mem_toList.mpr ((P.mem_adjEdgesIncidentFinset i C).mpr hmemAdj))
    have hP'_j'_sub : P'.partVertsFinset j' ⊆
        P.partVertsFinset j' ∪ EdgePartition.subgraphVertsFinset C :=
      fun v hv ↦ hP₁_j'_sub ((P₁.mem_partVertsFinset).mpr
        (hverts' j' ((P'.mem_partVertsFinset).mp hv)))
    have hcard_i : (P'.partVertsFinset i).card + (EdgePartition.subgraphVertsFinset C).card ≤
        (P.partVertsFinset i).card := by
      have h1 := Finset.card_le_card hP'_i_sub
      rw [Finset.card_sdiff_of_subset hCsub] at h1
      have hle := Finset.card_le_card hCsub
      omega
    have hcard_j' : (P'.partVertsFinset j').card +
        (P.partVertsFinset j' ∩ EdgePartition.subgraphVertsFinset C).card ≤
        (P.partVertsFinset j').card + (EdgePartition.subgraphVertsFinset C).card := by
      have h1 := Finset.card_le_card hP'_j'_sub
      have h2 := Finset.card_union_add_card_inter (P.partVertsFinset j')
        (EdgePartition.subgraphVertsFinset C)
      omega
    have hpos_inter : 0 < (P.partVertsFinset j' ∩ EdgePartition.subgraphVertsFinset C).card :=
      Finset.card_pos.mpr hj'_inter
    have hsum_split : ∀ Q : EdgePartition G k,
        Q.totalVertexCopies = (Q.partVertsFinset i).card + (Q.partVertsFinset j').card +
          ∑ l ∈ (Finset.univ.erase i).erase j', (Q.partVertsFinset l).card := by
      intro Q
      rw [EdgePartition.totalVertexCopies_eq_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj'i, Finset.mem_univ j'⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      omega
    have hrest :
        ∑ l ∈ (Finset.univ.erase i).erase j', (P'.partVertsFinset l).card ≤
        ∑ l ∈ (Finset.univ.erase i).erase j', (P.partVertsFinset l).card := by
      refine Finset.sum_le_sum fun l hl ↦ Finset.card_le_card fun v hv ↦ ?_
      have hlj : l ≠ j' := Finset.ne_of_mem_erase hl
      exact hP₁_other l hlj ((P₁.mem_partVertsFinset).mpr
        (hverts' l ((P'.mem_partVertsFinset).mp hv)))
    rw [hsum_split P', hsum_split P]
    omega

/-- Algorithm 1 (`RA(C)`) strictly decreases the replication factor whenever it succeeds
(`main.tex:306-326`). -/
theorem greedyBlockAdjust_rf_lt [Nonempty V] {P P' : EdgePartition G k} {α : ℝ} {i : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) (hrun : greedyBlockAdjust P α i C = some P') :
    P'.replicationFactor < P.replicationFactor :=
  (EdgePartition.replicationFactor_lt_iff).mpr (greedyBlockAdjust_totalVertexCopies_lt hC hrun)

private theorem greedyMoveAdjList_isSome_of_slack (i : Fin k) (bound : ℕ) :
    ∀ (es : List G.edgeSet) (P : EdgePartition G k),
      es.Nodup →
      (∀ e ∈ es, P.assign e = i) →
      (∀ e ∈ es, ∃ j : Fin k, j ≠ i ∧ P.Reachable j e ∧
        (P.partFinset j).card + es.length ≤ bound) →
      (greedyMoveAdjList i bound es P).isSome
  | [], _, _, _, _ => rfl
  | e :: rest, P, hnodup, hsrc, hslack => by
    classical
    obtain ⟨he_not_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    unfold greedyMoveAdjList
    obtain ⟨j₀, hj₀i, hj₀r, hj₀c⟩ := hslack e List.mem_cons_self
    have hcand : j₀ ∈ Finset.univ.filter fun j : Fin k ↦
        j ≠ i ∧ P.Reachable j e ∧ (P.partFinset j).card < bound := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀i, hj₀r, ?_⟩
      simp only [List.length_cons] at hj₀c
      omega
    generalize hlist : (Finset.univ.filter fun j : Fin k ↦
        j ≠ i ∧ P.Reachable j e ∧ (P.partFinset j).card < bound).toList = js
    cases js with
    | nil =>
      have hmem : j₀ ∈ ([] : List (Fin k)) := hlist ▸ Finset.mem_toList.mpr hcand
      exact absurd hmem List.not_mem_nil
    | cons j' _ =>
      set P' := P.moveEdge e j'
      have hsrc' : ∀ f ∈ rest, P'.assign f = i := by
        intro f hf
        have hne : f ≠ e := fun h ↦ he_not_rest (h ▸ hf)
        rw [P.moveEdge_assign_ne hne]
        exact hsrc f (List.mem_cons_of_mem e hf)
      have hpart_sub : ∀ l : Fin k, l ≠ i → P.part l ⊆ P'.part l := by
        intro l hli f hf
        obtain ⟨hfG, hfP⟩ := (P.mem_part_iff).mp hf
        refine (P'.mem_part_iff).mpr ⟨hfG, ?_⟩
        have hne : (⟨f, hfG⟩ : G.edgeSet) ≠ e := fun h ↦
          hli (hfP.symm.trans ((congrArg P.assign h).trans (hsrc e List.mem_cons_self)))
        rw [P.moveEdge_assign_ne hne]
        exact hfP
      have hcard_le : ∀ l : Fin k, (P'.partFinset l).card ≤ (P.partFinset l).card + 1 := by
        intro l
        have hsub : P'.partFinset l ⊆ P.partFinset l ∪ {e.1} := by
          intro f hf
          obtain ⟨hfG, hfP'⟩ := (P'.mem_part_iff).mp ((P'.mem_partFinset).mp hf)
          rw [Finset.mem_union, EdgePartition.mem_partFinset, Finset.mem_singleton]
          by_cases hfe : f = e.1
          · exact Or.inr hfe
          · left
            have hne : (⟨f, hfG⟩ : G.edgeSet) ≠ e := fun h ↦ hfe (congrArg Subtype.val h)
            rw [P.moveEdge_assign_ne hne] at hfP'
            exact (P.mem_part_iff).mpr ⟨hfG, hfP'⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
      refine greedyMoveAdjList_isSome_of_slack i bound rest P' hnodup_rest hsrc' fun f hf ↦ ?_
      obtain ⟨j, hji, hjr, hjc⟩ := hslack f (List.mem_cons_of_mem e hf)
      refine ⟨j, hji, (P'.reachable_mem_iff).mpr fun v hv ↦ ?_, ?_⟩
      · rw [EdgePartition.partVerts_eq_edgeVerts]
        exact edgeVerts_mono (hpart_sub j hji)
          ((P.partVerts_eq_edgeVerts j) ▸ (P.reachable_mem_iff).mp hjr v hv)
      · have hc' := hcard_le j
        simp only [List.length_cons] at hjc
        omega

/-- Sufficient slack condition guaranteeing that Algorithm 1 (`RA(C)`) succeeds on a non-vertex
block `C` (`main.tex:306-326`). -/
theorem greedyBlockAdjust_isSome_of_slack {P : EdgePartition G k} {α : ℝ} {i : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) (hEne : C.edgeSet.Nonempty)
    (hdest : ∃ j₀ : Fin k, j₀ ≠ i ∧
      (P.partFinset j₀).card + (EdgePartition.subgraphEdgesFinset C).card ≤
        EdgePartition.balanceThreshold G k α ∧
      (P.partVertsFinset j₀ ∩ EdgePartition.subgraphVertsFinset C).Nonempty)
    (hslack : ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident i C →
      ∃ j : Fin k, j ≠ i ∧ P.Reachable j e ∧
        (P.partFinset j).card + (EdgePartition.subgraphEdgesFinset C).card +
          (P.adjEdgesIncidentFinset i C).card ≤
          EdgePartition.balanceThreshold G k α) :
    (greedyBlockAdjust P α i C).isSome := by
  classical
  unfold greedyBlockAdjust
  dsimp only
  have hCedges_ne : EdgePartition.subgraphEdgesFinset C ≠ ∅ := by
    obtain ⟨f, hf⟩ := hEne
    exact Finset.nonempty_iff_ne_empty.mp
      ⟨⟨f, C.edgeSet_subset hf⟩, (EdgePartition.mem_subgraphEdgesFinset).mpr hf⟩
  have hcands : (Finset.univ.filter fun j : Fin k ↦
      j ≠ i ∧ (P.partFinset j).card + (EdgePartition.subgraphEdgesFinset C).card ≤
        EdgePartition.balanceThreshold G k α ∧
      (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).Nonempty).Nonempty := by
    obtain ⟨j₀, hj₀i, hj₀c, hj₀v⟩ := hdest
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀i, hj₀c, hj₀v⟩⟩
  split_ifs with hempty
  · exact absurd hempty hCedges_ne
  · set j' := Classical.choose (Finset.exists_max_image _
      (fun j ↦ (P.partVertsFinset j ∩ EdgePartition.subgraphVertsFinset C).card) hcands)
    set P₁ := P.moveSubgraphEdges C j'
    have hpart_sub : ∀ l : Fin k, l ≠ i → P.part l ⊆ P₁.part l := by
      intro l hli f hf
      obtain ⟨hfG, hfP⟩ := (P.mem_part_iff).mp hf
      refine (P₁.mem_part_iff).mpr ⟨hfG, ?_⟩
      have hfC : f ∉ C.edgeSet := fun hmem ↦
        hli (hfP.symm.trans (P.assign_eq_of_mem_part (hC.edgeSet_subset_part hmem)))
      rw [P.moveSubgraphEdges_assign_of_notMem j' hfC]
      exact hfP
    refine greedyMoveAdjList_isSome_of_slack i (EdgePartition.balanceThreshold G k α)
      (P.adjEdgesIncidentFinset i C).toList P₁ (P.adjEdgesIncidentFinset i C).nodup_toList
      (fun e he ↦ moveSubgraphEdges_assign_of_mem_adjList hC he) fun e he ↦ ?_
    rw [Finset.mem_toList, EdgePartition.mem_adjEdgesIncidentFinset] at he
    obtain ⟨j, hji, hjr, hjc⟩ := hslack e he
    refine ⟨j, hji, (P₁.reachable_mem_iff).mpr fun v hv ↦ ?_, ?_⟩
    · rw [EdgePartition.partVerts_eq_edgeVerts]
      exact edgeVerts_mono (hpart_sub j hji)
        ((P.partVerts_eq_edgeVerts j) ▸ (P.reachable_mem_iff).mp hjr v hv)
    · have hcl : (P₁.partFinset j).card ≤
          (P.partFinset j).card + (EdgePartition.subgraphEdgesFinset C).card :=
        card_partFinset_moveSubgraphEdges_le P C j' j
      rw [Finset.length_toList]
      omega

/-- List of all blocks of part `i` in `P`, sorted by non-decreasing vertex cardinality
(Algorithm 2 line 4, `main.tex:330,342`). -/
noncomputable def orderedBlocksOfPart (P : EdgePartition G k) (i : Fin k) : List G.Subgraph := by
  classical
  let blocks : Finset G.Subgraph :=
    (P.partVertsFinset i).attach.image fun v ↦
      P.blockOfComponent i ((P.blockSubgraph i).coe.connectedComponentMk
        ⟨v.1, (P.blockSubgraph_verts i).symm ▸ (P.mem_partVertsFinset).mp v.2⟩)
  exact blocks.toList.mergeSort fun C₁ C₂ ↦
    decide ((EdgePartition.subgraphVertsFinset C₁).card ≤
      (EdgePartition.subgraphVertsFinset C₂).card)

/-- Single inner `for`-loop pass of Algorithm 2 (`LS-G`, lines 5–8, `main.tex:349-352`) scanning
a list of candidate blocks of part `i`, applying `RA(C)` whenever `C` is still a block of `i`,
and marking all parts changed during each successful move. -/
noncomputable def lsGScanBlocks (α : ℝ) (i : Fin k) :
    List G.Subgraph → EdgePartition G k → Finset (Fin k) → EdgePartition G k × Finset (Fin k)
  | [], P, marked => (P, marked)
  | C :: rest, P, marked => by
    classical
    exact if P.IsBlock i C then
      match greedyBlockAdjust P α i C with
      | none => lsGScanBlocks α i rest P marked
      | some P' =>
        let changed := Finset.univ.filter fun l : Fin k ↦ P'.partFinset l ≠ P.partFinset l
        lsGScanBlocks α i rest P' (marked ∪ changed)
    else
      lsGScanBlocks α i rest P marked

private theorem lsGScanBlocks_spec (α : ℝ) (i : Fin k) (blocks : List G.Subgraph)
    (P : EdgePartition G k) (marked : Finset (Fin k)) :
    let res := lsGScanBlocks α i blocks P marked
    (res.1.totalVertexCopies < P.totalVertexCopies ∨
      (res.1 = P ∧ res.2 = marked)) ∧
    (P.IsAlphaBalanced α → res.1.IsAlphaBalanced α) := by
  classical
  induction blocks generalizing P marked with
  | nil =>
    exact ⟨Or.inr ⟨rfl, rfl⟩, id⟩
  | cons C rest ih =>
    simp only [lsGScanBlocks]
    by_cases hC : P.IsBlock i C
    · simp only [hC, ↓reduceIte]
      cases hrun : greedyBlockAdjust P α i C with
      | none =>
        exact ih P marked
      | some P' =>
        have hlt : P'.totalVertexCopies < P.totalVertexCopies :=
          greedyBlockAdjust_totalVertexCopies_lt hC hrun
        have hbal : P.IsAlphaBalanced α → P'.IsAlphaBalanced α :=
          fun hb ↦ greedyBlockAdjust_isAlphaBalanced hC hb hrun
        obtain ⟨hord_ih, hbal_ih⟩ := ih P'
          (marked ∪ Finset.univ.filter fun l : Fin k ↦ P'.partFinset l ≠ P.partFinset l)
        refine ⟨Or.inl ?_, fun hb ↦ hbal_ih (hbal hb)⟩
        rcases hord_ih with hlt' | ⟨heq', _⟩
        · exact lt_trans hlt' hlt
        · rwa [heq']
    · simp only [hC, ↓reduceIte]
      exact ih P marked

/-- Termination loop for Algorithm 2 (`LS-G`, `main.tex:333-356`), well-founded on the
lexicographic measure `(P.totalVertexCopies, marked.card)`. -/
noncomputable def lsGLoop (α : ℝ) (P : EdgePartition G k) (marked : Finset (Fin k)) :
    EdgePartition G k :=
  if h : marked.Nonempty then
    let i := h.choose
    let marked' := marked.erase i
    let res := lsGScanBlocks α i (orderedBlocksOfPart P i) P marked'
    lsGLoop α res.1 res.2
  else
    P
termination_by (P.totalVertexCopies, marked.card)
decreasing_by
  have hspec := (lsGScanBlocks_spec α h.choose (orderedBlocksOfPart P h.choose) P
    (marked.erase h.choose)).1
  rcases hspec with hlt | ⟨heq, hmeq⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq, hmeq]
    exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem h.choose_spec)

/-- Algorithm 2 (`LS-G`, `main.tex:333-356`): starting with all parts marked `'b'` (`Finset.univ`),
iteratively scans marked parts and applies `RA(C)` to each block until no marked parts remain. -/
noncomputable def lsG (P : EdgePartition G k) (α : ℝ) : EdgePartition G k :=
  lsGLoop α P Finset.univ

private theorem lsGLoop_spec (α : ℝ) (P : EdgePartition G k) (marked : Finset (Fin k)) :
    (lsGLoop α P marked).totalVertexCopies ≤ P.totalVertexCopies ∧
    (P.IsAlphaBalanced α → (lsGLoop α P marked).IsAlphaBalanced α) := by
  unfold lsGLoop
  by_cases h : marked.Nonempty
  · simp only [h, ↓reduceDIte]
    let i := h.choose
    let marked' := marked.erase i
    let res := lsGScanBlocks α i (orderedBlocksOfPart P i) P marked'
    have hspec := lsGScanBlocks_spec α i (orderedBlocksOfPart P i) P marked'
    have hrec := lsGLoop_spec α res.1 res.2
    refine ⟨le_trans hrec.1 ?_, fun hb ↦ hrec.2 (hspec.2 hb)⟩
    rcases hspec.1 with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · rw [heq]
  · simp only [h, ↓reduceDIte]
    exact ⟨le_rfl, id⟩
termination_by (P.totalVertexCopies, marked.card)
decreasing_by
  have hspec := (lsGScanBlocks_spec α h.choose (orderedBlocksOfPart P h.choose) P
    (marked.erase h.choose)).1
  rcases hspec with hlt | ⟨heq, hmeq⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq, hmeq]
    exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem h.choose_spec)

/-- Algorithm 2 (`LS-G`) preserves `α`-balance (`main.tex:333-356`). -/
theorem lsG_isAlphaBalanced {P : EdgePartition G k} {α : ℝ} (hbal : P.IsAlphaBalanced α) :
    (lsG P α).IsAlphaBalanced α :=
  (lsGLoop_spec α P Finset.univ).2 hbal

/-- Algorithm 2 (`LS-G`) never increases the replication factor (`main.tex:333-356`). -/
theorem lsG_rf_le (P : EdgePartition G k) (α : ℝ) :
    (lsG P α).replicationFactor ≤ P.replicationFactor :=
  EdgePartition.replicationFactor_le_of_totalVertexCopies_le
    (lsGLoop_spec α P Finset.univ).1

end GreedyAlgorithms

end Papers.arxiv_2012_09451
