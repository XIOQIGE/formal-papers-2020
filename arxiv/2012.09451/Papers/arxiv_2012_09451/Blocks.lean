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

public import Papers.arxiv_2012_09451.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adjustable-Edge Moves, Block Movement, and Lemma 4.1 (`arXiv:2012.09451`)

This module formalizes the structural properties of adjustable-edge and block moves from Section 3
(`main.tex:254-265`) together with the analysis, counterexamples, and sharp repairs of Lemma 4.1
(`lem_one`, `main.tex:364-379`) from `arXiv:2012.09451`.

## Main results

* `EdgePartition.replicationFactor_moveEdge_le_of_reachable` and
  `EdgePartition.replicationFactor_moveEdge_lt_iff`: moving an adjustable edge to a reachable part
  never increases `RF` and strictly decreases `RF` iff an endpoint has degree `1` in `G[E_i]`
  (`main.tex:254-255`).
* `EdgePartition.replicationFactor_moveEdges_le_of_reachable`: simultaneous moves of adjustable
  edges to initially reachable parts never increase `RF`.
* `EdgePartition.blockMove_totalVertexCopies_le`, `EdgePartition.blockMove_rf_decrease`, and
  `EdgePartition.vertexBlockMove_totalVertexCopies_le`: moving all adjustable edges incident to a
  block `C` to reachable parts and moving `C` to `E_j` reduces `RF` by at least
  `|V(C) ∩ V(E_j)| / |V|` (`main.tex:264-265,304`).
* `EdgePartition.isBlock_moveEdge_iff`, `EdgePartition.lem_one_of_disjoint_verts`,
  `EdgePartition.lem_one_of_reachable`, and `EdgePartition.lem_one_after_block_move`: exact
  characterization and sharp repairs of Lemma 4.1 (`lem_one`, `main.tex:364-379`).
* `lem_one_literal_false_nonvertex`, `lem_one_literal_false_vertex_reachable`, and
  `chord_adjustable_edge_counterexample`: concrete counterexamples documenting the literal
  discrepancies in Lemma 4.1 (`main.tex:364-368`) and crossing-only `A(C)` (`main.tex:298`).
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph

section SingleAndSimultaneousEdgeMoves

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace EdgePartition

/-- Moving an edge `e` to a reachable part `j` does not enlarge `V(E_j)` (`main.tex:254`). -/
theorem partVerts_moveEdge_eq_of_reachable [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet)
    {j : Fin k} (hreach : P.Reachable j e) :
    (P.moveEdge e j).partVerts j = P.partVerts j := by
  ext v
  rw [partVerts_eq_edgeVerts, P.part_moveEdge_target e j, edgeVerts_insert,
    ← partVerts_eq_edgeVerts]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun hv ↦ (P.reachable_mem_iff).mp hreach v hv) id, Or.inr⟩

/-- Moving a set of edges simultaneously to parts that are reachable in `P` does not enlarge
`V(E_l)` for any part `l` (`main.tex:254,409-410`). -/
theorem partVerts_moveEdges_subset_of_reachable (P : EdgePartition G k)
    (target : G.edgeSet → Option (Fin k))
    (hreach : ∀ e j, target e = some j → P.Reachable j e) (l : Fin k) :
    (P.moveEdges target).partVerts l ⊆ P.partVerts l := by
  intro v hv
  obtain ⟨f, hf, hvf⟩ := ((P.moveEdges target).mem_partVerts_iff).mp hv
  obtain ⟨hfG, hassign⟩ := ((P.moveEdges target).mem_part_iff).mp hf
  rw [moveEdges_assign] at hassign
  cases h : target ⟨f, hfG⟩ with
  | none =>
    rw [h, Option.getD_none] at hassign
    exact (P.mem_partVerts_iff).mpr ⟨f, (P.mem_part_iff).mpr ⟨hfG, hassign⟩, hvf⟩
  | some j =>
    rw [h, Option.getD_some] at hassign
    subst hassign
    exact (P.reachable_mem_iff).mp (hreach ⟨f, hfG⟩ j h) v hvf

/-- If `target` only moves edges out of part `i` to reachable parts `j ≠ i`, then every other
part `l ≠ i` keeps the exact same vertex set `V(E_l)`. -/
theorem partVerts_moveEdges_eq_of_source (P : EdgePartition G k) {i : Fin k}
    (target : G.edgeSet → Option (Fin k))
    (hsrc : ∀ e j, target e = some j → P.assign e = i ∧ j ≠ i)
    (hreach : ∀ e j, target e = some j → P.Reachable j e) {l : Fin k} (hl : l ≠ i) :
    (P.moveEdges target).partVerts l = P.partVerts l := by
  apply Set.Subset.antisymm (P.partVerts_moveEdges_subset_of_reachable target hreach l)
  intro v hv
  obtain ⟨f, hf, hvf⟩ := (P.mem_partVerts_iff).mp hv
  obtain ⟨hfG, hassign⟩ := (P.mem_part_iff).mp hf
  refine (EdgePartition.mem_partVerts_iff _).mpr ⟨f, (EdgePartition.mem_part_iff _).mpr ⟨hfG, ?_⟩,
    hvf⟩
  rw [moveEdges_assign]
  cases h : target ⟨f, hfG⟩ with
  | none => simpa using hassign
  | some j =>
    exact absurd ((hsrc ⟨f, hfG⟩ j h).1.symm.trans hassign) hl.symm

end EdgePartition

section FiniteMoveLemmas

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

namespace EdgePartition

/-- Moving a single edge to a reachable part never increases `totalVertexCopies`. -/
theorem totalVertexCopies_moveEdge_le_of_reachable (P : EdgePartition G k) (e : G.edgeSet)
    {j : Fin k} (hreach : P.Reachable j e) :
    (P.moveEdge e j).totalVertexCopies ≤ P.totalVertexCopies := by
  apply totalVertexCopies_mono
  intro l
  apply Finset.card_le_card
  intro v hv
  rw [mem_partVertsFinset] at hv ⊢
  by_cases hlj : l = j
  · subst hlj
    rwa [P.partVerts_moveEdge_eq_of_reachable e hreach] at hv
  · by_cases hls : l = P.assign e
    · subst hls
      exact P.partVerts_moveEdge_subset_source e (Ne.symm hlj) hv
    · rwa [partVerts_eq_edgeVerts, P.part_moveEdge_of_ne e hls hlj,
        ← partVerts_eq_edgeVerts] at hv

/-- Moving an adjustable edge to a reachable part never increases `RF` (`main.tex:254`). -/
theorem replicationFactor_moveEdge_le_of_reachable (P : EdgePartition G k) (e : G.edgeSet)
    {j : Fin k} (hreach : P.Reachable j e) :
    (P.moveEdge e j).replicationFactor ≤ P.replicationFactor :=
  replicationFactor_le_of_totalVertexCopies_le
    (P.totalVertexCopies_moveEdge_le_of_reachable e hreach)

/-- Moving an edge `e ∈ E_i` to a reachable part `E_j` (`j ≠ i`) strictly decreases
`totalVertexCopies` iff at least one endpoint of `e` disappears from `V(E_i)`, i.e., has degree `1`
in `G[E_i]` (`main.tex:255`). -/
theorem totalVertexCopies_moveEdge_lt_iff (P : EdgePartition G k) (e : G.edgeSet) {j : Fin k}
    (hj : j ≠ P.assign e) (hreach : P.Reachable j e) :
    (P.moveEdge e j).totalVertexCopies < P.totalVertexCopies ↔
      ∃ v ∈ (e : Sym2 V), ∀ f ∈ P.part (P.assign e), v ∈ f → f = (e : Sym2 V) := by
  have hsub : ∀ l : Fin k, (P.moveEdge e j).partVertsFinset l ⊆ P.partVertsFinset l := by
    intro l v hv
    rw [mem_partVertsFinset] at hv ⊢
    by_cases hlj : l = j
    · subst hlj
      rwa [P.partVerts_moveEdge_eq_of_reachable e hreach] at hv
    · by_cases hls : l = P.assign e
      · subst hls
        exact P.partVerts_moveEdge_subset_source e hj hv
      · rwa [partVerts_eq_edgeVerts, P.part_moveEdge_of_ne e hls hlj,
          ← partVerts_eq_edgeVerts] at hv
  have heq_ne : ∀ l : Fin k, l ≠ P.assign e →
      (P.moveEdge e j).partVertsFinset l = P.partVertsFinset l := by
    intro l hl
    ext v
    simp only [mem_partVertsFinset]
    by_cases hlj : l = j
    · subst hlj
      rw [P.partVerts_moveEdge_eq_of_reachable e hreach]
    · rw [partVerts_eq_edgeVerts, P.part_moveEdge_of_ne e hl hlj, ← partVerts_eq_edgeVerts]
  have hsum_diff : (P.moveEdge e j).totalVertexCopies < P.totalVertexCopies ↔
      ((P.moveEdge e j).partVertsFinset (P.assign e)).card <
        (P.partVertsFinset (P.assign e)).card := by
    rw [totalVertexCopies_eq_sum, totalVertexCopies_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (P.assign e)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (P.assign e))]
    have hrest :
        ∑ x ∈ Finset.univ.erase (P.assign e), ((P.moveEdge e j).partVertsFinset x).card =
        ∑ x ∈ Finset.univ.erase (P.assign e), (P.partVertsFinset x).card := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [heq_ne l (Finset.ne_of_mem_erase hl)]
    rw [hrest]
    omega
  rw [hsum_diff]
  constructor
  · intro hlt
    have hne : (P.moveEdge e j).partVertsFinset (P.assign e) ≠ P.partVertsFinset (P.assign e) :=
      fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hssub : (P.moveEdge e j).partVertsFinset (P.assign e) ⊂ P.partVertsFinset (P.assign e) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub (P.assign e), hne⟩
    obtain ⟨v, hvP, hvNot⟩ := Finset.exists_of_ssubset hssub
    rw [mem_partVertsFinset, mem_partVerts_iff] at hvP hvNot
    obtain ⟨f, hf, hvf⟩ := hvP
    have hfe : f = (e : Sym2 V) := by
      by_contra hne_f
      refine hvNot ⟨f, ?_, hvf⟩
      rw [P.part_moveEdge_source e hj]
      exact ⟨hf, hne_f⟩
    subst hfe
    refine ⟨v, hvf, fun f' hf' hvf' ↦ ?_⟩
    by_contra hne_f'
    refine hvNot ⟨f', ?_, hvf'⟩
    rw [P.part_moveEdge_source e hj]
    exact ⟨hf', hne_f'⟩
  · rintro ⟨v, hve, huniq⟩
    have hvP : v ∈ P.partVertsFinset (P.assign e) := by
      rw [mem_partVertsFinset, mem_partVerts_iff]
      exact ⟨e, P.mem_part_assign e, hve⟩
    have hvNot : v ∉ (P.moveEdge e j).partVertsFinset (P.assign e) := by
      intro hmem
      rw [mem_partVertsFinset, mem_partVerts_iff] at hmem
      obtain ⟨f, hf, hvf⟩ := hmem
      rw [P.part_moveEdge_source e hj] at hf
      exact hf.2 (huniq f hf.1 hvf)
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub (P.assign e), fun heq ↦ hvNot (heq ▸ hvP)⟩)

/-- Moving an adjustable edge `e ∈ E_i` to a reachable part `E_j` (`j ≠ i`) strictly decreases
`RF` iff an endpoint of `e` has degree `1` in `G[E_i]` (`main.tex:255`). -/
theorem replicationFactor_moveEdge_lt_iff [Nonempty V] (P : EdgePartition G k) (e : G.edgeSet)
    {j : Fin k} (hj : j ≠ P.assign e) (hreach : P.Reachable j e) :
    (P.moveEdge e j).replicationFactor < P.replicationFactor ↔
      ∃ v ∈ (e : Sym2 V), ∀ f ∈ P.part (P.assign e), v ∈ f → f = (e : Sym2 V) := by
  rw [replicationFactor_lt_iff]
  exact P.totalVertexCopies_moveEdge_lt_iff e hj hreach

/-- Simultaneously moving adjustable edges to initially reachable parts never increases
`totalVertexCopies`. -/
theorem totalVertexCopies_moveEdges_le_of_reachable (P : EdgePartition G k)
    (target : G.edgeSet → Option (Fin k))
    (hreach : ∀ e j, target e = some j → P.Reachable j e) :
    (P.moveEdges target).totalVertexCopies ≤ P.totalVertexCopies := by
  apply totalVertexCopies_mono
  intro l
  apply Finset.card_le_card
  intro v hv
  rw [mem_partVertsFinset] at hv ⊢
  exact P.partVerts_moveEdges_subset_of_reachable target hreach l hv

/-- Simultaneously moving adjustable edges to initially reachable parts never increases `RF`
(`main.tex:264,409-410`). -/
theorem replicationFactor_moveEdges_le_of_reachable (P : EdgePartition G k)
    (target : G.edgeSet → Option (Fin k))
    (hreach : ∀ e j, target e = some j → P.Reachable j e) :
    (P.moveEdges target).replicationFactor ≤ P.replicationFactor :=
  replicationFactor_le_of_totalVertexCopies_le
    (P.totalVertexCopies_moveEdges_le_of_reachable target hreach)

/-- Block-movement decrease in total vertex copies (`main.tex:264-265`): if all adjustable edges
incident on a block `C` of `E_i` are moved out of `E_i` to reachable parts and all edges of `C`
are moved to `E_j` (`j ≠ i`), then total vertex copies decrease by at least `|V(C) ∩ V(E_j)|`. -/
theorem blockMove_totalVertexCopies_le (P : EdgePartition G k) {i j : Fin k} (hij : j ≠ i)
    {C : G.Subgraph} (hC : P.IsBlock i C)
    (adjTarget : G.edgeSet → Option (Fin k))
    (hadj_dom : ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident i C ↔
      (adjTarget e).isSome)
    (hadj_ne : ∀ e r, adjTarget e = some r → r ≠ i)
    (hadj_reach : ∀ e r, adjTarget e = some r → P.Reachable r e) :
    ((P.moveEdges adjTarget).moveSubgraphEdges C j).totalVertexCopies +
      (subgraphVertsFinset C ∩ P.partVertsFinset j).card ≤ P.totalVertexCopies := by
  classical
  set P₁ := P.moveEdges adjTarget
  set P₂ := P₁.moveSubgraphEdges C j
  set Cverts := subgraphVertsFinset C
  have hCsub : Cverts ⊆ P.partVertsFinset i := by
    intro v hv
    rw [mem_subgraphVertsFinset] at hv
    exact (P.mem_partVertsFinset).mpr (hC.verts_subset hv)
  have hP₁_ne : ∀ l : Fin k, l ≠ i → P₁.partVerts l = P.partVerts l := by
    intro l hl
    refine P.partVerts_moveEdges_eq_of_source adjTarget (fun e r hr ↦ ?_) hadj_reach hl
    have hmem : (e : Sym2 V) ∈ P.adjEdgesIncident i C :=
      (hadj_dom e).mpr (by simp [hr])
    exact ⟨P.assign_eq_of_mem_part ((P.mem_adjEdgesIncident_iff).mp hmem).1, hadj_ne e r hr⟩
  have hP₂_i_sub : P₂.partVertsFinset i ⊆ P.partVertsFinset i \ Cverts := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := (P₂.mem_partVerts_iff).mp ((P₂.mem_partVertsFinset).mp hv)
    obtain ⟨hfG, hfP₂⟩ := (P₂.mem_part_iff).mp hf
    by_cases hfC : f ∈ C.edgeSet
    · rw [P₁.moveSubgraphEdges_assign_of_mem j hfC] at hfP₂
      exact absurd hfP₂ hij
    · rw [P₁.moveSubgraphEdges_assign_of_notMem j hfC, moveEdges_assign] at hfP₂
      cases htar : adjTarget ⟨f, hfG⟩ with
      | some r =>
        rw [htar, Option.getD_some] at hfP₂
        exact absurd hfP₂ (hadj_ne ⟨f, hfG⟩ r htar)
      | none =>
        rw [htar, Option.getD_none] at hfP₂
        have hfP : f ∈ P.part i := (P.mem_part_iff).mpr ⟨hfG, hfP₂⟩
        rw [Finset.mem_sdiff, mem_partVertsFinset, mem_subgraphVertsFinset]
        refine ⟨(P.mem_partVerts_iff).mpr ⟨f, hfP, hvf⟩, fun hvC ↦ ?_⟩
        have hor := (P.mem_part_incident_block_iff hC).mp ⟨hfP, v, hvC, hvf⟩
        rcases hor with hmemC | hmemAdj
        · exact hfC hmemC
        · have hsome := (hadj_dom ⟨f, hfG⟩).mp hmemAdj
          rw [htar] at hsome
          simp at hsome
  have hP₂_j_sub : P₂.partVertsFinset j ⊆ P.partVertsFinset j ∪ Cverts := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := (P₂.mem_partVerts_iff).mp ((P₂.mem_partVertsFinset).mp hv)
    obtain ⟨hfG, hfP₂⟩ := (P₂.mem_part_iff).mp hf
    rw [Finset.mem_union, mem_partVertsFinset, mem_subgraphVertsFinset]
    by_cases hfC : f ∈ C.edgeSet
    · right
      rcases f with ⟨a, b⟩
      rw [Subgraph.mem_edgeSet] at hfC
      rw [Sym2.mem_iff] at hvf
      rcases hvf with rfl | rfl
      · exact C.edge_vert hfC
      · exact C.edge_vert hfC.symm
    · left
      rw [P₁.moveSubgraphEdges_assign_of_notMem j hfC] at hfP₂
      rw [← hP₁_ne j hij]
      exact (P₁.mem_partVerts_iff).mpr ⟨f, (P₁.mem_part_iff).mpr ⟨hfG, hfP₂⟩, hvf⟩
  have hP₂_other : ∀ l : Fin k, l ≠ i → l ≠ j → P₂.partVertsFinset l ⊆ P.partVertsFinset l := by
    intro l hli hlj v hv
    obtain ⟨f, hf, hvf⟩ := (P₂.mem_partVerts_iff).mp ((P₂.mem_partVertsFinset).mp hv)
    obtain ⟨hfG, hfP₂⟩ := (P₂.mem_part_iff).mp hf
    by_cases hfC : f ∈ C.edgeSet
    · rw [P₁.moveSubgraphEdges_assign_of_mem j hfC] at hfP₂
      exact absurd hfP₂.symm hlj
    · rw [P₁.moveSubgraphEdges_assign_of_notMem j hfC] at hfP₂
      rw [mem_partVertsFinset, ← hP₁_ne l hli]
      exact (P₁.mem_partVerts_iff).mpr ⟨f, (P₁.mem_part_iff).mpr ⟨hfG, hfP₂⟩, hvf⟩
  have hcard_i : (P₂.partVertsFinset i).card + Cverts.card ≤ (P.partVertsFinset i).card := by
    have h1 := Finset.card_le_card hP₂_i_sub
    rw [Finset.card_sdiff_of_subset hCsub] at h1
    have hle := Finset.card_le_card hCsub
    omega
  have hcard_j : (P₂.partVertsFinset j).card + (Cverts ∩ P.partVertsFinset j).card ≤
      (P.partVertsFinset j).card + Cverts.card := by
    have h1 := Finset.card_le_card hP₂_j_sub
    have h2 := Finset.card_union_add_card_inter (P.partVertsFinset j) Cverts
    rw [Finset.inter_comm] at h2
    omega
  have hsum_split : ∀ Q : EdgePartition G k,
      Q.totalVertexCopies = (Q.partVertsFinset i).card + (Q.partVertsFinset j).card +
        ∑ l ∈ (Finset.univ.erase i).erase j, (Q.partVertsFinset l).card := by
    intro Q
    rw [totalVertexCopies_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    omega
  have hrest_le :
      ∑ l ∈ (Finset.univ.erase i).erase j, (P₂.partVertsFinset l).card ≤
      ∑ l ∈ (Finset.univ.erase i).erase j, (P.partVertsFinset l).card := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    exact Finset.card_le_card (hP₂_other l hli hlj)
  rw [hsum_split P₂, hsum_split P]
  omega

/-- Replication-factor reduction for moving a block `C` and its incident adjustable edges
(`main.tex:264-265`): `RF(P₂) ≤ RF(P) - |V(C) ∩ V(E_j)| / |V|`. -/
theorem blockMove_rf_decrease [Nonempty V] (P : EdgePartition G k) {i j : Fin k} (hij : j ≠ i)
    {C : G.Subgraph} (hC : P.IsBlock i C)
    (adjTarget : G.edgeSet → Option (Fin k))
    (hadj_dom : ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident i C ↔
      (adjTarget e).isSome)
    (hadj_ne : ∀ e r, adjTarget e = some r → r ≠ i)
    (hadj_reach : ∀ e r, adjTarget e = some r → P.Reachable r e) :
    ((P.moveEdges adjTarget).moveSubgraphEdges C j).replicationFactor +
      ((subgraphVertsFinset C ∩ P.partVertsFinset j).card : ℝ) / (Fintype.card V : ℝ) ≤
      P.replicationFactor := by
  have hnat := P.blockMove_totalVertexCopies_le hij hC adjTarget hadj_dom hadj_ne hadj_reach
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [replicationFactor_eq_div, replicationFactor_eq_div, ← add_div,
    div_le_div_iff_of_pos_right hpos]
  exact_mod_cast hnat

/-- Vertex-block adjustment (`main.tex:304`): removing all incident adjustable edges of a vertex
block `C` to reachable parts strictly reduces total vertex copies by at least `1` without needing
a destination part for `C`. -/
theorem vertexBlockMove_totalVertexCopies_le (P : EdgePartition G k) {i : Fin k}
    {C : G.Subgraph} (hC : P.IsVertexBlock i C)
    (adjTarget : G.edgeSet → Option (Fin k))
    (hadj_dom : ∀ e : G.edgeSet, (e : Sym2 V) ∈ P.adjEdgesIncident i C ↔
      (adjTarget e).isSome)
    (hadj_ne : ∀ e r, adjTarget e = some r → r ≠ i)
    (hadj_reach : ∀ e r, adjTarget e = some r → P.Reachable r e) :
    (P.moveEdges adjTarget).totalVertexCopies + 1 ≤ P.totalVertexCopies := by
  classical
  set P₁ := P.moveEdges adjTarget
  obtain ⟨v₀, hv₀⟩ := hC.isBlock.verts_nonempty
  have hempty : C.edgeSet = ∅ := (P.isVertexBlock_iff_edgeSet_empty hC.isBlock).mp hC
  have hv₀_in : v₀ ∈ P.partVertsFinset i :=
    (P.mem_partVertsFinset).mpr (hC.isBlock.verts_subset hv₀)
  have hv₀_out : v₀ ∉ P₁.partVertsFinset i := by
    intro hmem
    obtain ⟨f, hf, hvf⟩ := (P₁.mem_partVerts_iff).mp ((P₁.mem_partVertsFinset).mp hmem)
    obtain ⟨hfG, hassign⟩ := (P₁.mem_part_iff).mp hf
    rw [moveEdges_assign] at hassign
    cases htar : adjTarget ⟨f, hfG⟩ with
    | some r =>
      rw [htar, Option.getD_some] at hassign
      exact hadj_ne ⟨f, hfG⟩ r htar hassign
    | none =>
      rw [htar, Option.getD_none] at hassign
      have hfP : f ∈ P.part i := (P.mem_part_iff).mpr ⟨hfG, hassign⟩
      have hor := (P.mem_part_incident_block_iff hC.isBlock).mp ⟨hfP, v₀, hv₀, hvf⟩
      rcases hor with hCedge | hAdj
      · rw [hempty] at hCedge
        exact hCedge.elim
      · have hsome := (hadj_dom ⟨f, hfG⟩).mp hAdj
        rw [htar] at hsome
        simp at hsome
  have hsub : ∀ l : Fin k, P₁.partVertsFinset l ⊆ P.partVertsFinset l := fun l v hv ↦
    (P.mem_partVertsFinset).mpr
      (P.partVerts_moveEdges_subset_of_reachable adjTarget hadj_reach l
        ((P₁.mem_partVertsFinset).mp hv))
  have hlt_i : (P₁.partVertsFinset i).card < (P.partVertsFinset i).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub i, fun h ↦ hv₀_out (h ▸ hv₀_in)⟩)
  rw [totalVertexCopies_eq_sum, totalVertexCopies_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ l ∈ Finset.univ.erase i, (P₁.partVertsFinset l).card ≤
      ∑ l ∈ Finset.univ.erase i, (P.partVertsFinset l).card :=
    Finset.sum_le_sum fun l _ ↦ Finset.card_le_card (hsub l)
  omega

end EdgePartition

end FiniteMoveLemmas

end SingleAndSimultaneousEdgeMoves

section LemmaOneAnalysis

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace EdgePartition

/-- Exact characterization of when a block `C` in `E_i` remains a block in `E'_i` after moving an
edge `e ∈ E_i \ E(C)` to `E_j` (`j ≠ i`), sharpening Lemma 4.1 (`lem_one`, `main.tex:364-376`). -/
theorem isBlock_moveEdge_iff [DecidableEq V] (P : EdgePartition G k) {i j : Fin k} (hij : j ≠ i)
    {C : G.Subgraph} (hC : P.IsBlock i C) (e : G.edgeSet) (he : (e : Sym2 V) ∈ P.part i)
    (heC : (e : Sym2 V) ∉ C.edgeSet) :
    (P.moveEdge e j).IsBlock i C ↔
      C.verts ⊆ (P.moveEdge e j).partVerts i ∧
        ∀ f ∈ C.edgeSet, ¬ (P.moveEdge e j).Reachable j f := by
  set P' := P.moveEdge e j
  have hass : P.assign e = i := P.assign_eq_of_mem_part he
  have hsub_block : P'.blockSubgraph i ≤ P.blockSubgraph i := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [blockSubgraph_verts] at hv ⊢
      have := P.partVerts_moveEdge_subset_source e (hass.symm ▸ hij)
      rw [hass] at this
      exact this hv
    · intro u v huv
      rw [blockSubgraph_adj] at huv ⊢
      have hsrc := P.part_moveEdge_source e (hass.symm ▸ hij)
      rw [hass] at hsrc
      have hmemP : s(u, v) ∈ P.part i := (hsrc ▸ huv.1).1
      refine ⟨hmemP, fun hadjP ↦ huv.2 ?_⟩
      obtain ⟨l, hli, hreachP⟩ := (P.isAdjustable_iff hmemP).mp hadjP
      refine (P'.isAdjustable_iff huv.1).mpr ⟨l, hli, (P'.reachable_mem_iff).mpr fun x hx ↦ ?_⟩
      have hsub_l := P.partVerts_subset_moveEdge_of_ne_source e (j := j) (hass.symm ▸ hli)
      exact hsub_l ((P.reachable_mem_iff).mp hreachP x hx)
  constructor
  · intro hC'
    refine ⟨hC'.verts_subset, fun f hf hreach ↦ ?_⟩
    have hfP' : f ∈ P'.part i := hC'.edgeSet_subset_part hf
    have hadj : P'.IsAdjustable f := (P'.isAdjustable_iff hfP').mpr ⟨j, hij, hreach⟩
    exact hC'.not_isAdjustable_of_mem_edgeSet hf hadj
  · rintro ⟨hverts, hnotreach⟩
    have hCle : C ≤ P'.blockSubgraph i := by
      refine ⟨(P'.blockSubgraph_verts i).symm ▸ hverts, fun {u v} huv ↦ ?_⟩
      rw [blockSubgraph_adj]
      have hfC : s(u, v) ∈ C.edgeSet := huv
      have hfP : s(u, v) ∈ P.part i := hC.edgeSet_subset_part hfC
      have hne : s(u, v) ≠ (e : Sym2 V) := fun h ↦ heC (h ▸ hfC)
      have hfP' : s(u, v) ∈ P'.part i := by
        have hsrc := P.part_moveEdge_source e (hass.symm ▸ hij)
        rw [hass] at hsrc
        exact hsrc.symm ▸ ⟨hfP, hne⟩
      refine ⟨hfP', fun hadj' ↦ ?_⟩
      obtain ⟨l, hli, hreach'⟩ := (P'.isAdjustable_iff hfP').mp hadj'
      by_cases hlj : l = j
      · subst hlj
        exact hnotreach s(u, v) hfC hreach'
      · have heq_l : P'.part l = P.part l := P.part_moveEdge_of_ne e (hass.symm ▸ hli) hlj
        have hreachP : P.Reachable l s(u, v) := (P.reachable_mem_iff).mpr fun x hx ↦ by
          have := (P'.reachable_mem_iff).mp hreach' x hx
          rwa [partVerts_eq_edgeVerts, heq_l, ← partVerts_eq_edgeVerts] at this
        have hadjP : P.IsAdjustable s(u, v) := (P.isAdjustable_iff hfP).mpr ⟨l, hli, hreachP⟩
        exact hC.not_isAdjustable_of_mem_edgeSet hfC hadjP
    rw [isBlock_iff]
    refine ⟨⟨hCle, hC.connected⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
    exact ((P.isBlock_iff i C).mp hC).le_of_ge ⟨le_trans hKsub hsub_block, hKconn⟩ hCK

/-- Repaired Lemma 4.1 (`lem_one`, `main.tex:364-376`), non-incident edge form: if an edge
`e ∈ E_i` is not incident to any vertex of a block `C` in `E_i`, then after moving `e` to any
other part `E_j` (`j ≠ i`), `C` is still a block in `E'_i`. -/
theorem lem_one_of_disjoint_verts [DecidableEq V] (P : EdgePartition G k) {i j : Fin k}
    (hij : j ≠ i) {C : G.Subgraph} (hC : P.IsBlock i C) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ P.part i) (hdisj : ∀ v ∈ (e : Sym2 V), v ∉ C.verts) :
    (P.moveEdge e j).IsBlock i C := by
  have hass : P.assign e = i := P.assign_eq_of_mem_part he
  have heC : (e : Sym2 V) ∉ C.edgeSet := by
    intro hmem
    rcases e with ⟨⟨a, b⟩, _⟩
    exact hdisj a (Sym2.mem_mk_left a b) (C.edge_vert hmem)
  rw [P.isBlock_moveEdge_iff hij hC e he heC]
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨f, hf, hvf⟩ := (P.mem_partVerts_iff).mp (hC.verts_subset hv)
    have hne : f ≠ (e : Sym2 V) := fun h ↦ hdisj v (h ▸ hvf) hv
    have hsrc := P.part_moveEdge_source e (hass.symm ▸ hij)
    rw [hass] at hsrc
    exact (EdgePartition.mem_partVerts_iff _).mpr ⟨f, hsrc.symm ▸ ⟨hf, hne⟩, hvf⟩
  · intro f hf hreach'
    have hfP : f ∈ P.part i := hC.edgeSet_subset_part hf
    have hreachP : P.Reachable j f := by
      refine (P.reachable_mem_iff).mpr fun x hx ↦ ?_
      have hx' := ((P.moveEdge e j).reachable_mem_iff).mp hreach' x hx
      rw [partVerts_eq_edgeVerts, P.part_moveEdge_target e j, edgeVerts_insert] at hx'
      rcases hx' with hxe | hxj
      · rcases f with ⟨a, b⟩
        rw [Subgraph.mem_edgeSet] at hf
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact absurd (C.edge_vert hf) (hdisj x hxe)
        · exact absurd (C.edge_vert hf.symm) (hdisj x hxe)
      · exact (P.partVerts_eq_edgeVerts j).symm ▸ hxj
    exact hC.not_isAdjustable_of_mem_edgeSet hf ((P.isAdjustable_iff hfP).mpr ⟨j, hij, hreachP⟩)

/-- Repaired Lemma 4.1 (`lem_one`, `main.tex:364-376`), reachable-move form: if `E_j` (`j ≠ i`) is
reachable for `e ∈ E_i \ E(C)` and either `C` has at least one edge (non-vertex block) or
`V(C) ⊆ V(E'_i)`, then after moving `e` to `E_j`, `C` is still a block in `E'_i`. -/
theorem lem_one_of_reachable [DecidableEq V] (P : EdgePartition G k) {i j : Fin k}
    (hij : j ≠ i) {C : G.Subgraph} (hC : P.IsBlock i C) (e : G.edgeSet)
    (he : (e : Sym2 V) ∈ P.part i) (heC : (e : Sym2 V) ∉ C.edgeSet)
    (hreach : P.Reachable j e)
    (hsurv : C.edgeSet.Nonempty ∨ C.verts ⊆ (P.moveEdge e j).partVerts i) :
    (P.moveEdge e j).IsBlock i C := by
  have hass : P.assign e = i := P.assign_eq_of_mem_part he
  rw [P.isBlock_moveEdge_iff hij hC e he heC]
  refine ⟨?_, ?_⟩
  · rcases hsurv with ⟨f₀, hf₀⟩ | hsub
    · intro v hv
      rcases f₀ with ⟨a, b⟩
      rw [Subgraph.mem_edgeSet] at hf₀
      have hconn : C.coe.Reachable ⟨v, hv⟩ ⟨a, C.edge_vert hf₀⟩ :=
        hC.connected.coe ⟨v, hv⟩ ⟨a, C.edge_vert hf₀⟩
      obtain ⟨w⟩ := hconn
      have hsrc := P.part_moveEdge_source e (hass.symm ▸ hij)
      rw [hass] at hsrc
      cases w with
      | nil =>
        have hne : s(v, b) ≠ (e : Sym2 V) := fun h ↦ heC (h ▸ hf₀)
        exact (EdgePartition.mem_partVerts_iff _).mpr
          ⟨s(v, b), hsrc.symm ▸ ⟨hC.edgeSet_subset_part hf₀, hne⟩, Sym2.mem_mk_left v b⟩
      | @cons _ u _ hadj _ =>
        have hne : s(v, u.1) ≠ (e : Sym2 V) := fun h ↦ heC (h ▸ hadj)
        exact (EdgePartition.mem_partVerts_iff _).mpr
          ⟨s(v, u.1), hsrc.symm ▸ ⟨hC.edgeSet_subset_part hadj, hne⟩, Sym2.mem_mk_left v u.1⟩
    · exact hsub
  · intro f hf hreach'
    have hreachP : P.Reachable j f := (P.reachable_mem_iff).mpr fun x hx ↦ by
      have := ((P.moveEdge e j).reachable_mem_iff).mp hreach' x hx
      rwa [P.partVerts_moveEdge_eq_of_reachable e hreach] at this
    exact hC.not_isAdjustable_of_mem_edgeSet hf
      ((P.isAdjustable_iff (hC.edgeSet_subset_part hf)).mpr ⟨j, hij, hreachP⟩)

/-- Consequence of Lemma 4.1 (`main.tex:377-379`): after moving a block `C₀` to another part `E_j'`
and moving its incident adjustable edges out of `E_i` to reachable parts, any distinct non-vertex
block `C ≠ C₀` of `E_i` remains a block in `E'_i` (and any distinct vertex block remains a block
iff its vertex stays in `V(E'_i)`). -/
theorem lem_one_after_block_move (P : EdgePartition G k) {i j' : Fin k} (hj' : j' ≠ i)
    {C₀ C : G.Subgraph} (hC₀ : P.IsBlock i C₀) (hC : P.IsBlock i C) (hne : C ≠ C₀)
    (adjTarget : G.edgeSet → Option (Fin k))
    (hadj_src : ∀ e r, adjTarget e = some r → (e : Sym2 V) ∈ P.adjEdgesIncident i C₀ ∧ r ≠ i)
    (hadj_reach : ∀ e r, adjTarget e = some r → P.Reachable r e) :
    ((P.moveEdges adjTarget).moveSubgraphEdges C₀ j').IsBlock i C ↔
      C.verts ⊆ ((P.moveEdges adjTarget).moveSubgraphEdges C₀ j').partVerts i := by
  classical
  set P₁ := P.moveEdges adjTarget
  set P₂ := P₁.moveSubgraphEdges C₀ j'
  have hdisj_verts : Disjoint C.verts C₀.verts := hC.disjoint_verts_of_ne hC₀ hne
  have hpart_i_sub : P₂.part i ⊆ P.part i := by
    intro f hf
    obtain ⟨hfG, hfP₂⟩ := (P₂.mem_part_iff).mp hf
    by_cases hfC₀ : f ∈ C₀.edgeSet
    · rw [P₁.moveSubgraphEdges_assign_of_mem j' hfC₀] at hfP₂
      exact absurd hfP₂ hj'
    · rw [P₁.moveSubgraphEdges_assign_of_notMem j' hfC₀, moveEdges_assign] at hfP₂
      cases htar : adjTarget ⟨f, hfG⟩ with
      | some r =>
        rw [htar, Option.getD_some] at hfP₂
        exact absurd hfP₂ (hadj_src ⟨f, hfG⟩ r htar).2
      | none =>
        rw [htar, Option.getD_none] at hfP₂
        exact (P.mem_part_iff).mpr ⟨hfG, hfP₂⟩
  have hpart_other_sub : ∀ l : Fin k, l ≠ i → P.part l ⊆ P₂.part l := by
    intro l hli f hf
    obtain ⟨hfG, hfP⟩ := (P.mem_part_iff).mp hf
    refine (P₂.mem_part_iff).mpr ⟨hfG, ?_⟩
    have hfC₀ : f ∉ C₀.edgeSet := fun hc ↦ hli (hfP.symm.trans (P.assign_eq_of_mem_part
      (hC₀.edgeSet_subset_part hc)))
    rw [P₁.moveSubgraphEdges_assign_of_notMem j' hfC₀, moveEdges_assign]
    cases htar : adjTarget ⟨f, hfG⟩ with
    | none => simpa using hfP
    | some r =>
      have hsrc := ((P.mem_adjEdgesIncident_iff).mp (hadj_src ⟨f, hfG⟩ r htar).1).1
      exact absurd (hfP.symm.trans (P.assign_eq_of_mem_part hsrc)) hli
  have hC_in_P₂ : C.edgeSet ⊆ P₂.part i := by
    intro f hf
    have hfP : f ∈ P.part i := hC.edgeSet_subset_part hf
    refine (P₂.mem_part_iff).mpr ⟨P.mem_edgeSet_of_mem_part hfP, ?_⟩
    have hfC₀ : f ∉ C₀.edgeSet := by
      intro hmem
      rcases f with ⟨a, b⟩
      exact Set.disjoint_left.mp hdisj_verts (C.edge_vert hf) (C₀.edge_vert hmem)
    rw [P₁.moveSubgraphEdges_assign_of_notMem j' hfC₀, moveEdges_assign]
    cases htar : adjTarget ⟨f, P.mem_edgeSet_of_mem_part hfP⟩ with
    | none => simpa using P.assign_eq_of_mem_part hfP
    | some r =>
      have hadj := ((P.mem_adjEdgesIncident_iff).mp (hadj_src _ r htar).1).2.1
      exact absurd hadj (hC.not_isAdjustable_of_mem_edgeSet hf)
  have hP₂_verts_C : ∀ l : Fin k, l ≠ i → ∀ v ∈ C.verts,
      v ∈ P₂.partVerts l ↔ v ∈ P.partVerts l := by
    intro l hli v hvC
    constructor
    · intro hv
      obtain ⟨f, hf, hvf⟩ := (P₂.mem_partVerts_iff).mp hv
      obtain ⟨hfG, hfP₂⟩ := (P₂.mem_part_iff).mp hf
      by_cases hfC₀ : f ∈ C₀.edgeSet
      · rcases f with ⟨a, b⟩
        rw [Subgraph.mem_edgeSet] at hfC₀
        rw [Sym2.mem_iff] at hvf
        rcases hvf with rfl | rfl
        · exact absurd (C₀.edge_vert hfC₀) (Set.disjoint_left.mp hdisj_verts hvC)
        · exact absurd (C₀.edge_vert hfC₀.symm) (Set.disjoint_left.mp hdisj_verts hvC)
      · rw [P₁.moveSubgraphEdges_assign_of_notMem j' hfC₀, moveEdges_assign] at hfP₂
        cases htar : adjTarget ⟨f, hfG⟩ with
        | none =>
          rw [htar, Option.getD_none] at hfP₂
          exact (P.mem_partVerts_iff).mpr ⟨f, (P.mem_part_iff).mpr ⟨hfG, hfP₂⟩, hvf⟩
        | some r =>
          rw [htar, Option.getD_some] at hfP₂
          subst hfP₂
          exact (P.reachable_mem_iff).mp (hadj_reach ⟨f, hfG⟩ r htar) v hvf
    · intro hv
      rw [partVerts_eq_edgeVerts] at hv ⊢
      exact edgeVerts_mono (hpart_other_sub l hli) hv
  have hblock_le : P₂.blockSubgraph i ≤ P.blockSubgraph i := by
    refine ⟨?_, fun {u v} huv ↦ ?_⟩
    · intro v hv
      rw [blockSubgraph_verts, partVerts_eq_edgeVerts] at hv ⊢
      exact edgeVerts_mono hpart_i_sub hv
    · rw [blockSubgraph_adj] at huv ⊢
      refine ⟨hpart_i_sub huv.1, fun hadjP ↦ huv.2 ?_⟩
      obtain ⟨l, hli, hreachP⟩ := (P.isAdjustable_iff (hpart_i_sub huv.1)).mp hadjP
      refine (P₂.isAdjustable_iff huv.1).mpr ⟨l, hli, (P₂.reachable_mem_iff).mpr fun x hx ↦ ?_⟩
      rw [partVerts_eq_edgeVerts]
      exact edgeVerts_mono (hpart_other_sub l hli)
        ((P.partVerts_eq_edgeVerts l) ▸ (P.reachable_mem_iff).mp hreachP x hx)
  constructor
  · intro hC₂
    exact hC₂.verts_subset
  · intro hverts
    have hCle : C ≤ P₂.blockSubgraph i := by
      refine ⟨(P₂.blockSubgraph_verts i).symm ▸ hverts, fun {u v} huv ↦ ?_⟩
      rw [blockSubgraph_adj]
      have hfP₂ : s(u, v) ∈ P₂.part i := hC_in_P₂ huv
      refine ⟨hfP₂, fun hadj₂ ↦ ?_⟩
      obtain ⟨l, hli, hreach₂⟩ := (P₂.isAdjustable_iff hfP₂).mp hadj₂
      have hreachP : P.Reachable l s(u, v) := by
        rw [reachable_iff]
        have hu := (hP₂_verts_C l hli u (C.edge_vert huv)).mp
          ((P₂.reachable_mem_iff).mp hreach₂ u (Sym2.mem_mk_left u v))
        have hv := (hP₂_verts_C l hli v (C.edge_vert huv.symm)).mp
          ((P₂.reachable_mem_iff).mp hreach₂ v (Sym2.mem_mk_right u v))
        exact ⟨hu, hv⟩
      exact hC.not_isAdjustable_of_mem_edgeSet huv
        ((P.isAdjustable_iff (hC.edgeSet_subset_part huv)).mpr ⟨l, hli, hreachP⟩)
    rw [isBlock_iff]
    refine ⟨⟨hCle, hC.connected⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
    exact ((P.isBlock_iff i C).mp hC).le_of_ge ⟨le_trans hKsub hblock_le, hKconn⟩ hCK

end EdgePartition

/-! ### Concrete Counterexamples to Literal Lemma 4.1 and Crossing-Only `A(C)` -/

/-- The `4`-vertex graph with edges `{0,1}, {1,2}, {0,3}, {1,3}, {2,3}` used to refute the
literal statement of Lemma 4.1 (`lem_one`, `main.tex:364-368`) on a non-vertex block. -/
@[expose] def lemOneCexGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

instance : DecidableRel lemOneCexGraph.Adj := fun u v ↦ by
  unfold lemOneCexGraph
  infer_instance

/-- The `3`-part edge partition `E_0 = {{0,1},{1,2}}`, `E_1 = {{0,3}}`, `E_2 = {{1,3},{2,3}}`
of `lemOneCexGraph`. -/
@[expose] def lemOneCexPartition : EdgePartition lemOneCexGraph 3 where
  assign e :=
    if (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(1, 2) then 0
    else if (e : Sym2 (Fin 4)) = s(0, 3) then 1
    else 2

/-- Concrete counterexample refuting the literal wording of Lemma 4.1 (`lem_one`,
`main.tex:364-368`) for a non-vertex block: `C = ({0,1}, {{0,1}})` is a block in `E_0`,
`e = {1,2} ∈ E_0 \ E(C)`, yet moving `e` to `E_1` makes `{0,1}` adjustable and splits `C`. -/
theorem lem_one_literal_false_nonvertex :
    let P := lemOneCexPartition
    let C : lemOneCexGraph.Subgraph := lemOneCexGraph.subgraphOfAdj (v := 0) (w := 1)
      (by simp [lemOneCexGraph])
    let e : lemOneCexGraph.edgeSet := ⟨s(1, 2), by simp [lemOneCexGraph]⟩
    P.IsBlock 0 C ∧ (e : Sym2 (Fin 4)) ∈ P.part 0 ∧ (e : Sym2 (Fin 4)) ∉ C.edgeSet ∧
      ¬ (P.moveEdge e 1).IsBlock 0 C := by
  intro P C e
  have he_part0 : (e : Sym2 (Fin 4)) ∈ P.part 0 := by
    refine (P.mem_part_iff).mpr ⟨e.2, ?_⟩
    simp [P, lemOneCexPartition, e]
  have he01_part0 : s((0 : Fin 4), 1) ∈ P.part 0 := by
    refine (P.mem_part_iff).mpr ⟨by simp [lemOneCexGraph], ?_⟩
    simp [P, lemOneCexPartition]
  have he03_part1 : s((0 : Fin 4), 3) ∈ P.part 1 := by
    refine (P.mem_part_iff).mpr ⟨by simp [lemOneCexGraph], ?_⟩
    simp [P, lemOneCexPartition]
  have he13_part2 : s((1 : Fin 4), 3) ∈ P.part 2 := by
    refine (P.mem_part_iff).mpr ⟨by simp [lemOneCexGraph], ?_⟩
    simp [P, lemOneCexPartition]
  have he23_part2 : s((2 : Fin 4), 3) ∈ P.part 2 := by
    refine (P.mem_part_iff).mpr ⟨by simp [lemOneCexGraph], ?_⟩
    simp [P, lemOneCexPartition]
  have hnot_adj_01 : ¬ P.IsAdjustable s((0 : Fin 4), 1) := by
    rw [P.isAdjustable_iff he01_part0]
    rintro ⟨j, hj0, hreach⟩
    rw [EdgePartition.reachable_iff] at hreach
    fin_cases j
    · exact hj0 rfl
    · obtain ⟨f, hf, h1f⟩ := (P.mem_partVerts_iff).mp hreach.2
      have hfG := P.mem_edgeSet_of_mem_part hf
      have hfa := P.assign_eq_of_mem_part hf
      rcases f with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [P, lemOneCexPartition, lemOneCexGraph] at hfG hfa h1f
    · obtain ⟨f, hf, h0f⟩ := (P.mem_partVerts_iff).mp hreach.1
      have hfG := P.mem_edgeSet_of_mem_part hf
      have hfa := P.assign_eq_of_mem_part hf
      rcases f with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [P, lemOneCexPartition, lemOneCexGraph] at hfG hfa h0f
  have hadj_12 : P.IsAdjustable s((1 : Fin 4), 2) := by
    rw [P.isAdjustable_iff he_part0]
    refine ⟨2, by decide, ?_⟩
    rw [EdgePartition.reachable_iff]
    exact ⟨(P.mem_partVerts_iff).mpr ⟨s(1, 3), he13_part2, Sym2.mem_mk_left 1 3⟩,
      (P.mem_partVerts_iff).mpr ⟨s(2, 3), he23_part2, Sym2.mem_mk_left 2 3⟩⟩
  have hCle : C ≤ P.blockSubgraph 0 := by
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [C, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rw [EdgePartition.blockSubgraph_verts, EdgePartition.mem_partVerts_iff]
      rcases hv with rfl | rfl
      · exact ⟨s(0, 1), he01_part0, Sym2.mem_mk_left 0 1⟩
      · exact ⟨s(0, 1), he01_part0, Sym2.mem_mk_right 0 1⟩
    · intro u v huv
      rw [EdgePartition.blockSubgraph_adj]
      simp only [C, subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he01_part0, hnot_adj_01⟩
      · exact ⟨Sym2.eq_swap ▸ he01_part0, Sym2.eq_swap ▸ hnot_adj_01⟩
  have hCblock : P.IsBlock 0 C := by
    rw [EdgePartition.isBlock_iff]
    refine ⟨⟨hCle, Subgraph.subgraphOfAdj_connected _⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
    have hKverts : K.verts ⊆ C.verts := by
      intro v hv
      have hv0 : v ∈ P.partVerts 0 := (P.blockSubgraph_verts 0) ▸ hKsub.1 hv
      have hnot3 : v ≠ 3 := by
        rintro rfl
        obtain ⟨f, hf, h3f⟩ := (P.mem_partVerts_iff).mp hv0
        have hfG := P.mem_edgeSet_of_mem_part hf
        have hfa := P.assign_eq_of_mem_part hf
        rcases f with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [P, lemOneCexPartition, lemOneCexGraph] at hfG hfa h3f
      have hnot2 : v ≠ 2 := by
        rintro rfl
        have h0K : (0 : Fin 4) ∈ K.verts := hCK.1 (by simp [C])
        obtain ⟨w⟩ := hKconn.coe ⟨2, hv⟩ ⟨0, h0K⟩
        cases w with
        | @cons _ u _ hadj _ =>
          have hblock := hKsub.2 hadj
          rw [EdgePartition.blockSubgraph_adj] at hblock
          have hfG := P.mem_edgeSet_of_mem_part hblock.1
          have hfa := P.assign_eq_of_mem_part hblock.1
          have hne2 : u.1 = 1 := by
            rcases u with ⟨u, _⟩
            fin_cases u <;> simp [P, lemOneCexPartition, lemOneCexGraph] at hfG hfa
            rfl
          rw [hne2] at hblock
          exact hblock.2 (Sym2.eq_swap ▸ hadj_12)
      fin_cases v
      · simp [C]
      · simp [C]
      · exact absurd rfl hnot2
      · exact absurd rfl hnot3
    refine ⟨hKverts, fun {u v} huv ↦ ?_⟩
    have hu := hKverts (K.edge_vert huv)
    have hv := hKverts (K.edge_vert huv.symm)
    have hne : u ≠ v := lemOneCexGraph.ne_of_adj (K.adj_sub huv)
    simp only [C, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    simp only [C, subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  have he_not_C : (e : Sym2 (Fin 4)) ∉ C.edgeSet := by
    simp [C, e]
  refine ⟨hCblock, he_part0, he_not_C, ?_⟩
  rw [P.isBlock_moveEdge_iff (by decide : (1 : Fin 3) ≠ 0) hCblock e he_part0 he_not_C]
  rintro ⟨_, hnotreach⟩
  refine hnotreach s(0, 1) (by simp [C]) ?_
  rw [EdgePartition.reachable_iff]
  have h0_in : (0 : Fin 4) ∈ (P.moveEdge e 1).partVerts 1 := by
    have hsub := P.partVerts_subset_moveEdge_of_ne_source e (j := 1) (l := 1)
      (by rw [P.assign_eq_of_mem_part he_part0]; decide)
    exact hsub ((P.mem_partVerts_iff).mpr ⟨s(0, 3), he03_part1, Sym2.mem_mk_left 0 3⟩)
  have h1_in : (1 : Fin 4) ∈ (P.moveEdge e 1).partVerts 1 := by
    refine (EdgePartition.mem_partVerts_iff _).mpr ⟨e, ?_, Sym2.mem_mk_left 1 2⟩
    rw [P.part_moveEdge_target e 1]
    exact Set.mem_insert _ _
  exact ⟨h0_in, h1_in⟩

/-- Concrete counterexample refuting the literal wording of Lemma 4.1 (`lem_one`,
`main.tex:364-368`) for a vertex block even when the target part `E_1` is reachable for `e`:
in `K_3` with `E_0 = {{0,1}}` and `E_1 = {{0,2},{1,2}}`, `C = ({0}, ∅)` is a vertex block in `E_0`,
`e = {0,1} ∈ E_0 \ E(C)` has reachable part `E_1`, and moving `e` to `E_1` empties `V(E'_0)`. -/
theorem lem_one_literal_false_vertex_reachable :
    let G : SimpleGraph (Fin 3) := ⊤
    let P : EdgePartition G 2 :=
      ⟨fun e ↦ if (e : Sym2 (Fin 3)) = s(0, 1) then 0 else 1⟩
    let C : G.Subgraph := G.singletonSubgraph 0
    let e : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
    P.IsVertexBlock 0 C ∧ (e : Sym2 (Fin 3)) ∈ P.part 0 ∧ (e : Sym2 (Fin 3)) ∉ C.edgeSet ∧
      P.Reachable 1 e ∧ ¬ (P.moveEdge e 1).IsBlock 0 C := by
  intro G P C e
  have he01 : s((0 : Fin 3), 1) ∈ P.part 0 :=
    (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have he02 : s((0 : Fin 3), 2) ∈ P.part 1 :=
    (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have he12 : s((1 : Fin 3), 2) ∈ P.part 1 :=
    (P.mem_part_iff).mpr ⟨by simp [G], by simp [P]⟩
  have hreach : P.Reachable 1 e := by
    rw [EdgePartition.reachable_iff]
    exact ⟨(P.mem_partVerts_iff).mpr ⟨s(0, 2), he02, Sym2.mem_mk_left 0 2⟩,
      (P.mem_partVerts_iff).mpr ⟨s(1, 2), he12, Sym2.mem_mk_left 1 2⟩⟩
  have hadj01 : P.IsAdjustable s((0 : Fin 3), 1) :=
    (P.isAdjustable_iff he01).mpr ⟨1, by decide, hreach⟩
  have hCblock : P.IsBlock 0 C := by
    have hCle : C ≤ P.blockSubgraph 0 := by
      refine ⟨?_, fun {_ _} h ↦ (by simp [C] at h)⟩
      intro v hv
      simp only [C, singletonSubgraph_verts, Set.mem_singleton_iff] at hv
      subst hv
      rw [EdgePartition.blockSubgraph_verts]
      exact (P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_left 0 1⟩
    rw [EdgePartition.isBlock_iff]
    refine ⟨⟨hCle, Subgraph.singletonSubgraph_connected⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
    have hKverts : K.verts ⊆ C.verts := by
      intro v hv
      have h0K : (0 : Fin 3) ∈ K.verts := hCK.1 (by simp [C])
      obtain ⟨w⟩ := hKconn.coe ⟨v, hv⟩ ⟨0, h0K⟩
      cases w with
      | nil => simp [C]
      | @cons _ u _ hadj _ =>
        have hblock := hKsub.2 hadj
        rw [EdgePartition.blockSubgraph_adj] at hblock
        have hfa := P.assign_eq_of_mem_part hblock.1
        have heq : s(v, u.1) = s(0, 1) := by
          by_contra hne
          simp [P, hne] at hfa
        exact absurd (heq ▸ hadj01) hblock.2
    refine ⟨hKverts, fun {u v} huv ↦ ?_⟩
    have hu := hKverts (K.edge_vert huv)
    have hv := hKverts (K.edge_vert huv.symm)
    simp only [C, singletonSubgraph_verts, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) (G.ne_of_adj (K.adj_sub huv))
  have hVblock : P.IsVertexBlock 0 C :=
    (P.isVertexBlock_iff 0 C).mpr ⟨hCblock, Set.subsingleton_singleton⟩
  have he_not_C : (e : Sym2 (Fin 3)) ∉ C.edgeSet := by simp [C, e]
  refine ⟨hVblock, he01, he_not_C, hreach, ?_⟩
  intro hblock'
  have h0_in : (0 : Fin 3) ∈ (P.moveEdge e 1).partVerts 0 := hblock'.verts_subset (by simp [C])
  obtain ⟨f, hf, _⟩ := (EdgePartition.mem_partVerts_iff _).mp h0_in
  have hass : P.assign e = 0 := P.assign_eq_of_mem_part he01
  have hsrc := P.part_moveEdge_source e (j := 1) (hass.symm ▸ by decide)
  rw [hass] at hsrc
  rw [hsrc] at hf
  have hfa := P.assign_eq_of_mem_part hf.1
  have hfe : f = s(0, 1) := by
    by_contra hne
    simp [P, hne] at hfa
  exact hf.2 hfe

/-- The `4`-vertex graph with edges `{0,1}, {1,2}, {0,2}, {0,3}, {2,3}` illustrating chord
adjustable edges inside a block (`main.tex:298`). -/
@[expose] def chordCexGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

instance : DecidableRel chordCexGraph.Adj := fun u v ↦ by
  unfold chordCexGraph
  infer_instance

/-- Concrete `4`-vertex witness showing why chord adjustable edges (`|{a, b} ∩ V(C)| = 2`) must
be included in `A(C)` (clarifying `main.tex:298`): in `chordCexGraph` with
`E_0 = {{0,1},{1,2},{0,2}}` and `E_1 = {{0,3},{2,3}}`, block `C` is path `0-1-2` and chord
`{0,2}` is adjustable; moving only `E(C)` without `{0,2}` achieves `0` decrease in
`totalVertexCopies` despite `|V(C) ∩ V(E_1)| = 2`. -/
theorem chord_adjustable_edge_counterexample :
    let P : EdgePartition chordCexGraph 2 :=
      ⟨fun e ↦ if (e : Sym2 (Fin 4)) = s(0, 3) ∨ (e : Sym2 (Fin 4)) = s(2, 3) then 1 else 0⟩
    let C : chordCexGraph.Subgraph :=
      chordCexGraph.subgraphOfAdj (v := 0) (w := 1) (by simp [chordCexGraph]) ⊔
      chordCexGraph.subgraphOfAdj (v := 1) (w := 2) (by simp [chordCexGraph])
    let P_moveC := P.moveSubgraphEdges C 1
    P.IsBlock 0 C ∧ P.adjEdgesCrossing 0 C = ∅ ∧ s((0 : Fin 4), 2) ∈ P.adjEdgesIncident 0 C ∧
      P_moveC.totalVertexCopies = P.totalVertexCopies := by
  intro P C P_moveC
  have he01 : s((0 : Fin 4), 1) ∈ P.part 0 :=
    (P.mem_part_iff).mpr ⟨by simp [chordCexGraph], by simp [P]⟩
  have he12 : s((1 : Fin 4), 2) ∈ P.part 0 :=
    (P.mem_part_iff).mpr ⟨by simp [chordCexGraph], by simp [P]⟩
  have he02 : s((0 : Fin 4), 2) ∈ P.part 0 :=
    (P.mem_part_iff).mpr ⟨by simp [chordCexGraph], by simp [P]⟩
  have he03 : s((0 : Fin 4), 3) ∈ P.part 1 :=
    (P.mem_part_iff).mpr ⟨by simp [chordCexGraph], by simp [P]⟩
  have he23 : s((2 : Fin 4), 3) ∈ P.part 1 :=
    (P.mem_part_iff).mpr ⟨by simp [chordCexGraph], by simp [P]⟩
  have h1_not_part1 : (1 : Fin 4) ∉ P.partVerts 1 := by
    intro h
    obtain ⟨f, hf, h1f⟩ := (P.mem_partVerts_iff).mp h
    have hfG := P.mem_edgeSet_of_mem_part hf
    have hfa := P.assign_eq_of_mem_part hf
    rcases f with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [P, chordCexGraph] at hfG hfa h1f
  have h3_not_part0 : (3 : Fin 4) ∉ P.partVerts 0 := by
    intro h
    obtain ⟨f, hf, h3f⟩ := (P.mem_partVerts_iff).mp h
    have hfG := P.mem_edgeSet_of_mem_part hf
    have hfa := P.assign_eq_of_mem_part hf
    rcases f with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [P, chordCexGraph] at hfG hfa h3f
  have hadj02 : P.IsAdjustable s((0 : Fin 4), 2) := by
    rw [P.isAdjustable_iff he02]
    refine ⟨1, by decide, ?_⟩
    rw [EdgePartition.reachable_iff]
    exact ⟨(P.mem_partVerts_iff).mpr ⟨s(0, 3), he03, Sym2.mem_mk_left 0 3⟩,
      (P.mem_partVerts_iff).mpr ⟨s(2, 3), he23, Sym2.mem_mk_left 2 3⟩⟩
  have hnot01 : ¬ P.IsAdjustable s((0 : Fin 4), 1) := by
    rw [P.isAdjustable_iff he01]
    rintro ⟨j, hj, hreach⟩
    fin_cases j
    · exact hj rfl
    · exact h1_not_part1 ((P.reachable_mem_iff).mp hreach 1 (Sym2.mem_mk_right 0 1))
  have hnot12 : ¬ P.IsAdjustable s((1 : Fin 4), 2) := by
    rw [P.isAdjustable_iff he12]
    rintro ⟨j, hj, hreach⟩
    fin_cases j
    · exact hj rfl
    · exact h1_not_part1 ((P.reachable_mem_iff).mp hreach 1 (Sym2.mem_mk_left 1 2))
  have hCverts : C.verts = {0, 1, 2} := by
    ext v
    simp only [C, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hCblock : P.IsBlock 0 C := by
    have hCle : C ≤ P.blockSubgraph 0 := by
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [hCverts] at hv
        rw [EdgePartition.blockSubgraph_verts]
        rcases hv with rfl | rfl | rfl
        · exact (P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_left 0 1⟩
        · exact (P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_right 0 1⟩
        · exact (P.mem_partVerts_iff).mpr ⟨s(1, 2), he12, Sym2.mem_mk_right 1 2⟩
      · intro u v huv
        rw [EdgePartition.blockSubgraph_adj]
        simp only [C, Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he01, hnot01⟩
        · exact ⟨Sym2.eq_swap ▸ he01, Sym2.eq_swap ▸ hnot01⟩
        · exact ⟨he12, hnot12⟩
        · exact ⟨Sym2.eq_swap ▸ he12, Sym2.eq_swap ▸ hnot12⟩
    have hCconn : C.Connected := by
      refine Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected _).preconnected
        (Subgraph.subgraphOfAdj_connected _).preconnected ⟨1, by simp, by simp⟩
    rw [EdgePartition.isBlock_iff]
    refine ⟨⟨hCle, hCconn⟩, fun K ⟨hKsub, _⟩ _ ↦ ?_⟩
    have hKv : K.verts ⊆ C.verts := by
      intro v hv
      rw [hCverts]
      have hv0 : v ∈ P.partVerts 0 := (P.blockSubgraph_verts 0) ▸ hKsub.1 hv
      fin_cases v
      · simp
      · simp
      · simp
      · exact absurd hv0 h3_not_part0
    refine ⟨hKv, fun {u v} huv ↦ ?_⟩
    have hblock := hKsub.2 huv
    rw [EdgePartition.blockSubgraph_adj] at hblock
    have hfG := P.mem_edgeSet_of_mem_part hblock.1
    have hfa := P.assign_eq_of_mem_part hblock.1
    fin_cases u <;> fin_cases v <;> simp [P, chordCexGraph] at hfG hfa
    · simp [C]
    · exact absurd hadj02 hblock.2
    · simp [C]
    · simp [C]
    · exact absurd (Sym2.eq_swap ▸ hadj02) hblock.2
    · simp [C]
  have hcross : P.adjEdgesCrossing 0 C = ∅ := by
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    obtain ⟨hf0, _, _, v, hvNot, hvf⟩ := (P.mem_adjEdgesCrossing_iff).mp hmem
    have hv0 : v ∈ P.partVerts 0 := (P.mem_partVerts_iff).mpr ⟨f, hf0, hvf⟩
    rw [hCverts] at hvNot
    fin_cases v
    · exact hvNot (by simp)
    · exact hvNot (by simp)
    · exact hvNot (by simp)
    · exact h3_not_part0 hv0
  have hinc : s((0 : Fin 4), 2) ∈ P.adjEdgesIncident 0 C :=
    (P.mem_adjEdgesIncident_iff).mpr ⟨he02, hadj02, 0, by rw [hCverts]; simp, Sym2.mem_mk_left 0 2⟩
  have hP_0 : P.partVertsFinset 0 = {0, 1, 2} := by
    ext v
    rw [EdgePartition.mem_partVertsFinset]
    fin_cases v
    · simp [(P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_left 0 1⟩]
    · simp [(P.mem_partVerts_iff).mpr ⟨s(0, 1), he01, Sym2.mem_mk_right 0 1⟩]
    · simp [(P.mem_partVerts_iff).mpr ⟨s(1, 2), he12, Sym2.mem_mk_right 1 2⟩]
    · simp [h3_not_part0]
  have hP_1 : P.partVertsFinset 1 = {0, 2, 3} := by
    ext v
    rw [EdgePartition.mem_partVertsFinset]
    fin_cases v
    · simp [(P.mem_partVerts_iff).mpr ⟨s(0, 3), he03, Sym2.mem_mk_left 0 3⟩]
    · simp [h1_not_part1]
    · simp [(P.mem_partVerts_iff).mpr ⟨s(2, 3), he23, Sym2.mem_mk_left 2 3⟩]
    · simp [(P.mem_partVerts_iff).mpr ⟨s(0, 3), he03, Sym2.mem_mk_right 0 3⟩]
  have hnot02_C : s((0 : Fin 4), 2) ∉ C.edgeSet := by
    simp [C]
  have h01_C : s((0 : Fin 4), 1) ∈ C.edgeSet := by
    simp [C]
  have h12_C : s((1 : Fin 4), 2) ∈ C.edgeSet := by
    simp [C]
  have hnot03_C : s((0 : Fin 4), 3) ∉ C.edgeSet := by
    simp [C]
  have hnot23_C : s((2 : Fin 4), 3) ∉ C.edgeSet := by
    simp [C]
  have hPm_0 : P_moveC.partVertsFinset 0 = {0, 2} := by
    ext v
    rw [EdgePartition.mem_partVertsFinset]
    have h02_m : s((0 : Fin 4), 2) ∈ P_moveC.part 0 := by
      refine (P_moveC.mem_part_iff).mpr ⟨by simp [chordCexGraph], ?_⟩
      rw [P.moveSubgraphEdges_assign_of_notMem 1 hnot02_C]
      simp [P]
    fin_cases v
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(0, 2), h02_m, Sym2.mem_mk_left 0 2⟩]
    · constructor
      · intro h
        obtain ⟨f, hf, h1f⟩ := (P_moveC.mem_partVerts_iff).mp h
        have hfG := P_moveC.mem_edgeSet_of_mem_part hf
        have hfa := P_moveC.assign_eq_of_mem_part hf
        rcases f with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [chordCexGraph] at hfG h1f
        · rw [P.moveSubgraphEdges_assign_of_mem 1 (by simp [C])] at hfa; contradiction
        · rw [P.moveSubgraphEdges_assign_of_mem 1 (by simp [C])] at hfa; contradiction
        · rw [P.moveSubgraphEdges_assign_of_mem 1 (by simp [C])] at hfa; contradiction
        · rw [P.moveSubgraphEdges_assign_of_mem 1 (by simp [C])] at hfa; contradiction
      · intro h; simp at h
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(0, 2), h02_m, Sym2.mem_mk_right 0 2⟩]
    · constructor
      · intro h
        obtain ⟨f, hf, h3f⟩ := (P_moveC.mem_partVerts_iff).mp h
        have hfG := P_moveC.mem_edgeSet_of_mem_part hf
        have hfa := P_moveC.assign_eq_of_mem_part hf
        rcases f with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [chordCexGraph] at hfG h3f
        · rw [P.moveSubgraphEdges_assign_of_notMem 1 (by simp [C])] at hfa; simp [P] at hfa
        · rw [P.moveSubgraphEdges_assign_of_notMem 1 (by simp [C])] at hfa; simp [P] at hfa
        · rw [P.moveSubgraphEdges_assign_of_notMem 1 (by simp [C])] at hfa; simp [P] at hfa
        · rw [P.moveSubgraphEdges_assign_of_notMem 1 (by simp [C])] at hfa; simp [P] at hfa
      · intro h; simp at h
  have hPm_1 : P_moveC.partVertsFinset 1 = {0, 1, 2, 3} := by
    ext v
    rw [EdgePartition.mem_partVertsFinset]
    have h01_m : s((0 : Fin 4), 1) ∈ P_moveC.part 1 :=
      (P_moveC.mem_part_iff).mpr ⟨by simp [chordCexGraph],
        P.moveSubgraphEdges_assign_of_mem 1 h01_C⟩
    have h23_m : s((2 : Fin 4), 3) ∈ P_moveC.part 1 := by
      refine (P_moveC.mem_part_iff).mpr ⟨by simp [chordCexGraph], ?_⟩
      rw [P.moveSubgraphEdges_assign_of_notMem 1 hnot23_C]
      simp [P]
    fin_cases v
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(0, 1), h01_m, Sym2.mem_mk_left 0 1⟩]
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(0, 1), h01_m, Sym2.mem_mk_right 0 1⟩]
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(2, 3), h23_m, Sym2.mem_mk_left 2 3⟩]
    · simp [(P_moveC.mem_partVerts_iff).mpr ⟨s(2, 3), h23_m, Sym2.mem_mk_right 2 3⟩]
  refine ⟨hCblock, hcross, hinc, ?_⟩
  rw [EdgePartition.totalVertexCopies_eq_sum, EdgePartition.totalVertexCopies_eq_sum]
  simp [Fin.sum_univ_two, hP_0, hP_1, hPm_0, hPm_1]

end LemmaOneAnalysis

end Papers.arxiv_2012_09451
