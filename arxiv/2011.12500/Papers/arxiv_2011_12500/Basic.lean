module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Graph.Biadjacency

import TauCeti.Combinatorics.Graph.Delete

/-!
# Foundations of $r$-Pseudoforests and the $r$-Pseudoforest Deletion Problem

This module formalizes the foundational definitions, cyclomatic characterizations, component
decompositions, heredity properties, and problem formulation for $r$-pseudoforests from Sections 1–3
of Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$*
(`arXiv:2011.12500v1`).

## Main declarations

* `Papers.«arxiv-2011.12500».IsAlmostRForest`: predicate stating that a multigraph becomes a forest
  after deleting a finite set of at most `r` edges.
* `Papers.«arxiv-2011.12500».IsRPseudoforest`: predicate stating that every connected component of
  a multigraph is an almost `r`-forest.
* `Papers.«arxiv-2011.12500».IsPseudoforest`: `1`-pseudoforests.
* `Papers.«arxiv-2011.12500».connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le`,
  `Papers.«arxiv-2011.12500».isRPseudoforest_iff_forall_component_ncard_edgeSet_add_one_le`:
  exact cyclomatic characterization `|E(C)| + 1 ≤ |V(C)| + r` on finite connected components.
* `Papers.«arxiv-2011.12500».ncard_edgeSet_le_of_isRPseudoforest`: edge-count bound
  `|E(G)| ≤ |V(G)| + r - 1` for connected finite `r`-pseudoforests with `1 ≤ r`.
* `Papers.«arxiv-2011.12500».IsRPseudoforestDeletionSet`,
  `Papers.«arxiv-2011.12500».IsYesInstance`: `r`-pseudoforest deletion sets of size at most `k`
  and yes-instances `(G, r, k)`.

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 1 & Section 2 (lines 127, 145): `IsAlmostRForest`, `IsRPseudoforest`, `IsPseudoforest`.
* Section 3, Problem Definition (lines 155–162): `IsRPseudoforestDeletionSet`, `IsYesInstance`.
* Section 3, Lemma 2 (lines 276–282): `ncard_edgeSet_le_of_isRPseudoforest`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2011_12500

section AlmostRForest

variable {α β : Type*} {r r' : ℕ} {G H : Graph α β}

/-- A multigraph `G` is an almost `r`-forest if there exists a finite edge subset `F ⊆ E(G)` of
cardinality at most `r` whose deletion leaves a forest `G.deleteEdges F`. -/
def IsAlmostRForest (r : ℕ) (G : Graph α β) : Prop :=
  ∃ F ⊆ E(G), F.Finite ∧ F.ncard ≤ r ∧ (G.deleteEdges F).IsForest

/-- Unfolding characterization of `IsAlmostRForest`. -/
theorem isAlmostRForest_def (r : ℕ) (G : Graph α β) :
    IsAlmostRForest r G ↔
      ∃ F ⊆ E(G), F.Finite ∧ F.ncard ≤ r ∧ (G.deleteEdges F).IsForest :=
  Iff.rfl

/-- Almost `r`-forests are closed under increasing the edge-deletion budget `r`. -/
theorem IsAlmostRForest.mono_r (hrr' : r ≤ r') (hG : IsAlmostRForest r G) :
    IsAlmostRForest r' G := by
  obtain ⟨F, hFE, hFfin, hFcard, hFfor⟩ := hG
  exact ⟨F, hFE, hFfin, hFcard.trans hrr', hFfor⟩

/-- Almost `r`-forests are hereditary under taking subgraphs `H ≤ G`. -/
theorem IsAlmostRForest.anti (hHG : H ≤ G) (hG : IsAlmostRForest r G) : IsAlmostRForest r H := by
  obtain ⟨F, _, hFfin, hFcard, hFfor⟩ := hG
  refine ⟨F ∩ E(H), inter_subset_right, hFfin.subset inter_subset_left, ?_, ?_⟩
  · exact (ncard_le_ncard inter_subset_left hFfin).trans hFcard
  · have hle : H.deleteEdges (F ∩ E(H)) ≤ G.deleteEdges F := by
      refine ⟨hHG.vertexSet_mono, fun e x y hlink ↦ ?_⟩
      rw [Graph.deleteEdges_isLink] at hlink ⊢
      exact ⟨hlink.1.mono hHG, fun heF ↦ hlink.2 ⟨heF, hlink.1.edge_mem⟩⟩
    exact Graph.IsForest.anti hle hFfor

/-- Every forest is an almost `r`-forest for every `r : ℕ`. -/
theorem isAlmostRForest_of_isForest (hG : G.IsForest) (r : ℕ) :
    IsAlmostRForest r G :=
  ⟨∅, empty_subset _, finite_empty, by simp, by simpa using hG⟩

private theorem one_le_componentCount_of_nonempty {α β : Type*} (K : Graph α β)
    [Finite V(K)] (hne : V(K).Nonempty) : 1 ≤ K.componentCount := by
  by_contra hlt
  have h0 : K.componentCount = 0 := by omega
  exact hne.ne_empty (Graph.componentCount_eq_zero_iff.mp h0)

/-- In a finite connected almost `r`-forest `G`, `E(G).ncard + 1 ≤ V(G).ncard + r`. -/
theorem IsAlmostRForest.ncard_edgeSet_add_one_le [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hG : IsAlmostRForest r G) :
    E(G).ncard + 1 ≤ V(G).ncard + r := by
  obtain ⟨F, hFE, _, hFcard, hFfor⟩ := hG
  have hVfin : Finite V(G.deleteEdges F) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
  have hVne : V(G.deleteEdges F).Nonempty := by
    rw [Graph.vertexSet_deleteEdges]; exact hconn.nonempty
  have hcomp : 1 ≤ (G.deleteEdges F).componentCount :=
    one_le_componentCount_of_nonempty (G.deleteEdges F) hVne
  have hid := hFfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges] at hid
  have hsplit := ncard_sdiff_add_ncard_of_subset hFE (Set.toFinite E(G))
  omega

private theorem deleteEdges_sdiff_spanningTree_eq {α β : Type*} {G T : Graph α β}
    (hT : T.IsSpanningTree G) :
    G.deleteEdges (E(G) \ E(T)) = T := by
  refine Graph.ext (by simp [hT.vertexSet_eq]) fun e x y ↦ ?_
  rw [Graph.deleteEdges_isLink, mem_sdiff, not_and, not_not]
  refine ⟨fun ⟨hG, heT⟩ ↦ (hT.le.isLink_iff (heT hG.edge_mem)).mpr hG,
    fun hTlink ↦ ⟨hTlink.mono hT.le, fun _ ↦ hTlink.edge_mem⟩⟩

/-- A finite connected multigraph `G` satisfying `E(G).ncard + 1 ≤ V(G).ncard + r` is an
almost `r`-forest. -/
theorem isAlmostRForest_of_connected_of_ncard_edgeSet_add_one_le [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hle : E(G).ncard + 1 ≤ V(G).ncard + r) :
    IsAlmostRForest r G := by
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  have hVfinT : Finite V(T) := by rw [hT.vertexSet_eq]; infer_instance
  have hTid := hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hT.vertexSet_eq] at hTid
  have hsplit := ncard_sdiff_add_ncard_of_subset hT.le.edgeSet_mono (Set.toFinite E(G))
  refine ⟨E(G) \ E(T), sdiff_subset, (Set.toFinite E(G)).subset sdiff_subset, ?_, ?_⟩
  · omega
  · rw [deleteEdges_sdiff_spanningTree_eq hT]
    exact hT.isTree.isForest

/-- **Cyclomatic Characterization of Connected Almost `r`-Forests**: a finite connected multigraph
`G` is an almost `r`-forest if and only if `E(G).ncard + 1 ≤ V(G).ncard + r`. -/
theorem connected_isAlmostRForest_iff_ncard_edgeSet_add_one_le [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) :
    IsAlmostRForest r G ↔ E(G).ncard + 1 ≤ V(G).ncard + r :=
  ⟨fun h ↦ h.ncard_edgeSet_add_one_le hconn,
    fun h ↦ isAlmostRForest_of_connected_of_ncard_edgeSet_add_one_le hconn h⟩

end AlmostRForest

section RPseudoforest

variable {α β : Type*} {r r' : ℕ} {G H : Graph α β}

/-- A multigraph `G` is an `r`-pseudoforest if every connected component of `G` can be made into a
forest by deleting at most `r` edges. -/
def IsRPseudoforest (r : ℕ) (G : Graph α β) : Prop :=
  ∀ C : G.ConnectedComponent, IsAlmostRForest r C.1

/-- A pseudoforest is a `1`-pseudoforest. -/
def IsPseudoforest (G : Graph α β) : Prop :=
  IsRPseudoforest 1 G

/-- Unfolding characterization of `IsRPseudoforest`. -/
theorem isRPseudoforest_def (r : ℕ) (G : Graph α β) :
    IsRPseudoforest r G ↔ ∀ C : G.ConnectedComponent, IsAlmostRForest r C.1 :=
  Iff.rfl

/-- Unfolding characterization of `IsPseudoforest`. -/
theorem isPseudoforest_def (G : Graph α β) :
    IsPseudoforest G ↔ IsRPseudoforest 1 G :=
  Iff.rfl

/-- Component-predicate characterization of `IsRPseudoforest`. -/
theorem isRPseudoforest_iff_forall_isConnectedComponentOf :
    IsRPseudoforest r G ↔
      ∀ H : Graph α β, H.IsConnectedComponentOf G → IsAlmostRForest r H :=
  Subtype.forall

/-- Every connected component of an `r`-pseudoforest is an almost `r`-forest. -/
theorem IsRPseudoforest.component (hG : IsRPseudoforest r G) (C : G.ConnectedComponent) :
    IsAlmostRForest r C.1 :=
  hG C

/-- Component-predicate form of `IsRPseudoforest.component`. -/
theorem IsRPseudoforest.isAlmostRForest_of_isConnectedComponentOf
    (hG : IsRPseudoforest r G) {H : Graph α β} (hH : H.IsConnectedComponentOf G) :
    IsAlmostRForest r H :=
  hG ⟨H, hH⟩

/-- An `r`-pseudoforest for `r` is also an `r'`-pseudoforest for any `r ≤ r'`. -/
theorem IsRPseudoforest.mono_r (hrr' : r ≤ r') (hG : IsRPseudoforest r G) :
    IsRPseudoforest r' G :=
  fun C ↦ (hG C).mono_r hrr'

/-- A connected multigraph `G` is an `r`-pseudoforest if and only if it is an almost `r`-forest. -/
theorem connected_isRPseudoforest_iff_isAlmostRForest (hconn : G.Connected) :
    IsRPseudoforest r G ↔ IsAlmostRForest r G := by
  refine ⟨fun h ↦ h ⟨G, Graph.connected_iff_isConnectedComponentOf_self.mp hconn⟩, fun h C ↦ ?_⟩
  have hCeq : C.1 = G :=
    hconn.ext_of_isClosedSubgraph C.property.isClosedSubgraph C.property.nonempty
  rwa [hCeq]

/-- `r`-pseudoforests are hereditary under taking arbitrary subgraphs `H ≤ G`. -/
theorem IsRPseudoforest.anti (hHG : H ≤ G) (hG : IsRPseudoforest r G) :
    IsRPseudoforest r H := by
  intro C
  let D : G.ConnectedComponent := Graph.ConnectedComponent.mapOfLE hHG C
  have hCD : C.1 ≤ D.1 := by
    refine ⟨fun x hx ↦ C.mem_vertexSet_mapOfLE hHG hx, fun e x y he ↦ ?_⟩
    exact D.property.isInducedSubgraph.isLink_of_mem_mem ((he.mono C.property.le).mono hHG)
      (C.mem_vertexSet_mapOfLE hHG he.left_mem) (C.mem_vertexSet_mapOfLE hHG he.right_mem)
  exact (hG D).anti hCD

/-- `r`-pseudoforests are closed under deleting any set of vertices `X`. -/
theorem IsRPseudoforest.deleteVerts (hG : IsRPseudoforest r G) (X : Set α) :
    IsRPseudoforest r (G.deleteVerts X) :=
  hG.anti Graph.deleteVerts_le

/-- `r`-pseudoforests are closed under deleting any set of edges `F`. -/
theorem IsRPseudoforest.deleteEdges (hG : IsRPseudoforest r G) (F : Set β) :
    IsRPseudoforest r (G.deleteEdges F) :=
  hG.anti Graph.deleteEdges_le

/-- Every forest is an `r`-pseudoforest for every `r : ℕ`. -/
theorem isRPseudoforest_of_isForest (hG : G.IsForest) (r : ℕ) :
    IsRPseudoforest r G :=
  fun C ↦ isAlmostRForest_of_isForest (hG.anti C.property.le) r

/-- A finite multigraph `G` is an `r`-pseudoforest if and only if every connected component `C` of
`G` satisfies `E(C.1).ncard + 1 ≤ V(C.1).ncard + r`. -/
theorem isRPseudoforest_iff_forall_component_ncard_edgeSet_add_one_le
    [Finite V(G)] [Finite E(G)] :
    IsRPseudoforest r G ↔
      ∀ C : G.ConnectedComponent, E(C.1).ncard + 1 ≤ V(C.1).ncard + r := by
  refine forall_congr' fun C ↦ ?_
  have hVC : Finite V(C.1) := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
  have hEC : Finite E(C.1) := (Set.toFinite E(G)).subset C.property.le.edgeSet_mono
  exact connected_isAlmostRForest_iff_ncard_edgeSet_add_one_le C.property.connected

/-- Component-predicate form of the cyclomatic characterization of finite `r`-pseudoforests. -/
theorem isRPseudoforest_iff_forall_isConnectedComponentOf_ncard_edgeSet_add_one_le
    [Finite V(G)] [Finite E(G)] :
    IsRPseudoforest r G ↔
      ∀ H : Graph α β, H.IsConnectedComponentOf G → E(H).ncard + 1 ≤ V(H).ncard + r :=
  isRPseudoforest_iff_forall_component_ncard_edgeSet_add_one_le.trans Subtype.forall

/-- A finite connected multigraph `G` is an `r`-pseudoforest if and only if
`E(G).ncard + 1 ≤ V(G).ncard + r`. -/
theorem connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) :
    IsRPseudoforest r G ↔ E(G).ncard + 1 ≤ V(G).ncard + r := by
  rw [connected_isRPseudoforest_iff_isAlmostRForest hconn,
    connected_isAlmostRForest_iff_ncard_edgeSet_add_one_le hconn]

/-- **Lemma 2 (`arXiv:2011.12500v1`)**: if a finite connected multigraph `G` is an
`r`-pseudoforest, then `E(G).ncard ≤ V(G).ncard + r - 1`. -/
theorem ncard_edgeSet_le_of_isRPseudoforest [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hG : IsRPseudoforest r G) :
    E(G).ncard ≤ V(G).ncard + r - 1 := by
  have h := (connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hconn).mp hG
  omega

/-- Component-wise edge bound on any connected component `H` of a finite `r`-pseudoforest `G`. -/
theorem IsRPseudoforest.ncard_edgeSet_le_of_isConnectedComponentOf [Finite V(G)] [Finite E(G)]
    (hG : IsRPseudoforest r G) {H : Graph α β} (hH : H.IsConnectedComponentOf G) :
    E(H).ncard ≤ V(H).ncard + r - 1 := by
  have h := (isRPseudoforest_iff_forall_isConnectedComponentOf_ncard_edgeSet_add_one_le.mp hG) H hH
  omega

/-- A finite connected multigraph `G` is a pseudoforest (`1`-pseudoforest) if and only if
`E(G).ncard ≤ V(G).ncard`. -/
theorem connected_isPseudoforest_iff_ncard_edgeSet_le [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) :
    IsPseudoforest G ↔ E(G).ncard ≤ V(G).ncard := by
  rw [isPseudoforest_def, connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hconn]
  omega

end RPseudoforest

section ComponentDecomposition

variable {α β : Type*} {G H : Graph α β} {x : α}

private theorem ncard_biUnion_univ_of_pairwiseDisjoint {ι γ : Type*} [Fintype ι]
    (f : ι → Set γ) (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (hfin : ∀ i, (f i).Finite) :
    (⋃ i : ι, f i).ncard = ∑ i : ι, (f i).ncard := by
  classical
  have hbi : (⋃ i ∈ (Finset.univ : Finset ι), f i) = ⋃ i : ι, f i := by simp
  rw [← hbi]
  clear hbi
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a
    have hfs : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion fun i _ ↦ hfin i
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a i (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs, ih]

/-- The vertex set of `G` is the disjoint union of the vertex sets of its connected components,
so `V(G).ncard = ∑ C : G.ConnectedComponent, V(C.1).ncard`. -/
theorem ncard_vertexSet_eq_sum_component (G : Graph α β)
    [Fintype G.ConnectedComponent] [Finite V(G)] :
    V(G).ncard = ∑ C : G.ConnectedComponent, V(C.1).ncard := by
  have hVeq : V(G) = ⋃ C : G.ConnectedComponent, V(C.1) := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ⟨G.connectedComponentOf x hx, G.mem_vertexSet_connectedComponentOf_self hx⟩,
      fun ⟨C, hxC⟩ ↦ C.property.le.vertexSet_mono hxC⟩
  have hdisj : ∀ C D : G.ConnectedComponent, C ≠ D → Disjoint V(C.1) V(D.1) := by
    intro C D hCD
    rw [Set.disjoint_left]
    intro x hxC hxD
    exact hCD (Graph.ConnectedComponent.eq_of_mem_of_mem hxC hxD)
  rw [hVeq, ncard_biUnion_univ_of_pairwiseDisjoint _ hdisj
    fun C ↦ (Set.toFinite V(G)).subset C.property.le.vertexSet_mono]

/-- The edge set of `G` is the disjoint union of the edge sets of its connected components,
so `E(G).ncard = ∑ C : G.ConnectedComponent, E(C.1).ncard`. -/
theorem ncard_edgeSet_eq_sum_component (G : Graph α β)
    [Fintype G.ConnectedComponent] [Finite E(G)] :
    E(G).ncard = ∑ C : G.ConnectedComponent, E(C.1).ncard := by
  have hEeq : E(G) = ⋃ C : G.ConnectedComponent, E(C.1) := by
    ext e
    simp only [mem_iUnion]
    refine ⟨fun he ↦ ?_, fun ⟨C, heC⟩ ↦ C.property.le.edgeSet_mono heC⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    let C := G.connectedComponentOf x hxy.left_mem
    have hyC : y ∈ V(C.1) :=
      (G.mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy.reachable
    exact ⟨C, (C.property.isClosedSubgraph.isLink_congr hyC).mpr hxy.symm |>.edge_mem⟩
  have hdisj : ∀ C D : G.ConnectedComponent, C ≠ D → Disjoint E(C.1) E(D.1) := by
    intro C D hCD
    rw [Set.disjoint_left]
    intro e heC heD
    obtain ⟨x, _, hxy⟩ := C.1.exists_isLink_of_mem_edgeSet heC
    obtain ⟨u, v, huv⟩ := D.1.exists_isLink_of_mem_edgeSet heD
    rcases (hxy.mono C.property.le).left_eq_or_eq (huv.mono D.property.le) with rfl | rfl
    · exact hCD (Graph.ConnectedComponent.eq_of_mem_of_mem hxy.left_mem huv.left_mem)
    · exact hCD (Graph.ConnectedComponent.eq_of_mem_of_mem hxy.left_mem huv.right_mem)
  rw [hEeq, ncard_biUnion_univ_of_pairwiseDisjoint _ hdisj
    fun C ↦ (Set.toFinite E(G)).subset C.property.le.edgeSet_mono]

/-- Total edge count bound for any finite `r`-pseudoforest (`1 ≤ r`):
`E(G).ncard ≤ V(G).ncard + (r - 1) * G.componentCount`. -/
theorem IsRPseudoforest.ncard_edgeSet_le_add_componentCount [Finite V(G)] [Finite E(G)]
    {r : ℕ} (hG : IsRPseudoforest r G) (hr : 1 ≤ r) :
    E(G).ncard ≤ V(G).ncard + (r - 1) * G.componentCount := by
  cases nonempty_fintype G.ConnectedComponent
  rw [ncard_edgeSet_eq_sum_component G, ncard_vertexSet_eq_sum_component G,
    G.componentCount_def, Nat.card_eq_fintype_card, mul_comm (r - 1), ← Finset.card_univ,
    ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  have hVC : Finite V(C.1) := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
  have hEC : Finite E(C.1) := (Set.toFinite E(G)).subset C.property.le.edgeSet_mono
  have hCR : IsRPseudoforest r C.1 :=
    (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hG C)
  have hle := ncard_edgeSet_le_of_isRPseudoforest C.property.connected hCR
  omega

/-- On a closed subgraph `H ≤c G`, every vertex `x ∈ V(H)` has the same degree in `H` and `G`. -/
theorem degree_eq_of_isClosedSubgraph [Finite E(G)] (hHG : H ≤c G) (hx : x ∈ V(H)) :
    H.degree x = G.degree x := by
  have hinc : H.incidenceSet x = G.incidenceSet x := by
    ext e
    simp only [Graph.mem_incidenceSet]
    exact hHG.inc_congr hx
  have hloop : H.loopSet x = G.loopSet x := by
    ext e
    simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff]
    exact hHG.isLink_congr hx
  have hfinG : (G.incidenceSet x).Finite := G.finite_incidenceSet x
  have hfinH : (H.incidenceSet x).Finite := hinc ▸ hfinG
  rw [H.degree_eq_ncard_add_ncard hfinH, G.degree_eq_ncard_add_ncard hfinG, hinc, hloop]

/-- Any connected closed subgraph of `G` is a connected component of `G`. -/
theorem isConnectedComponentOf_of_isClosedSubgraph_of_connected
    (hHG : H ≤c G) (hconn : H.Connected) : H.IsConnectedComponentOf G := by
  refine Graph.isConnectedComponentOf_iff.mpr ⟨hHG, hconn.nonempty, fun K hKG hKne hKH ↦ ?_⟩
  exact hconn.ext_of_isClosedSubgraph (hKG.anti_right hKH hHG.le) hKne

end ComponentDecomposition

section ProblemDefinition

variable {α β : Type*} {r : ℕ} {k k' : ℤ} {G : Graph α β} {X : Set α}

/-- A vertex subset `X` is an `r`-pseudoforest deletion set for `(G, r, k)` if `X ⊆ V(G)`, `X` is
finite with `(X.ncard : ℤ) ≤ k`, and `G.deleteVerts X` is an `r`-pseudoforest. -/
def IsRPseudoforestDeletionSet (G : Graph α β) (r : ℕ) (k : ℤ) (X : Set α) : Prop :=
  X ⊆ V(G) ∧ X.Finite ∧ (X.ncard : ℤ) ≤ k ∧ IsRPseudoforest r (G.deleteVerts X)

/-- Unfolding characterization of `IsRPseudoforestDeletionSet`. -/
theorem isRPseudoforestDeletionSet_def (G : Graph α β) (r : ℕ) (k : ℤ) (X : Set α) :
    IsRPseudoforestDeletionSet G r k X ↔
      X ⊆ V(G) ∧ X.Finite ∧ (X.ncard : ℤ) ≤ k ∧ IsRPseudoforest r (G.deleteVerts X) :=
  Iff.rfl

/-- Constructor for `IsRPseudoforestDeletionSet`. -/
theorem isRPseudoforestDeletionSet_mk (hsub : X ⊆ V(G)) (hfin : X.Finite)
    (hcard : (X.ncard : ℤ) ≤ k) (hdel : IsRPseudoforest r (G.deleteVerts X)) :
    IsRPseudoforestDeletionSet G r k X :=
  ⟨hsub, hfin, hcard, hdel⟩

/-- Vertex subset property of an `r`-pseudoforest deletion set. -/
theorem IsRPseudoforestDeletionSet.vertexSet_subset
    (hX : IsRPseudoforestDeletionSet G r k X) : X ⊆ V(G) :=
  hX.1

/-- Finiteness of an `r`-pseudoforest deletion set. -/
theorem IsRPseudoforestDeletionSet.finite
    (hX : IsRPseudoforestDeletionSet G r k X) : X.Finite :=
  hX.2.1

/-- Cardinality bound of an `r`-pseudoforest deletion set. -/
theorem IsRPseudoforestDeletionSet.ncard_le
    (hX : IsRPseudoforestDeletionSet G r k X) : (X.ncard : ℤ) ≤ k :=
  hX.2.2.1

/-- Deleting an `r`-pseudoforest deletion set leaves an `r`-pseudoforest. -/
theorem IsRPseudoforestDeletionSet.isRPseudoforest
    (hX : IsRPseudoforestDeletionSet G r k X) : IsRPseudoforest r (G.deleteVerts X) :=
  hX.2.2.2

/-- `(G, r, k)` is a yes-instance of `r`-Pseudoforest Deletion if there exists an
`r`-pseudoforest deletion set `X` for `(G, r, k)`. -/
def IsYesInstance (G : Graph α β) (r : ℕ) (k : ℤ) : Prop :=
  ∃ X : Set α, IsRPseudoforestDeletionSet G r k X

/-- Unfolding characterization of `IsYesInstance`. -/
theorem isYesInstance_def (G : Graph α β) (r : ℕ) (k : ℤ) :
    IsYesInstance G r k ↔ ∃ X : Set α, IsRPseudoforestDeletionSet G r k X :=
  Iff.rfl

/-- Witnessing a yes-instance from an explicit deletion set. -/
theorem isYesInstance_of_deletionSet (hX : IsRPseudoforestDeletionSet G r k X) :
    IsYesInstance G r k :=
  ⟨X, hX⟩

/-- Increasing the parameter `k` preserves deletion sets. -/
theorem IsRPseudoforestDeletionSet.mono_k (hk : k ≤ k')
    (hX : IsRPseudoforestDeletionSet G r k X) :
    IsRPseudoforestDeletionSet G r k' X :=
  ⟨hX.1, hX.2.1, hX.2.2.1.trans hk, hX.2.2.2⟩

/-- Increasing the parameter `k` preserves yes-instances. -/
theorem IsYesInstance.mono_k (hk : k ≤ k') (hG : IsYesInstance G r k) :
    IsYesInstance G r k' :=
  let ⟨X, hX⟩ := hG
  ⟨X, hX.mono_k hk⟩

/-- If `G` is already an `r`-pseudoforest and `0 ≤ k`, then `(G, r, k)` is a yes-instance
witnessed by `∅`. -/
theorem isYesInstance_of_isRPseudoforest (hk : 0 ≤ k) (hG : IsRPseudoforest r G) :
    IsYesInstance G r k :=
  ⟨∅, empty_subset _, finite_empty, by simpa using hk, by simpa using hG⟩

/-- If `k < 0`, `(G, r, k)` is a no-instance (Reduction Rule 6). -/
theorem not_isYesInstance_of_neg (hk : k < 0) : ¬ IsYesInstance G r k := by
  rintro ⟨X, _, _, hcard, _⟩
  omega

end ProblemDefinition

section Benchmarks

variable {α β : Type*} {r : ℕ}

/-- An edgeless multigraph `Graph.noEdge V β` is an `r`-pseudoforest for every `r : ℕ`. -/
@[simp]
theorem isRPseudoforest_noEdge (V : Set α) (r : ℕ) :
    IsRPseudoforest r (Graph.noEdge V β) :=
  isRPseudoforest_of_isForest (Graph.isForest_noEdge V) r

/-- The empty multigraph `⊥` is an `r`-pseudoforest for every `r : ℕ`. -/
@[simp]
theorem isRPseudoforest_bot (r : ℕ) : IsRPseudoforest r (⊥ : Graph α β) := by
  rw [← Graph.noEdge_empty]
  exact isRPseudoforest_noEdge ∅ r

/-- A finite bouquet `Graph.bouquet v F` is an `r`-pseudoforest if and only if `F.ncard ≤ r`. -/
theorem isRPseudoforest_bouquet_iff (v : α) (F : Set β) [Finite F] (r : ℕ) :
    IsRPseudoforest r (Graph.bouquet v F) ↔ F.ncard ≤ r := by
  have hVfin : Finite V(Graph.bouquet v F) := by
    rw [Graph.vertexSet_bouquet]; exact finite_singleton v
  have hEeq : E(Graph.bouquet v F) = F := by ext; simp
  have hEfin : Finite E(Graph.bouquet v F) := by rw [hEeq]; infer_instance
  have hconn : (Graph.bouquet v F).Connected :=
    Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_bouquet v F)
  rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hconn, hEeq,
    Graph.vertexSet_bouquet, ncard_singleton]
  omega

/-- A nonempty finite banana `Graph.banana u w F` on distinct vertices `u ≠ w` is an
`r`-pseudoforest if and only if `F.ncard ≤ r + 1`. -/
theorem isRPseudoforest_banana_iff {u w : α} (huw : u ≠ w) (F : Set β)
    (hFne : F.Nonempty) [Finite F] (r : ℕ) :
    IsRPseudoforest r (Graph.banana u w F) ↔ F.ncard ≤ r + 1 := by
  have hVfin : Finite V(Graph.banana u w F) := by
    rw [Graph.vertexSet_banana]; exact (finite_singleton w).insert u
  have hEfin : Finite E(Graph.banana u w F) := by
    rw [Graph.edgeSet_banana]; infer_instance
  have hconn : (Graph.banana u w F).Connected :=
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana hFne)
  rw [connected_isRPseudoforest_iff_ncard_edgeSet_add_one_le hconn, Graph.edgeSet_banana,
    Graph.vertexSet_banana, ncard_pair huw]
  omega

end Benchmarks

end Papers.arxiv_2011_12500
