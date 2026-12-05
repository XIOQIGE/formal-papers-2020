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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Balanced Graph Edge Partition (`arXiv:2012.09451`)

This module formalizes the foundational definitions and structural API from Sections 2, 3, and 5
of Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang Zhang, and Kian-Lee Tan,
*Enhancing Balanced Graph Edge Partition with Effective Local Search* (`arXiv:2012.09451`).

## Main definitions

* `Papers.arxiv_2012_09451.edgeVerts`: the set `V(E')` of vertices incident to an edge set `E'`
  (`main.tex:214-217`).
* `Papers.arxiv_2012_09451.EdgePartition`: a `k`-edge partition `P = {E_1, ..., E_k}` of a
  simple graph `G` (`main.tex:219-220`), together with `part`, `partVerts`, `partFinset`,
  `partVertsFinset`, `balanceThreshold`, `IsAlphaBalanced` (`main.tex:221-222`),
  `totalVertexCopies`, `replicationFactor` (`main.tex:223-225`), `optimalRF` (`main.tex:226`),
  and `averageDegree` (`main.tex:477,493`).
* `Papers.arxiv_2012_09451.EdgePartition.Reachable` (Definition 3.1, `main.tex:244-246`),
  `Papers.arxiv_2012_09451.EdgePartition.IsAdjustable` (Definition 3.2, `main.tex:248-250`),
  `Papers.arxiv_2012_09451.EdgePartition.blockSubgraph`,
  `Papers.arxiv_2012_09451.EdgePartition.IsBlock`, and
  `Papers.arxiv_2012_09451.EdgePartition.IsVertexBlock` (Definition 3.3, `main.tex:258-262`).
* `Papers.arxiv_2012_09451.EdgePartition.adjEdgesIncident` and
  `Papers.arxiv_2012_09451.EdgePartition.adjEdgesCrossing` (`main.tex:297-298`).
* `Papers.arxiv_2012_09451.EdgePartition.AreIndepBlocks` and
  `Papers.arxiv_2012_09451.EdgePartition.IsIndepBlockSet`
  (Definition 5.1, `indepBlockDef`, `main.tex:402-406`).

## Main results

* Double-counting identity `EdgePartition.totalVertexCopies_eq_sum_partCount` and degree bound
  `EdgePartition.partCount_le_degree`.
* Attainment and lower bound `exists_optimal_partition`, `one_le_replicationFactor_of_no_isolated`,
  and `one_le_optimalRF_of_no_isolated`.
* Connected-component characterization `EdgePartition.isBlock_iff_exists_connectedComponent`,
  disjointness of distinct blocks, and incident-edge decomposition for blocks.
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph

section EdgeSetVerts

variable {V : Type*}

/-- The set `V(E')` of vertices appearing as endpoints of edges in `E'` (`main.tex:214-217`). -/
def edgeVerts (E' : Set (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ E', v ∈ e}

@[simp]
theorem mem_edgeVerts {E' : Set (Sym2 V)} {v : V} :
    v ∈ edgeVerts E' ↔ ∃ e ∈ E', v ∈ e := by
  unfold edgeVerts
  rfl

@[simp]
theorem edgeVerts_empty : edgeVerts (∅ : Set (Sym2 V)) = ∅ := by
  ext v
  simp

theorem edgeVerts_mono {E₁ E₂ : Set (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeVerts E₁ ⊆ edgeVerts E₂ := by
  rintro v ⟨e, he, hv⟩
  exact ⟨e, h he, hv⟩

theorem edgeVerts_union (E₁ E₂ : Set (Sym2 V)) :
    edgeVerts (E₁ ∪ E₂) = edgeVerts E₁ ∪ edgeVerts E₂ := by
  ext v
  simp only [mem_edgeVerts, Set.mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

theorem edgeVerts_insert (e : Sym2 V) (E' : Set (Sym2 V)) :
    edgeVerts (insert e E') = {v : V | v ∈ e} ∪ edgeVerts E' := by
  ext v
  simp only [mem_edgeVerts, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e', rfl | he', hv⟩
    · exact Or.inl hv
    · exact Or.inr ⟨e', he', hv⟩
  · rintro (hv | ⟨e', he', hv⟩)
    · exact ⟨e, Or.inl rfl, hv⟩
    · exact ⟨e', Or.inr he', hv⟩

/-- The `Finset` of vertices appearing in a finite edge set `E'` (`main.tex:214-217`). -/
def edgeVertsFinset [Fintype V] [DecidableEq V] (E' : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ E', v ∈ e

@[simp]
theorem mem_edgeVertsFinset [Fintype V] [DecidableEq V] {E' : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVertsFinset E' ↔ ∃ e ∈ E', v ∈ e := by
  simp [edgeVertsFinset]

@[simp, norm_cast]
theorem coe_edgeVertsFinset [Fintype V] [DecidableEq V] (E' : Finset (Sym2 V)) :
    (edgeVertsFinset E' : Set V) = edgeVerts (E' : Set (Sym2 V)) := by
  ext v
  simp

theorem edgeVertsFinset_mono [Fintype V] [DecidableEq V] {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeVertsFinset E₁ ⊆ edgeVertsFinset E₂ := by
  intro v hv
  rw [mem_edgeVertsFinset] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact ⟨e, h he, hve⟩

theorem edgeVertsFinset_union [Fintype V] [DecidableEq V] (E₁ E₂ : Finset (Sym2 V)) :
    edgeVertsFinset (E₁ ∪ E₂) = edgeVertsFinset E₁ ∪ edgeVertsFinset E₂ := by
  ext v
  simp only [mem_edgeVertsFinset, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

theorem card_edgeVertsFinset_le_two_mul [Fintype V] [DecidableEq V] (E' : Finset (Sym2 V)) :
    (edgeVertsFinset E').card ≤ 2 * E'.card := by
  classical
  induction E' using Finset.induction_on with
  | empty =>
    simp [edgeVertsFinset]
  | insert e s hes ih =>
    have hsub : edgeVertsFinset (insert e s) ⊆ e.toFinset ∪ edgeVertsFinset s := by
      intro v hv
      rw [mem_edgeVertsFinset] at hv
      obtain ⟨e', he', hve'⟩ := hv
      rw [Finset.mem_union, Sym2.mem_toFinset, mem_edgeVertsFinset]
      rcases Finset.mem_insert.mp he' with rfl | hs
      · exact Or.inl hve'
      · exact Or.inr ⟨e', hs, hve'⟩
    have hcard_e : e.toFinset.card ≤ 2 := by
      rcases e with ⟨a, b⟩
      have hsub2 : (s(a, b) : Sym2 V).toFinset ⊆ ({a, b} : Finset V) := by
        intro x hx
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        simpa using hx
      calc
        (s(a, b) : Sym2 V).toFinset.card ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub2
        _ ≤ 2 := Finset.card_le_two
    calc
      (edgeVertsFinset (insert e s)).card ≤ (e.toFinset ∪ edgeVertsFinset s).card :=
        Finset.card_le_card hsub
      _ ≤ e.toFinset.card + (edgeVertsFinset s).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 * s.card := by omega
      _ = 2 * (insert e s).card := by
        rw [Finset.card_insert_of_notMem hes]
        omega

end EdgeSetVerts

section EdgePartitionCore

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A `k`-edge partition `P = {E_1, ..., E_k}` of `G = (V, E)` (`main.tex:219-220`), represented
by the unique part index `assign e : Fin k` of each edge `e ∈ G.edgeSet`. -/
@[ext]
structure EdgePartition (G : SimpleGraph V) (k : ℕ) where
  /-- Assignment of each edge of `G` to one of the `k` parts. -/
  assign : G.edgeSet → Fin k

namespace EdgePartition

/-- The edge subset `E_i ⊆ E(G)` assigned to part `i` (`main.tex:219-220`). -/
def part (P : EdgePartition G k) (i : Fin k) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ h : e ∈ G.edgeSet, P.assign ⟨e, h⟩ = i}

theorem mem_part_iff (P : EdgePartition G k) {i : Fin k} {e : Sym2 V} :
    e ∈ P.part i ↔ ∃ h : e ∈ G.edgeSet, P.assign ⟨e, h⟩ = i := by
  unfold part
  rfl

theorem mem_edgeSet_of_mem_part {P : EdgePartition G k} {i : Fin k} {e : Sym2 V}
    (he : e ∈ P.part i) : e ∈ G.edgeSet :=
  ((P.mem_part_iff).mp he).1

theorem assign_eq_of_mem_part {P : EdgePartition G k} {i : Fin k} {e : Sym2 V}
    (he : e ∈ P.part i) : P.assign ⟨e, P.mem_edgeSet_of_mem_part he⟩ = i :=
  ((P.mem_part_iff).mp he).2

theorem mem_part_assign (P : EdgePartition G k) (e : G.edgeSet) :
    (e : Sym2 V) ∈ P.part (P.assign e) :=
  (P.mem_part_iff).mpr ⟨e.2, rfl⟩

theorem part_subset_edgeSet (P : EdgePartition G k) (i : Fin k) :
    P.part i ⊆ G.edgeSet :=
  fun _ h ↦ P.mem_edgeSet_of_mem_part h

theorem disjoint_part (P : EdgePartition G k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (P.part i) (P.part j) := by
  rw [Set.disjoint_left]
  intro e hi hj
  rw [mem_part_iff] at hi hj
  obtain ⟨_, hi⟩ := hi
  obtain ⟨_, hj⟩ := hj
  exact hij (hi.symm.trans hj)

theorem iUnion_part (P : EdgePartition G k) :
    (⋃ i : Fin k, P.part i) = G.edgeSet := by
  ext e
  simp only [Set.mem_iUnion, mem_part_iff]
  constructor
  · rintro ⟨_, he, _⟩
    exact he
  · intro he
    exact ⟨P.assign ⟨e, he⟩, he, rfl⟩

theorem ext_part {P Q : EdgePartition G k} (h : ∀ i, P.part i = Q.part i) : P = Q := by
  apply EdgePartition.ext
  funext ⟨e, he⟩
  have hmem : e ∈ Q.part (P.assign ⟨e, he⟩) := by
    rw [← h]
    exact (P.mem_part_iff).mpr ⟨he, rfl⟩
  exact ((Q.mem_part_iff).mp hmem).2.symm

/-- Construct an `EdgePartition G k` from `k` edge sets covering `G.edgeSet` (`main.tex:219-220`).
When the sets are pairwise disjoint, `part_ofParts` recovers each `parts i`. -/
noncomputable def ofParts (parts : Fin k → Set (Sym2 V))
    (hcov : (⋃ i, parts i) = G.edgeSet) : EdgePartition G k where
  assign e :=
    Classical.choose (Set.mem_iUnion.mp (by rw [hcov]; exact e.2 : (e : Sym2 V) ∈ ⋃ i, parts i))

theorem part_ofParts (parts : Fin k → Set (Sym2 V))
    (hdisj : Pairwise fun i j ↦ Disjoint (parts i) (parts j))
    (hcov : (⋃ i, parts i) = G.edgeSet) (i : Fin k) :
    (ofParts parts hcov).part i = parts i := by
  ext e
  rw [mem_part_iff]
  constructor
  · rintro ⟨he, hi⟩
    have hmem : e ∈ parts ((ofParts parts hcov).assign ⟨e, he⟩) := by
      unfold ofParts
      exact Classical.choose_spec
        (Set.mem_iUnion.mp (by rw [hcov]; exact he : e ∈ ⋃ j, parts j))
    rwa [hi] at hmem
  · intro hei
    have he : e ∈ G.edgeSet := by
      rw [← hcov]
      exact Set.mem_iUnion.mpr ⟨i, hei⟩
    refine ⟨he, ?_⟩
    have hmem : e ∈ parts ((ofParts parts hcov).assign ⟨e, he⟩) := by
      unfold ofParts
      exact Classical.choose_spec
        (Set.mem_iUnion.mp (by rw [hcov]; exact he : e ∈ ⋃ j, parts j))
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hmem hei

/-- The vertex set `V(E_i)` of vertices appearing in part `E_i` (`main.tex:214-217`). -/
def partVerts (P : EdgePartition G k) (i : Fin k) : Set V :=
  edgeVerts (P.part i)

theorem partVerts_eq_edgeVerts (P : EdgePartition G k) (i : Fin k) :
    P.partVerts i = edgeVerts (P.part i) := by
  unfold partVerts
  rfl

theorem mem_partVerts_iff (P : EdgePartition G k) {i : Fin k} {v : V} :
    v ∈ P.partVerts i ↔ ∃ e ∈ P.part i, v ∈ e := by
  unfold partVerts
  exact mem_edgeVerts

theorem mem_partVerts_iff_exists_adj (P : EdgePartition G k) {i : Fin k} {v : V} :
    v ∈ P.partVerts i ↔ ∃ w : V, s(v, w) ∈ P.part i := by
  rw [mem_partVerts_iff]
  constructor
  · rintro ⟨e, he, hve⟩
    rcases e with ⟨a, b⟩
    rw [Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact ⟨b, he⟩
    · exact ⟨a, Sym2.eq_swap ▸ he⟩
  · rintro ⟨w, hw⟩
    exact ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩

theorem adj_of_mem_part {P : EdgePartition G k} {i : Fin k} {u v : V}
    (h : s(u, v) ∈ P.part i) : G.Adj u v :=
  G.mem_edgeSet.mp (P.mem_edgeSet_of_mem_part h)

/-- The subgraph `G[E_i] = (V(E_i), E_i)` induced by edge set `E_i` (`main.tex:216-217`). -/
def partSubgraph (P : EdgePartition G k) (i : Fin k) : G.Subgraph where
  verts := P.partVerts i
  Adj u v := s(u, v) ∈ P.part i
  adj_sub h := adj_of_mem_part h
  edge_vert h := (P.mem_partVerts_iff).mpr ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩

@[simp]
theorem partSubgraph_verts (P : EdgePartition G k) (i : Fin k) :
    (P.partSubgraph i).verts = P.partVerts i := by
  unfold partSubgraph
  rfl

@[simp]
theorem partSubgraph_adj (P : EdgePartition G k) (i : Fin k) (u v : V) :
    (P.partSubgraph i).Adj u v ↔ s(u, v) ∈ P.part i := by
  unfold partSubgraph
  rfl

@[simp]
theorem partSubgraph_edgeSet (P : EdgePartition G k) (i : Fin k) :
    (P.partSubgraph i).edgeSet = P.part i := by
  ext e
  rcases e with ⟨u, v⟩
  exact P.partSubgraph_adj i u v

/-- Move a single edge `e ∈ G.edgeSet` to part `j` (`main.tex:365-367`). -/
def moveEdge [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet) (j : Fin k) :
    EdgePartition G k where
  assign := Function.update P.assign e j

@[simp]
theorem moveEdge_assign_self [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet) (j : Fin k) :
    (P.moveEdge e j).assign e = j := by
  unfold moveEdge
  exact Function.update_self e j P.assign

theorem moveEdge_assign_ne [DecidableEq V] (P : EdgePartition G k) {e e' : G.edgeSet}
    (hne : e' ≠ e) (j : Fin k) :
    (P.moveEdge e j).assign e' = P.assign e' := by
  unfold moveEdge
  exact Function.update_of_ne hne j P.assign

theorem part_moveEdge_of_ne [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet) {j l : Fin k}
    (hl : l ≠ P.assign e) (hlj : l ≠ j) :
    (P.moveEdge e j).part l = P.part l := by
  ext f
  simp only [mem_part_iff]
  constructor
  · rintro ⟨hf, hassign⟩
    refine ⟨hf, ?_⟩
    by_cases hfe : (⟨f, hf⟩ : G.edgeSet) = e
    · subst hfe
      rw [P.moveEdge_assign_self] at hassign
      exact absurd hassign.symm hlj
    · rwa [P.moveEdge_assign_ne hfe] at hassign
  · rintro ⟨hf, hassign⟩
    refine ⟨hf, ?_⟩
    have hfe : (⟨f, hf⟩ : G.edgeSet) ≠ e := fun h ↦ by
      rw [h] at hassign
      exact hl hassign.symm
    rwa [P.moveEdge_assign_ne hfe]

theorem part_moveEdge_source [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet) {j : Fin k}
    (hj : j ≠ P.assign e) :
    (P.moveEdge e j).part (P.assign e) = P.part (P.assign e) \ {(e : Sym2 V)} := by
  ext f
  simp only [mem_part_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf, hassign⟩
    by_cases hfe : (⟨f, hf⟩ : G.edgeSet) = e
    · subst hfe
      rw [P.moveEdge_assign_self] at hassign
      exact absurd hassign hj
    · refine ⟨⟨hf, ?_⟩, fun h ↦ hfe (Subtype.ext h)⟩
      rwa [P.moveEdge_assign_ne hfe] at hassign
  · rintro ⟨⟨hf, hassign⟩, hne⟩
    have hfe : (⟨f, hf⟩ : G.edgeSet) ≠ e := fun h ↦ hne (congrArg Subtype.val h)
    refine ⟨hf, ?_⟩
    rwa [P.moveEdge_assign_ne hfe]

theorem part_moveEdge_target [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet) (j : Fin k) :
    (P.moveEdge e j).part j = insert (e : Sym2 V) (P.part j) := by
  ext f
  simp only [mem_part_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hf, hassign⟩
    by_cases hfe : (⟨f, hf⟩ : G.edgeSet) = e
    · exact Or.inl (congrArg Subtype.val hfe)
    · right
      refine ⟨hf, ?_⟩
      rwa [P.moveEdge_assign_ne hfe] at hassign
  · rintro (rfl | ⟨hf, hassign⟩)
    · exact ⟨e.2, P.moveEdge_assign_self e j⟩
    · refine ⟨hf, ?_⟩
      by_cases hfe : (⟨f, hf⟩ : G.edgeSet) = e
      · subst hfe
        exact P.moveEdge_assign_self _ j
      · rwa [P.moveEdge_assign_ne hfe]

theorem partVerts_moveEdge_subset_source [DecidableEq V] (P : EdgePartition G k) (e : G.edgeSet)
    {j : Fin k} (hj : j ≠ P.assign e) :
    (P.moveEdge e j).partVerts (P.assign e) ⊆ P.partVerts (P.assign e) := by
  rw [partVerts, partVerts, P.part_moveEdge_source e hj]
  exact edgeVerts_mono Set.sdiff_subset

theorem partVerts_subset_moveEdge_of_ne_source [DecidableEq V] (P : EdgePartition G k)
    (e : G.edgeSet) {j l : Fin k} (hl : l ≠ P.assign e) :
    P.partVerts l ⊆ (P.moveEdge e j).partVerts l := by
  by_cases hlj : l = j
  · subst hlj
    rw [partVerts, partVerts, P.part_moveEdge_target e l]
    exact edgeVerts_mono (Set.subset_insert _ _)
  · rw [partVerts, partVerts, P.part_moveEdge_of_ne e hl hlj]

/-- Simultaneously reassign edges according to a partial target map `target : G.edgeSet → Option
(Fin k)`: edges with `target e = some j` move to `j`, while edges with `target e = none` stay. -/
def moveEdges (P : EdgePartition G k) (target : G.edgeSet → Option (Fin k)) :
    EdgePartition G k where
  assign e := (target e).getD (P.assign e)

@[simp]
theorem moveEdges_assign (P : EdgePartition G k) (target : G.edgeSet → Option (Fin k))
    (e : G.edgeSet) :
    (P.moveEdges target).assign e = (target e).getD (P.assign e) := by
  unfold moveEdges
  rfl

end EdgePartition

end EdgePartitionCore

section FinitePartMetrics

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

/-- Finite edge set `E_i` of part `i` (`main.tex:219-220`). -/
def partFinset (P : EdgePartition G k) (i : Fin k) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ if h : e ∈ G.edgeSet then P.assign ⟨e, h⟩ = i else False

@[simp]
theorem mem_partFinset (P : EdgePartition G k) {i : Fin k} {e : Sym2 V} :
    e ∈ P.partFinset i ↔ e ∈ P.part i := by
  simp only [partFinset, Finset.mem_filter, mem_edgeFinset, mem_part_iff]
  constructor
  · rintro ⟨he, h⟩
    simp only [he, ↓reduceDIte] at h
    exact ⟨he, h⟩
  · rintro ⟨he, h⟩
    exact ⟨he, by simp only [he, ↓reduceDIte]; exact h⟩

@[simp, norm_cast]
theorem coe_partFinset (P : EdgePartition G k) (i : Fin k) :
    (P.partFinset i : Set (Sym2 V)) = P.part i := by
  ext e
  simp

theorem disjoint_partFinset (P : EdgePartition G k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (P.partFinset i) (P.partFinset j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rw [mem_partFinset] at hi hj
  exact Set.disjoint_left.mp (P.disjoint_part hij) hi hj

theorem biUnion_partFinset [DecidableEq V] (P : EdgePartition G k) :
    Finset.univ.biUnion P.partFinset = G.edgeFinset := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_partFinset, mem_edgeFinset,
    mem_part_iff]
  constructor
  · rintro ⟨_, he, _⟩
    exact he
  · intro he
    exact ⟨P.assign ⟨e, he⟩, he, rfl⟩

theorem sum_card_partFinset (P : EdgePartition G k) :
    ∑ i : Fin k, (P.partFinset i).card = G.edgeFinset.card := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ P.disjoint_partFinset hij), P.biUnion_partFinset]

end EdgePartition

end FinitePartMetrics

section GraphPartMetrics

variable {V : Type*} [Fintype V]

namespace EdgePartition

/-- The workload balance threshold `⌈α |E| / k⌉` (`main.tex:222`). -/
noncomputable def balanceThreshold (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) : ℕ :=
  ⌈α * (G.edgeFinset.card : ℝ) / (k : ℝ)⌉₊

theorem balanceThreshold_eq_ceil (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) :
    balanceThreshold G k α = ⌈α * (G.edgeFinset.card : ℝ) / (k : ℝ)⌉₊ := by
  unfold balanceThreshold
  rfl

/-- Average degree `d̃ = 2 |E| / |V|` of `G` (`main.tex:477,493`). -/
noncomputable def averageDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)

theorem averageDegree_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageDegree G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
  unfold averageDegree
  rfl

theorem averageDegree_eq_sum_degrees_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  unfold averageDegree
  congr 1
  have hhand := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast hhand.symm

end EdgePartition

end GraphPartMetrics

section FinitePartBalance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

/-- A `k`-edge partition is `α`-balanced if every part satisfies `|E_i| ≤ ⌈α |E| / k⌉`
(`main.tex:221-222`). -/
def IsAlphaBalanced (P : EdgePartition G k) (α : ℝ) : Prop :=
  ∀ i : Fin k, (P.partFinset i).card ≤ balanceThreshold G k α

theorem isAlphaBalanced_iff (P : EdgePartition G k) (α : ℝ) :
    P.IsAlphaBalanced α ↔ ∀ i : Fin k, (P.partFinset i).card ≤ balanceThreshold G k α := by
  unfold IsAlphaBalanced
  rfl

end EdgePartition

end FinitePartBalance

section FiniteVertMetrics

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

/-- Finite vertex set `V(E_i)` of vertices appearing in part `i` (`main.tex:214-217`). -/
def partVertsFinset (P : EdgePartition G k) (i : Fin k) : Finset V :=
  edgeVertsFinset (P.partFinset i)

@[simp]
theorem mem_partVertsFinset (P : EdgePartition G k) {i : Fin k} {v : V} :
    v ∈ P.partVertsFinset i ↔ v ∈ P.partVerts i := by
  simp [partVertsFinset, partVerts]

@[simp, norm_cast]
theorem coe_partVertsFinset (P : EdgePartition G k) (i : Fin k) :
    (P.partVertsFinset i : Set V) = P.partVerts i := by
  ext v
  simp

/-- The set of parts containing vertex `v`. -/
def partsOfVertex (P : EdgePartition G k) (v : V) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ v ∈ P.partVertsFinset i

@[simp]
theorem mem_partsOfVertex (P : EdgePartition G k) {v : V} {i : Fin k} :
    i ∈ P.partsOfVertex v ↔ v ∈ P.partVerts i := by
  simp [partsOfVertex]

/-- Number `p_v` of parts in `P` containing vertex `v` (`main.tex:519`). -/
def partCount (P : EdgePartition G k) (v : V) : ℕ :=
  (P.partsOfVertex v).card

theorem partCount_eq_card (P : EdgePartition G k) (v : V) :
    P.partCount v = (P.partsOfVertex v).card := by
  unfold partCount
  rfl

theorem partCount_le_k (P : EdgePartition G k) (v : V) : P.partCount v ≤ k := by
  simpa [partCount] using Finset.card_le_univ (P.partsOfVertex v)

theorem partCount_le_degree (P : EdgePartition G k) (v : V) : P.partCount v ≤ G.degree v := by
  classical
  have hex : ∀ i : Fin k, i ∈ P.partsOfVertex v → ∃ w ∈ G.neighborFinset v, s(v, w) ∈ P.part i := by
    intro i hi
    rw [mem_partsOfVertex, mem_partVerts_iff_exists_adj] at hi
    obtain ⟨w, hw⟩ := hi
    exact ⟨w, (G.mem_neighborFinset v w).mpr (adj_of_mem_part hw), hw⟩
  let f : Fin k → V := fun i ↦
    if h : i ∈ P.partsOfVertex v then Classical.choose (hex i h) else v
  have hcard : (P.partsOfVertex v).card ≤ (G.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · simp only [Finset.mem_coe] at hi ⊢
      have hspec := Classical.choose_spec (hex i hi)
      simpa only [f, hi, ↓reduceDIte] using hspec.1
    · simp only [Finset.mem_coe] at hi₁ hi₂
      have hf₁ : f i₁ = Classical.choose (hex i₁ hi₁) := by
        simp only [f, hi₁, ↓reduceDIte]
      have hf₂ : f i₂ = Classical.choose (hex i₂ hi₂) := by
        simp only [f, hi₂, ↓reduceDIte]
      have h1 : s(v, f i₁) ∈ P.part i₁ := hf₁ ▸ (Classical.choose_spec (hex i₁ hi₁)).2
      have h2 : s(v, f i₂) ∈ P.part i₂ := hf₂ ▸ (Classical.choose_spec (hex i₂ hi₂)).2
      by_contra hne
      rw [heq] at h1
      exact Set.disjoint_left.mp (P.disjoint_part hne) h1 h2
  calc
    P.partCount v = (P.partsOfVertex v).card := rfl
    _ ≤ (G.neighborFinset v).card := hcard
    _ = G.degree v := G.card_neighborFinset_eq_degree v

theorem one_le_partCount_of_exists_adj (P : EdgePartition G k) {v : V} (h : ∃ w, G.Adj v w) :
    1 ≤ P.partCount v := by
  obtain ⟨w, hw⟩ := h
  have he : s(v, w) ∈ G.edgeSet := G.mem_edgeSet.mpr hw
  let i := P.assign ⟨s(v, w), he⟩
  have hi : i ∈ P.partsOfVertex v := by
    rw [mem_partsOfVertex, mem_partVerts_iff]
    exact ⟨s(v, w), (P.mem_part_iff).mpr ⟨he, rfl⟩, Sym2.mem_mk_left v w⟩
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-- Total number of vertex copies `∑_{i=1}^k |V(E_i)|` (`main.tex:224,255`). -/
def totalVertexCopies (P : EdgePartition G k) : ℕ :=
  ∑ i : Fin k, (P.partVertsFinset i).card

theorem totalVertexCopies_eq_sum (P : EdgePartition G k) :
    P.totalVertexCopies = ∑ i : Fin k, (P.partVertsFinset i).card := by
  unfold totalVertexCopies
  rfl

theorem totalVertexCopies_mono {P Q : EdgePartition G k}
    (h : ∀ i : Fin k, (P.partVertsFinset i).card ≤ (Q.partVertsFinset i).card) :
    P.totalVertexCopies ≤ Q.totalVertexCopies := by
  rw [totalVertexCopies_eq_sum, totalVertexCopies_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ h i

theorem totalVertexCopies_eq_sum_partCount (P : EdgePartition G k) :
    P.totalVertexCopies = ∑ v : V, P.partCount v := by
  simp only [totalVertexCopies, partCount, partsOfVertex, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  simp

theorem totalVertexCopies_le_two_mul_edges (P : EdgePartition G k) :
    P.totalVertexCopies ≤ 2 * G.edgeFinset.card := by
  calc
    P.totalVertexCopies = ∑ i : Fin k, (edgeVertsFinset (P.partFinset i)).card := rfl
    _ ≤ ∑ i : Fin k, 2 * (P.partFinset i).card :=
      Finset.sum_le_sum fun i _ ↦ card_edgeVertsFinset_le_two_mul _
    _ = 2 * ∑ i : Fin k, (P.partFinset i).card := (Finset.mul_sum _ _ _).symm
    _ = 2 * G.edgeFinset.card := by rw [P.sum_card_partFinset]

theorem totalVertexCopies_le_k_mul_card (P : EdgePartition G k) :
    P.totalVertexCopies ≤ k * Fintype.card V := by
  rw [P.totalVertexCopies_eq_sum_partCount]
  calc
    ∑ v : V, P.partCount v ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ P.partCount_le_k v
    _ = Fintype.card V * k := by simp
    _ = k * Fintype.card V := mul_comm _ _

theorem card_le_totalVertexCopies_of_no_isolated (P : EdgePartition G k)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    Fintype.card V ≤ P.totalVertexCopies := by
  rw [P.totalVertexCopies_eq_sum_partCount]
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, P.partCount v :=
      Finset.sum_le_sum fun v _ ↦ P.one_le_partCount_of_exists_adj (hiso v)

/-- The replication factor `RF(P) = (1 / |V|) ∑_{i=1}^k |V(E_i)|` (`main.tex:223-225`). -/
noncomputable def replicationFactor (P : EdgePartition G k) : ℝ :=
  (P.totalVertexCopies : ℝ) / (Fintype.card V : ℝ)

theorem replicationFactor_eq_div (P : EdgePartition G k) :
    P.replicationFactor = (P.totalVertexCopies : ℝ) / (Fintype.card V : ℝ) := by
  unfold replicationFactor
  rfl

theorem replicationFactor_le_of_totalVertexCopies_le {P Q : EdgePartition G k}
    (h : P.totalVertexCopies ≤ Q.totalVertexCopies) :
    P.replicationFactor ≤ Q.replicationFactor := by
  rw [replicationFactor_eq_div, replicationFactor_eq_div]
  gcongr

theorem replicationFactor_nonneg (P : EdgePartition G k) : 0 ≤ P.replicationFactor := by
  unfold replicationFactor
  positivity

theorem replicationFactor_le_iff [Nonempty V] {P Q : EdgePartition G k} :
    P.replicationFactor ≤ Q.replicationFactor ↔ P.totalVertexCopies ≤ Q.totalVertexCopies := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold replicationFactor
  rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le]

theorem replicationFactor_lt_iff [Nonempty V] {P Q : EdgePartition G k} :
    P.replicationFactor < Q.replicationFactor ↔ P.totalVertexCopies < Q.totalVertexCopies := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold replicationFactor
  rw [div_lt_div_iff_of_pos_right hpos, Nat.cast_lt]

theorem one_le_replicationFactor_of_no_isolated [Nonempty V] (P : EdgePartition G k)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    1 ≤ P.replicationFactor := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold replicationFactor
  rw [one_le_div hpos]
  exact_mod_cast P.card_le_totalVertexCopies_of_no_isolated hiso

end EdgePartition

end FiniteVertMetrics

section GraphOptimalRF

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace EdgePartition

/-- Optimal replication factor for the `α`-balanced `k`-Edge Partition Problem (`main.tex:226`). -/
noncomputable def optimalRF (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : EdgePartition G k, P.IsAlphaBalanced α ∧ P.replicationFactor = r}

end EdgePartition

end GraphOptimalRF

section FiniteOptimalMetrics

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

theorem exists_optimal_partition {α : ℝ} (hfeas : ∃ P : EdgePartition G k, P.IsAlphaBalanced α) :
    ∃ P_opt : EdgePartition G k, P_opt.IsAlphaBalanced α ∧
      P_opt.replicationFactor = optimalRF G k α ∧
      ∀ Q : EdgePartition G k, Q.IsAlphaBalanced α →
        P_opt.replicationFactor ≤ Q.replicationFactor := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ P : EdgePartition G k, P.IsAlphaBalanced α ∧ P.replicationFactor = r}
  have hne : S.Nonempty := by
    obtain ⟨P, hP⟩ := hfeas
    exact ⟨P.replicationFactor, P, hP, rfl⟩
  have hfin : S.Finite := by
    have : Finite (EdgePartition G k) :=
      Finite.of_injective EdgePartition.assign fun P Q h ↦ by
        apply EdgePartition.ext
        exact h
    refine (Set.finite_range (fun P : EdgePartition G k ↦ P.replicationFactor)).subset ?_
    rintro r ⟨P, _, rfl⟩
    exact ⟨P, rfl⟩
  have hne_fin : hfin.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hfin.mem_toFinset.mpr hr⟩
  obtain ⟨r_min, hr_mem, hr_le⟩ := Finset.exists_min_image hfin.toFinset id hne_fin
  have hr_S : r_min ∈ S := hfin.mem_toFinset.mp hr_mem
  have hmin : ∀ r ∈ S, r_min ≤ r := fun r hr ↦ hr_le r (hfin.mem_toFinset.mpr hr)
  have hsInf : optimalRF G k α = r_min := by
    unfold optimalRF
    exact le_antisymm (csInf_le ⟨r_min, fun r hr ↦ hmin r hr⟩ hr_S) (le_csInf hne hmin)
  obtain ⟨P_opt, hPbal, hPrf⟩ := hr_S
  refine ⟨P_opt, hPbal, hPrf.trans hsInf.symm, fun Q hQbal ↦ ?_⟩
  rw [hPrf]
  exact hmin Q.replicationFactor ⟨Q, hQbal, rfl⟩

theorem optimalRF_le_replicationFactor {α : ℝ} {P : EdgePartition G k} (hP : P.IsAlphaBalanced α) :
    optimalRF G k α ≤ P.replicationFactor := by
  obtain ⟨P_opt, _, hopt, hmin⟩ := exists_optimal_partition ⟨P, hP⟩
  rw [← hopt]
  exact hmin P hP

theorem one_le_optimalRF_of_no_isolated [Nonempty V] {α : ℝ}
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hfeas : ∃ P : EdgePartition G k, P.IsAlphaBalanced α) :
    1 ≤ optimalRF G k α := by
  obtain ⟨P_opt, _, hopt, _⟩ := exists_optimal_partition hfeas
  rw [← hopt]
  exact P_opt.one_le_replicationFactor_of_no_isolated hiso

end EdgePartition

end FiniteOptimalMetrics

section AdjustableAndBlocks

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace EdgePartition

/-- Definition 3.1 (**Reachability**, `main.tex:244-246`): part `E_i` is *reachable* for an edge
`e` if `E_i` contains both endpoints of `e` (i.e., `∀ v ∈ e, v ∈ V(E_i)`). -/
def Reachable (P : EdgePartition G k) (i : Fin k) (e : Sym2 V) : Prop :=
  ∀ v ∈ e, v ∈ P.partVerts i

theorem reachable_mem_iff (P : EdgePartition G k) {i : Fin k} {e : Sym2 V} :
    P.Reachable i e ↔ ∀ v ∈ e, v ∈ P.partVerts i := by
  unfold Reachable
  rfl

theorem reachable_iff (P : EdgePartition G k) {i : Fin k} {u v : V} :
    P.Reachable i s(u, v) ↔ u ∈ P.partVerts i ∧ v ∈ P.partVerts i := by
  constructor
  · intro h
    exact ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨hu, hv⟩ x hx
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv

theorem reachable_self {P : EdgePartition G k} {i : Fin k} {e : Sym2 V} (he : e ∈ P.part i) :
    P.Reachable i e :=
  fun _ hv ↦ (P.mem_partVerts_iff).mpr ⟨e, he, hv⟩

/-- Definition 3.2 (**Adjustable Edge**, `main.tex:248-250`): an edge `e ∈ E_i` is *adjustable*
if there exists another part `E_j` (`j ≠ i`) containing both endpoints of `e`. -/
def IsAdjustable (P : EdgePartition G k) (e : Sym2 V) : Prop :=
  ∃ (h : e ∈ G.edgeSet) (j : Fin k), j ≠ P.assign ⟨e, h⟩ ∧ P.Reachable j e

theorem isAdjustable_iff (P : EdgePartition G k) {i : Fin k} {e : Sym2 V} (he : e ∈ P.part i) :
    P.IsAdjustable e ↔ ∃ j : Fin k, j ≠ i ∧ P.Reachable j e := by
  constructor
  · rintro ⟨h, j, hjne, hreach⟩
    have hass := P.assign_eq_of_mem_part he
    rw [hass] at hjne
    exact ⟨j, hjne, hreach⟩
  · rintro ⟨j, hjne, hreach⟩
    exact ⟨P.mem_edgeSet_of_mem_part he, j, (P.assign_eq_of_mem_part he).symm ▸ hjne, hreach⟩

/-- The set `E*` of all adjustable edges of `P` (`main.tex:259`). -/
def adjustableEdges (P : EdgePartition G k) : Set (Sym2 V) :=
  {e : Sym2 V | P.IsAdjustable e}

/-- The set of non-adjustable edges in part `E_i`. -/
def nonAdjustableEdges (P : EdgePartition G k) (i : Fin k) : Set (Sym2 V) :=
  {e ∈ P.part i | ¬ P.IsAdjustable e}

/-- The subgraph `G[E_i] - E*` obtained by deleting all adjustable edges from `G[E_i]`
(`main.tex:258-262`). Its vertex set is `V(E_i)` and its edges are `E_i \ E*`. -/
def blockSubgraph (P : EdgePartition G k) (i : Fin k) : G.Subgraph where
  verts := P.partVerts i
  Adj u v := s(u, v) ∈ P.part i ∧ ¬ P.IsAdjustable s(u, v)
  adj_sub h := adj_of_mem_part h.1
  edge_vert h := (P.mem_partVerts_iff).mpr ⟨s(_, _), h.1, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩

@[simp]
theorem blockSubgraph_verts (P : EdgePartition G k) (i : Fin k) :
    (P.blockSubgraph i).verts = P.partVerts i := by
  unfold blockSubgraph
  rfl

@[simp]
theorem blockSubgraph_adj (P : EdgePartition G k) (i : Fin k) (u v : V) :
    (P.blockSubgraph i).Adj u v ↔ s(u, v) ∈ P.part i ∧ ¬ P.IsAdjustable s(u, v) := by
  unfold blockSubgraph
  rfl

@[simp]
theorem blockSubgraph_edgeSet (P : EdgePartition G k) (i : Fin k) :
    (P.blockSubgraph i).edgeSet = P.nonAdjustableEdges i := by
  ext e
  rcases e with ⟨u, v⟩
  exact P.blockSubgraph_adj i u v

theorem blockSubgraph_le_partSubgraph (P : EdgePartition G k) (i : Fin k) :
    P.blockSubgraph i ≤ P.partSubgraph i :=
  ⟨fun _ hv ↦ hv, fun {_ _} h ↦ h.1⟩

/-- Definition 3.3 (**Block**, `main.tex:258-262`): a subgraph `C` of `G` is a *block* of part
`E_i` if it is a connected component (maximal connected subgraph) of `G[E_i] - E*`. -/
def IsBlock (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) : Prop :=
  Maximal (fun K : G.Subgraph ↦ K ≤ P.blockSubgraph i ∧ K.Connected) C

theorem isBlock_iff (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) :
    P.IsBlock i C ↔ Maximal (fun K : G.Subgraph ↦ K ≤ P.blockSubgraph i ∧ K.Connected) C := by
  unfold IsBlock
  rfl

/-- Definition 3.3 (**Vertex Block**, `main.tex:260-261`): a block consisting of a single vertex. -/
def IsVertexBlock (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) : Prop :=
  P.IsBlock i C ∧ C.verts.Subsingleton

theorem isVertexBlock_iff (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) :
    P.IsVertexBlock i C ↔ P.IsBlock i C ∧ C.verts.Subsingleton := by
  unfold IsVertexBlock
  rfl

theorem IsVertexBlock.isBlock {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsVertexBlock i C) : P.IsBlock i C :=
  ((P.isVertexBlock_iff i C).mp hC).1

theorem IsVertexBlock.subsingleton {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsVertexBlock i C) : C.verts.Subsingleton :=
  ((P.isVertexBlock_iff i C).mp hC).2

theorem IsBlock.le_blockSubgraph {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C ≤ P.blockSubgraph i :=
  hC.prop.1

theorem IsBlock.connected {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C.Connected :=
  hC.prop.2

theorem IsBlock.verts_subset {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C.verts ⊆ P.partVerts i :=
  hC.le_blockSubgraph.1

theorem IsBlock.verts_nonempty {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C.verts.Nonempty :=
  hC.connected.nonempty

theorem IsBlock.edgeSet_subset_nonAdjustable {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C.edgeSet ⊆ P.nonAdjustableEdges i := by
  rw [← P.blockSubgraph_edgeSet i]
  exact Subgraph.edgeSet_mono hC.le_blockSubgraph

theorem IsBlock.edgeSet_subset_part {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) : C.edgeSet ⊆ P.part i :=
  fun _ he ↦ (hC.edgeSet_subset_nonAdjustable he).1

theorem IsBlock.not_isAdjustable_of_mem_edgeSet {P : EdgePartition G k} {i : Fin k}
    {C : G.Subgraph} (hC : P.IsBlock i C) {e : Sym2 V} (he : e ∈ C.edgeSet) :
    ¬ P.IsAdjustable e :=
  (hC.edgeSet_subset_nonAdjustable he).2

/-- The subgraph of `G` corresponding to a connected component `c` of `G[E_i] - E*`. -/
def blockOfComponent (P : EdgePartition G k) (i : Fin k)
    (c : (P.blockSubgraph i).coe.ConnectedComponent) : G.Subgraph :=
  (P.blockSubgraph i).induce (Subtype.val '' c.supp)

private theorem blockOfComponent_le (P : EdgePartition G k) (i : Fin k)
    (c : (P.blockSubgraph i).coe.ConnectedComponent) :
    P.blockOfComponent i c ≤ P.blockSubgraph i := by
  refine ⟨?_, fun {_ _} h ↦ h.2.2⟩
  rintro _ ⟨v, _, rfl⟩
  exact v.2

theorem blockOfComponent_connected (P : EdgePartition G k) (i : Fin k)
    (c : (P.blockSubgraph i).coe.ConnectedComponent) :
    (P.blockOfComponent i c).Connected := by
  refine Subgraph.connected_iff.mpr ⟨⟨?_⟩, ?_⟩
  · rintro ⟨u, ⟨u', hu', rfl⟩⟩ ⟨v, ⟨v', hv', rfl⟩⟩
    have hreach : (P.blockSubgraph i).coe.Reachable u' v' := by
      rw [ConnectedComponent.mem_supp_iff] at hu' hv'
      exact ConnectedComponent.exact (hu'.trans hv'.symm)
    obtain ⟨w⟩ := hreach
    have liftWalk : ∀ {x y : (P.blockSubgraph i).verts}
        (hx : x ∈ c.supp) (hy : y ∈ c.supp),
        (P.blockSubgraph i).coe.Walk x y →
        (P.blockOfComponent i c).coe.Walk ⟨x.1, ⟨x, hx, rfl⟩⟩ ⟨y.1, ⟨y, hy, rfl⟩⟩ := by
      intro x y hx hy p
      induction p with
      | nil => exact Walk.nil
      | @cons a b d hab p' ih =>
        have hb : b ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (ConnectedComponent.sound (Adj.reachable hab.symm)).trans hx
        have hstep : (P.blockOfComponent i c).coe.Adj
            ⟨a.1, ⟨a, hx, rfl⟩⟩ ⟨b.1, ⟨b, hb, rfl⟩⟩ :=
          ⟨⟨a, hx, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
        exact Walk.cons hstep (ih hb hy)
    exact ⟨liftWalk hu' hv' w⟩
  · obtain ⟨v, hv⟩ := c.nonempty_supp
    exact ⟨v.1, v, hv, rfl⟩

/-- Every block of `E_i` is the induced subgraph of a connected component of `G[E_i] - E*`
(`main.tex:258-262`). -/
theorem isBlock_iff_exists_connectedComponent (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) :
    P.IsBlock i C ↔ ∃ c : (P.blockSubgraph i).coe.ConnectedComponent,
      C = P.blockOfComponent i c := by
  constructor
  · intro hC
    obtain ⟨v, hv⟩ := hC.verts_nonempty
    let v' : (P.blockSubgraph i).verts := ⟨v, hC.verts_subset hv⟩
    let c := (P.blockSubgraph i).coe.connectedComponentMk v'
    refine ⟨c, ?_⟩
    have hle : C ≤ P.blockOfComponent i c := by
      have hvsub : C.verts ⊆ (P.blockOfComponent i c).verts := by
        intro u hu
        have hu' : u ∈ (P.blockSubgraph i).verts := hC.verts_subset hu
        refine ⟨⟨u, hu'⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff]
        have hreach : C.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hC.connected.coe ⟨u, hu⟩ ⟨v, hv⟩
        exact ConnectedComponent.sound (hreach.map (Subgraph.inclusion hC.le_blockSubgraph))
      refine ⟨hvsub, fun {x y} hxy ↦ ?_⟩
      exact ⟨hvsub (C.edge_vert hxy), hvsub (C.edge_vert hxy.symm), hC.le_blockSubgraph.2 hxy⟩
    have hge : P.blockOfComponent i c ≤ C :=
      hC.le_of_ge ⟨P.blockOfComponent_le i c, P.blockOfComponent_connected i c⟩ hle
    exact le_antisymm hle hge
  · rintro ⟨c, rfl⟩
    refine ⟨⟨P.blockOfComponent_le i c, P.blockOfComponent_connected i c⟩, ?_⟩
    intro K ⟨hKsub, hKconn⟩ hle
    obtain ⟨v, hv⟩ := (P.blockOfComponent_connected i c).nonempty
    obtain ⟨v', hv', rfl⟩ := hv
    have hvK : v'.1 ∈ K.verts := hle.1 ⟨v', hv', rfl⟩
    have hvsub : K.verts ⊆ (P.blockOfComponent i c).verts := by
      intro u hu
      refine ⟨⟨u, hKsub.1 hu⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hv' ⊢
      have hreach : K.coe.Reachable ⟨u, hu⟩ ⟨v'.1, hvK⟩ := hKconn.coe ⟨u, hu⟩ ⟨v'.1, hvK⟩
      exact (ConnectedComponent.sound (hreach.map (Subgraph.inclusion hKsub))).trans hv'
    exact ⟨hvsub, fun {x y} hxy ↦
      ⟨hvsub (K.edge_vert hxy), hvsub (K.edge_vert hxy.symm), hKsub.2 hxy⟩⟩

theorem IsBlock.adj_of_blockSubgraph_adj {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) {u v : V} (hu : u ∈ C.verts) (huv : (P.blockSubgraph i).Adj u v) :
    v ∈ C.verts ∧ C.Adj u v := by
  obtain ⟨c, rfl⟩ := (P.isBlock_iff_exists_connectedComponent i C).mp hC
  obtain ⟨u', hu', rfl⟩ := hu
  have hv_mem : v ∈ (P.blockSubgraph i).verts := (P.blockSubgraph i).edge_vert huv.symm
  let v' : (P.blockSubgraph i).verts := ⟨v, hv_mem⟩
  have hv_supp : v' ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hu' ⊢
    exact (ConnectedComponent.sound (Adj.reachable huv.symm)).trans hu'
  have hvC : v ∈ (P.blockOfComponent i c).verts := ⟨v', hv_supp, rfl⟩
  exact ⟨hvC, ⟨u', hu', rfl⟩, hvC, huv⟩

theorem IsBlock.eq_of_mem_verts {P : EdgePartition G k} {i : Fin k} {C₁ C₂ : G.Subgraph}
    (h₁ : P.IsBlock i C₁) (h₂ : P.IsBlock i C₂) {v : V} (hv₁ : v ∈ C₁.verts)
    (hv₂ : v ∈ C₂.verts) : C₁ = C₂ := by
  obtain ⟨c₁, rfl⟩ := (P.isBlock_iff_exists_connectedComponent i C₁).mp h₁
  obtain ⟨c₂, rfl⟩ := (P.isBlock_iff_exists_connectedComponent i C₂).mp h₂
  obtain ⟨v₁, hv₁', h1⟩ := hv₁
  obtain ⟨v₂, hv₂', h2⟩ := hv₂
  have hv_eq : v₁ = v₂ := Subtype.ext (h1.trans h2.symm)
  subst hv_eq
  rw [ConnectedComponent.mem_supp_iff] at hv₁' hv₂'
  rw [← hv₁', hv₂']

theorem IsBlock.disjoint_verts_of_ne {P : EdgePartition G k} {i : Fin k} {C₁ C₂ : G.Subgraph}
    (h₁ : P.IsBlock i C₁) (h₂ : P.IsBlock i C₂) (hne : C₁ ≠ C₂) :
    Disjoint C₁.verts C₂.verts := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  exact hne (h₁.eq_of_mem_verts h₂ hv₁ hv₂)

theorem isVertexBlock_iff_edgeSet_empty {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) :
    P.IsVertexBlock i C ↔ C.edgeSet = ∅ := by
  constructor
  · rintro ⟨_, hsub⟩
    ext e
    rcases e with ⟨u, v⟩
    simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    intro huv
    exact G.ne_of_adj (C.adj_sub huv) (hsub (C.edge_vert huv) (C.edge_vert huv.symm))
  · intro hempty
    refine ⟨hC, fun u hu v hv ↦ ?_⟩
    have hreach : C.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hC.connected.coe ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => rfl
    | cons hadj _ =>
      have hmem : s(u, _) ∈ C.edgeSet := hadj
      rw [hempty] at hmem
      exact hmem.elim

/-- All adjustable edges in `E_i` incident to at least one vertex of `C` (`main.tex:264,297`). -/
def adjEdgesIncident (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) : Set (Sym2 V) :=
  {e ∈ P.part i | P.IsAdjustable e ∧ ∃ v ∈ C.verts, v ∈ e}

theorem mem_adjEdgesIncident_iff (P : EdgePartition G k) {i : Fin k} {C : G.Subgraph}
    {e : Sym2 V} :
    e ∈ P.adjEdgesIncident i C ↔ e ∈ P.part i ∧ P.IsAdjustable e ∧ ∃ v ∈ C.verts, v ∈ e := by
  unfold adjEdgesIncident
  rfl

/-- Adjustable edges in `E_i` with exactly one endpoint in `V(C)` (`main.tex:298`). -/
def adjEdgesCrossing (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) : Set (Sym2 V) :=
  {e ∈ P.part i | P.IsAdjustable e ∧ (∃ u ∈ C.verts, u ∈ e) ∧ (∃ v ∉ C.verts, v ∈ e)}

theorem mem_adjEdgesCrossing_iff (P : EdgePartition G k) {i : Fin k} {C : G.Subgraph}
    {e : Sym2 V} :
    e ∈ P.adjEdgesCrossing i C ↔
      e ∈ P.part i ∧ P.IsAdjustable e ∧ (∃ u ∈ C.verts, u ∈ e) ∧ (∃ v ∉ C.verts, v ∈ e) := by
  unfold adjEdgesCrossing
  rfl

/-- Move all edges belonging to a subgraph `C` to part `j`, leaving all other edges unchanged. -/
noncomputable def moveSubgraphEdges (P : EdgePartition G k) (C : G.Subgraph) (j : Fin k) :
    EdgePartition G k := by
  classical
  exact P.moveEdges fun e ↦ if (e : Sym2 V) ∈ C.edgeSet then some j else none

theorem moveSubgraphEdges_assign_of_mem (P : EdgePartition G k) {C : G.Subgraph} (j : Fin k)
    {e : G.edgeSet} (he : (e : Sym2 V) ∈ C.edgeSet) :
    (P.moveSubgraphEdges C j).assign e = j := by
  classical
  unfold moveSubgraphEdges
  simp [he]

theorem moveSubgraphEdges_assign_of_notMem (P : EdgePartition G k) {C : G.Subgraph} (j : Fin k)
    {e : G.edgeSet} (he : (e : Sym2 V) ∉ C.edgeSet) :
    (P.moveSubgraphEdges C j).assign e = P.assign e := by
  classical
  unfold moveSubgraphEdges
  simp [he]

/-- Finite vertex set `V(C)` of a subgraph `C` on a finite vertex type. -/
noncomputable def subgraphVertsFinset [Fintype V] (C : G.Subgraph) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ C.verts

@[simp]
theorem mem_subgraphVertsFinset [Fintype V] {C : G.Subgraph} {v : V} :
    v ∈ subgraphVertsFinset C ↔ v ∈ C.verts := by
  classical
  simp [subgraphVertsFinset]

/-- Finite edge set `E(C)` of a subgraph `C` on a finite graph. -/
noncomputable def subgraphEdgesFinset [Fintype V] [DecidableRel G.Adj] (C : G.Subgraph) :
    Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ C.edgeSet

@[simp]
theorem mem_subgraphEdgesFinset [Fintype V] [DecidableRel G.Adj] {C : G.Subgraph}
    {e : G.edgeSet} :
    e ∈ subgraphEdgesFinset C ↔ (e : Sym2 V) ∈ C.edgeSet := by
  classical
  simp [subgraphEdgesFinset]

/-- Finite set of adjustable edges in `E_i` incident on `C` (`A_inc(C)`). -/
noncomputable def adjEdgesIncidentFinset [Fintype V] [DecidableRel G.Adj]
    (P : EdgePartition G k) (i : Fin k) (C : G.Subgraph) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ P.adjEdgesIncident i C

@[simp]
theorem mem_adjEdgesIncidentFinset [Fintype V] [DecidableRel G.Adj] (P : EdgePartition G k)
    (i : Fin k) (C : G.Subgraph) {e : G.edgeSet} :
    e ∈ P.adjEdgesIncidentFinset i C ↔ (e : Sym2 V) ∈ P.adjEdgesIncident i C := by
  classical
  simp [adjEdgesIncidentFinset]

theorem adjEdgesCrossing_subset_adjEdgesIncident (P : EdgePartition G k) (i : Fin k)
    (C : G.Subgraph) :
    P.adjEdgesCrossing i C ⊆ P.adjEdgesIncident i C :=
  fun _ ⟨hp, hadj, hu, _⟩ ↦ ⟨hp, hadj, hu⟩

/-- Any edge in `E_i` crossing the boundary of a block `C` must be adjustable. -/
theorem isAdjustable_of_mem_part_crossing_block {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) {u v : V} (he : s(u, v) ∈ P.part i) (hu : u ∈ C.verts)
    (hv : v ∉ C.verts) : P.IsAdjustable s(u, v) := by
  by_contra hnot
  exact hv (hC.adj_of_blockSubgraph_adj hu ⟨he, hnot⟩).1

/-- Every edge of `E_i` incident to a block `C` belongs either to `C.edgeSet` or to
`P.adjEdgesIncident i C`. -/
theorem mem_part_incident_block_iff {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) {e : Sym2 V} :
    (e ∈ P.part i ∧ ∃ v ∈ C.verts, v ∈ e) ↔ e ∈ C.edgeSet ∨ e ∈ P.adjEdgesIncident i C := by
  constructor
  · rintro ⟨he, v, hv, hve⟩
    by_cases hadj : P.IsAdjustable e
    · exact Or.inr ⟨he, hadj, v, hv, hve⟩
    · left
      rcases e with ⟨a, b⟩
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact (hC.adj_of_blockSubgraph_adj hv ⟨he, hadj⟩).2
      · exact (hC.adj_of_blockSubgraph_adj hv ⟨Sym2.eq_swap ▸ he, Sym2.eq_swap ▸ hadj⟩).2.symm
  · rintro (he | ⟨he, _, hv⟩)
    · rcases e with ⟨a, b⟩
      exact ⟨hC.edgeSet_subset_part he, a, C.edge_vert he, Sym2.mem_mk_left a b⟩
    · exact ⟨he, hv⟩

theorem disjoint_block_edgeSet_adjEdgesIncident {P : EdgePartition G k} {i : Fin k} {C : G.Subgraph}
    (hC : P.IsBlock i C) :
    Disjoint C.edgeSet (P.adjEdgesIncident i C) := by
  rw [Set.disjoint_left]
  intro e heC heAdj
  exact hC.not_isAdjustable_of_mem_edgeSet heC heAdj.2.1

/-- A block paired with the part index `i : Fin k` to which it belongs. -/
@[ext]
structure LocatedBlock (P : EdgePartition G k) where
  /-- Part index containing the block. -/
  partIdx : Fin k
  /-- Underlying subgraph representing the block. -/
  subgraph : G.Subgraph
  /-- Proof that `subgraph` is a block of `partIdx`. -/
  isBlock : P.IsBlock partIdx subgraph

/-- Definition 5.1 (**Independent Blocks**, `indepBlockDef`, `main.tex:402-406`): two blocks are
*independent* if they belong to the same part or the shortest distance between their vertex sets
in `G` is at least `2` (using extended graph distance `G.edist` so disconnected vertices have
distance `⊤ ≥ 2`). -/
def AreIndepBlocks (P : EdgePartition G k) (B₁ B₂ : LocatedBlock P) : Prop :=
  B₁.partIdx = B₂.partIdx ∨ ∀ u ∈ B₁.subgraph.verts, ∀ v ∈ B₂.subgraph.verts, 2 ≤ G.edist u v

theorem areIndepBlocks_iff (P : EdgePartition G k) (B₁ B₂ : LocatedBlock P) :
    P.AreIndepBlocks B₁ B₂ ↔
      B₁.partIdx = B₂.partIdx ∨
        ∀ u ∈ B₁.subgraph.verts, ∀ v ∈ B₂.subgraph.verts, 2 ≤ G.edist u v := by
  unfold AreIndepBlocks
  rfl

theorem areIndepBlocks_symm {P : EdgePartition G k} {B₁ B₂ : LocatedBlock P}
    (h : P.AreIndepBlocks B₁ B₂) : P.AreIndepBlocks B₂ B₁ := by
  rcases h with heq | hdist
  · exact Or.inl heq.symm
  · right
    intro v hv u hu
    rw [edist_comm]
    exact hdist u hu v hv

/-- Definition 5.1 (**Independent Block Set**, `indepBlockDef`, `main.tex:404-406`): a set of
blocks is *independent* if every pair of blocks in it are independent. -/
def IsIndepBlockSet (P : EdgePartition G k) (Cset : Set (LocatedBlock P)) : Prop :=
  Cset.Pairwise fun B₁ B₂ ↦ P.AreIndepBlocks B₁ B₂

theorem isIndepBlockSet_iff (P : EdgePartition G k) (Cset : Set (LocatedBlock P)) :
    P.IsIndepBlockSet Cset ↔ Cset.Pairwise fun B₁ B₂ ↦ P.AreIndepBlocks B₁ B₂ := by
  unfold IsIndepBlockSet
  rfl

/-- Graph extended distance is at least `2` iff the vertices are distinct and non-adjacent. -/
theorem two_le_edist_iff {u v : V} :
    2 ≤ G.edist u v ↔ u ≠ v ∧ ¬ G.Adj u v := by
  have h1 : (2 : ℕ∞) ≤ G.edist u v ↔ ¬ G.edist u v ≤ 1 := by
    constructor
    · intro h2 hle
      have : (2 : ℕ∞) ≤ 1 := le_trans h2 hle
      norm_num at this
    · intro hnot
      have hlt : (1 : ℕ∞) < G.edist u v := lt_of_not_ge hnot
      exact Order.add_one_le_of_lt hlt
  rw [h1, edist_le_one_iff_adj_or_eq, not_or, and_comm]

theorem AreIndepBlocks.disjoint_verts_of_ne {P : EdgePartition G k} {B₁ B₂ : LocatedBlock P}
    (hind : P.AreIndepBlocks B₁ B₂) (hne : B₁ ≠ B₂) :
    Disjoint B₁.subgraph.verts B₂.subgraph.verts := by
  rcases hind with hp | hdist
  · have hsub : B₁.subgraph ≠ B₂.subgraph := fun h ↦ hne (LocatedBlock.ext hp h)
    have h2 : P.IsBlock B₁.partIdx B₂.subgraph := hp ▸ B₂.isBlock
    exact B₁.isBlock.disjoint_verts_of_ne h2 hsub
  · rw [Set.disjoint_left]
    intro v hv₁ hv₂
    exact (two_le_edist_iff.mp (hdist v hv₁ v hv₂)).1 rfl

end EdgePartition

end AdjustableAndBlocks

end Papers.arxiv_2012_09451
