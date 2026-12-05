module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card

/-!
# Phylogenetic Networks, Ancestral Profiles, and Cherry Operations

This module defines the foundational objects of Bai, Erdős, Semple, and Steel (2020)
(`arXiv:2012.00109`), strictly on canonical `Digraph`, `Digraph.IsAcyclic`, and
`TauCeti.ArrowWalk` carriers:

- `PhylogeneticNetwork`: rooted finite acyclic digraphs on leaf set `X` (including the 1-vertex
  trivial network when `|X| = 1`), with tree vertices `(1, 2)` and reticulations `(≥ 2, 1)`.
- Vertex and arc classifications (`IsTreeVertex`, `IsReticulation`, `IsStackArc`, `IsStackFree`,
  `IsBinary`, `IsTreeChild`, `IsTreeSibling`, `IsTimeConsistent`).
- Leaf-preserving isomorphisms (`NetworkIsoAlong`, `NetworkIso`, `Isomorphic`).
- Path counts (`pathCount`) via `TauCeti.ArrowWalk` and ancestral profiles (`ancestralVec`,
  `SameAncestralProfile`).
- Cherries (`IsCherry`) and reticulated cherries (`IsReticulatedCherry`).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

public section

section CoreDefinitions

/-- A phylogenetic network on a finite non-empty leaf set `X` with finite vertex set `V`
(following `orchard2.tex`, Section 2): a rooted acyclic simple digraph with unique root of
in-degree `0` and out-degree `2` (or `0` when `|V| = 1`), leaves `X` of out-degree `0` and
in-degree `1` (or `0` when `|V| = 1`), and all other vertices either tree vertices `(1, 2)` or
reticulations `(≥ 2, 1)`. -/
structure PhylogeneticNetwork (X : Type*) (V : Type*) [Fintype V] where
  /-- Underlying finite acyclic simple digraph of the phylogenetic network. -/
  digraph : Digraph V
  /-- Injective embedding of the leaf label set `X` into the vertex set `V`. -/
  leaf : X ↪ V
  /-- Unique root vertex of in-degree `0`. -/
  root : V
  nonempty_leaves : Nonempty X
  acyclic : digraph.IsAcyclic
  root_inDegree : digraph.inDegree root = 0
  root_outDegree :
    (Fintype.card V = 1 ∧ digraph.outDegree root = 0 ∧ ∃ x : X, leaf x = root) ∨
    (digraph.outDegree root = 2 ∧ root ∉ Set.range leaf)
  leaf_inDegree : ∀ x : X, digraph.inDegree (leaf x) = if Fintype.card V = 1 then 0 else 1
  leaf_outDegree : ∀ x : X, digraph.outDegree (leaf x) = 0
  internal_degree : ∀ v : V, v ≠ root → v ∉ Set.range leaf →
    (digraph.inDegree v = 1 ∧ digraph.outDegree v = 2) ∨
    (2 ≤ digraph.inDegree v ∧ digraph.outDegree v = 1)

namespace PhylogeneticNetwork

section BasicProperties

variable {X : Type*} {V : Type*} [Fintype V]

/-- Non-leaf vertices `V - X` of a phylogenetic network `N`. -/
abbrev NonLeaf (N : PhylogeneticNetwork X V) : Type _ := {v : V // v ∉ Set.range N.leaf}

/-- A vertex `v` is a tree vertex if it has in-degree `1` and out-degree `2`. -/
def IsTreeVertex (N : PhylogeneticNetwork X V) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2

@[simp] theorem isTreeVertex_iff (N : PhylogeneticNetwork X V) {v : V} :
    N.IsTreeVertex v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2 := .rfl

/-- A vertex `v` is a reticulation if it has in-degree at least `2` and out-degree `1`. -/
def IsReticulation (N : PhylogeneticNetwork X V) (v : V) : Prop :=
  2 ≤ N.digraph.inDegree v ∧ N.digraph.outDegree v = 1

@[simp] theorem isReticulation_iff (N : PhylogeneticNetwork X V) {v : V} :
    N.IsReticulation v ↔ 2 ≤ N.digraph.inDegree v ∧ N.digraph.outDegree v = 1 := .rfl

/-- A network is binary if every vertex has in-degree at most `2`. -/
def IsBinary (N : PhylogeneticNetwork X V) : Prop := ∀ v : V, N.digraph.inDegree v ≤ 2

@[simp] theorem isBinary_iff (N : PhylogeneticNetwork X V) :
    N.IsBinary ↔ ∀ v : V, N.digraph.inDegree v ≤ 2 := .rfl

/-- An arc `(u, v)` is a stack arc if both `u` and `v` are reticulations. -/
def IsStackArc (N : PhylogeneticNetwork X V) (u v : V) : Prop :=
  N.IsReticulation u ∧ N.IsReticulation v ∧ N.digraph.Adj u v

@[simp] theorem isStackArc_iff (N : PhylogeneticNetwork X V) {u v : V} :
    N.IsStackArc u v ↔ N.IsReticulation u ∧ N.IsReticulation v ∧ N.digraph.Adj u v := .rfl

/-- A phylogenetic network is stack-free if it has no stack arcs. -/
def IsStackFree (N : PhylogeneticNetwork X V) : Prop := ∀ u v : V, ¬ N.IsStackArc u v

@[simp] theorem isStackFree_iff (N : PhylogeneticNetwork X V) :
    N.IsStackFree ↔ ∀ u v : V, ¬ N.IsStackArc u v := .rfl

theorem finite_leaves (N : PhylogeneticNetwork X V) : Finite X :=
  Finite.of_injective N.leaf N.leaf.injective

theorem nonempty_vertices (N : PhylogeneticNetwork X V) : Nonempty V :=
  let ⟨x⟩ := N.nonempty_leaves
  ⟨N.leaf x⟩

theorem card_vertices_pos (N : PhylogeneticNetwork X V) : 0 < Fintype.card V :=
  @Fintype.card_pos V _ N.nonempty_vertices

theorem card_leaves_le_card_vertices [Fintype X] (N : PhylogeneticNetwork X V) :
    Fintype.card X ≤ Fintype.card V :=
  Fintype.card_le_of_injective N.leaf N.leaf.injective

theorem one_lt_card_vertices_of_one_lt_card_leaves [Fintype X]
    (N : PhylogeneticNetwork X V) (hX : 1 < Fintype.card X) :
    1 < Fintype.card V :=
  lt_of_lt_of_le hX N.card_leaves_le_card_vertices

theorem IsReticulation.ne_root {N : PhylogeneticNetwork X V} {v : V}
    (hv : N.IsReticulation v) : v ≠ N.root := by
  rw [isReticulation_iff] at hv
  rintro rfl
  have hr := N.root_inDegree
  linarith [hv.1]

theorem IsReticulation.notMem_range_leaf {N : PhylogeneticNetwork X V} {v : V}
    (hv : N.IsReticulation v) : v ∉ Set.range N.leaf := by
  rw [isReticulation_iff] at hv
  rintro ⟨x, rfl⟩
  have hl := N.leaf_outDegree x
  omega

theorem IsTreeVertex.ne_root {N : PhylogeneticNetwork X V} {v : V}
    (hv : N.IsTreeVertex v) : v ≠ N.root := by
  rw [isTreeVertex_iff] at hv
  rintro rfl
  have hr := N.root_inDegree
  omega

theorem IsTreeVertex.notMem_range_leaf {N : PhylogeneticNetwork X V} {v : V}
    (hv : N.IsTreeVertex v) : v ∉ Set.range N.leaf := by
  rw [isTreeVertex_iff] at hv
  rintro ⟨x, rfl⟩
  have hl := N.leaf_outDegree x
  omega

theorem IsReticulation.not_isTreeVertex {N : PhylogeneticNetwork X V} {v : V}
    (hv : N.IsReticulation v) : ¬ N.IsTreeVertex v := by
  rw [isReticulation_iff] at hv
  rw [isTreeVertex_iff]
  intro ht
  omega

theorem isReticulation_iff_outDegree_eq_one (N : PhylogeneticNetwork X V) {v : V} :
    N.IsReticulation v ↔ N.digraph.outDegree v = 1 := by
  rw [isReticulation_iff]
  refine ⟨fun h ↦ h.2, fun hout ↦ ?_⟩
  by_cases hroot : v = N.root
  · subst hroot
    rcases N.root_outDegree with ⟨_, h0, _⟩ | ⟨h2, _⟩ <;> omega
  · by_cases hleaf : v ∈ Set.range N.leaf
    · rcases hleaf with ⟨x, rfl⟩
      have hl := N.leaf_outDegree x
      omega
    · rcases N.internal_degree v hroot hleaf with ⟨_, h2⟩ | hret
      · omega
      · exact hret

theorem isRoot_iff_inDegree_eq_zero (N : PhylogeneticNetwork X V) {v : V} :
    v = N.root ↔ N.digraph.inDegree v = 0 := by
  refine ⟨fun h ↦ h ▸ N.root_inDegree, fun hin ↦ ?_⟩
  by_contra hne
  by_cases hleaf : v ∈ Set.range N.leaf
  · rcases hleaf with ⟨x, rfl⟩
    have hl := N.leaf_inDegree x
    split_ifs at hl with hcard
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hne (Subsingleton.elim (N.leaf x) N.root)
    · omega
  · rcases N.internal_degree v hne hleaf with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

theorem mem_range_leaf_iff_outDegree_eq_zero (N : PhylogeneticNetwork X V) {v : V} :
    v ∈ Set.range N.leaf ↔ N.digraph.outDegree v = 0 := by
  refine ⟨?_, fun hout ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact N.leaf_outDegree x
  · by_contra hnot
    by_cases hroot : v = N.root
    · subst hroot
      rcases N.root_outDegree with ⟨_, _, x, hx⟩ | ⟨h2, _⟩
      · exact hnot ⟨x, hx⟩
      · omega
    · rcases N.internal_degree v hroot hnot with ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega

theorem root_notMem_range_leaf_of_one_lt_card (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) : N.root ∉ Set.range N.leaf := by
  rcases N.root_outDegree with ⟨h1, _⟩ | ⟨_, hnot⟩
  · omega
  · exact hnot

theorem outDegree_eq_two_of_nonLeaf_not_ret (N : PhylogeneticNetwork X V) {v : V}
    (hv : v ∉ Set.range N.leaf) (hret : ¬ N.IsReticulation v) :
    N.digraph.outDegree v = 2 := by
  by_cases hroot : v = N.root
  · subst hroot
    rcases N.root_outDegree with ⟨_, _, x, hx⟩ | ⟨h2, _⟩
    · exact absurd ⟨x, hx⟩ hv
    · exact h2
  · rcases N.internal_degree v hroot hv with ⟨_, h2⟩ | hret'
    · exact h2
    · exact absurd ((N.isReticulation_iff).mpr hret') hret

/-- Classification of every vertex in a phylogenetic network. -/
theorem vertex_cases (N : PhylogeneticNetwork X V) (v : V) :
    v = N.root ∨ v ∈ Set.range N.leaf ∨ N.IsTreeVertex v ∨ N.IsReticulation v := by
  by_cases hr : v = N.root
  · exact Or.inl hr
  · by_cases hl : v ∈ Set.range N.leaf
    · exact Or.inr (Or.inl hl)
    · rcases N.internal_degree v hr hl with ht | hret
      · exact Or.inr (Or.inr (Or.inl ((N.isTreeVertex_iff).mpr ht)))
      · exact Or.inr (Or.inr (Or.inr ((N.isReticulation_iff).mpr hret)))

/-- If `v` has in-degree `1`, it has a unique parent. -/
theorem existsUnique_parent_of_inDegree_eq_one (N : PhylogeneticNetwork X V) {v : V}
    (hin : N.digraph.inDegree v = 1) : ∃! u : V, N.digraph.Adj u v := by
  rw [Digraph.inDegree_def, Set.ncard_eq_one] at hin
  rcases hin with ⟨u, hu⟩
  refine ⟨u, ?_, fun w hw ↦ ?_⟩
  · have : u ∈ N.digraph.inNeighborSet v := hu ▸ Set.mem_singleton u
    exact this
  · have : w ∈ N.digraph.inNeighborSet v := hw
    rw [hu] at this
    exact this

/-- The unique parent of a vertex `v` of in-degree `1` (or `v` itself otherwise). -/
noncomputable def parent (N : PhylogeneticNetwork X V) (v : V) : V := by
  classical
  exact if h : N.digraph.inDegree v = 1 then
    (N.existsUnique_parent_of_inDegree_eq_one h).choose else v

private lemma parent_eq_choose (N : PhylogeneticNetwork X V) {v : V}
    (hin : N.digraph.inDegree v = 1) :
    N.parent v = (N.existsUnique_parent_of_inDegree_eq_one hin).choose := by
  classical
  dsimp only [parent]
  exact dite_eq_left_of_eq_true (eq_true hin)

theorem parent_adj (N : PhylogeneticNetwork X V) {v : V} (hin : N.digraph.inDegree v = 1) :
    N.digraph.Adj (N.parent v) v := by
  rw [N.parent_eq_choose hin]
  exact (N.existsUnique_parent_of_inDegree_eq_one hin).choose_spec.1

theorem eq_parent_of_adj (N : PhylogeneticNetwork X V) {u v : V}
    (hin : N.digraph.inDegree v = 1) (huv : N.digraph.Adj u v) : u = N.parent v := by
  rw [N.parent_eq_choose hin]
  exact (N.existsUnique_parent_of_inDegree_eq_one hin).choose_spec.2 u huv

theorem adj_iff_eq_parent (N : PhylogeneticNetwork X V) {u v : V}
    (hin : N.digraph.inDegree v = 1) : N.digraph.Adj u v ↔ u = N.parent v :=
  ⟨N.eq_parent_of_adj hin, fun h ↦ h ▸ N.parent_adj hin⟩

/-- The unique parent of leaf `x` when `1 < Fintype.card V`. -/
noncomputable def leafParent (N : PhylogeneticNetwork X V) (x : X) : V :=
  N.parent (N.leaf x)

theorem leafParent_inDegree_eq_one (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) (x : X) : N.digraph.inDegree (N.leaf x) = 1 := by
  rw [N.leaf_inDegree x, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

theorem leafParent_adj (N : PhylogeneticNetwork X V) (hcard : 1 < Fintype.card V) (x : X) :
    N.digraph.Adj (N.leafParent x) (N.leaf x) :=
  N.parent_adj (N.leafParent_inDegree_eq_one hcard x)

theorem adj_leaf_iff (N : PhylogeneticNetwork X V) (hcard : 1 < Fintype.card V)
    {u : V} {x : X} : N.digraph.Adj u (N.leaf x) ↔ u = N.leafParent x :=
  N.adj_iff_eq_parent (N.leafParent_inDegree_eq_one hcard x)

theorem leafParent_notMem_range_leaf (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) (x : X) : N.leafParent x ∉ Set.range N.leaf := by
  rintro ⟨y, hy⟩
  have hadj := N.leafParent_adj hcard x
  rw [← hy] at hadj
  have h0 := N.leaf_outDegree y
  rw [Digraph.outDegree_eq_zero_iff] at h0
  exact h0 (N.leaf x) hadj

/-- If `v` has out-degree `1` (i.e. is a reticulation), it has a unique child. -/
theorem existsUnique_child_of_outDegree_eq_one (N : PhylogeneticNetwork X V) {v : V}
    (hout : N.digraph.outDegree v = 1) : ∃! w : V, N.digraph.Adj v w := by
  rw [Digraph.outDegree_def, Set.ncard_eq_one] at hout
  rcases hout with ⟨w, hw⟩
  refine ⟨w, ?_, fun z hz ↦ ?_⟩
  · have : w ∈ N.digraph.outNeighborSet v := hw ▸ Set.mem_singleton w
    exact this
  · have : z ∈ N.digraph.outNeighborSet v := hz
    rw [hw] at this
    exact this

/-- The unique child of a reticulation `v` (or `v` itself otherwise). -/
noncomputable def retChild (N : PhylogeneticNetwork X V) (v : V) : V := by
  classical
  exact if h : N.digraph.outDegree v = 1 then
    (N.existsUnique_child_of_outDegree_eq_one h).choose else v

private lemma retChild_eq_choose (N : PhylogeneticNetwork X V) {v : V}
    (hout : N.digraph.outDegree v = 1) :
    N.retChild v = (N.existsUnique_child_of_outDegree_eq_one hout).choose := by
  classical
  dsimp only [retChild]
  exact dite_eq_left_of_eq_true (eq_true hout)

theorem retChild_adj (N : PhylogeneticNetwork X V) {v : V} (hv : N.IsReticulation v) :
    N.digraph.Adj v (N.retChild v) := by
  rw [isReticulation_iff] at hv
  rw [N.retChild_eq_choose hv.2]
  exact (N.existsUnique_child_of_outDegree_eq_one hv.2).choose_spec.1

theorem adj_iff_eq_retChild (N : PhylogeneticNetwork X V) {v w : V} (hv : N.IsReticulation v) :
    N.digraph.Adj v w ↔ w = N.retChild v := by
  have hv' := hv
  rw [isReticulation_iff] at hv
  refine ⟨fun hvw ↦ ?_, fun h ↦ h ▸ N.retChild_adj hv'⟩
  rw [N.retChild_eq_choose hv.2]
  exact (N.existsUnique_child_of_outDegree_eq_one hv.2).choose_spec.2 w hvw

/-- A vertex of out-degree `2` with one known child `c` has a unique other child `w ≠ c`. -/
theorem existsUnique_otherChild (N : PhylogeneticNetwork X V) {v c : V}
    (hout : N.digraph.outDegree v = 2) (hvc : N.digraph.Adj v c) :
    ∃! w : V, w ≠ c ∧ N.digraph.Adj v w := by
  classical
  rw [Digraph.outDegree_eq_card_filter] at hout
  have hmem : c ∈ Finset.univ.filter (fun w ↦ N.digraph.Adj v w) := by simpa using hvc
  have hcard1 : ((Finset.univ.filter (fun w ↦ N.digraph.Adj v w)).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, hout]
  rw [Finset.card_eq_one] at hcard1
  rcases hcard1 with ⟨w, hw⟩
  have hmem_w : w ∈ (Finset.univ.filter (fun u ↦ N.digraph.Adj v u)).erase c := by
    rw [hw]; exact Finset.mem_singleton_self w
  rw [Finset.mem_erase, Finset.mem_filter] at hmem_w
  refine ⟨w, ⟨hmem_w.1, hmem_w.2.2⟩, fun z ⟨hzc, hvz⟩ ↦ ?_⟩
  have hz_mem : z ∈ (Finset.univ.filter (fun u ↦ N.digraph.Adj v u)).erase c :=
    Finset.mem_erase.mpr ⟨hzc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩⟩
  rw [hw, Finset.mem_singleton] at hz_mem
  exact hz_mem

/-- The other child of a vertex of out-degree `2` alongside a given child `c`. -/
noncomputable def otherChild (N : PhylogeneticNetwork X V) (v c : V) : V := by
  classical
  exact if h : N.digraph.outDegree v = 2 ∧ N.digraph.Adj v c then
    (N.existsUnique_otherChild h.1 h.2).choose else c

private lemma otherChild_eq_choose (N : PhylogeneticNetwork X V) {v c : V}
    (hout : N.digraph.outDegree v = 2) (hvc : N.digraph.Adj v c) :
    N.otherChild v c = (N.existsUnique_otherChild hout hvc).choose := by
  classical
  dsimp only [otherChild]
  exact dite_eq_left_of_eq_true (eq_true ⟨hout, hvc⟩)

theorem otherChild_ne (N : PhylogeneticNetwork X V) {v c : V}
    (hout : N.digraph.outDegree v = 2) (hvc : N.digraph.Adj v c) :
    N.otherChild v c ≠ c := by
  rw [N.otherChild_eq_choose hout hvc]
  exact (N.existsUnique_otherChild hout hvc).choose_spec.1.1

theorem otherChild_adj (N : PhylogeneticNetwork X V) {v c : V}
    (hout : N.digraph.outDegree v = 2) (hvc : N.digraph.Adj v c) :
    N.digraph.Adj v (N.otherChild v c) := by
  rw [N.otherChild_eq_choose hout hvc]
  exact (N.existsUnique_otherChild hout hvc).choose_spec.1.2

theorem eq_otherChild_of_adj_ne (N : PhylogeneticNetwork X V) {v c w : V}
    (hout : N.digraph.outDegree v = 2) (hvc : N.digraph.Adj v c)
    (hvw : N.digraph.Adj v w) (hwc : w ≠ c) : w = N.otherChild v c := by
  rw [N.otherChild_eq_choose hout hvc]
  exact (N.existsUnique_otherChild hout hvc).choose_spec.2 w ⟨hwc, hvw⟩

end BasicProperties

section SecondaryClasses

variable {X : Type*} {V : Type*} [Fintype V]

/-- A phylogenetic network is tree-child if every non-leaf vertex is a parent of a tree vertex
or a leaf (`orchard2.tex`, Section 3). -/
def IsTreeChild (N : PhylogeneticNetwork X V) : Prop :=
  ∀ v : V, v ∉ Set.range N.leaf →
    ∃ w : V, N.digraph.Adj v w ∧ (N.IsTreeVertex w ∨ w ∈ Set.range N.leaf)

theorem isTreeChild_iff (N : PhylogeneticNetwork X V) :
    N.IsTreeChild ↔
      ∀ v : V, v ∉ Set.range N.leaf →
        ∃ w : V, N.digraph.Adj v w ∧ (N.IsTreeVertex w ∨ w ∈ Set.range N.leaf) := .rfl

/-- A phylogenetic network is tree-sibling if every reticulation has a parent that is also a
parent of a tree vertex or a leaf (`orchard2.tex`, Section 3). -/
def IsTreeSibling (N : PhylogeneticNetwork X V) : Prop :=
  ∀ v : V, N.IsReticulation v →
    ∃ p w : V, N.digraph.Adj p v ∧ N.digraph.Adj p w ∧ w ≠ v ∧
      (N.IsTreeVertex w ∨ w ∈ Set.range N.leaf)

theorem isTreeSibling_iff (N : PhylogeneticNetwork X V) :
    N.IsTreeSibling ↔
      ∀ v : V, N.IsReticulation v →
        ∃ p w : V, N.digraph.Adj p v ∧ N.digraph.Adj p w ∧ w ≠ v ∧
          (N.IsTreeVertex w ∨ w ∈ Set.range N.leaf) := .rfl

/-- A phylogenetic network is time-consistent if there is a time-stamping `t : V → ℕ` such that
`t u = t v` on every reticulation arc and `t u < t v` on every tree arc (`orchard2.tex`, Sec 3). -/
def IsTimeConsistent (N : PhylogeneticNetwork X V) : Prop := by
  classical
  exact ∃ t : V → ℕ, ∀ u v : V, N.digraph.Adj u v →
    if N.IsReticulation v then t u = t v else t u < t v

theorem isTimeConsistent_iff (N : PhylogeneticNetwork X V) :
    N.IsTimeConsistent ↔
      ∃ t : V → ℕ, ∀ u v : V, N.digraph.Adj u v →
        (N.IsReticulation v → t u = t v) ∧ (¬ N.IsReticulation v → t u < t v) := by
  classical
  dsimp only [IsTimeConsistent]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun u v huv ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, fun u v huv ↦ ?_⟩⟩
  · have h := ht u v huv
    split_ifs at h with hr
    · exact ⟨fun _ ↦ h, fun hnr ↦ absurd hr hnr⟩
    · exact ⟨fun hr' ↦ absurd hr' hr, fun _ ↦ h⟩
  · obtain ⟨h1, h2⟩ := ht u v huv
    split_ifs with hr
    · exact h1 hr
    · exact h2 hr

end SecondaryClasses

end PhylogeneticNetwork

section Isomorphism

/-- Leaf-relabeling isomorphism between two phylogenetic networks along `e : X₁ ≃ X₂`. -/
structure NetworkIsoAlong {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : X₁ ≃ X₂) (N₁ : PhylogeneticNetwork X₁ V₁) (N₂ : PhylogeneticNetwork X₂ V₂) where
  /-- Digraph isomorphism between the underlying digraphs of `N₁` and `N₂`. -/
  toIso : N₁.digraph.Iso N₂.digraph
  /-- Compatibility of the isomorphism with the leaf embeddings along `e`. -/
  leaf_eq : ∀ x : X₁, toIso (N₁.leaf x) = N₂.leaf (e x)

/-- Isomorphism between two phylogenetic networks on the same leaf set `X` fixing `X`. -/
abbrev NetworkIso {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) :=
  NetworkIsoAlong (Equiv.refl X) N₁ N₂

/-- Two phylogenetic networks on `X` are isomorphic if there is a leaf-fixing digraph iso. -/
def Isomorphic {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) : Prop :=
  Nonempty (NetworkIso N₁ N₂)

theorem isomorphic_iff {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) :
    Isomorphic N₁ N₂ ↔ Nonempty (NetworkIso N₁ N₂) := .rfl

namespace NetworkIsoAlong

variable {X₁ X₂ X₃ V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- Identity isomorphism on a phylogenetic network `N`. -/
def refl {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) :
    NetworkIsoAlong (Equiv.refl X) N N where
  toIso := RelIso.refl N.digraph.Adj
  leaf_eq _ := rfl

/-- Inverse of a leaf-relabeling network isomorphism. -/
def symm {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    (φ : NetworkIsoAlong e N₁ N₂) : NetworkIsoAlong e.symm N₂ N₁ where
  toIso := φ.toIso.symm
  leaf_eq y := by
    apply φ.toIso.injective
    simp [φ.leaf_eq]

/-- Composition of two leaf-relabeling network isomorphisms. -/
def trans {e₁ : X₁ ≃ X₂} {e₂ : X₂ ≃ X₃}
    {N₁ : PhylogeneticNetwork X₁ V₁} {N₂ : PhylogeneticNetwork X₂ V₂}
    {N₃ : PhylogeneticNetwork X₃ V₃}
    (φ : NetworkIsoAlong e₁ N₁ N₂) (ψ : NetworkIsoAlong e₂ N₂ N₃) :
    NetworkIsoAlong (e₁.trans e₂) N₁ N₃ where
  toIso := φ.toIso.trans ψ.toIso
  leaf_eq x := by simp [φ.leaf_eq, ψ.leaf_eq]

theorem outDegree_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (v : V₁) :
    N₂.digraph.outDegree (φ.toIso v) = N₁.digraph.outDegree v :=
  Digraph.Iso.outDegree_eq φ.toIso v

theorem inDegree_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (v : V₁) :
    N₂.digraph.inDegree (φ.toIso v) = N₁.digraph.inDegree v :=
  Digraph.Iso.inDegree_eq φ.toIso v

theorem isReticulation_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (v : V₁) :
    N₂.IsReticulation (φ.toIso v) ↔ N₁.IsReticulation v := by
  simp only [PhylogeneticNetwork.isReticulation_iff, φ.inDegree_eq, φ.outDegree_eq]

theorem isTreeVertex_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (v : V₁) :
    N₂.IsTreeVertex (φ.toIso v) ↔ N₁.IsTreeVertex v := by
  simp only [PhylogeneticNetwork.isTreeVertex_iff, φ.inDegree_eq, φ.outDegree_eq]

theorem root_eq {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) :
    φ.toIso N₁.root = N₂.root := by
  rw [N₂.isRoot_iff_inDegree_eq_zero, φ.inDegree_eq, N₁.root_inDegree]

theorem mem_range_leaf_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) (v : V₁) :
    φ.toIso v ∈ Set.range N₂.leaf ↔ v ∈ Set.range N₁.leaf := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, φ.toIso.injective ?_⟩
    rw [φ.leaf_eq, e.apply_symm_apply, hy]
  · rintro ⟨x, rfl⟩
    exact ⟨e x, (φ.leaf_eq x).symm⟩

theorem isStackFree_iff {e : X₁ ≃ X₂} {N₁ : PhylogeneticNetwork X₁ V₁}
    {N₂ : PhylogeneticNetwork X₂ V₂} (φ : NetworkIsoAlong e N₁ N₂) :
    N₁.IsStackFree ↔ N₂.IsStackFree := by
  simp only [PhylogeneticNetwork.isStackFree_iff, PhylogeneticNetwork.isStackArc_iff]
  refine ⟨fun h u' v' ⟨hu', hv', huv'⟩ ↦ ?_, fun h u v ⟨hu, hv, huv⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.toIso.surjective u'
    obtain ⟨v, rfl⟩ := φ.toIso.surjective v'
    exact h u v ⟨(φ.isReticulation_iff u).mp hu', (φ.isReticulation_iff v).mp hv',
      φ.toIso.map_rel_iff.mp huv'⟩
  · exact h (φ.toIso u) (φ.toIso v) ⟨(φ.isReticulation_iff u).mpr hu,
      (φ.isReticulation_iff v).mpr hv, φ.toIso.map_rel_iff.mpr huv⟩

end NetworkIsoAlong

theorem Isomorphic.refl {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) :
    Isomorphic N N := ⟨NetworkIsoAlong.refl N⟩

theorem Isomorphic.symm {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (h : Isomorphic N₁ N₂) : Isomorphic N₂ N₁ := ⟨h.some.symm⟩

theorem Isomorphic.trans {X V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {N₃ : PhylogeneticNetwork X V₃}
    (h₁ : Isomorphic N₁ N₂) (h₂ : Isomorphic N₂ N₃) : Isomorphic N₁ N₃ :=
  ⟨h₁.some.trans h₂.some⟩

end Isomorphism

section PathCountsAndProfiles

private def arrowWalkListSet {V : Type*} (D : Digraph V) (u v : V) : Type _ :=
  {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v}

private lemma list_isChain_map_of_hom {V₁ V₂ : Type*} {r₁ : V₁ → V₁ → Prop} {r₂ : V₂ → V₂ → Prop}
    (f : r₁ →r r₂) : ∀ {l : List V₁}, l.IsChain r₁ → (l.map f).IsChain r₂
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | _ :: _ :: _, h =>
    List.isChain_cons_cons.mpr
      ⟨f.map_rel (List.isChain_cons_cons.mp h).1,
        list_isChain_map_of_hom f (List.isChain_cons_cons.mp h).2⟩

private noncomputable def arrowWalkConsEquiv {V : Type*} {D : Digraph V} {u v : V} (hne : u ≠ v) :
    TauCeti.ArrowWalk D.AdjHom u v ≃
      Σ w : {w : V // D.Adj u w}, TauCeti.ArrowWalk D.AdjHom w.1 v := by
  let e1 : TauCeti.ArrowWalk D.AdjHom u v ≃ arrowWalkListSet D u v := D.arrowWalkEquiv u v
  let e2 : arrowWalkListSet D u v ≃ Σ w : {w : V // D.Adj u w}, arrowWalkListSet D w.1 v :=
    { toFun := fun ⟨l, hl⟩ ↦ by
        rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · exact False.elim (by have := hl.2.1; simp_all)
        · exact False.elim (by
            have hx : x = u := by have := hl.2.1; simp_all
            have hv : x = v := by have := hl.2.2; simp_all
            exact hne (hx.symm.trans hv))
        · have hx : x = u := by have := hl.2.1; simp_all
          have hxy : D.Adj u y := hx ▸ (List.isChain_cons_cons.mp hl.1).1
          have hrest : (y :: rest).IsChain D.Adj := (List.isChain_cons_cons.mp hl.1).2
          have hlast : (y :: rest).getLast? = some v := by
            simpa [List.getLast?_cons_cons] using hl.2.2
          exact ⟨⟨y, hxy⟩, ⟨y :: rest, hrest, rfl, hlast⟩⟩
      invFun := fun ⟨⟨y, huy⟩, ⟨q, hq⟩⟩ ↦
        ⟨u :: q, by
          rcases q with _ | ⟨z, zs⟩
          · exact False.elim (by have := hq.2.1; simp_all)
          · have hzy : z = y := by have := hq.2.1; simp_all
            exact List.isChain_cons_cons.mpr ⟨hzy.symm ▸ huy, hq.1⟩,
          rfl, by
          rcases q with _ | ⟨z, zs⟩
          · exact False.elim (by have := hq.2.1; simp_all)
          · simpa [List.getLast?_cons_cons] using hq.2.2⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · exact False.elim (by have := hl.2.1; simp_all)
        · exact False.elim (by
            have hx : x = u := by have := hl.2.1; simp_all
            have hv : x = v := by have := hl.2.2; simp_all
            exact hne (hx.symm.trans hv))
        · have hx : x = u := by have := hl.2.1; simp_all
          apply Subtype.ext
          dsimp only
          exact congrArg (· :: y :: rest) hx.symm
      right_inv := fun ⟨⟨y, huy⟩, ⟨q, hq⟩⟩ ↦ by
        rcases q with _ | ⟨z, zs⟩
        · exact False.elim (by have := hq.2.1; simp_all)
        · have hzy : z = y := by have := hq.2.1; simp_all
          subst hzy
          rfl }
  let e3 : (Σ w : {w : V // D.Adj u w}, arrowWalkListSet D w.1 v) ≃
      Σ w : {w : V // D.Adj u w}, TauCeti.ArrowWalk D.AdjHom w.1 v :=
    Equiv.sigmaCongrRight fun w ↦ (D.arrowWalkEquiv w.1 v).symm
  exact e1.trans (e2.trans e3)

theorem finite_arrowWalk_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (u v : V) : Finite (TauCeti.ArrowWalk D.AdjHom u v) := by
  let _inst : Fintype V := Fintype.ofFinite V
  let f : TauCeti.ArrowWalk D.AdjHom u v → Σ n : ℕ, (Fin n → V) :=
    fun p ↦ ⟨p.vertices.length, fun i ↦ p.vertices.get i⟩
  let S : Set (Σ n : ℕ, (Fin n → V)) :=
    {x | x.1 ≤ Fintype.card V}
  have hf_mem : ∀ p, f p ∈ S := fun p ↦
    ((TauCeti.ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)).nodup.length_le_card
  let f' : TauCeti.ArrowWalk D.AdjHom u v → S := fun p ↦ ⟨f p, hf_mem p⟩
  let g : S → Σ n : Fin (Fintype.card V + 1), Fin n → V :=
    fun ⟨⟨n, l⟩, hn⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, l⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨n₁, l₁⟩, h₁⟩ ⟨⟨n₂, l₂⟩, h₂⟩ heq
    have hn : n₁ = n₂ :=
      congrArg (fun x : (Σ n : Fin (Fintype.card V + 1), Fin n → V) ↦ x.1.1) heq
    subst hn
    have hl : l₁ = l₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
    subst hl
    rfl
  have hf' : Function.Injective f' := by
    intro p₁ p₂ heq
    have hfx : f p₁ = f p₂ := congrArg Subtype.val heq
    have hlen : p₁.vertices.length = p₂.vertices.length := congrArg Sigma.fst hfx
    have hv : p₁.vertices = p₂.vertices := by
      apply List.ext_get hlen
      intro i hi₁ hi₂
      have hfun : (fun j : Fin p₁.vertices.length ↦ p₁.vertices.get j) ≍
          (fun j : Fin p₂.vertices.length ↦ p₂.vertices.get j) :=
        (Sigma.ext_iff.mp hfx).2
      exact (Fin.heq_fun_iff hlen).mp hfun ⟨i, hi₁⟩
    exact (D.arrowWalkEquiv u v).injective (Subtype.ext (by
      simpa [D.arrowWalkEquiv_apply_coe] using hv))
  have : Finite S := Finite.of_injective g hg
  exact Finite.of_injective f' hf'

/-- Number of directed paths (walks) from `u` to `v` in an acyclic finite digraph `D`. -/
noncomputable def pathCount {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (u v : V) : ℕ := by
  have := finite_arrowWalk_of_isAcyclic hD u v
  exact Nat.card (TauCeti.ArrowWalk D.AdjHom u v)

theorem pathCount_self {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) : pathCount hD v v = 1 := by
  have huniq : Unique (TauCeti.ArrowWalk D.AdjHom v v) :=
    { default := TauCeti.ArrowWalk.nil v
      uniq := fun p ↦ by
        have hlen : p.length = 0 :=
          (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) v p
        cases p with
        | nil => rfl
        | cons q e => simp at hlen }
  rw [pathCount]
  exact Nat.card_unique

theorem pathCount_eq_zero_of_not_reflTransGen {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hnot : ¬ ReflTransGen D.Adj u v) :
    pathCount hD u v = 0 := by
  have hemp : IsEmpty (TauCeti.ArrowWalk D.AdjHom u v) := ⟨fun p ↦
    hnot (D.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)⟩
  rw [pathCount]
  exact Nat.card_of_isEmpty

theorem pathCount_pos_iff_reflTransGen {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (u v : V) : 0 < pathCount hD u v ↔ ReflTransGen D.Adj u v := by
  have := finite_arrowWalk_of_isAcyclic hD u v
  rw [pathCount, Nat.card_pos_iff]
  refine ⟨fun ⟨⟨p⟩, _⟩ ↦ D.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩, fun h ↦ ?_⟩
  obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr h
  exact ⟨⟨p⟩, inferInstance⟩

theorem pathCount_rec {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (hne : u ≠ v) :
    pathCount hD u v =
      ∑ w ∈ (by classical exact Finset.univ.filter fun w : V ↦ D.Adj u w), pathCount hD w v := by
  classical
  have := finite_arrowWalk_of_isAcyclic hD u v
  have : ∀ w : {w : V // D.Adj u w}, Finite (TauCeti.ArrowWalk D.AdjHom w.1 v) :=
    fun w ↦ finite_arrowWalk_of_isAcyclic hD w.1 v
  rw [pathCount, Nat.card_congr (arrowWalkConsEquiv hne), Nat.card_sigma]
  have heq : (∑ w : {w : V // D.Adj u w}, Nat.card (TauCeti.ArrowWalk D.AdjHom w.1 v)) =
      ∑ w : {w : V // w ∈ Finset.univ.filter fun w : V ↦ D.Adj u w},
        pathCount hD w.1 v := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun w ↦ by simp)) _ _ fun w ↦ rfl
  rw [heq]
  convert Finset.sum_coe_sort (Finset.univ.filter fun w : V ↦ D.Adj u w) (fun w ↦ pathCount hD w v)

theorem pathCount_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hD₁ : D₁.IsAcyclic) (hD₂ : D₂.IsAcyclic) (φ : D₁.Iso D₂) (u v : V₁) :
    pathCount hD₂ (φ u) (φ v) = pathCount hD₁ u v := by
  let f : TauCeti.ArrowWalk D₁.AdjHom u v → TauCeti.ArrowWalk D₂.AdjHom (φ u) (φ v) :=
    Digraph.Hom.mapArrowWalk φ.toRelEmbedding.toRelHom
  let g : TauCeti.ArrowWalk D₂.AdjHom (φ u) (φ v) → TauCeti.ArrowWalk D₁.AdjHom u v :=
    fun q ↦ (D₁.arrowWalkEquiv u v).symm
      ⟨q.vertices.map φ.symm,
        list_isChain_map_of_hom φ.symm.toRelEmbedding.toRelHom (D₂.isChain_vertices q),
        by
          cases hqv : q.vertices with
          | nil =>
            have hhead := (D₂.arrowWalkEquiv (φ u) (φ v) q).2.2.1
            rw [D₂.arrowWalkEquiv_apply_coe, hqv] at hhead
            simp at hhead
          | cons a as =>
            have ha : a = φ u := by
              have hhead := (D₂.arrowWalkEquiv (φ u) (φ v) q).2.2.1
              rw [D₂.arrowWalkEquiv_apply_coe, hqv] at hhead
              exact Option.some.inj hhead
            simp [ha, φ.symm_apply_apply],
        by
          have hlast := TauCeti.ArrowWalk.vertices_getLast? q
          rw [List.getLast?_map, hlast]
          simp [φ.symm_apply_apply]⟩
  have hg_verts : ∀ q : TauCeti.ArrowWalk D₂.AdjHom (φ u) (φ v),
      (g q).vertices = q.vertices.map φ.symm := fun q ↦ by
    dsimp only [g]
    rw [D₁.vertices_arrowWalkEquiv_symm_apply]
  have e : TauCeti.ArrowWalk D₁.AdjHom u v ≃ TauCeti.ArrowWalk D₂.AdjHom (φ u) (φ v) :=
    { toFun := f
      invFun := g
      left_inv := fun p ↦ by
        apply (D₁.arrowWalkEquiv u v).injective
        apply Subtype.ext
        rw [D₁.arrowWalkEquiv_apply_coe, D₁.arrowWalkEquiv_apply_coe, hg_verts]
        dsimp only [f]
        rw [Digraph.Hom.vertices_mapArrowWalk, List.map_map]
        have hcomp : ((⇑(RelIso.symm φ)) ∘ ⇑φ) = id := by
          ext x; exact φ.symm_apply_apply x
        simp [hcomp]
      right_inv := fun q ↦ by
        apply (D₂.arrowWalkEquiv (φ u) (φ v)).injective
        apply Subtype.ext
        rw [D₂.arrowWalkEquiv_apply_coe, D₂.arrowWalkEquiv_apply_coe]
        dsimp only [f]
        rw [Digraph.Hom.vertices_mapArrowWalk, hg_verts, List.map_map]
        have hcomp : (⇑φ ∘ ⇑(RelIso.symm φ)) = id := by
          ext y; exact φ.apply_symm_apply y
        simp [hcomp] }
  rw [pathCount, pathCount]
  exact (Nat.card_congr e).symm

/-- Ancestral tuple of leaf `x` in `N`: assigns to each non-leaf vertex `v` the path count
`pathCount N.acyclic v.1 (N.leaf x)`. -/
noncomputable def PhylogeneticNetwork.ancestralVec {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (x : X) (v : N.NonLeaf) : ℕ :=
  pathCount N.acyclic v.1 (N.leaf x)

theorem PhylogeneticNetwork.ancestralVec_apply {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (x : X) (v : N.NonLeaf) :
    N.ancestralVec x v = pathCount N.acyclic v.1 (N.leaf x) := by
  dsimp only [PhylogeneticNetwork.ancestralVec]

/-- Two networks on `X` have the same ancestral profile if there exists a bijection between their
non-leaf vertex sets matching every leaf's ancestral tuple. -/
def SameAncestralProfile {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) : Prop :=
  ∃ π : N₁.NonLeaf ≃ N₂.NonLeaf, ∀ (v : N₁.NonLeaf) (x : X),
    N₂.ancestralVec x (π v) = N₁.ancestralVec x v

theorem sameAncestralProfile_iff {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) :
    SameAncestralProfile N₁ N₂ ↔
      ∃ π : N₁.NonLeaf ≃ N₂.NonLeaf, ∀ (v : N₁.NonLeaf) (x : X),
        N₂.ancestralVec x (π v) = N₁.ancestralVec x v := .rfl

theorem sameAncestralProfile_refl {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) :
    SameAncestralProfile N N := ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

theorem sameAncestralProfile_symm {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (h : SameAncestralProfile N₁ N₂) : SameAncestralProfile N₂ N₁ := by
  rcases h with ⟨π, hπ⟩
  refine ⟨π.symm, fun w x ↦ ?_⟩
  have := hπ (π.symm w) x
  simpa using this.symm

theorem sameAncestralProfile_trans {X V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {N₃ : PhylogeneticNetwork X V₃}
    (h₁ : SameAncestralProfile N₁ N₂) (h₂ : SameAncestralProfile N₂ N₃) :
    SameAncestralProfile N₁ N₃ := by
  rcases h₁ with ⟨π₁, hπ₁⟩
  rcases h₂ with ⟨π₂, hπ₂⟩
  exact ⟨π₁.trans π₂, fun v x ↦ (hπ₂ (π₁ v) x).trans (hπ₁ v x)⟩

theorem sameAncestralProfile_of_isomorphic {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hiso : Isomorphic N₁ N₂) : SameAncestralProfile N₁ N₂ := by
  rcases hiso with ⟨φ⟩
  refine ⟨⟨fun v ↦ ⟨φ.toIso v.1, fun hmem ↦ v.2 ((φ.mem_range_leaf_iff v.1).mp hmem)⟩,
    fun w ↦ ⟨φ.toIso.symm w.1, fun hmem ↦ w.2 ?_⟩,
    fun v ↦ Subtype.ext (φ.toIso.symm_apply_apply v.1),
    fun w ↦ Subtype.ext (φ.toIso.apply_symm_apply w.1)⟩, fun v x ↦ ?_⟩
  · have := (φ.mem_range_leaf_iff (φ.toIso.symm w.1)).mpr hmem
    simpa using this
  · rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
    have hx := φ.leaf_eq x
    simp only [Equiv.refl_apply] at hx
    rw [← hx]
    exact pathCount_iso N₁.acyclic N₂.acyclic φ.toIso v.1 (N₁.leaf x)

end PathCountsAndProfiles

section Cherries

variable {X : Type*} {V : Type*} [Fintype V]

/-- Two distinct leaves `{a, b}` form a cherry if `a` and `b` share the same parent. -/
def PhylogeneticNetwork.IsCherry (N : PhylogeneticNetwork X V) (a b : X) : Prop :=
  a ≠ b ∧ 1 < Fintype.card V ∧ N.leafParent a = N.leafParent b

theorem PhylogeneticNetwork.isCherry_iff (N : PhylogeneticNetwork X V) {a b : X} :
    N.IsCherry a b ↔ a ≠ b ∧ 1 < Fintype.card V ∧ N.leafParent a = N.leafParent b := .rfl

theorem PhylogeneticNetwork.IsCherry.symm {N : PhylogeneticNetwork X V} {a b : X}
    (h : N.IsCherry a b) : N.IsCherry b a :=
  ⟨h.1.symm, h.2.1, h.2.2.symm⟩

/-- An ordered pair `(a, b)` of distinct leaves is a reticulated cherry with reticulation leaf
`b` if `p_b` is a reticulation and `(p_a, p_b)` is an arc of `N`. -/
def PhylogeneticNetwork.IsReticulatedCherry (N : PhylogeneticNetwork X V) (a b : X) : Prop :=
  a ≠ b ∧ 1 < Fintype.card V ∧
    N.IsReticulation (N.leafParent b) ∧ N.digraph.Adj (N.leafParent a) (N.leafParent b)

theorem PhylogeneticNetwork.isReticulatedCherry_iff (N : PhylogeneticNetwork X V) {a b : X} :
    N.IsReticulatedCherry a b ↔
      a ≠ b ∧ 1 < Fintype.card V ∧
        N.IsReticulation (N.leafParent b) ∧ N.digraph.Adj (N.leafParent a) (N.leafParent b) :=
  .rfl

theorem PhylogeneticNetwork.IsReticulatedCherry.parent_a_not_reticulation
    {N : PhylogeneticNetwork X V} {a b : X}
    (h : N.IsReticulatedCherry a b) : ¬ N.IsReticulation (N.leafParent a) := by
  intro hret
  have h1 := N.leafParent_adj h.2.1 a
  have h2 := h.2.2.2
  have h_eq1 := (N.adj_iff_eq_retChild hret).mp h1
  have h_eq2 := (N.adj_iff_eq_retChild hret).mp h2
  exact N.leafParent_notMem_range_leaf h.2.1 b ⟨a, h_eq1.trans h_eq2.symm⟩

end Cherries

end CoreDefinitions

end

end Papers.arxiv_2012_00109
