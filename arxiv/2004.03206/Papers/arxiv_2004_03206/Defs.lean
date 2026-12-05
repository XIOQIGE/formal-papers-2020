module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Barth, Dorothea Wagner, "Zipping
   Segment Trees", arXiv:2004.03206, https://arxiv.org/abs/2004.03206, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2020.25. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Tree.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Zipping Segment Trees

This module defines the edge-annotated ranked binary search tree carrier `ZipSegTree` for
Lukas Barth and Dorothea Wagner, *Zipping Segment Trees* (`arXiv:2004.03206`, SEA 2020),
Sections 2–3 (`main.tex:390-585`).

## Main definitions

* `ZipSegTree`: edge-annotated ranked binary tree with keys in `K`, ranks in `ℕ`, and
  left/right outgoing edge annotations in `A`.
* `ZipSegTree.toKeyTree`, `ZipSegTree.keys`, `ZipSegTree.BSTOrdered`: bridge to
  `Mathlib`'s `BinaryTree` and `CslibFrontier`'s `Cslib.DataStructure.SearchTree.Ordered`.
* `ZipSegTree.ZipRankValid` and `ZipSegTree.MaxHeapValid`: canonical rightmost-maximum zip-tree
  rank invariant (`rank(L) ≤ rank(v)` and `rank(R) < rank(v)`) and the max-heap condition
  (`main.tex:568`).
* `ZipSegTree.leftSpine`, `ZipSegTree.rightSpine`: tree spines (`main.tex:393-400`).
* `IsCut`, `ZipSegTree.queryEdgeList`, `ZipSegTree.queryFold`, `ZipSegTree.querySum`,
  `ZipSegTree.querySet`, `ZipSegTree.queryCount`: Dedekind-cut search-path edge collection.
* `ZipSegTree.PathDisjoint`: structural disjointness invariant implying exact-once weak
  segment tree annotations along every search path (`main.tex:485-490`).

## Main results

* `ZipSegTree.leftSpine_last_is_predecessor`, `ZipSegTree.rightSpine_last_is_successor`:
  spines terminate at the in-order predecessor and successor of the root (`main.tex:395-400`).
* `ZipSegTree.shape_unique`: history-independence of `BSTOrdered` + `ZipRankValid` trees.
* `ZipSegTree.PathDisjoint.queryCount_eq_one_iff`: `PathDisjoint` certifies that each reported
  interval appears on exactly one edge along the search path.
* `ZipSegTree.nodeDepth_eq_card_properAncestors`: depth of a node equals the count of its
  proper ancestors.
-/

public section

namespace Papers.arxiv_2004_03206

open Cslib.DataStructure.SearchTree

/-- Edge-annotated ranked binary tree for zipping segment trees. Every internal node stores
a key `key : K`, a rank `rank : ℕ`, and outgoing edge annotations `leftAnn` and `rightAnn`
on edges to `left` and `right` (including external leaves `.nil`). -/
inductive ZipSegTree (K A : Type*) where
  | nil : ZipSegTree K A
  | node (key : K) (rank : ℕ) (leftAnn : A) (left : ZipSegTree K A)
      (rightAnn : A) (right : ZipSegTree K A) : ZipSegTree K A
  deriving DecidableEq

namespace ZipSegTree

section Basic

variable {K A : Type*}

/-- Forget ranks and edge annotations to obtain the underlying `BinaryTree` of keys. -/
@[expose] def toKeyTree : ZipSegTree K A → BinaryTree K
  | .nil => .nil
  | .node k _ _ l _ r => .node k l.toKeyTree r.toKeyTree

/-- Forget edge annotations to obtain the underlying `BinaryTree` of `(key, rank)` pairs. -/
@[expose] def toRankedTree : ZipSegTree K A → BinaryTree (K × ℕ)
  | .nil => .nil
  | .node k rk _ l _ r => .node (k, rk) l.toRankedTree r.toRankedTree

/-- Number of internal nodes in a zipping segment tree. -/
@[expose] def size : ZipSegTree K A → ℕ
  | .nil => 0
  | .node _ _ _ l _ r => 1 + l.size + r.size

/-- Height (maximum root-to-leaf node count) of a zipping segment tree. -/
@[expose] def height : ZipSegTree K A → ℕ
  | .nil => 0
  | .node _ _ _ l _ r => 1 + max l.height r.height

/-- Map a function across all edge annotations, preserving keys, ranks, and tree shape. -/
@[expose] def mapAnn {B : Type*} (f : A → B) : ZipSegTree K A → ZipSegTree K B
  | .nil => .nil
  | .node k rk lv l rv r => .node k rk (f lv) (l.mapAnn f) (f rv) (r.mapAnn f)

/-- Predicate holding on every node's rank in the tree. -/
@[expose] def AllRanks (P : ℕ → Prop) : ZipSegTree K A → Prop
  | .nil => True
  | .node _ rk _ l _ r => P rk ∧ AllRanks P l ∧ AllRanks P r

/-- Canonical zip-tree rank invariant (rightmost-maximum tie-breaking matching Algorithm 2
line 719, `main.tex:719`): every node in the left subtree has rank `≤` the root's rank, and
every node in the right subtree has rank `<` the root's rank. -/
@[expose] def ZipRankValid : ZipSegTree K A → Prop
  | .nil => True
  | .node _ rk _ l _ r =>
      ZipRankValid l ∧ ZipRankValid r ∧ AllRanks (· ≤ rk) l ∧ AllRanks (· < rk) r

/-- Weak max-heap rank invariant stated in `main.tex:568`: both children (and hence all
descendants) have rank `≤` the parent's rank. -/
@[expose] def MaxHeapValid : ZipSegTree K A → Prop
  | .nil => True
  | .node _ rk _ l _ r =>
      MaxHeapValid l ∧ MaxHeapValid r ∧ AllRanks (· ≤ rk) l ∧ AllRanks (· ≤ rk) r

@[simp] theorem toKeyTree_nil : (nil : ZipSegTree K A).toKeyTree = .nil := rfl

@[simp] theorem toKeyTree_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).toKeyTree = .node k l.toKeyTree r.toKeyTree := rfl

@[simp] theorem toRankedTree_nil : (nil : ZipSegTree K A).toRankedTree = .nil := rfl

@[simp] theorem toRankedTree_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).toRankedTree = .node (k, rk) l.toRankedTree r.toRankedTree := rfl

@[simp] theorem size_nil : (nil : ZipSegTree K A).size = 0 := rfl

@[simp] theorem size_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).size = 1 + l.size + r.size := rfl

/-- `size` matches `Mathlib.Data.Tree.Basic`'s `BinaryTree.numNodes`. -/
theorem size_eq_numNodes (t : ZipSegTree K A) : t.size = t.toKeyTree.numNodes := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp [size, toKeyTree, BinaryTree.numNodes, ihl, ihr]
    omega

/-- `height` matches `Mathlib.Data.Tree.Basic`'s `BinaryTree.height`. -/
theorem height_eq_toKeyTree_height (t : ZipSegTree K A) : t.height = t.toKeyTree.height := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp [height, toKeyTree, BinaryTree.height, ihl, ihr]
    omega

@[simp] theorem mapAnn_nil {B : Type*} (f : A → B) :
    (nil : ZipSegTree K A).mapAnn f = nil := rfl

@[simp] theorem mapAnn_node {B : Type*} (f : A → B) (k : K) (rk : ℕ) (lv : A)
    (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).mapAnn f = node k rk (f lv) (l.mapAnn f) (f rv) (r.mapAnn f) := rfl

@[simp] theorem allRanks_nil (P : ℕ → Prop) : AllRanks P (nil : ZipSegTree K A) := trivial

/-- Node characterization of `AllRanks`. -/
theorem allRanks_node (P : ℕ → Prop) (k : K) (rk : ℕ) (lv : A)
    (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    AllRanks P (node k rk lv l rv r) ↔ P rk ∧ AllRanks P l ∧ AllRanks P r := Iff.rfl

@[simp] theorem zipRankValid_nil : ZipRankValid (nil : ZipSegTree K A) := trivial

/-- Node characterization of `ZipRankValid`. -/
theorem zipRankValid_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    ZipRankValid (node k rk lv l rv r) ↔
      ZipRankValid l ∧ ZipRankValid r ∧ AllRanks (· ≤ rk) l ∧ AllRanks (· < rk) r := Iff.rfl

@[simp] theorem maxHeapValid_nil : MaxHeapValid (nil : ZipSegTree K A) := trivial

/-- Node characterization of `MaxHeapValid`. -/
theorem maxHeapValid_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    MaxHeapValid (node k rk lv l rv r) ↔
      MaxHeapValid l ∧ MaxHeapValid r ∧ AllRanks (· ≤ rk) l ∧ AllRanks (· ≤ rk) r := Iff.rfl

@[simp] theorem mapAnn_toKeyTree {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    (t.mapAnn f).toKeyTree = t.toKeyTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr => simp [mapAnn, ihl, ihr]

@[simp] theorem mapAnn_toRankedTree {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    (t.mapAnn f).toRankedTree = t.toRankedTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr => simp [mapAnn, ihl, ihr]

/-- Monotonicity of `AllRanks` with respect to pointwise implication. -/
theorem AllRanks.mono {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) {t : ZipSegTree K A}
    (ht : AllRanks P t) : AllRanks Q t := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    exact ⟨hPQ rk ht.1, ihl ht.2.1, ihr ht.2.2⟩

/-- `AllRanks` is invariant under mapping edge annotations. -/
theorem allRanks_mapAnn {B : Type*} (f : A → B) {P : ℕ → Prop} (t : ZipSegTree K A) :
    AllRanks P (t.mapAnn f) ↔ AllRanks P t := by
  induction t with
  | nil => simp [mapAnn, AllRanks]
  | node k rk lv l rv r ihl ihr => simp [mapAnn, AllRanks, ihl, ihr]

/-- `ZipRankValid` is invariant under mapping edge annotations. -/
theorem zipRankValid_mapAnn {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    ZipRankValid (t.mapAnn f) ↔ ZipRankValid t := by
  induction t with
  | nil => simp [mapAnn, ZipRankValid]
  | node k rk lv l rv r ihl ihr =>
    simp [mapAnn, ZipRankValid, ihl, ihr, allRanks_mapAnn]

/-- The canonical zip-tree rank invariant implies the max-heap invariant (`main.tex:568`). -/
theorem ZipRankValid.maxHeapValid {t : ZipSegTree K A} (h : ZipRankValid t) :
    MaxHeapValid t := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    exact ⟨ihl h.1, ihr h.2.1, h.2.2.1, h.2.2.2.mono (fun _ hx => le_of_lt hx)⟩

/-- Mapping `Prod.fst` over `toRankedTree` recovers `toKeyTree`. -/
theorem toRankedTree_map_fst (t : ZipSegTree K A) :
    t.toRankedTree.map Prod.fst = t.toKeyTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp [toRankedTree, toKeyTree, BinaryTree.map, ihl, ihr]

end Basic

section Spines

variable {K A : Type*}

/-- Keys along the path descending repeatedly to the right child from the root. -/
@[expose] def rightmostPath : ZipSegTree K A → List K
  | .nil => []
  | .node k _ _ _ _ r => k :: rightmostPath r

/-- Keys along the path descending repeatedly to the left child from the root. -/
@[expose] def leftmostPath : ZipSegTree K A → List K
  | .nil => []
  | .node k _ _ l _ _ => k :: leftmostPath l

/-- Left spine of a subtree (`main.tex:395-398`): starts at the root, exits left once,
and then follows right children to the in-order predecessor of the root. -/
@[expose] def leftSpine : ZipSegTree K A → List K
  | .nil => []
  | .node k _ _ l _ _ => k :: rightmostPath l

/-- Right spine of a subtree (`main.tex:398-399`): starts at the root, exits right once,
and then follows left children to the in-order successor of the root. -/
@[expose] def rightSpine : ZipSegTree K A → List K
  | .nil => []
  | .node k _ _ _ _ r => k :: leftmostPath r

@[simp] theorem rightmostPath_nil : (nil : ZipSegTree K A).rightmostPath = [] := rfl

@[simp] theorem rightmostPath_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).rightmostPath = k :: r.rightmostPath := rfl

@[simp] theorem leftmostPath_nil : (nil : ZipSegTree K A).leftmostPath = [] := rfl

@[simp] theorem leftmostPath_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).leftmostPath = k :: l.leftmostPath := rfl

@[simp] theorem rightmostPath_ne_nil_iff {t : ZipSegTree K A} :
    t.rightmostPath ≠ [] ↔ t ≠ nil := by
  cases t <;> simp [rightmostPath]

@[simp] theorem leftmostPath_ne_nil_iff {t : ZipSegTree K A} :
    t.leftmostPath ≠ [] ↔ t ≠ nil := by
  cases t <;> simp [leftmostPath]

end Spines

section Ordered

variable {K A : Type*} [LinearOrder K]

/-- Finite set of keys stored in `t`, reusing `CslibFrontier`'s
`Cslib.DataStructure.SearchTree.elements`. -/
@[expose] def keys (t : ZipSegTree K A) : Finset K :=
  Cslib.DataStructure.SearchTree.elements t.toKeyTree

/-- Finite set of `(key, rank)` entries stored at internal nodes of `t`. -/
@[expose] def entries : ZipSegTree K A → Finset (K × ℕ)
  | .nil => ∅
  | .node k rk _ l _ r => insert (k, rk) (l.entries ∪ r.entries)

/-- Strict binary search tree ordering on keys, reusing `CslibFrontier`'s
`Cslib.DataStructure.SearchTree.Ordered`. -/
@[expose] def BSTOrdered (t : ZipSegTree K A) : Prop :=
  Cslib.DataStructure.SearchTree.Ordered t.toKeyTree

@[simp] theorem keys_nil : (nil : ZipSegTree K A).keys = ∅ := rfl

@[simp] theorem keys_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).keys = insert k (l.keys ∪ r.keys) := rfl

/-- Membership characterization for `keys` of a `node`. -/
theorem mem_keys_node {x k : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A} :
    x ∈ (node k rk lv l rv r).keys ↔ x = k ∨ x ∈ l.keys ∨ x ∈ r.keys := by
  simp [keys, Cslib.DataStructure.SearchTree.mem_elements_node]

@[simp] theorem entries_nil : (nil : ZipSegTree K A).entries = ∅ := rfl

@[simp] theorem entries_node (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    (node k rk lv l rv r).entries = insert (k, rk) (l.entries ∪ r.entries) := rfl

/-- Membership characterization for `entries` of a `node`. -/
theorem mem_entries_node {p : K × ℕ} {k : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A} :
    p ∈ (node k rk lv l rv r).entries ↔ p = (k, rk) ∨ p ∈ l.entries ∨ p ∈ r.entries := by
  simp [entries]

/-- The key set is the first-coordinate projection of `entries`. -/
theorem keys_eq_image_fst (t : ZipSegTree K A) :
    t.keys = t.entries.image Prod.fst := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    simp [keys_node, entries_node, Finset.image_insert, Finset.image_union, ihl, ihr]

/-- Membership in `keys` corresponds to existence of a rank in `entries`. -/
theorem mem_keys_iff_exists_entry {t : ZipSegTree K A} {x : K} :
    x ∈ t.keys ↔ ∃ rk, (x, rk) ∈ t.entries := by
  rw [keys_eq_image_fst, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, rk⟩, hmem, rfl⟩
    exact ⟨rk, hmem⟩
  · rintro ⟨rk, hmem⟩
    exact ⟨(x, rk), hmem, rfl⟩

/-- `AllRanks P t` holds iff every `(k, rk) ∈ t.entries` satisfies `P rk`. -/
theorem allRanks_iff_entries {P : ℕ → Prop} {t : ZipSegTree K A} :
    AllRanks P t ↔ ∀ p ∈ t.entries, P p.2 := by
  induction t with
  | nil => simp [AllRanks]
  | node k rk lv l rv r ihl ihr =>
    simp only [AllRanks, mem_entries_node, ihl, ihr]
    constructor
    · rintro ⟨hrk, hl, hr⟩ p (rfl | hp | hp)
      · exact hrk
      · exact hl p hp
      · exact hr p hp
    · intro h
      exact ⟨h (k, rk) (Or.inl rfl),
        fun p hp => h p (Or.inr (Or.inl hp)),
        fun p hp => h p (Or.inr (Or.inr hp))⟩

@[simp] theorem bstOrdered_nil : BSTOrdered (nil : ZipSegTree K A) := trivial

/-- Structural characterization of `BSTOrdered` on a node. -/
theorem bstOrdered_node_iff {k : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A} :
    BSTOrdered (node k rk lv l rv r) ↔
      BSTOrdered l ∧ BSTOrdered r ∧
      (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x) :=
  Iff.rfl

@[simp] theorem keys_mapAnn {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    (t.mapAnn f).keys = t.keys := by
  simp [keys, mapAnn_toKeyTree]

@[simp] theorem entries_mapAnn {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    (t.mapAnn f).entries = t.entries := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr => simp [mapAnn, ihl, ihr]

/-- `BSTOrdered` is invariant under mapping edge annotations. -/
theorem bstOrdered_mapAnn {B : Type*} (f : A → B) (t : ZipSegTree K A) :
    BSTOrdered (t.mapAnn f) ↔ BSTOrdered t := by
  simp [BSTOrdered, mapAnn_toKeyTree]

/-- Two trees with identical `toKeyTree` have identical `keys`. -/
theorem keys_eq_of_toKeyTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toKeyTree = t₂.toKeyTree) : t₁.keys = t₂.keys := by
  simp [keys, h]

/-- `BSTOrdered` is preserved across trees sharing the same `toKeyTree`. -/
theorem bstOrdered_of_toKeyTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toKeyTree = t₂.toKeyTree) (ho : t₁.BSTOrdered) : t₂.BSTOrdered := by
  simpa [BSTOrdered, h] using ho

/-- The cardinality of `keys` equals `size` for an ordered tree (via `CslibFrontier`). -/
theorem card_keys_eq_size {t : ZipSegTree K A} (ht : BSTOrdered t) :
    t.keys.card = t.size := by
  rw [size_eq_numNodes]
  exact Cslib.DataStructure.SearchTree.card_elements ht

/-- An ordered tree stores at most one rank per key. -/
theorem BSTOrdered.rank_eq_of_mem_entries {t : ZipSegTree K A} (ht : BSTOrdered t)
    {k : K} {r₁ r₂ : ℕ} (h₁ : (k, r₁) ∈ t.entries) (h₂ : (k, r₂) ∈ t.entries) :
    r₁ = r₂ := by
  induction t with
  | nil => simp at h₁
  | node x rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ht
    rw [mem_entries_node] at h₁ h₂
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
    · exact (Prod.mk.inj (h₁.trans h₂.symm)).2
    · exfalso
      have hx : k = x := (Prod.mk.inj h₁).1
      have hlt : k < x := ht.2.2.1 k (mem_keys_iff_exists_entry.mpr ⟨r₂, h₂⟩)
      exact lt_irrefl x (hx ▸ hlt)
    · exfalso
      have hx : k = x := (Prod.mk.inj h₁).1
      have hgt : x < k := ht.2.2.2 k (mem_keys_iff_exists_entry.mpr ⟨r₂, h₂⟩)
      exact lt_irrefl x (hx ▸ hgt)
    · exfalso
      have hx : k = x := (Prod.mk.inj h₂).1
      have hlt : k < x := ht.2.2.1 k (mem_keys_iff_exists_entry.mpr ⟨r₁, h₁⟩)
      exact lt_irrefl x (hx ▸ hlt)
    · exact ihl ht.1 h₁ h₂
    · exfalso
      have hlt : k < x := ht.2.2.1 k (mem_keys_iff_exists_entry.mpr ⟨r₁, h₁⟩)
      have hgt : x < k := ht.2.2.2 k (mem_keys_iff_exists_entry.mpr ⟨r₂, h₂⟩)
      exact lt_asymm hlt hgt
    · exfalso
      have hx : k = x := (Prod.mk.inj h₂).1
      have hgt : x < k := ht.2.2.2 k (mem_keys_iff_exists_entry.mpr ⟨r₁, h₁⟩)
      exact lt_irrefl x (hx ▸ hgt)
    · exfalso
      have hlt : k < x := ht.2.2.1 k (mem_keys_iff_exists_entry.mpr ⟨r₂, h₂⟩)
      have hgt : x < k := ht.2.2.2 k (mem_keys_iff_exists_entry.mpr ⟨r₁, h₁⟩)
      exact lt_asymm hlt hgt
    · exact ihr ht.2.1 h₁ h₂

/-- Every key on `rightmostPath` lies in `keys`. -/
theorem mem_keys_of_mem_rightmostPath {t : ZipSegTree K A} {x : K}
    (hx : x ∈ t.rightmostPath) : x ∈ t.keys := by
  induction t with
  | nil => simp [rightmostPath] at hx
  | node k rk lv l rv r _ ihr =>
    simp only [rightmostPath, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mem_keys_node.mpr (Or.inl rfl)
    · exact mem_keys_node.mpr (Or.inr (Or.inr (ihr hx)))

/-- Every key on `leftmostPath` lies in `keys`. -/
theorem mem_keys_of_mem_leftmostPath {t : ZipSegTree K A} {x : K}
    (hx : x ∈ t.leftmostPath) : x ∈ t.keys := by
  induction t with
  | nil => simp [leftmostPath] at hx
  | node k rk lv l rv r ihl _ =>
    simp only [leftmostPath, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mem_keys_node.mpr (Or.inl rfl)
    · exact mem_keys_node.mpr (Or.inr (Or.inl (ihl hx)))

/-- In a `BSTOrdered` nonempty tree, the last key on `rightmostPath` is the maximum key. -/
theorem rightmostPath_last_is_max {t : ZipSegTree K A} (ht : BSTOrdered t) (hne : t ≠ nil) :
    let m := t.rightmostPath.getLast (rightmostPath_ne_nil_iff.mpr hne)
    m ∈ t.keys ∧ ∀ x ∈ t.keys, x ≤ m := by
  induction t with
  | nil => exact (hne rfl).elim
  | node k rk lv l rv r _ ihr =>
    rw [bstOrdered_node_iff] at ht
    cases r with
    | nil =>
      refine ⟨mem_keys_node.mpr (Or.inl rfl), fun x hx => ?_⟩
      rw [mem_keys_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact le_rfl
      · exact le_of_lt (ht.2.2.1 x hxl)
      · simp at hxr
    | node kr rkr lvr lr rvr rr =>
      have hrne : node kr rkr lvr lr rvr rr ≠ nil := by simp
      have hrec := ihr ht.2.1 hrne
      have hlast : (node k rk lv l rv (node kr rkr lvr lr rvr rr)).rightmostPath.getLast
          (rightmostPath_ne_nil_iff.mpr hne) =
          (node kr rkr lvr lr rvr rr).rightmostPath.getLast
            (rightmostPath_ne_nil_iff.mpr hrne) := by
        simp [rightmostPath]
      dsimp only
      rw [hlast]
      refine ⟨mem_keys_node.mpr (Or.inr (Or.inr hrec.1)), fun x hx => ?_⟩
      have hkm : k < (node kr rkr lvr lr rvr rr).rightmostPath.getLast
          (rightmostPath_ne_nil_iff.mpr hrne) := ht.2.2.2 _ hrec.1
      rw [mem_keys_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact le_of_lt hkm
      · exact le_of_lt (lt_trans (ht.2.2.1 x hxl) hkm)
      · exact hrec.2 x hxr

/-- In a `BSTOrdered` nonempty tree, the last key on `leftmostPath` is the minimum key. -/
theorem leftmostPath_last_is_min {t : ZipSegTree K A} (ht : BSTOrdered t) (hne : t ≠ nil) :
    let m := t.leftmostPath.getLast (leftmostPath_ne_nil_iff.mpr hne)
    m ∈ t.keys ∧ ∀ x ∈ t.keys, m ≤ x := by
  induction t with
  | nil => exact (hne rfl).elim
  | node k rk lv l rv r ihl _ =>
    rw [bstOrdered_node_iff] at ht
    cases l with
    | nil =>
      refine ⟨mem_keys_node.mpr (Or.inl rfl), fun x hx => ?_⟩
      rw [mem_keys_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact le_rfl
      · simp at hxl
      · exact le_of_lt (ht.2.2.2 x hxr)
    | node kl rkl lvl ll rvl rl =>
      have hlne : node kl rkl lvl ll rvl rl ≠ nil := by simp
      have hrec := ihl ht.1 hlne
      have hlast : (node k rk lv (node kl rkl lvl ll rvl rl) rv r).leftmostPath.getLast
          (leftmostPath_ne_nil_iff.mpr hne) =
          (node kl rkl lvl ll rvl rl).leftmostPath.getLast
            (leftmostPath_ne_nil_iff.mpr hlne) := by
        simp [leftmostPath]
      dsimp only
      rw [hlast]
      refine ⟨mem_keys_node.mpr (Or.inr (Or.inl hrec.1)), fun x hx => ?_⟩
      have hmk : (node kl rkl lvl ll rvl rl).leftmostPath.getLast
          (leftmostPath_ne_nil_iff.mpr hlne) < k := ht.2.2.1 _ hrec.1
      rw [mem_keys_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact le_of_lt hmk
      · exact hrec.2 x hxl
      · exact le_of_lt (lt_trans hmk (ht.2.2.2 x hxr))

/-- The left spine of a node with nonempty left subtree terminates at the in-order
predecessor of the root in that subtree (`main.tex:395-398`). -/
theorem leftSpine_last_is_predecessor {k : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A}
    (ht : BSTOrdered (node k rk lv l rv r)) (hl : l ≠ nil) :
    let p := (node k rk lv l rv r).leftSpine.getLast (by simp [leftSpine])
    p ∈ (node k rk lv l rv r).keys ∧ p < k ∧
      ∀ x ∈ (node k rk lv l rv r).keys, x < k → x ≤ p := by
  rw [bstOrdered_node_iff] at ht
  have hmax := rightmostPath_last_is_max ht.1 hl
  have hlast : (node k rk lv l rv r).leftSpine.getLast (by simp [leftSpine]) =
      l.rightmostPath.getLast (rightmostPath_ne_nil_iff.mpr hl) := by
    simp [leftSpine, List.getLast_cons (rightmostPath_ne_nil_iff.mpr hl)]
  dsimp only
  rw [hlast]
  refine ⟨mem_keys_node.mpr (Or.inr (Or.inl hmax.1)), ht.2.2.1 _ hmax.1, fun x hx hxk => ?_⟩
  rw [mem_keys_node] at hx
  rcases hx with rfl | hxl | hxr
  · exact (lt_irrefl x hxk).elim
  · exact hmax.2 x hxl
  · exact (lt_asymm hxk (ht.2.2.2 x hxr)).elim

/-- The right spine of a node with nonempty right subtree terminates at the in-order
successor of the root in that subtree (`main.tex:398-399`). -/
theorem rightSpine_last_is_successor {k : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A}
    (ht : BSTOrdered (node k rk lv l rv r)) (hr : r ≠ nil) :
    let s := (node k rk lv l rv r).rightSpine.getLast (by simp [rightSpine])
    s ∈ (node k rk lv l rv r).keys ∧ k < s ∧
      ∀ x ∈ (node k rk lv l rv r).keys, k < x → s ≤ x := by
  rw [bstOrdered_node_iff] at ht
  have hmin := leftmostPath_last_is_min ht.2.1 hr
  have hlast : (node k rk lv l rv r).rightSpine.getLast (by simp [rightSpine]) =
      r.leftmostPath.getLast (leftmostPath_ne_nil_iff.mpr hr) := by
    simp [rightSpine, List.getLast_cons (leftmostPath_ne_nil_iff.mpr hr)]
  dsimp only
  rw [hlast]
  refine ⟨mem_keys_node.mpr (Or.inr (Or.inr hmin.1)), ht.2.2.2 _ hmin.1, fun x hx hkx => ?_⟩
  rw [mem_keys_node] at hx
  rcases hx with rfl | hxl | hxr
  · exact (lt_irrefl x hkx).elim
  · exact (lt_asymm hkx (ht.2.2.1 x hxl)).elim
  · exact hmin.2 x hxr

/-- History independence (canonical shape uniqueness): two `BSTOrdered` and `ZipRankValid`
trees storing the exact same `(key, rank)` entries have identical underlying ranked binary
tree shapes. -/
theorem shape_unique {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (ho₁ : BSTOrdered t₁) (hz₁ : ZipRankValid t₁)
    (ho₂ : BSTOrdered t₂) (hz₂ : ZipRankValid t₂)
    (heq : t₁.entries = t₂.entries) :
    t₁.toRankedTree = t₂.toRankedTree := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node k rk _ _ _ _ =>
      have hmem : (k, rk) ∈ (nil : ZipSegTree K A).entries := by
        rw [heq]; exact mem_entries_node.mpr (Or.inl rfl)
      simp at hmem
  | node k₁ rk₁ lv₁ l₁ rv₁ r₁ ihl ihr =>
    cases t₂ with
    | nil =>
      have hmem : (k₁, rk₁) ∈ (nil : ZipSegTree K B).entries := by
        rw [← heq]; exact mem_entries_node.mpr (Or.inl rfl)
      simp at hmem
    | node k₂ rk₂ lv₂ l₂ rv₂ r₂ =>
      rw [bstOrdered_node_iff] at ho₁ ho₂
      have h1in2 : (k₁, rk₁) ∈ (node k₂ rk₂ lv₂ l₂ rv₂ r₂).entries := by
        rw [← heq]; exact mem_entries_node.mpr (Or.inl rfl)
      have h2in1 : (k₂, rk₂) ∈ (node k₁ rk₁ lv₁ l₁ rv₁ r₁).entries := by
        rw [heq]; exact mem_entries_node.mpr (Or.inl rfl)
      have hroot : k₁ = k₂ ∧ rk₁ = rk₂ := by
        rw [mem_entries_node] at h1in2 h2in1
        rcases h1in2 with h1 | h1l | h1r
        · exact Prod.mk.inj h1
        · have hle1 : rk₁ ≤ rk₂ := (allRanks_iff_entries.mp hz₂.2.2.1) (k₁, rk₁) h1l
          have hklt : k₁ < k₂ := ho₂.2.2.1 k₁ (mem_keys_iff_exists_entry.mpr ⟨rk₁, h1l⟩)
          rcases h2in1 with h2 | h2l | h2r
          · exact (ne_of_lt hklt (Prod.mk.inj h2).1.symm).elim
          · exact (lt_asymm hklt (ho₁.2.2.1 k₂ (mem_keys_iff_exists_entry.mpr ⟨rk₂, h2l⟩))).elim
          · have hlt2 : rk₂ < rk₁ := (allRanks_iff_entries.mp hz₁.2.2.2) (k₂, rk₂) h2r
            omega
        · have hlt1 : rk₁ < rk₂ := (allRanks_iff_entries.mp hz₂.2.2.2) (k₁, rk₁) h1r
          have hkgt : k₂ < k₁ := ho₂.2.2.2 k₁ (mem_keys_iff_exists_entry.mpr ⟨rk₁, h1r⟩)
          rcases h2in1 with h2 | h2l | h2r
          · exact (ne_of_gt hkgt (Prod.mk.inj h2).1.symm).elim
          · have hle2 : rk₂ ≤ rk₁ := (allRanks_iff_entries.mp hz₁.2.2.1) (k₂, rk₂) h2l
            omega
          · exact (lt_asymm hkgt (ho₁.2.2.2 k₂ (mem_keys_iff_exists_entry.mpr ⟨rk₂, h2r⟩))).elim
      rcases hroot with ⟨rfl, rfl⟩
      have hl_eq : l₁.entries = l₂.entries := by
        ext ⟨x, rx⟩
        constructor
        · intro hx
          have hlt : x < k₁ := ho₁.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩)
          have hmem : (x, rx) ∈ (node k₁ rk₁ lv₂ l₂ rv₂ r₂).entries := by
            rw [← heq]; exact mem_entries_node.mpr (Or.inr (Or.inl hx))
          rw [mem_entries_node] at hmem
          rcases hmem with h | h | h
          · exact (ne_of_lt hlt (Prod.mk.inj h).1).elim
          · exact h
          · exact (lt_asymm hlt (ho₂.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, h⟩))).elim
        · intro hx
          have hlt : x < k₁ := ho₂.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩)
          have hmem : (x, rx) ∈ (node k₁ rk₁ lv₁ l₁ rv₁ r₁).entries := by
            rw [heq]; exact mem_entries_node.mpr (Or.inr (Or.inl hx))
          rw [mem_entries_node] at hmem
          rcases hmem with h | h | h
          · exact (ne_of_lt hlt (Prod.mk.inj h).1).elim
          · exact h
          · exact (lt_asymm hlt (ho₁.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, h⟩))).elim
      have hr_eq : r₁.entries = r₂.entries := by
        ext ⟨x, rx⟩
        constructor
        · intro hx
          have hgt : k₁ < x := ho₁.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩)
          have hmem : (x, rx) ∈ (node k₁ rk₁ lv₂ l₂ rv₂ r₂).entries := by
            rw [← heq]; exact mem_entries_node.mpr (Or.inr (Or.inr hx))
          rw [mem_entries_node] at hmem
          rcases hmem with h | h | h
          · exact (ne_of_gt hgt (Prod.mk.inj h).1).elim
          · exact (lt_asymm hgt (ho₂.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, h⟩))).elim
          · exact h
        · intro hx
          have hgt : k₁ < x := ho₂.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩)
          have hmem : (x, rx) ∈ (node k₁ rk₁ lv₁ l₁ rv₁ r₁).entries := by
            rw [heq]; exact mem_entries_node.mpr (Or.inr (Or.inr hx))
          rw [mem_entries_node] at hmem
          rcases hmem with h | h | h
          · exact (ne_of_gt hgt (Prod.mk.inj h).1).elim
          · exact (lt_asymm hgt (ho₁.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, h⟩))).elim
          · exact h
      simp only [toRankedTree_node]
      rw [ihl ho₁.1 hz₁.1 ho₂.1 hz₂.1 hl_eq, ihr ho₁.2.1 hz₁.2.1 ho₂.2.1 hz₂.2.1 hr_eq]

end Ordered

section CutsAndQueries

variable {K A : Type*}

/-- A Dedekind cut `c : K → Bool` guiding binary search: `c k = true` descends left at `k`
(the query lies to the left of `k`), and `c k = false` descends right at `k` (the query lies
to the right of `k`). Monotonicity ensures consistency with BST ordering. -/
@[expose] def IsCut [LinearOrder K] (c : K → Bool) : Prop :=
  ∀ ⦃x y : K⦄, x ≤ y → c x = true → c y = true

/-- Contrapositive form of `IsCut`: if a cut goes right at `y`, it goes right at all `x ≤ y`. -/
theorem IsCut.false_of_le [LinearOrder K] {c : K → Bool} (hc : IsCut c)
    {x y : K} (hxy : x ≤ y) (hy : c y = false) : c x = false := by
  cases h : c x with
  | false => rfl
  | true =>
    have := hc hxy h
    rw [hy] at this
    exact Bool.noConfusion this

/-- The cut landing immediately to the left of key `k` (goes left at `≥ k`, right at `< k`). -/
@[expose] def cutLeft [LinearOrder K] (k : K) : K → Bool := fun x => decide (k ≤ x)

/-- The cut landing immediately to the right of key `k` (goes left at `> k`, right at `≤ k`). -/
@[expose] def cutRight [LinearOrder K] (k : K) : K → Bool := fun x => decide (k < x)

/-- `cutLeft k x = true` whenever `k ≤ x`. -/
theorem cutLeft_eq_true [LinearOrder K] {k x : K} (h : k ≤ x) : cutLeft k x = true := by
  simp [cutLeft, h]

/-- `cutLeft k x = false` whenever `¬ k ≤ x`. -/
theorem cutLeft_eq_false [LinearOrder K] {k x : K} (h : ¬ k ≤ x) : cutLeft k x = false := by
  simp [cutLeft, h]

/-- `cutRight k x = true` whenever `k < x`. -/
theorem cutRight_eq_true [LinearOrder K] {k x : K} (h : k < x) : cutRight k x = true := by
  simp [cutRight, h]

/-- `cutRight k x = false` whenever `¬ k < x`. -/
theorem cutRight_eq_false [LinearOrder K] {k x : K} (h : ¬ k < x) : cutRight k x = false := by
  simp [cutRight, h]

/-- `cutLeft k` is a valid Dedekind cut. -/
theorem isCut_cutLeft [LinearOrder K] (k : K) : IsCut (cutLeft k) := by
  intro x y hxy hx
  simp only [cutLeft, decide_eq_true_eq] at hx ⊢
  exact le_trans hx hxy

/-- `cutRight k` is a valid Dedekind cut. -/
theorem isCut_cutRight [LinearOrder K] (k : K) : IsCut (cutRight k) := by
  intro x y hxy hx
  simp only [cutRight, decide_eq_true_eq] at hx ⊢
  exact lt_of_lt_of_le hx hxy

/-- The constant-`true` cut (always descends left to the leftmost external leaf). -/
theorem isCut_const_true [LinearOrder K] : IsCut (fun _ : K => true) :=
  fun _ _ _ _ => rfl

/-- The constant-`false` cut (always descends right to the rightmost external leaf). -/
theorem isCut_const_false [LinearOrder K] : IsCut (fun _ : K => false) :=
  fun _ _ _ h => Bool.noConfusion h

/-- List of outgoing edge annotations encountered along the root-to-leaf search path
guided by `c : K → Bool`. -/
@[expose] def queryEdgeList (c : K → Bool) : ZipSegTree K A → List A
  | .nil => []
  | .node k _ lv l rv r =>
      if c k then lv :: queryEdgeList c l else rv :: queryEdgeList c r

@[simp] theorem queryEdgeList_nil (c : K → Bool) :
    queryEdgeList c (nil : ZipSegTree K A) = [] := rfl

@[simp] theorem queryEdgeList_node (c : K → Bool) (k : K) (rk : ℕ) (lv : A)
    (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    queryEdgeList c (node k rk lv l rv r) =
      if c k then lv :: queryEdgeList c l else rv :: queryEdgeList c r := rfl

/-- Fold the edge annotations along the search path of `c` using binary operation `op` and
identity `e`. -/
@[expose] def queryFold (e : A) (op : A → A → A) (c : K → Bool) (t : ZipSegTree K A) : A :=
  (queryEdgeList c t).foldr op e

@[simp] theorem queryFold_nil (e : A) (op : A → A → A) (c : K → Bool) :
    queryFold e op c (nil : ZipSegTree K A) = e := rfl

@[simp] theorem queryFold_node (e : A) (op : A → A → A) (c : K → Bool) (k : K) (rk : ℕ)
    (lv : A) (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    queryFold e op c (node k rk lv l rv r) =
      if c k then op lv (queryFold e op c l) else op rv (queryFold e op c r) := by
  by_cases h : c k <;> simp [queryFold, h]

/-- Combined annotation along the leftmost root-to-leaf path (constant-`true` cut). -/
@[expose] def leftmostAnn (e : A) (op : A → A → A) (t : ZipSegTree K A) : A :=
  queryFold e op (fun _ => true) t

/-- Combined annotation along the rightmost root-to-leaf path (constant-`false` cut). -/
@[expose] def rightmostAnn (e : A) (op : A → A → A) (t : ZipSegTree K A) : A :=
  queryFold e op (fun _ => false) t

@[simp] theorem leftmostAnn_nil (e : A) (op : A → A → A) :
    leftmostAnn e op (nil : ZipSegTree K A) = e := rfl

@[simp] theorem leftmostAnn_node (e : A) (op : A → A → A) (k : K) (rk : ℕ)
    (lv : A) (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    leftmostAnn e op (node k rk lv l rv r) = op lv (leftmostAnn e op l) := rfl

@[simp] theorem rightmostAnn_nil (e : A) (op : A → A → A) :
    rightmostAnn e op (nil : ZipSegTree K A) = e := rfl

@[simp] theorem rightmostAnn_node (e : A) (op : A → A → A) (k : K) (rk : ℕ)
    (lv : A) (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    rightmostAnn e op (node k rk lv l rv r) = op rv (rightmostAnn e op r) := rfl

/-- If `c` goes left at every key of `t`, `queryFold` agrees with `leftmostAnn`. -/
theorem queryFold_eq_leftmostAnn [LinearOrder K] (e : A) (op : A → A → A)
    {c : K → Bool} {t : ZipSegTree K A} (h : ∀ x ∈ t.keys, c x = true) :
    queryFold e op c t = leftmostAnn e op t := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl _ =>
    have hk : c k = true := h k (mem_keys_node.mpr (Or.inl rfl))
    simp only [queryFold_node, hk, ↓reduceIte, leftmostAnn_node]
    rw [ihl (fun x hx => h x (mem_keys_node.mpr (Or.inr (Or.inl hx))))]

/-- If `c` goes right at every key of `t`, `queryFold` agrees with `rightmostAnn`. -/
theorem queryFold_eq_rightmostAnn [LinearOrder K] (e : A) (op : A → A → A)
    {c : K → Bool} {t : ZipSegTree K A} (h : ∀ x ∈ t.keys, c x = false) :
    queryFold e op c t = rightmostAnn e op t := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r _ ihr =>
    have hk : c k = false := h k (mem_keys_node.mpr (Or.inl rfl))
    simp only [queryFold_node, hk, Bool.false_eq_true, ↓reduceIte, rightmostAnn_node]
    rw [ihr (fun x hx => h x (mem_keys_node.mpr (Or.inr (Or.inr hx))))]

/-- Additive-monoid query sum along the search path of `c` (used for Appendix B numeric
annotations, `main.tex:1057-1076`). -/
@[expose] def querySum [AddMonoid A] (c : K → Bool) (t : ZipSegTree K A) : A :=
  queryFold 0 (· + ·) c t

@[simp] theorem querySum_nil [AddMonoid A] (c : K → Bool) :
    querySum c (nil : ZipSegTree K A) = 0 := rfl

@[simp] theorem querySum_node [AddMonoid A] (c : K → Bool) (k : K) (rk : ℕ) (lv : A)
    (l : ZipSegTree K A) (rv : A) (r : ZipSegTree K A) :
    querySum c (node k rk lv l rv r) =
      if c k then lv + querySum c l else rv + querySum c r := by
  simp [querySum]

/-- `querySum` equals the list sum of `queryEdgeList`. -/
theorem querySum_eq_list_sum [AddMonoid A] (c : K → Bool) (t : ZipSegTree K A) :
    querySum c t = (queryEdgeList c t).sum := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    by_cases h : c k
    · simp only [querySum, queryFold_node, queryEdgeList_node, h, ↓reduceIte, List.sum_cons]
      rw [← ihl]; rfl
    · simp only [querySum, queryFold_node, queryEdgeList_node, h, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons]
      rw [← ihr]; rfl

/-- Search-path length (number of traversed edges) is at most `t.height`. -/
theorem queryEdgeList_length_le_height (c : K → Bool) (t : ZipSegTree K A) :
    (queryEdgeList c t).length ≤ t.height := by
  induction t with
  | nil => simp [height]
  | node k rk lv l rv r ihl ihr =>
    by_cases h : c k <;> simp [height, h] <;> omega

end CutsAndQueries

section SetAnnotations

variable {K I : Type*} [DecidableEq I]

/-- Union of all interval-set annotations along the search path of `c`. -/
@[expose] def querySet (c : K → Bool) (t : ZipSegTree K (Finset I)) : Finset I :=
  queryFold ∅ (· ∪ ·) c t

/-- Number of edges along the search path of `c` carrying interval `i`. -/
@[expose] def queryCount (i : I) (c : K → Bool) (t : ZipSegTree K (Finset I)) : ℕ :=
  (queryEdgeList c t).countP (fun s => decide (i ∈ s))

/-- Union of all edge annotations occurring anywhere in `t`. -/
@[expose] def subtreeAnns : ZipSegTree K (Finset I) → Finset I
  | .nil => ∅
  | .node _ _ lv l rv r => lv ∪ rv ∪ subtreeAnns l ∪ subtreeAnns r

/-- Structural path-disjointness invariant: every edge annotation at a node is disjoint from
all annotations in the subtree beneath that edge. This guarantees pairwise disjointness along
every root-to-leaf path (hence the exact-once weak segment tree property). -/
@[expose] def PathDisjoint : ZipSegTree K (Finset I) → Prop
  | .nil => True
  | .node _ _ lv l rv r =>
      PathDisjoint l ∧ PathDisjoint r ∧
      Disjoint lv (subtreeAnns l) ∧ Disjoint rv (subtreeAnns r)

@[simp] theorem querySet_nil (c : K → Bool) :
    querySet c (nil : ZipSegTree K (Finset I)) = ∅ := rfl

@[simp] theorem querySet_node (c : K → Bool) (k : K) (rk : ℕ) (lv : Finset I)
    (l : ZipSegTree K (Finset I)) (rv : Finset I) (r : ZipSegTree K (Finset I)) :
    querySet c (node k rk lv l rv r) =
      if c k then lv ∪ querySet c l else rv ∪ querySet c r := by
  simp [querySet]

@[simp] theorem queryCount_nil (i : I) (c : K → Bool) :
    queryCount i c (nil : ZipSegTree K (Finset I)) = 0 := rfl

@[simp] theorem queryCount_node (i : I) (c : K → Bool) (k : K) (rk : ℕ) (lv : Finset I)
    (l : ZipSegTree K (Finset I)) (rv : Finset I) (r : ZipSegTree K (Finset I)) :
    queryCount i c (node k rk lv l rv r) =
      if c k then (if i ∈ lv then 1 else 0) + queryCount i c l
      else (if i ∈ rv then 1 else 0) + queryCount i c r := by
  by_cases h : c k <;> simp [queryCount, h, List.countP_cons] <;> split_ifs <;> omega

@[simp] theorem subtreeAnns_nil :
    subtreeAnns (nil : ZipSegTree K (Finset I)) = ∅ := rfl

@[simp] theorem subtreeAnns_node (k : K) (rk : ℕ) (lv : Finset I)
    (l : ZipSegTree K (Finset I)) (rv : Finset I) (r : ZipSegTree K (Finset I)) :
    subtreeAnns (node k rk lv l rv r) = lv ∪ rv ∪ subtreeAnns l ∪ subtreeAnns r := rfl

@[simp] theorem pathDisjoint_nil :
    PathDisjoint (nil : ZipSegTree K (Finset I)) := trivial

/-- Node characterization of `PathDisjoint`. -/
theorem pathDisjoint_node (k : K) (rk : ℕ) (lv : Finset I)
    (l : ZipSegTree K (Finset I)) (rv : Finset I) (r : ZipSegTree K (Finset I)) :
    PathDisjoint (node k rk lv l rv r) ↔
      PathDisjoint l ∧ PathDisjoint r ∧
      Disjoint lv (subtreeAnns l) ∧ Disjoint rv (subtreeAnns r) := Iff.rfl

/-- Every edge annotation along any search path is a subset of `subtreeAnns`. -/
theorem mem_queryEdgeList_subset_subtreeAnns {c : K → Bool} {t : ZipSegTree K (Finset I)}
    {s : Finset I} (hs : s ∈ queryEdgeList c t) : s ⊆ subtreeAnns t := by
  induction t with
  | nil => simp at hs
  | node k rk lv l rv r ihl ihr =>
    simp only [queryEdgeList_node] at hs
    by_cases h : c k
    · simp only [h, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hs
      · intro x hx; simp [hx]
      · intro x hx; have := ihl hs hx; simp [this]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hs
      · intro x hx; simp [hx]
      · intro x hx; have := ihr hs hx; simp [this]

/-- `querySet c t` is a subset of `subtreeAnns t`. -/
theorem querySet_subset_subtreeAnns (c : K → Bool) (t : ZipSegTree K (Finset I)) :
    querySet c t ⊆ subtreeAnns t := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    by_cases h : c k
    · simp only [querySet_node, h, ↓reduceIte, subtreeAnns_node]
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · simp [hx]
      · have := ihl hx; simp [this]
    · simp only [querySet_node, h, Bool.false_eq_true, ↓reduceIte, subtreeAnns_node]
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · simp [hx]
      · have := ihr hx; simp [this]

/-- `i ∈ querySet c t` iff at least one edge along the search path carries `i`. -/
theorem mem_querySet_iff_queryCount_pos {i : I} {c : K → Bool} {t : ZipSegTree K (Finset I)} :
    i ∈ querySet c t ↔ 0 < queryCount i c t := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    by_cases h : c k
    · simp only [querySet_node, queryCount_node, h, ↓reduceIte, Finset.mem_union, ihl]
      by_cases hi : i ∈ lv <;> simp [hi]
    · simp only [querySet_node, queryCount_node, h, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_union, ihr]
      by_cases hi : i ∈ rv <;> simp [hi]

/-- Under `PathDisjoint`, the edge annotations along every search path are pairwise disjoint. -/
theorem PathDisjoint.pairwise_queryEdgeList {t : ZipSegTree K (Finset I)}
    (hd : PathDisjoint t) (c : K → Bool) :
    List.Pairwise Disjoint (queryEdgeList c t) := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    by_cases h : c k
    · simp only [queryEdgeList_node, h, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun s hs => Disjoint.mono_right (mem_queryEdgeList_subset_subtreeAnns hs) hdlv,
        ihl hdl⟩
    · simp only [queryEdgeList_node, h, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun s hs => Disjoint.mono_right (mem_queryEdgeList_subset_subtreeAnns hs) hdrv,
        ihr hdr⟩

/-- Under `PathDisjoint`, every interval appears on at most one edge of any search path. -/
theorem PathDisjoint.queryCount_le_one {t : ZipSegTree K (Finset I)}
    (hd : PathDisjoint t) (i : I) (c : K → Bool) :
    queryCount i c t ≤ 1 := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    by_cases h : c k
    · simp only [queryCount_node, h, ↓reduceIte]
      by_cases hi : i ∈ lv
      · have hnot : i ∉ querySet c l := fun hmem =>
          Finset.disjoint_left.mp hdlv hi (querySet_subset_subtreeAnns c l hmem)
        have hzero : queryCount i c l = 0 := by
          have := mt mem_querySet_iff_queryCount_pos.mpr hnot
          omega
        simp [hi, hzero]
      · simp [hi, ihl hdl]
    · simp only [queryCount_node, h, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i ∈ rv
      · have hnot : i ∉ querySet c r := fun hmem =>
          Finset.disjoint_left.mp hdrv hi (querySet_subset_subtreeAnns c r hmem)
        have hzero : queryCount i c r = 0 := by
          have := mt mem_querySet_iff_queryCount_pos.mpr hnot
          omega
        simp [hi, hzero]
      · simp [hi, ihr hdr]

/-- Under `PathDisjoint`, an interval appears on **exactly one** edge of `c`'s search path
iff it belongs to `querySet c t` (`main.tex:485-490`). -/
theorem PathDisjoint.queryCount_eq_one_iff {t : ZipSegTree K (Finset I)}
    (hd : PathDisjoint t) (i : I) (c : K → Bool) :
    queryCount i c t = 1 ↔ i ∈ querySet c t := by
  have hle := hd.queryCount_le_one i c
  rw [mem_querySet_iff_queryCount_pos]
  omega

/-- An interval appears on **zero** edges of `c`'s search path iff it does not belong to
`querySet c t` (`main.tex:487-488`). -/
theorem queryCount_eq_zero_iff {t : ZipSegTree K (Finset I)} (i : I) (c : K → Bool) :
    queryCount i c t = 0 ↔ i ∉ querySet c t := by
  rw [mem_querySet_iff_queryCount_pos]
  omega

/-- Under `PathDisjoint`, the sum of edge-annotation cardinalities along `c`'s search path
equals `(querySet c t).card` (each reported interval is visited once, `main.tex:844`). -/
theorem PathDisjoint.sum_card_queryEdgeList {t : ZipSegTree K (Finset I)}
    (hd : PathDisjoint t) (c : K → Bool) :
    ((queryEdgeList c t).map Finset.card).sum = (querySet c t).card := by
  induction t with
  | nil => simp
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    by_cases h : c k
    · simp only [queryEdgeList_node, querySet_node, h, ↓reduceIte, List.map_cons, List.sum_cons,
        ihl hdl]
      have hdisj : Disjoint lv (querySet c l) :=
        Disjoint.mono_right (querySet_subset_subtreeAnns c l) hdlv
      rw [Finset.card_union_of_disjoint hdisj]
    · simp only [queryEdgeList_node, querySet_node, h, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, ihr hdr]
      have hdisj : Disjoint rv (querySet c r) :=
        Disjoint.mono_right (querySet_subset_subtreeAnns c r) hdrv
      rw [Finset.card_union_of_disjoint hdisj]

end SetAnnotations

section DepthAndAncestors

variable {K A : Type*} [LinearOrder K]

/-- Depth of key `x` in `t` (number of edges from the root to `x`; `0` at the root). -/
@[expose] def nodeDepth (x : K) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node k _ _ l _ r =>
      if x < k then 1 + nodeDepth x l
      else if k < x then 1 + nodeDepth x r
      else 0

@[simp] theorem nodeDepth_nil (x : K) : nodeDepth x (nil : ZipSegTree K A) = 0 := rfl

/-- Node recurrence for `nodeDepth`. -/
theorem nodeDepth_node (x k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    nodeDepth x (node k rk lv l rv r) =
      if x < k then 1 + nodeDepth x l
      else if k < x then 1 + nodeDepth x r
      else 0 := rfl

/-- Proper-ancestor relation in `t`: `a` is a proper ancestor of `b` iff `b` lies strictly
inside the left or right subtree of the node with key `a`. -/
@[expose] def IsProperAncestor (a b : K) : ZipSegTree K A → Prop
  | .nil => False
  | .node k _ _ l _ r =>
      (k = a ∧ (b ∈ l.keys ∨ b ∈ r.keys)) ∨
      IsProperAncestor a b l ∨ IsProperAncestor a b r

/-- Decidable finite set of proper ancestors of `b` in `t`. -/
@[expose] def properAncestors (b : K) : ZipSegTree K A → Finset K
  | .nil => ∅
  | .node k _ _ l _ r =>
      if b < k then insert k (properAncestors b l)
      else if k < b then insert k (properAncestors b r)
      else ∅

/-- Every key in `properAncestors b t` is in `t.keys`. -/
theorem properAncestors_subset_keys (b : K) (t : ZipSegTree K A) :
    properAncestors b t ⊆ t.keys := by
  induction t with
  | nil => simp [properAncestors]
  | node k rk lv l rv r ihl ihr =>
    simp only [properAncestors]
    split_ifs
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_keys_node.mpr (Or.inl rfl)
      · exact mem_keys_node.mpr (Or.inr (Or.inl (ihl hx)))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_keys_node.mpr (Or.inl rfl)
      · exact mem_keys_node.mpr (Or.inr (Or.inr (ihr hx)))
    · simp

/-- If `a` is a proper ancestor of `b` in `t`, then `b ∈ t.keys`. -/
theorem mem_keys_of_isProperAncestor_right {t : ZipSegTree K A} {a b : K}
    (h : IsProperAncestor a b t) : b ∈ t.keys := by
  induction t with
  | nil => exact False.elim h
  | node k _ _ l _ r ihl ihr =>
    rcases h with ⟨_, hl | hr⟩ | hl | hr
    · exact mem_keys_node.mpr (Or.inr (Or.inl hl))
    · exact mem_keys_node.mpr (Or.inr (Or.inr hr))
    · exact mem_keys_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_keys_node.mpr (Or.inr (Or.inr (ihr hr)))

/-- For a `BSTOrdered` tree and `b ∈ t.keys`, `properAncestors b t` captures `IsProperAncestor`. -/
theorem mem_properAncestors_iff {t : ZipSegTree K A} (ht : BSTOrdered t) {a b : K}
    (hb : b ∈ t.keys) :
    a ∈ properAncestors b t ↔ IsProperAncestor a b t := by
  induction t with
  | nil => simp at hb
  | node k rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ht
    rw [mem_keys_node] at hb
    simp only [properAncestors, IsProperAncestor]
    by_cases hbk : b < k
    · have hbl : b ∈ l.keys := by
        rcases hb with rfl | hbl | hbr
        · exact (lt_irrefl b hbk).elim
        · exact hbl
        · exact (lt_asymm hbk (ht.2.2.2 b hbr)).elim
      have hnotr : ¬ IsProperAncestor a b r := fun hpa =>
        lt_asymm hbk (ht.2.2.2 b (mem_keys_of_isProperAncestor_right hpa))
      simp only [hbk, ↓reduceIte, Finset.mem_insert, ihl ht.1 hbl]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, Or.inl hbl⟩
        · exact Or.inr (Or.inl h)
      · rintro (⟨rfl, _⟩ | h | h)
        · exact Or.inl rfl
        · exact Or.inr h
        · exact (hnotr h).elim
    · by_cases hkb : k < b
      · have hbr : b ∈ r.keys := by
          rcases hb with rfl | hbl | hbr
          · exact (lt_irrefl b hkb).elim
          · exact (lt_asymm hkb (ht.2.2.1 b hbl)).elim
          · exact hbr
        have hnotl : ¬ IsProperAncestor a b l := fun hpa =>
          lt_asymm hkb (ht.2.2.1 b (mem_keys_of_isProperAncestor_right hpa))
        simp only [hbk, hkb, ↓reduceIte, Finset.mem_insert, ihr ht.2.1 hbr]
        constructor
        · rintro (rfl | h)
          · exact Or.inl ⟨rfl, Or.inr hbr⟩
          · exact Or.inr (Or.inr h)
        · rintro (⟨rfl, _⟩ | h | h)
          · exact Or.inl rfl
          · exact (hnotl h).elim
          · exact Or.inr h
      · have hbeqk : b = k := le_antisymm (le_of_not_gt hkb) (le_of_not_gt hbk)
        subst hbeqk
        simp only [hbk, ↓reduceIte, Finset.notMem_empty, false_iff, not_or]
        refine ⟨fun ⟨_, h⟩ => h.elim (fun hl => lt_irrefl b (ht.2.2.1 b hl))
            (fun hr => lt_irrefl b (ht.2.2.2 b hr)),
          fun hpa => lt_irrefl b (ht.2.2.1 b (mem_keys_of_isProperAncestor_right hpa)),
          fun hpa => lt_irrefl b (ht.2.2.2 b (mem_keys_of_isProperAncestor_right hpa))⟩

/-- For a `BSTOrdered` tree and `b ∈ t.keys`, `nodeDepth b t` equals the cardinality of
`properAncestors b t`. -/
theorem nodeDepth_eq_card_properAncestors {t : ZipSegTree K A} (ht : BSTOrdered t) {b : K}
    (hb : b ∈ t.keys) :
    nodeDepth b t = (properAncestors b t).card := by
  induction t with
  | nil => simp at hb
  | node k rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ht
    rw [mem_keys_node] at hb
    simp only [nodeDepth, properAncestors]
    by_cases hbk : b < k
    · have hbl : b ∈ l.keys := by
        rcases hb with rfl | hbl | hbr
        · exact (lt_irrefl b hbk).elim
        · exact hbl
        · exact (lt_asymm hbk (ht.2.2.2 b hbr)).elim
      have hk_not : k ∉ properAncestors b l := fun hk =>
        lt_irrefl k (ht.2.2.1 k (properAncestors_subset_keys b l hk))
      simp only [hbk, ↓reduceIte, Finset.card_insert_of_notMem hk_not, ihl ht.1 hbl]
      omega
    · by_cases hkb : k < b
      · have hbr : b ∈ r.keys := by
          rcases hb with rfl | hbl | hbr
          · exact (lt_irrefl b hkb).elim
          · exact (lt_asymm hkb (ht.2.2.1 b hbl)).elim
          · exact hbr
        have hk_not : k ∉ properAncestors b r := fun hk =>
          lt_irrefl k (ht.2.2.2 k (properAncestors_subset_keys b r hk))
        simp only [hbk, hkb, ↓reduceIte, Finset.card_insert_of_notMem hk_not, ihr ht.2.1 hbr]
        omega
      · simp [hbk, hkb]

end DepthAndAncestors

end ZipSegTree

end Papers.arxiv_2004_03206
