module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Two Quick Proofs of a Catalan Lemma Needed by Lisa
Sauermann and Yuval Wigderson", arXiv:2011.07625v1 (2020-11-15), https://arxiv.org/abs/2011.07625.
Original paper copyright (c) 2020 Shalosh B. Ekhad and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Leaf-Labeled Binary Trees and `{1, 2}`-Words

This module defines `{1, 2}`-alphabet words (`wordsOfAlphabetOneTwo`, `oneTwoWords`) and
leaf-labeled full binary trees (`LeafBinaryTree`), proves their canonical bijection with
`BinaryTree Unit` shapes paired with matching label lists (`leafBinaryTreeEquiv`), and counts
trees and words matching Zeilberger's Proof 2 setups in Shalosh B. Ekhad and Doron Zeilberger,
*Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
(`arXiv:2011.07625v1`, 2020-11-15).

## Main declarations

- `{1, 2}`-alphabet words:
  `Papers.«arxiv-2011.07625».wordsOfAlphabetOneTwo`,
  `Papers.«arxiv-2011.07625».oneTwoWords`,
  `Papers.«arxiv-2011.07625».card_oneTwoWords`,
  `Papers.«arxiv-2011.07625».card_oneTwoWords_succ_left`,
  `Papers.«arxiv-2011.07625».length_le_sum_of_one_two`,
  `Papers.«arxiv-2011.07625».length_le_sum_of_mem_wordsOfAlphabetOneTwo`.
- Leaf-labeled full binary trees:
  `Papers.«arxiv-2011.07625».LeafBinaryTree`,
  `Papers.«arxiv-2011.07625».LeafBinaryTree.shape`,
  `Papers.«arxiv-2011.07625».LeafBinaryTree.leaves`,
  `Papers.«arxiv-2011.07625».LeafBinaryTree.numNodes`,
  `Papers.«arxiv-2011.07625».LeafBinaryTree.numLeaves`,
  `Papers.«arxiv-2011.07625».LeafBinaryTree.leafSum`,
  `Papers.«arxiv-2011.07625».ofBinaryTreeList`,
  `Papers.«arxiv-2011.07625».ofBinaryTreeList_congr`,
  `Papers.«arxiv-2011.07625».leafBinaryTreeEquiv`,
  `Papers.«arxiv-2011.07625».leafOneTwoTrees`,
  `Papers.«arxiv-2011.07625».card_leafOneTwoTrees`.

## Source correspondence

- `main.tex`, lines 50–56 and 120–126: binary trees with leaf labels in `{1, 2}` and words over
  `{1, 2}` of fixed length and sum.
-/

@[expose] public section

namespace Papers.arxiv_2011_07625

open Finset

/-! ### Words over the alphabet `{1, 2}` -/

/-- The finite set of all words of length `n` over the alphabet `{1, 2}`. -/
def wordsOfAlphabetOneTwo : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
    (wordsOfAlphabetOneTwo n).image (1 :: ·) ∪ (wordsOfAlphabetOneTwo n).image (2 :: ·)

/-- The empty word is the unique `{1, 2}`-alphabet word of length `0`. -/
theorem wordsOfAlphabetOneTwo_zero : wordsOfAlphabetOneTwo 0 = {[]} := rfl

/-- Words of length `n + 1` over `{1, 2}` are formed by prepending `1` or `2` to words of length
`n`. -/
theorem wordsOfAlphabetOneTwo_succ (n : ℕ) :
    wordsOfAlphabetOneTwo (n + 1) =
      (wordsOfAlphabetOneTwo n).image (1 :: ·) ∪ (wordsOfAlphabetOneTwo n).image (2 :: ·) := rfl

@[simp, grind =]
theorem mem_wordsOfAlphabetOneTwo_iff {n : ℕ} {w : List ℕ} :
    w ∈ wordsOfAlphabetOneTwo n ↔ w.length = n ∧ ∀ a ∈ w, a = 1 ∨ a = 2 := by
  induction n generalizing w with
  | zero =>
    rw [wordsOfAlphabetOneTwo_zero, mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hlen, -⟩
      exact List.length_eq_zero_iff.mp hlen
  | succ n ih =>
    rw [wordsOfAlphabetOneTwo_succ, mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · obtain ⟨hlen, hmem⟩ := (ih (w := v)).mp hv
        refine ⟨by simp [hlen], fun a ha ↦ ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl rfl
        · exact hmem a ha'
      · obtain ⟨hlen, hmem⟩ := (ih (w := v)).mp hv
        refine ⟨by simp [hlen], fun a ha ↦ ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inr rfl
        · exact hmem a ha'
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons a v =>
        have hvlen : v.length = n := by simpa using hlen
        have hvmem : ∀ b ∈ v, b = 1 ∨ b = 2 := fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
        have hv : v ∈ wordsOfAlphabetOneTwo n := (ih (w := v)).mpr ⟨hvlen, hvmem⟩
        rcases hmem a List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩

/-- Any list of natural numbers taking values in `{1, 2}` has length at most its entry sum. -/
theorem length_le_sum_of_one_two {w : List ℕ} (hw : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a v ih =>
    have hv := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    rcases hw a List.mem_cons_self with rfl | rfl <;> simp <;> omega

/-- Every word in `wordsOfAlphabetOneTwo n` has length at most its entry sum. -/
theorem length_le_sum_of_mem_wordsOfAlphabetOneTwo {n : ℕ} {w : List ℕ}
    (hw : w ∈ wordsOfAlphabetOneTwo n) : w.length ≤ w.sum :=
  length_le_sum_of_one_two (mem_wordsOfAlphabetOneTwo_iff.mp hw).2

/-- The finite set of all words of length `n` over `{1, 2}` whose entries sum to `S`. -/
def oneTwoWords (n S : ℕ) : Finset (List ℕ) :=
  (wordsOfAlphabetOneTwo n).filter fun w ↦ w.sum = S

/-- Unfolding equation for `oneTwoWords`. -/
theorem oneTwoWords_def (n S : ℕ) :
    oneTwoWords n S = (wordsOfAlphabetOneTwo n).filter fun w ↦ w.sum = S := rfl

@[simp, grind =]
theorem mem_oneTwoWords_iff {n S : ℕ} {w : List ℕ} :
    w ∈ oneTwoWords n S ↔ w.length = n ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ w.sum = S := by
  rw [oneTwoWords_def, mem_filter, mem_wordsOfAlphabetOneTwo_iff, and_assoc]

/-- The number of words of length `n` over `{1, 2}` with entry sum `S` is `n.choose (S - n)`
when `n ≤ S` and `0` otherwise. -/
theorem card_oneTwoWords (n S : ℕ) :
    #(oneTwoWords n S) = if n ≤ S then n.choose (S - n) else 0 := by
  induction n generalizing S with
  | zero =>
    cases S with
    | zero =>
      have hset : oneTwoWords 0 0 = {[]} := by
        ext w
        simp only [mem_oneTwoWords_iff, List.length_eq_zero_iff, mem_singleton]
        constructor
        · rintro ⟨rfl, -, -⟩
          rfl
        · rintro rfl
          simp
      simp [hset]
    | succ s =>
      have hset : oneTwoWords 0 (s + 1) = ∅ := by
        ext w
        simp only [mem_oneTwoWords_iff, notMem_empty, iff_false, not_and]
        intro hlen _ hsum
        rw [List.length_eq_zero_iff.mp hlen] at hsum
        simp at hsum
      simp [hset, Nat.choose_zero_succ]
  | succ n ih =>
    rcases S with _ | _ | s
    · have hset : oneTwoWords (n + 1) 0 = ∅ := by
        ext w
        simp only [mem_oneTwoWords_iff, notMem_empty, iff_false, not_and]
        intro hlen hw hsum
        have hle := length_le_sum_of_one_two hw
        omega
      simp [hset]
    · have hset : oneTwoWords (n + 1) 1 = (oneTwoWords n 0).image (1 :: ·) := by
        ext w
        simp only [mem_oneTwoWords_iff, mem_image]
        constructor
        · rintro ⟨hlen, hmem, hsum⟩
          cases w with
          | nil => simp at hlen
          | cons a v =>
            have hvmem : ∀ b ∈ v, b = 1 ∨ b = 2 := fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
            rcases hmem a List.mem_cons_self with rfl | rfl
            · refine ⟨v, ⟨by simpa using hlen, hvmem, by simpa using hsum⟩, rfl⟩
            · simp at hsum
              omega
        · rintro ⟨v, ⟨hvlen, hvmem, hvsum⟩, rfl⟩
          refine ⟨by simp [hvlen], fun b hb ↦ ?_, by simp [hvsum]⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inl rfl
          · exact hvmem b hb'
      rw [hset, card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih 0]
      cases n <;> simp
    · have hdisj : Disjoint
          ((oneTwoWords n (s + 1)).image (1 :: ·))
          ((oneTwoWords n s).image (2 :: ·)) := by
        rw [disjoint_left]
        rintro _ h1 h2
        rw [mem_image] at h1 h2
        rcases h1 with ⟨v₁, -, rfl⟩
        rcases h2 with ⟨v₂, -, h⟩
        simp at h
      have hset : oneTwoWords (n + 1) (s + 2) =
          ((oneTwoWords n (s + 1)).image (1 :: ·)).disjUnion
            ((oneTwoWords n s).image (2 :: ·)) hdisj := by
        ext w
        simp only [mem_disjUnion, mem_image, mem_oneTwoWords_iff]
        constructor
        · rintro ⟨hlen, hmem, hsum⟩
          cases w with
          | nil => simp at hlen
          | cons a v =>
            have hvlen : v.length = n := by simpa using hlen
            have hvmem : ∀ b ∈ v, b = 1 ∨ b = 2 := fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
            rcases hmem a List.mem_cons_self with rfl | rfl
            · exact Or.inl ⟨v, ⟨hvlen, hvmem, by simp at hsum; omega⟩, rfl⟩
            · exact Or.inr ⟨v, ⟨hvlen, hvmem, by simp at hsum; omega⟩, rfl⟩
        · rintro (⟨v, ⟨hvlen, hvmem, hvsum⟩, rfl⟩ | ⟨v, ⟨hvlen, hvmem, hvsum⟩, rfl⟩)
          · refine ⟨by simp [hvlen], fun b hb ↦ ?_, by simp [hvsum]; omega⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inl rfl
            · exact hvmem b hb'
          · refine ⟨by simp [hvlen], fun b hb ↦ ?_, by simp [hvsum]; omega⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr rfl
            · exact hvmem b hb'
      rw [hset, card_disjUnion,
        card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        ih (s + 1), ih s]
      by_cases h1 : n ≤ s + 1
      · by_cases h2 : n ≤ s
        · have h3 : n + 1 ≤ s + 2 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          have hs1 : s + 1 - n = (s - n) + 1 := by omega
          have hs2 : s + 2 - (n + 1) = (s - n) + 1 := by omega
          rw [hs1, hs2, add_comm, Nat.choose_succ_succ]
        · have hn : n = s + 1 := by omega
          subst hn
          simp
      · have h2 : ¬ n ≤ s := by omega
        have h3 : ¬ n + 1 ≤ s + 2 := by omega
        simp [h1, h2, h3]

/-- Specialization of `card_oneTwoWords` to `(i + 1)`-letter words summing to `s + 1`. -/
theorem card_oneTwoWords_succ_left (i s : ℕ) (his : i ≤ s) :
    #(oneTwoWords (i + 1) (s + 1)) = (i + 1).choose (s - i) := by
  have hle : i + 1 ≤ s + 1 := Nat.succ_le_succ his
  rw [card_oneTwoWords]
  simp only [hle, ↓reduceIte, Nat.succ_sub_succ]

/-! ### Leaf-labeled full binary trees -/

/-- A full binary tree whose leaves carry labels of type `α`. -/
inductive LeafBinaryTree (α : Type*) where
  | leaf : α → LeafBinaryTree α
  | node : LeafBinaryTree α → LeafBinaryTree α → LeafBinaryTree α
  deriving DecidableEq, Repr

namespace LeafBinaryTree

section Basic

variable {α : Type*}

/-- The underlying unlabeled full binary tree (`BinaryTree Unit`) obtained by forgetting leaf
labels. -/
def shape : LeafBinaryTree α → BinaryTree Unit
  | .leaf _ => .nil
  | .node l r => BinaryTree.node () l.shape r.shape

@[simp]
theorem shape_leaf (a : α) : (leaf a).shape = .nil := rfl

@[simp]
theorem shape_node (l r : LeafBinaryTree α) :
    (node l r).shape = BinaryTree.node () l.shape r.shape := rfl

/-- The left-to-right list of leaf labels of a `LeafBinaryTree α`. -/
def leaves : LeafBinaryTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

@[simp]
theorem leaves_leaf (a : α) : (leaf a).leaves = [a] := rfl

@[simp]
theorem leaves_node (l r : LeafBinaryTree α) : (node l r).leaves = l.leaves ++ r.leaves := rfl

/-- The number of internal nodes of a `LeafBinaryTree α`. -/
def numNodes : LeafBinaryTree α → ℕ
  | .leaf _ => 0
  | .node l r => l.numNodes + r.numNodes + 1

@[simp]
theorem numNodes_leaf (a : α) : (leaf a).numNodes = 0 := rfl

@[simp]
theorem numNodes_node (l r : LeafBinaryTree α) :
    (node l r).numNodes = l.numNodes + r.numNodes + 1 := rfl

/-- The number of leaves of a `LeafBinaryTree α`. -/
def numLeaves : LeafBinaryTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.numLeaves + r.numLeaves

@[simp]
theorem numLeaves_leaf (a : α) : (leaf a).numLeaves = 1 := rfl

@[simp]
theorem numLeaves_node (l r : LeafBinaryTree α) :
    (node l r).numLeaves = l.numLeaves + r.numLeaves := rfl

@[simp]
theorem numLeaves_eq_numNodes_add_one (t : LeafBinaryTree α) :
    t.numLeaves = t.numNodes + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    rw [numLeaves_node, ihl, ihr, numNodes_node]
    omega

@[simp]
theorem leaves_length (t : LeafBinaryTree α) : t.leaves.length = t.numNodes + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [ihl, ihr]
    omega

/-- The length of a tree's `leaves` list equals `t.numLeaves`. -/
theorem leaves_length_eq_numLeaves (t : LeafBinaryTree α) : t.leaves.length = t.numLeaves := by
  simp

@[simp]
theorem shape_numNodes (t : LeafBinaryTree α) : t.shape.numNodes = t.numNodes := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [ihl, ihr]

@[simp]
theorem shape_numLeaves (t : LeafBinaryTree α) : t.shape.numLeaves = t.numNodes + 1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, shape_numNodes]

end Basic

/-- The sum of the natural-number leaf labels of a `LeafBinaryTree ℕ`. -/
def leafSum : LeafBinaryTree ℕ → ℕ
  | .leaf a => a
  | .node l r => l.leafSum + r.leafSum

@[simp]
theorem leafSum_leaf (a : ℕ) : (leaf a).leafSum = a := rfl

@[simp]
theorem leafSum_node (l r : LeafBinaryTree ℕ) :
    (node l r).leafSum = l.leafSum + r.leafSum := rfl

/-- The leaf sum of a `LeafBinaryTree ℕ` equals the sum of its `leaves` list. -/
theorem leafSum_eq_sum_leaves (t : LeafBinaryTree ℕ) : t.leafSum = t.leaves.sum := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr => simp [ihl, ihr]

end LeafBinaryTree

/-- Constructs a `LeafBinaryTree α` from a tree shape `b : BinaryTree Unit` and a list of leaf
labels `w` of matching length `b.numLeaves`. -/
def ofBinaryTreeList {α : Type*} :
    (b : BinaryTree Unit) → (w : List α) → w.length = b.numLeaves → LeafBinaryTree α
  | .nil, w, hw =>
    match w with
    | [a] => .leaf a
    | [] => absurd hw (by simp)
    | _ :: _ :: _ => absurd hw (by simp)
  | .node () l r, w, hw =>
    have hu : (w.take l.numLeaves).length = l.numLeaves := by
      rw [List.length_take, min_eq_left]
      rw [hw]
      simp
    have hv : (w.drop l.numLeaves).length = r.numLeaves := by
      rw [List.length_drop, hw]
      simp
    .node (ofBinaryTreeList l (w.take l.numLeaves) hu)
      (ofBinaryTreeList r (w.drop l.numLeaves) hv)

@[simp]
theorem ofBinaryTreeList_nil {α : Type*} (a : α)
    (h : [a].length = (BinaryTree.nil : BinaryTree Unit).numLeaves) :
    ofBinaryTreeList .nil [a] h = .leaf a := rfl

/-- `ofBinaryTreeList` on a node splits the concatenated leaf list at the left child's leaf
count. -/
theorem ofBinaryTreeList_node {α : Type*} (l r : BinaryTree Unit) (u v : List α)
    (hu : u.length = l.numLeaves) (hv : v.length = r.numLeaves)
    (huv : (u ++ v).length = (BinaryTree.node () l r).numLeaves) :
    ofBinaryTreeList (BinaryTree.node () l r) (u ++ v) huv =
      .node (ofBinaryTreeList l u hu) (ofBinaryTreeList r v hv) := by
  have htake : (u ++ v).take l.numLeaves = u := by
    rw [← hu]
    exact List.take_left
  have hdrop : (u ++ v).drop l.numLeaves = v := by
    rw [← hu]
    exact List.drop_left
  simp [ofBinaryTreeList, htake, hdrop]

@[simp]
theorem shape_ofBinaryTreeList {α : Type*} (b : BinaryTree Unit) (w : List α)
    (hw : w.length = b.numLeaves) :
    (ofBinaryTreeList b w hw).shape = b := by
  induction b using BinaryTree.unitRecOn generalizing w with
  | base =>
    rcases w with _ | ⟨a, _ | ⟨b', w'⟩⟩
    · simp at hw
    · rfl
    · simp at hw
  | ind l r ihl ihr =>
    simp [ofBinaryTreeList, ihl, ihr]

@[simp]
theorem leaves_ofBinaryTreeList {α : Type*} (b : BinaryTree Unit) (w : List α)
    (hw : w.length = b.numLeaves) :
    (ofBinaryTreeList b w hw).leaves = w := by
  induction b using BinaryTree.unitRecOn generalizing w with
  | base =>
    rcases w with _ | ⟨a, _ | ⟨b', w'⟩⟩
    · simp at hw
    · rfl
    · simp at hw
  | ind l r ihl ihr =>
    simp [ofBinaryTreeList, ihl, ihr, List.take_append_drop]

/-- Congruence lemma for `ofBinaryTreeList` under equal shapes and leaf lists. -/
theorem ofBinaryTreeList_congr {α : Type*} {b₁ b₂ : BinaryTree Unit} {w₁ w₂ : List α}
    (hb : b₁ = b₂) (hw : w₁ = w₂) (h₁ : w₁.length = b₁.numLeaves)
    (h₂ : w₂.length = b₂.numLeaves) :
    ofBinaryTreeList b₁ w₁ h₁ = ofBinaryTreeList b₂ w₂ h₂ := by
  subst hb hw
  rfl

/-- Reconstructing a `LeafBinaryTree α` from its `shape` and `leaves` recovers the tree. -/
theorem ofBinaryTreeList_shape_leaves {α : Type*} (t : LeafBinaryTree α)
    (ht : t.leaves.length = t.shape.numLeaves) :
    ofBinaryTreeList t.shape t.leaves ht = t := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
    have hl : l.leaves.length = l.shape.numLeaves := by simp
    have hr : r.leaves.length = r.shape.numLeaves := by simp
    have huv : (l.leaves ++ r.leaves).length = (BinaryTree.node () l.shape r.shape).numLeaves := by
      simp
    rw [ofBinaryTreeList_congr (LeafBinaryTree.shape_node l r) (LeafBinaryTree.leaves_node l r)
      ht huv, ofBinaryTreeList_node l.shape r.shape l.leaves r.leaves hl hr huv, ihl hl, ihr hr]

/-- Canonical equivalence between `LeafBinaryTree α` and compatible pairs of a `BinaryTree Unit`
shape and a list of leaf labels of length `b.numLeaves`. -/
def leafBinaryTreeEquiv (α : Type*) :
    LeafBinaryTree α ≃ { p : BinaryTree Unit × List α // p.2.length = p.1.numLeaves } where
  toFun t := ⟨(t.shape, t.leaves), by simp⟩
  invFun p := ofBinaryTreeList p.1.1 p.1.2 p.2
  left_inv t := ofBinaryTreeList_shape_leaves t (by simp)
  right_inv p :=
    Subtype.ext (Prod.ext (shape_ofBinaryTreeList _ _ _) (leaves_ofBinaryTreeList _ _ _))

@[simp]
theorem leafBinaryTreeEquiv_apply {α : Type*} (t : LeafBinaryTree α) :
    leafBinaryTreeEquiv α t = ⟨(t.shape, t.leaves), by simp⟩ := rfl

@[simp]
theorem leafBinaryTreeEquiv_symm_apply {α : Type*}
    (p : { p : BinaryTree Unit × List α // p.2.length = p.1.numLeaves }) :
    (leafBinaryTreeEquiv α).symm p = ofBinaryTreeList p.1.1 p.1.2 p.2 := rfl

private lemma leafOneTwo_inj {i s : ℕ}
    {p q : { x : BinaryTree Unit × List ℕ //
      x ∈ BinaryTree.treesOfNumNodesEq i ×ˢ oneTwoWords (i + 1) s }}
    (hp : p.1.2.length = p.1.1.numLeaves) (hq : q.1.2.length = q.1.1.numLeaves)
    (h : ofBinaryTreeList p.1.1 p.1.2 hp = ofBinaryTreeList q.1.1 q.1.2 hq) :
    p = q := by
  apply Subtype.ext
  have hshape := congrArg LeafBinaryTree.shape h
  have hleaves := congrArg LeafBinaryTree.leaves h
  simp only [shape_ofBinaryTreeList, leaves_ofBinaryTreeList] at hshape hleaves
  exact Prod.ext hshape hleaves

/-- The finite set of `{1, 2}`-labeled full binary trees with `i` internal nodes and leaf sum
`s`. -/
def leafOneTwoTrees (i s : ℕ) : Finset (LeafBinaryTree ℕ) :=
  (BinaryTree.treesOfNumNodesEq i ×ˢ oneTwoWords (i + 1) s).attach.image fun p ↦
    ofBinaryTreeList p.1.1 p.1.2 (by
      have hp := mem_product.mp p.2
      have hb : p.1.1.numNodes = i := BinaryTree.mem_treesOfNumNodesEq.mp hp.1
      have hw : p.1.2.length = i + 1 := (mem_oneTwoWords_iff.mp hp.2).1
      rw [hw, BinaryTree.numLeaves_eq_numNodes_succ, hb])

/-- Unfolding equation for `leafOneTwoTrees`. -/
theorem leafOneTwoTrees_def (i s : ℕ) :
    leafOneTwoTrees i s =
      (BinaryTree.treesOfNumNodesEq i ×ˢ oneTwoWords (i + 1) s).attach.image fun p ↦
        ofBinaryTreeList p.1.1 p.1.2 (by
          have hp := mem_product.mp p.2
          have hb : p.1.1.numNodes = i := BinaryTree.mem_treesOfNumNodesEq.mp hp.1
          have hw : p.1.2.length = i + 1 := (mem_oneTwoWords_iff.mp hp.2).1
          rw [hw, BinaryTree.numLeaves_eq_numNodes_succ, hb]) := rfl

@[simp, grind =]
theorem mem_leafOneTwoTrees_iff {i s : ℕ} {t : LeafBinaryTree ℕ} :
    t ∈ leafOneTwoTrees i s ↔
      t.numNodes = i ∧ (∀ a ∈ t.leaves, a = 1 ∨ a = 2) ∧ t.leafSum = s := by
  rw [leafOneTwoTrees_def, mem_image]
  constructor
  · rintro ⟨⟨⟨b, w⟩, hbw⟩, -, rfl⟩
    obtain ⟨hb, hw⟩ := mem_product.mp hbw
    obtain ⟨hlen, hmem, hsum⟩ := mem_oneTwoWords_iff.mp hw
    refine ⟨?_, ?_, ?_⟩
    · rw [← LeafBinaryTree.shape_numNodes, shape_ofBinaryTreeList]
      exact BinaryTree.mem_treesOfNumNodesEq.mp hb
    · rw [leaves_ofBinaryTreeList]
      exact hmem
    · rw [LeafBinaryTree.leafSum_eq_sum_leaves, leaves_ofBinaryTreeList]
      exact hsum
  · rintro ⟨hnodes, hmem, hsum⟩
    have hb : t.shape ∈ BinaryTree.treesOfNumNodesEq i :=
      BinaryTree.mem_treesOfNumNodesEq.mpr (by simpa using hnodes)
    have hw : t.leaves ∈ oneTwoWords (i + 1) s :=
      mem_oneTwoWords_iff.mpr ⟨by simp [hnodes], hmem, by rwa [← t.leafSum_eq_sum_leaves]⟩
    refine ⟨⟨(t.shape, t.leaves), mem_product.mpr ⟨hb, hw⟩⟩, mem_attach _ _, ?_⟩
    exact ofBinaryTreeList_shape_leaves t (by simp)

/-- The number of `{1, 2}`-labeled full binary trees with `i` internal nodes and leaf sum `s` is
`catalan i * (i + 1).choose (s - (i + 1))` when `i + 1 ≤ s` and `0` otherwise. -/
theorem card_leafOneTwoTrees (i s : ℕ) :
    #(leafOneTwoTrees i s) =
      if i + 1 ≤ s then catalan i * (i + 1).choose (s - (i + 1)) else 0 := by
  rw [leafOneTwoTrees_def, card_image_of_injective _ (fun p q h ↦ leafOneTwo_inj _ _ h),
    card_attach, card_product, BinaryTree.treesOfNumNodesEq_card_eq_catalan, card_oneTwoWords]
  split_ifs <;> simp

end Papers.arxiv_2011_07625
