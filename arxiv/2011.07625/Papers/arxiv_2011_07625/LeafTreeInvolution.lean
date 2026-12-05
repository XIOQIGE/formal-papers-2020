module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Two Quick Proofs of a Catalan Lemma Needed by Lisa
Sauermann and Yuval Wigderson", arXiv:2011.07625v1 (2020-11-15), https://arxiv.org/abs/2011.07625.
Original paper copyright (c) 2020 Shalosh B. Ekhad and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_07625.LeafBinaryTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Zeilberger's Leaf-Tree Involution for Identities `(1)` and `(3)`

This module formalizes Doron Zeilberger's bijective involution proofs of the Catalan–binomial
identities `(1)` and `(3)` in Shalosh B. Ekhad and Doron Zeilberger, *Two Quick Proofs of a
Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson* (`arXiv:2011.07625v1`, 2020-11-15).

## Main declarations

- Zeilberger's involution and Proof 2 of `(1)`:
  `Papers.«arxiv-2011.07625».dzToggle`,
  `Papers.«arxiv-2011.07625».dzToggle_involutive`,
  `Papers.«arxiv-2011.07625».allOneTwoTreesOfSum`,
  `Papers.«arxiv-2011.07625».allOneTwoTreesOfSum_zero`,
  `Papers.«arxiv-2011.07625».sum_range_catalan_mul_choose_eq_card`,
  `Papers.«arxiv-2011.07625».even_numLeaves_card_eq_odd_numLeaves_card`,
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_ite_of_involution`,
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_of_involution`.
- Zeilberger's Proof 2 of `(3)`:
  `Papers.«arxiv-2011.07625».oneTwoTreeWordPairs`,
  `Papers.«arxiv-2011.07625».sum_oneTwoTreeWordPairs_eq`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_of_involution`.

## Source correspondence

- `main.tex`, lines 40–62 (Identity `(1)` and Proof 2 by DZ): formalized by `dzToggle`,
  `allOneTwoTreesOfSum`, `even_numLeaves_card_eq_odd_numLeaves_card`, and
  `catalan_choose_alt_sum_eq_zero_of_involution`.
- `main.tex`, lines 100–127 (Identity `(3)` and Proof 2 by DZ): formalized by
  `oneTwoTreeWordPairs`, `sum_oneTwoTreeWordPairs_eq`, and
  `catalan_choose_identity3_of_involution`.

## Formalization notes

- In `main.tex` lines 40–42, identity `(1)` omits the lower bound `s ≥ 1`. When `s = 0`, the
  alternating sum evaluates to `1` rather than `0`, corresponding to the unique fixed point
  `LeafBinaryTree.leaf 1` of `dzToggle` (`allOneTwoTreesOfSum_zero` and
  `catalan_choose_alt_sum_eq_ite_of_involution`).
-/

@[expose] public section

namespace Papers.arxiv_2011_07625

open Finset

/-! ### Zeilberger's involution `dzToggle` and Proof 2 of `(1)` -/

/-- Doron Zeilberger's involution on leaf-labeled binary trees: scans leaves from left to right and
either splits the first `2` into two `1`s or merges the first pair of sister `1`s into a `2`. -/
def dzToggle : LeafBinaryTree ℕ → LeafBinaryTree ℕ
  | .leaf 2 => .node (.leaf 1) (.leaf 1)
  | .node (.leaf 1) (.leaf 1) => .leaf 2
  | .node (.leaf 1) r => .node (.leaf 1) (dzToggle r)
  | .node l r => .node (dzToggle l) r
  | t => t

@[simp]
theorem dzToggle_leaf_one : dzToggle (.leaf 1) = .leaf 1 := rfl

@[simp]
theorem dzToggle_leaf_two : dzToggle (.leaf 2) = .node (.leaf 1) (.leaf 1) := rfl

@[simp]
theorem dzToggle_node_leaf_one_leaf_one :
    dzToggle (.node (.leaf 1) (.leaf 1)) = .leaf 2 := rfl

private theorem dzToggle_leaf_of_ne_two {a : ℕ} (ha : a ≠ 2) :
    dzToggle (.leaf a) = .leaf a := by
  rcases a with _ | _ | _ | k
  · rfl
  · rfl
  · exact absurd rfl ha
  · rfl

/-- Evaluation of `dzToggle` on `.node (.leaf 1) r` when `r ≠ .leaf 1`. -/
theorem dzToggle_node_leaf_one_of_ne {r : LeafBinaryTree ℕ} (hr : r ≠ .leaf 1) :
    dzToggle (.node (.leaf 1) r) = .node (.leaf 1) (dzToggle r) := by
  cases r with
  | leaf a =>
    rcases a with _ | _ | k
    · rfl
    · exact absurd rfl hr
    · rfl
  | node _ _ => rfl

/-- Evaluation of `dzToggle` on `.node l r` when `l ≠ .leaf 1`. -/
theorem dzToggle_node_of_ne_leaf_one {l r : LeafBinaryTree ℕ} (hl : l ≠ .leaf 1) :
    dzToggle (.node l r) = .node (dzToggle l) r := by
  cases l with
  | leaf a =>
    rcases a with _ | _ | k
    · rfl
    · exact absurd rfl hl
    · rfl
  | node _ _ => rfl

/-- `dzToggle` maps a tree to `.leaf 1` if and only if the tree is `.leaf 1`. -/
theorem dzToggle_eq_leaf_one_iff (t : LeafBinaryTree ℕ) :
    dzToggle t = .leaf 1 ↔ t = .leaf 1 := by
  cases t with
  | leaf a =>
    rcases a with _ | _ | _ | k <;> simp [dzToggle_leaf_of_ne_two]
  | node l r =>
    by_cases hl : l = .leaf 1
    · subst hl
      by_cases hr : r = .leaf 1
      · subst hr
        simp
      · simp [dzToggle_node_leaf_one_of_ne hr]
    · simp [dzToggle_node_of_ne_leaf_one hl]

/-- `dzToggle` is an involution on all `LeafBinaryTree ℕ`. -/
theorem dzToggle_involutive : Function.Involutive dzToggle := by
  intro t
  induction t with
  | leaf a =>
    by_cases ha : a = 2
    · subst ha
      simp
    · rw [dzToggle_leaf_of_ne_two ha, dzToggle_leaf_of_ne_two ha]
  | node l r ihl ihr =>
    by_cases hl : l = .leaf 1
    · subst hl
      by_cases hr : r = .leaf 1
      · subst hr
        simp
      · have hdr : dzToggle r ≠ .leaf 1 := by
          rwa [ne_eq, dzToggle_eq_leaf_one_iff]
        rw [dzToggle_node_leaf_one_of_ne hr, dzToggle_node_leaf_one_of_ne hdr, ihr]
    · have hdl : dzToggle l ≠ .leaf 1 := by
        rwa [ne_eq, dzToggle_eq_leaf_one_iff]
      rw [dzToggle_node_of_ne_leaf_one hl, dzToggle_node_of_ne_leaf_one hdl, ihl]

/-- `dzToggle` preserves the leaf sum. -/
theorem leafSum_dzToggle (t : LeafBinaryTree ℕ) : (dzToggle t).leafSum = t.leafSum := by
  induction t with
  | leaf a =>
    by_cases ha : a = 2
    · subst ha
      simp
    · rw [dzToggle_leaf_of_ne_two ha]
  | node l r ihl ihr =>
    by_cases hl : l = .leaf 1
    · subst hl
      by_cases hr : r = .leaf 1
      · subst hr
        simp
      · rw [dzToggle_node_leaf_one_of_ne hr]
        simp [ihr]
    · rw [dzToggle_node_of_ne_leaf_one hl]
      simp [ihl]

/-- `dzToggle` preserves the `{1, 2}`-labeling property on leaves. -/
theorem leaves_dzToggle_one_two {t : LeafBinaryTree ℕ}
    (ht : ∀ a ∈ t.leaves, a = 1 ∨ a = 2) :
    ∀ a ∈ (dzToggle t).leaves, a = 1 ∨ a = 2 := by
  induction t with
  | leaf a =>
    rcases ht a (by simp) with rfl | rfl
    · simp
    · simp
  | node l r ihl ihr =>
    have hlmem : ∀ a ∈ l.leaves, a = 1 ∨ a = 2 := fun a ha ↦ ht a (by simp [ha])
    have hrmem : ∀ a ∈ r.leaves, a = 1 ∨ a = 2 := fun a ha ↦ ht a (by simp [ha])
    by_cases hl : l = .leaf 1
    · subst hl
      by_cases hr : r = .leaf 1
      · subst hr
        simp
      · rw [dzToggle_node_leaf_one_of_ne hr]
        intro a ha
        simp only [LeafBinaryTree.leaves_node, LeafBinaryTree.leaves_leaf, List.singleton_append]
          at ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl rfl
        · exact ihr hrmem a ha'
    · rw [dzToggle_node_of_ne_leaf_one hl]
      intro a ha
      simp only [LeafBinaryTree.leaves_node, List.mem_append] at ha
      rcases ha with ha' | ha'
      · exact ihl hlmem a ha'
      · exact hrmem a ha'

/-- On any `{1, 2}`-labeled tree other than `.leaf 1`, `dzToggle` negates
`(-1 : ℤ) ^ t.numNodes`. -/
theorem neg_one_pow_numNodes_dzToggle {t : LeafBinaryTree ℕ}
    (ht : ∀ a ∈ t.leaves, a = 1 ∨ a = 2) (hne : t ≠ .leaf 1) :
    (-1 : ℤ) ^ (dzToggle t).numNodes = - (-1 : ℤ) ^ t.numNodes := by
  induction t with
  | leaf a =>
    rcases ht a (by simp) with rfl | rfl
    · exact absurd rfl hne
    · simp
  | node l r ihl ihr =>
    have hlmem : ∀ a ∈ l.leaves, a = 1 ∨ a = 2 := fun a ha ↦ ht a (by simp [ha])
    have hrmem : ∀ a ∈ r.leaves, a = 1 ∨ a = 2 := fun a ha ↦ ht a (by simp [ha])
    by_cases hl : l = .leaf 1
    · subst hl
      by_cases hr : r = .leaf 1
      · subst hr
        simp
      · rw [dzToggle_node_leaf_one_of_ne hr]
        have hr' := ihr hrmem hr
        simp only [LeafBinaryTree.numNodes_node, LeafBinaryTree.numNodes_leaf, zero_add]
        rw [pow_succ, pow_succ, hr']
        ring
    · rw [dzToggle_node_of_ne_leaf_one hl]
      have hl' := ihl hlmem hl
      simp only [LeafBinaryTree.numNodes_node]
      rw [pow_add, pow_add, hl']
      ring

/-- On any `{1, 2}`-labeled tree other than `.leaf 1`, `dzToggle` negates
`(-1 : ℤ) ^ t.numLeaves`. -/
theorem neg_one_pow_numLeaves_dzToggle {t : LeafBinaryTree ℕ}
    (ht : ∀ a ∈ t.leaves, a = 1 ∨ a = 2) (hne : t ≠ .leaf 1) :
    (-1 : ℤ) ^ (dzToggle t).numLeaves = - (-1 : ℤ) ^ t.numLeaves := by
  simp only [LeafBinaryTree.numLeaves_eq_numNodes_add_one, pow_succ,
    neg_one_pow_numNodes_dzToggle ht hne]
  ring

/-- The finite set of all `{1, 2}`-labeled full binary trees whose leaf labels sum to `s + 1`. -/
def allOneTwoTreesOfSum (s : ℕ) : Finset (LeafBinaryTree ℕ) :=
  (Finset.range (s + 1)).biUnion fun i ↦ leafOneTwoTrees i (s + 1)

/-- Unfolding equation for `allOneTwoTreesOfSum`. -/
theorem allOneTwoTreesOfSum_def (s : ℕ) :
    allOneTwoTreesOfSum s = (Finset.range (s + 1)).biUnion fun i ↦ leafOneTwoTrees i (s + 1) :=
  rfl

@[simp, grind =]
theorem mem_allOneTwoTreesOfSum_iff {s : ℕ} {t : LeafBinaryTree ℕ} :
    t ∈ allOneTwoTreesOfSum s ↔ (∀ a ∈ t.leaves, a = 1 ∨ a = 2) ∧ t.leafSum = s + 1 := by
  rw [allOneTwoTreesOfSum_def, mem_biUnion]
  constructor
  · rintro ⟨i, -, ht⟩
    exact (mem_leafOneTwoTrees_iff.mp ht).2
  · rintro ⟨hmem, hsum⟩
    have hle : t.leaves.length ≤ t.leaves.sum := length_le_sum_of_one_two hmem
    rw [LeafBinaryTree.leaves_length, ← LeafBinaryTree.leafSum_eq_sum_leaves, hsum] at hle
    refine ⟨t.numNodes, mem_range.mpr (by omega), ?_⟩
    exact mem_leafOneTwoTrees_iff.mpr ⟨rfl, hmem, hsum⟩

/-- When `s = 0`, the unique `{1, 2}`-labeled tree of leaf sum `1` is `.leaf 1`, which is fixed
by `dzToggle`. -/
theorem allOneTwoTreesOfSum_zero : allOneTwoTreesOfSum 0 = {.leaf 1} := by
  ext t
  rw [mem_allOneTwoTreesOfSum_iff, mem_singleton]
  constructor
  · rintro ⟨hmem, hsum⟩
    have hle : t.leaves.length ≤ t.leaves.sum := length_le_sum_of_one_two hmem
    rw [LeafBinaryTree.leaves_length, ← LeafBinaryTree.leafSum_eq_sum_leaves, hsum] at hle
    have hnodes : t.numNodes = 0 := by omega
    cases t with
    | leaf a =>
      have ha : a = 1 := by simpa using hsum
      simp [ha]
    | node l r =>
      simp at hnodes
  · rintro rfl
    simp

/-- The sum `∑ i ≤ s, C_i * choose (i + 1) (s - i)` equals the cardinality of
`allOneTwoTreesOfSum s`. -/
theorem sum_range_catalan_mul_choose_eq_card (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), catalan i * (i + 1).choose (s - i) =
      #(allOneTwoTreesOfSum s) := by
  rw [allOneTwoTreesOfSum_def, card_biUnion]
  · refine sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hle : i + 1 ≤ s + 1 := Nat.succ_le_succ his
    rw [card_leafOneTwoTrees]
    simp only [hle, ↓reduceIte, Nat.succ_sub_succ]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro t hti htj
    have hi := (mem_leafOneTwoTrees_iff.mp hti).1
    have hj := (mem_leafOneTwoTrees_iff.mp htj).1
    exact hij (hi.symm.trans hj)

private lemma even_iff_odd_of_neg_one_pow_eq_neg {a b : ℕ}
    (h : (-1 : ℤ) ^ a = -(-1 : ℤ) ^ b) :
    Even a ↔ Odd b := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h
    omega
  · simp [ha, hb]
  · simp [Nat.not_even_iff_odd.mpr ha, Nat.not_odd_iff_even.mpr hb]
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h
    omega

/-- For `1 ≤ s`, the number of trees in `allOneTwoTreesOfSum s` with an even number of leaves
equals the number with an odd number of leaves. -/
theorem even_numLeaves_card_eq_odd_numLeaves_card {s : ℕ} (hs : 1 ≤ s) :
    #((allOneTwoTreesOfSum s).filter fun t ↦ Even t.numLeaves) =
      #((allOneTwoTreesOfSum s).filter fun t ↦ Odd t.numLeaves) := by
  refine Finset.card_bij (fun t _ ↦ dzToggle t) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, mem_allOneTwoTreesOfSum_iff] at ht ⊢
    obtain ⟨⟨hmem, hsum⟩, heven⟩ := ht
    have hne : t ≠ .leaf 1 := by
      rintro rfl
      simp at hsum
      omega
    have hpow := neg_one_pow_numLeaves_dzToggle hmem hne
    have hpow' : (-1 : ℤ) ^ t.numLeaves = -(-1 : ℤ) ^ (dzToggle t).numLeaves := by
      rw [hpow]
      ring
    refine ⟨⟨leaves_dzToggle_one_two hmem, by rw [leafSum_dzToggle, hsum]⟩, ?_⟩
    exact (even_iff_odd_of_neg_one_pow_eq_neg hpow').mp heven
  · intro t₁ _ t₂ _ h
    exact dzToggle_involutive.injective h
  · intro u hu
    rw [mem_filter, mem_allOneTwoTreesOfSum_iff] at hu
    obtain ⟨⟨hmem, hsum⟩, hodd⟩ := hu
    have hne : u ≠ .leaf 1 := by
      rintro rfl
      simp at hsum
      omega
    have hpow := neg_one_pow_numLeaves_dzToggle hmem hne
    refine ⟨dzToggle u, ?_, dzToggle_involutive u⟩
    rw [mem_filter, mem_allOneTwoTreesOfSum_iff]
    exact ⟨⟨leaves_dzToggle_one_two hmem, by rw [leafSum_dzToggle, hsum]⟩,
      (even_iff_odd_of_neg_one_pow_eq_neg hpow).mpr hodd⟩

/-- The alternating sum `∑ i ≤ s, (-1)^i * C_i * choose (i + 1) (s - i)` equals `1` if `s = 0`
and `0` otherwise, proved via Zeilberger's involution. -/
theorem catalan_choose_alt_sum_eq_ite_of_involution (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) =
      if s = 0 then 1 else 0 := by
  have hsum :
      ∑ i ∈ Finset.range (s + 1), (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) =
        ∑ t ∈ allOneTwoTreesOfSum s, (-1 : ℤ) ^ t.numNodes := by
    rw [allOneTwoTreesOfSum_def, sum_biUnion]
    · refine sum_congr rfl fun i hi ↦ ?_
      have his : i ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hle : i + 1 ≤ s + 1 := Nat.succ_le_succ his
      have hconst : ∑ t ∈ leafOneTwoTrees i (s + 1), (-1 : ℤ) ^ t.numNodes =
          ∑ _t ∈ leafOneTwoTrees i (s + 1), (-1 : ℤ) ^ i := by
        refine sum_congr rfl fun t ht ↦ ?_
        rw [(mem_leafOneTwoTrees_iff.mp ht).1]
      rw [hconst, sum_const, nsmul_eq_mul, card_leafOneTwoTrees]
      simp only [hle, ↓reduceIte, Nat.succ_sub_succ]
      push_cast
      ring
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro t hti htj
      exact hij ((mem_leafOneTwoTrees_iff.mp hti).1.symm.trans (mem_leafOneTwoTrees_iff.mp htj).1)
  rw [hsum]
  cases s with
  | zero =>
    simp [allOneTwoTreesOfSum_zero]
  | succ s' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hs : 1 ≤ s' + 1 := Nat.succ_pos s'
    have hsplit := sum_filter_add_sum_filter_not (allOneTwoTreesOfSum (s' + 1))
      (fun t ↦ Even t.numLeaves) (fun t ↦ (-1 : ℤ) ^ t.numNodes)
    have hnot : (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ ¬ Even t.numLeaves) =
        (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ Odd t.numLeaves) := by
      ext t
      simp [Nat.not_even_iff_odd]
    have heven : ∑ t ∈ (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ Even t.numLeaves),
        (-1 : ℤ) ^ t.numNodes =
        - (#((allOneTwoTreesOfSum (s' + 1)).filter fun t ↦ Even t.numLeaves) : ℤ) := by
      have hterm : ∀ t ∈ (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ Even t.numLeaves),
          (-1 : ℤ) ^ t.numNodes = (-1 : ℤ) := by
        intro t ht
        have hodd : Odd t.numNodes := by
          have h := (mem_filter.mp ht).2
          rw [LeafBinaryTree.numLeaves_eq_numNodes_add_one] at h
          exact Nat.even_add_one.mp h |> Nat.not_even_iff_odd.mp
        exact hodd.neg_one_pow
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      ring
    have hodd : ∑ t ∈ (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ Odd t.numLeaves),
        (-1 : ℤ) ^ t.numNodes =
        (#((allOneTwoTreesOfSum (s' + 1)).filter fun t ↦ Odd t.numLeaves) : ℤ) := by
      have hterm : ∀ t ∈ (allOneTwoTreesOfSum (s' + 1)).filter (fun t ↦ Odd t.numLeaves),
          (-1 : ℤ) ^ t.numNodes = (1 : ℤ) := by
        intro t ht
        have hev : Even t.numNodes := by
          have h := (mem_filter.mp ht).2
          rw [LeafBinaryTree.numLeaves_eq_numNodes_add_one] at h
          exact Nat.odd_add_one.mp h |> Nat.not_odd_iff_even.mp
        exact hev.neg_one_pow
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      ring
    rw [← hsplit, hnot, heven, hodd, even_numLeaves_card_eq_odd_numLeaves_card hs]
    ring

/-- Identity `(1)` for `1 ≤ s`: `∑ i ≤ s, (-1)^i * C_i * choose (i + 1) (s - i) = 0`. -/
theorem catalan_choose_alt_sum_eq_zero_of_involution {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Finset.range (s + 1), (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ) =
      0 := by
  rw [catalan_choose_alt_sum_eq_ite_of_involution s]
  have hne : s ≠ 0 := by omega
  simp [hne]

/-! ### Zeilberger's Proof 2 of `(3)` -/

/-- The finite set of pairs `(t, v)` where `t` is a `{1, 2}`-labeled binary tree with at most `m`
internal nodes, `v` is a `{1, 2}`-word of length `l - m - 1`, and `t.leafSum + v.sum = l`. -/
def oneTwoTreeWordPairs (l m : ℕ) : Finset (LeafBinaryTree ℕ × List ℕ) :=
  (((Finset.range (m + 1)).biUnion fun k ↦
      (Finset.range (l + 1)).biUnion fun s ↦ leafOneTwoTrees k s) ×ˢ
    wordsOfAlphabetOneTwo (l - m - 1)).filter fun p ↦ p.1.leafSum + p.2.sum = l

/-- Unfolding equation for `oneTwoTreeWordPairs`. -/
theorem oneTwoTreeWordPairs_def (l m : ℕ) :
    oneTwoTreeWordPairs l m =
      (((Finset.range (m + 1)).biUnion fun k ↦
          (Finset.range (l + 1)).biUnion fun s ↦ leafOneTwoTrees k s) ×ˢ
        wordsOfAlphabetOneTwo (l - m - 1)).filter fun p ↦ p.1.leafSum + p.2.sum = l := rfl

@[simp, grind =]
theorem mem_oneTwoTreeWordPairs_iff {l m : ℕ} {p : LeafBinaryTree ℕ × List ℕ} :
    p ∈ oneTwoTreeWordPairs l m ↔
      p.1.numNodes ≤ m ∧ (∀ a ∈ p.1.leaves, a = 1 ∨ a = 2) ∧
        p.2 ∈ wordsOfAlphabetOneTwo (l - m - 1) ∧ p.1.leafSum + p.2.sum = l := by
  rw [oneTwoTreeWordPairs_def, mem_filter, mem_product, mem_biUnion]
  constructor
  · rintro ⟨⟨⟨k, hk, ht⟩, hv⟩, hsum⟩
    rw [mem_biUnion] at ht
    obtain ⟨s, -, hts⟩ := ht
    obtain ⟨hnodes, hmem, _⟩ := mem_leafOneTwoTrees_iff.mp hts
    exact ⟨hnodes ▸ Nat.lt_succ_iff.mp (mem_range.mp hk), hmem, hv, hsum⟩
  · rintro ⟨hnodes, hmem, hv, hsum⟩
    refine ⟨⟨⟨p.1.numNodes, mem_range.mpr (Nat.lt_succ_of_le hnodes), ?_⟩, hv⟩, hsum⟩
    rw [mem_biUnion]
    refine ⟨p.1.leafSum, mem_range.mpr (by omega), ?_⟩
    exact mem_leafOneTwoTrees_iff.mpr ⟨rfl, hmem, rfl⟩

/-- When `m + 1 ≤ l`, the signed count of `oneTwoTreeWordPairs l m` equals the left-hand side of
identity `(3)`. -/
theorem sum_oneTwoTreeWordPairs_eq {l m : ℕ} (hlm : m + 1 ≤ l) :
    ∑ p ∈ oneTwoTreeWordPairs l m, (-1 : ℤ) ^ p.1.numNodes =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * ((l - m + k).choose (m - k) : ℤ) * (catalan k : ℤ) := by
  have hpart : oneTwoTreeWordPairs l m =
      (Finset.range (m + 1)).biUnion fun k ↦
        (oneTwoTreeWordPairs l m).filter fun p ↦ p.1.numNodes = k := by
    ext p
    simp only [mem_biUnion, mem_filter, mem_range]
    constructor
    · intro hp
      exact ⟨p.1.numNodes, Nat.lt_succ_of_le (mem_oneTwoTreeWordPairs_iff.mp hp).1, hp, rfl⟩
    · rintro ⟨k, -, hp, -⟩
      exact hp
  rw [hpart, sum_biUnion]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hconst : ∑ p ∈ (oneTwoTreeWordPairs l m).filter (fun p ↦ p.1.numNodes = k),
        (-1 : ℤ) ^ p.1.numNodes =
        ∑ _p ∈ (oneTwoTreeWordPairs l m).filter (fun p ↦ p.1.numNodes = k), (-1 : ℤ) ^ k := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [(mem_filter.mp hp).2]
    have hcard : #((oneTwoTreeWordPairs l m).filter fun p ↦ p.1.numNodes = k) =
        catalan k * (l - m + k).choose (m - k) := by
      have hbij : #((oneTwoTreeWordPairs l m).filter fun p ↦ p.1.numNodes = k) =
          #(BinaryTree.treesOfNumNodesEq k ×ˢ oneTwoWords (l - m + k) l) := by
        refine Finset.card_bij (fun p _ ↦ (p.1.shape, p.1.leaves ++ p.2)) ?_ ?_ ?_
        · intro p hp
          rw [mem_filter, mem_oneTwoTreeWordPairs_iff] at hp
          obtain ⟨⟨_, hmem, hv, hsum⟩, hnodes⟩ := hp
          obtain ⟨hvlen, hvmem⟩ := mem_wordsOfAlphabetOneTwo_iff.mp hv
          rw [mem_product, BinaryTree.mem_treesOfNumNodesEq, mem_oneTwoWords_iff]
          refine ⟨by simp [hnodes], ?_, ?_, ?_⟩
          · rw [List.length_append, LeafBinaryTree.leaves_length, hnodes, hvlen]
            omega
          · intro a ha
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact hmem a ha1
            · exact hvmem a ha2
          · rw [List.sum_append, ← LeafBinaryTree.leafSum_eq_sum_leaves, hsum]
        · intro p₁ hp₁ p₂ hp₂ h
          rw [Prod.ext_iff] at h
          have hlen : p₁.1.leaves.length = p₂.1.leaves.length := by
            have hp₁' := (mem_filter.mp hp₁).2
            have hp₂' := (mem_filter.mp hp₂).2
            rw [LeafBinaryTree.leaves_length, LeafBinaryTree.leaves_length, hp₁', hp₂']
          have happ := List.append_inj h.2 hlen
          have ht : p₁.1 = p₂.1 := by
            have h1 := ofBinaryTreeList_shape_leaves p₁.1 (by simp)
            have h2 := ofBinaryTreeList_shape_leaves p₂.1 (by simp)
            rw [← h1, ← h2]
            exact ofBinaryTreeList_congr h.1 happ.1 (by simp) (by simp)
          exact Prod.ext ht happ.2
        · intro bw hbw
          rw [mem_product, BinaryTree.mem_treesOfNumNodesEq, mem_oneTwoWords_iff] at hbw
          obtain ⟨hb, hwlen, hwmem, hwsum⟩ := hbw
          have hklen : k + 1 ≤ l - m + k := by omega
          have hu : (bw.2.take (k + 1)).length = bw.1.numLeaves := by
            rw [List.length_take, hwlen, min_eq_left hklen,
              BinaryTree.numLeaves_eq_numNodes_succ, hb]
          have hv : bw.2.drop (k + 1) ∈ wordsOfAlphabetOneTwo (l - m - 1) := by
            rw [mem_wordsOfAlphabetOneTwo_iff]
            refine ⟨by rw [List.length_drop, hwlen]; omega, fun a ha ↦ ?_⟩
            exact hwmem a (List.mem_of_mem_drop ha)
          let t := ofBinaryTreeList bw.1 (bw.2.take (k + 1)) hu
          have htmem : ∀ a ∈ t.leaves, a = 1 ∨ a = 2 := by
            intro a ha
            rw [leaves_ofBinaryTreeList] at ha
            exact hwmem a (List.mem_of_mem_take ha)
          have htnodes : t.numNodes = k := by
            rw [← LeafBinaryTree.shape_numNodes, shape_ofBinaryTreeList, hb]
          have htsum : t.leafSum + (bw.2.drop (k + 1)).sum = l := by
            rw [LeafBinaryTree.leafSum_eq_sum_leaves, leaves_ofBinaryTreeList,
              ← List.sum_append, List.take_append_drop, hwsum]
          refine ⟨(t, bw.2.drop (k + 1)), ?_, ?_⟩
          · rw [mem_filter, mem_oneTwoTreeWordPairs_iff]
            exact ⟨⟨htnodes ▸ hkm, htmem, hv, htsum⟩, htnodes⟩
          · rw [Prod.ext_iff]
            exact ⟨shape_ofBinaryTreeList _ _ _, by
              rw [leaves_ofBinaryTreeList, List.take_append_drop]⟩
      have hle : l - m + k ≤ l := by omega
      rw [hbij, card_product, BinaryTree.treesOfNumNodesEq_card_eq_catalan, card_oneTwoWords]
      simp only [hle, ↓reduceIte]
      have hsub : l - (l - m + k) = m - k := by omega
      rw [hsub]
    rw [hconst, sum_const, nsmul_eq_mul, hcard]
    push_cast
    ring
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro p hpi hpj
    exact hij ((mem_filter.mp hpi).2.symm.trans (mem_filter.mp hpj).2)

/-- Identity `(3)` for `m + 1 ≤ l`:
`∑ k ≤ m, (-1)^k * choose (l - m + k) (m - k) * C_k = choose (l - m - 1) m`, proved via
Zeilberger's involution `dzToggle` acting on the first component of `oneTwoTreeWordPairs l m`. -/
theorem catalan_choose_identity3_of_involution {l m : ℕ} (hlm : m + 1 ≤ l) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * ((l - m + k).choose (m - k) : ℤ) * (catalan k : ℤ) =
      ((l - m - 1).choose m : ℤ) := by
  rw [← sum_oneTwoTreeWordPairs_eq hlm]
  have hsplit := sum_filter_add_sum_filter_not (oneTwoTreeWordPairs l m)
    (fun p ↦ p.1 = .leaf 1) (fun p ↦ (-1 : ℤ) ^ p.1.numNodes)
  have hcancel :
      ∑ p ∈ (oneTwoTreeWordPairs l m).filter (fun p ↦ p.1 ≠ .leaf 1),
        (-1 : ℤ) ^ p.1.numNodes = 0 := by
    refine Finset.sum_involution (fun p _ ↦ (dzToggle p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := mem_oneTwoTreeWordPairs_iff.mp (mem_filter.mp hp).1
      have hne : p.1 ≠ .leaf 1 := (mem_filter.mp hp).2
      rw [neg_one_pow_numNodes_dzToggle hp'.2.1 hne]
      ring
    · intro p hp _ hfix
      have h1 : dzToggle p.1 = p.1 := congrArg Prod.fst hfix
      have hp' := mem_oneTwoTreeWordPairs_iff.mp (mem_filter.mp hp).1
      have hne : p.1 ≠ .leaf 1 := (mem_filter.mp hp).2
      have hpow := neg_one_pow_numNodes_dzToggle hp'.2.1 hne
      rw [h1] at hpow
      have hzero : (-1 : ℤ) ^ p.1.numNodes = 0 := by omega
      exact (pow_ne_zero p.1.numNodes (by norm_num)) hzero
    · intro p hp
      rw [mem_filter, mem_oneTwoTreeWordPairs_iff] at hp ⊢
      obtain ⟨⟨_, hmem, hv, hsum⟩, hne⟩ := hp
      have hmem' := leaves_dzToggle_one_two hmem
      have hdtlen : (dzToggle p.1).numNodes + 1 ≤ p.1.leafSum := by
        have hle := length_le_sum_of_one_two hmem'
        rwa [LeafBinaryTree.leaves_length, ← LeafBinaryTree.leafSum_eq_sum_leaves,
          leafSum_dzToggle] at hle
      have hvlen : l - m - 1 ≤ p.2.sum := by
        have hle := length_le_sum_of_mem_wordsOfAlphabetOneTwo hv
        rwa [(mem_wordsOfAlphabetOneTwo_iff.mp hv).1] at hle
      have hnodes : (dzToggle p.1).numNodes ≤ m := by omega
      have hne' : dzToggle p.1 ≠ .leaf 1 := by
        rwa [ne_eq, dzToggle_eq_leaf_one_iff]
      exact ⟨⟨hnodes, hmem', hv, by rw [leafSum_dzToggle, hsum]⟩, hne'⟩
    · intro p _
      exact Prod.ext (dzToggle_involutive p.1) rfl
  have hsurv :
      (oneTwoTreeWordPairs l m).filter (fun p ↦ p.1 = .leaf 1) =
        (oneTwoWords (l - m - 1) (l - 1)).image (fun v ↦ (.leaf 1, v)) := by
    ext ⟨t, v⟩
    simp only [mem_filter, mem_oneTwoTreeWordPairs_iff, mem_image, mem_oneTwoWords_iff]
    constructor
    · rintro ⟨⟨_, _, hv, hsum⟩, rfl⟩
      obtain ⟨hvlen, hvmem⟩ := mem_wordsOfAlphabetOneTwo_iff.mp hv
      exact ⟨v, ⟨hvlen, hvmem, by simp at hsum; omega⟩, rfl⟩
    · rintro ⟨v', ⟨hvlen, hvmem, hvsum⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      refine ⟨⟨by simp, by simp, mem_wordsOfAlphabetOneTwo_iff.mpr ⟨hvlen, hvmem⟩, ?_⟩, rfl⟩
      simp
      omega
  have hsurvsum :
      ∑ p ∈ (oneTwoTreeWordPairs l m).filter (fun p ↦ p.1 = .leaf 1),
        (-1 : ℤ) ^ p.1.numNodes = ((l - m - 1).choose m : ℤ) := by
    rw [hsurv, sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    simp only [LeafBinaryTree.numNodes_leaf, pow_zero, sum_const, nsmul_eq_mul, mul_one]
    have hle : l - m - 1 ≤ l - 1 := by omega
    rw [card_oneTwoWords]
    simp only [hle, ↓reduceIte]
    have hsub : l - 1 - (l - m - 1) = m := by omega
    rw [hsub]
  rw [← hsplit, hsurvsum, hcancel, add_zero]

end Papers.arxiv_2011_07625
