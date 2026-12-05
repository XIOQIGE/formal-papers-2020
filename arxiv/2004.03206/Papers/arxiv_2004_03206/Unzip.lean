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

public import Papers.arxiv_2004_03206.Defs

import Mathlib.Tactic.Linarith

/-!
# Unzipping and Node Insertion (Algorithm 1)

This module formalizes Section 3.1 and Algorithm 1 (`main.tex:584-698`, `817-823`) of Lukas
Barth and Dorothea Wagner, *Zipping Segment Trees* (`arXiv:2004.03206`, SEA 2020).

## Main definitions

* `ZipSegTree.unzipAlg`: repaired Algorithm 1 unzipping a search path while propagating
  accumulated edge annotations to all off-path edges and to the two bottom external-leaf edges.
* `ZipSegTree.insertNodeAlg`: zip-tree node insertion locating the rank placement point and
  invoking `unzipAlg`.
* `ZipSegTree.unzipPathLen`, `ZipSegTree.unzipUnionCopyCalls`: unzipped path length and exact
  union-copy operation count (`main.tex:817-823`).
* `ZipSegTree.unzipAlg1Literal`: literal Algorithm 1 behavior without bottom-leaf propagation.

## Main results

* `ZipSegTree.bstOrdered_insertNodeAlg`, `ZipSegTree.zipRankValid_insertNodeAlg`: structural
  invariant preservation for insertion.
* `ZipSegTree.queryFold_insertNodeAlg`: preservation of every Dedekind-cut query under any
  associative monoid edge algebra.
* `ZipSegTree.pathDisjoint_insertNodeAlg`: preservation of `PathDisjoint` (hence exact-once
  weak segment tree property) on set-valued annotations.
* `ZipSegTree.unzipPathLen_eq_spine_sum`: exact equality between unzipped path length and the
  sum of the two resulting spine lengths below the inserted node.
* `ZipSegTree.alg1_literal_violates_weak_property`: compiling counterexample showing that
  omitting bottom-leaf propagation in Algorithm 1 violates the weak segment tree property.
-/

public section

namespace Papers.arxiv_2004_03206

namespace ZipSegTree

section Unzip

variable {K A : Type*} [LinearOrder K]

/-- Repaired Algorithm 1 (`main.tex:598-648`): unzips the search path for `k` in `t` while
accumulating edge annotations in `acc`, returning `(leftTree, leftAnn, rightTree, rightAnn)`
so that `node k rk leftAnn leftTree rightAnn rightTree` preserves every Dedekind-cut query
including the two newly split external leaves adjacent to `k`. -/
@[expose] def unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) :
    ZipSegTree K A → ZipSegTree K A × A × ZipSegTree K A × A
  | .nil => (.nil, acc, .nil, acc)
  | .node v rk lv l rv r =>
      if k < v then
        let res := unzipAlg e op k (op acc lv) l
        (res.1, res.2.1, .node v rk res.2.2.2 res.2.2.1 (op acc rv) r, e)
      else if v < k then
        let res := unzipAlg e op k (op acc rv) r
        (.node v rk (op acc lv) l res.2.1 res.1, e, res.2.2.1, res.2.2.2)
      else
        (l, op acc lv, r, op acc rv)

/-- Number of nodes visited on the unzipped search path for `k` in `t` (`main.tex:817-819`). -/
@[expose] def unzipPathLen (k : K) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node v _ _ l _ r =>
      if k < v then 1 + unzipPathLen k l
      else if v < k then 1 + unzipPathLen k r
      else 0

/-- Count of union-copy operations (`createSet`, `copySet`, `deleteSet`, `unionSets`)
performed by Algorithm 1 when unzipping `t` at `k` (`main.tex:820-823`). -/
@[expose] def unzipUnionCopyCalls (k : K) (t : ZipSegTree K A) : ℕ :=
  1 + 4 * unzipPathLen k t + 2

/-- Algorithm 1 performs at most `4 * unzipPathLen k t + 3` union-copy operations. -/
theorem unzipUnionCopyCalls_le (k : K) (t : ZipSegTree K A) :
    unzipUnionCopyCalls k t ≤ 4 * unzipPathLen k t + 3 := by
  simp only [unzipUnionCopyCalls]
  omega

/-- Decompose non-membership of `k` in a `node`'s key set. -/
private theorem not_mem_keys_split {k v : K} {rk : ℕ} {lv rv : A} {l r : ZipSegTree K A}
    (hk : k ∉ (node v rk lv l rv r).keys) :
    k ≠ v ∧ k ∉ l.keys ∧ k ∉ r.keys :=
  ⟨fun h => hk (mem_keys_node.mpr (Or.inl h)),
   fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h))),
   fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))⟩

/-- Unzipping preserves the exact set of `(key, rank)` entries when `k ∉ t.keys`. -/
theorem entries_unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) {t : ZipSegTree K A}
    (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    res.1.entries ∪ res.2.2.1.entries = t.entries := by
  induction t generalizing acc with
  | nil => simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) hkl
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte, entries_node]
      ext p
      have hp := congrArg (fun s => p ∈ s) ih
      simp only [Finset.mem_union, Finset.mem_insert] at hp ⊢
      tauto
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) hkr
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte, entries_node]
      ext p
      have hp := congrArg (fun s => p ∈ s) ih
      simp only [Finset.mem_union, Finset.mem_insert] at hp ⊢
      tauto

/-- Unzipping splits `t.keys` into keys `< k` in `lt` and keys `> k` in `rt`. -/
theorem keys_unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    res.1.keys ∪ res.2.2.1.keys = t.keys ∧
    (∀ x ∈ res.1.keys, x < k) ∧ (∀ x ∈ res.2.2.1.keys, k < x) := by
  induction t generalizing acc with
  | nil => simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) ho.1 hkl
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte, keys_node]
      refine ⟨?_, ih.2.1, ?_⟩
      · ext x
        have hx := congrArg (fun s => x ∈ s) ih.1
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_union] at hx
        rcases hx with rfl | hx | hx
        · exact hlt
        · exact ih.2.2 x hx
        · exact lt_trans hlt (ho.2.2.2 x hx)
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) ho.2.1 hkr
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte, keys_node]
      refine ⟨?_, ?_, ih.2.2⟩
      · ext x
        have hx := congrArg (fun s => x ∈ s) ih.1
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_union] at hx
        rcases hx with rfl | hx | hx
        · exact hgt
        · exact lt_trans (ho.2.2.1 x hx) hgt
        · exact ih.2.1 x hx

/-- Unzipping preserves `BSTOrdered` on both output spines. -/
theorem bstOrdered_unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    BSTOrdered res.1 ∧ BSTOrdered res.2.2.1 := by
  induction t generalizing acc with
  | nil => simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    have hkv : k ≠ v := fun h => hk (mem_keys_node.mpr (Or.inl h))
    have hkl : k ∉ l.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h)))
    have hkr : k ∉ r.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) ho.1 hkl
      have hksub := (keys_unzipAlg e op k (op acc lv) ho.1 hkl).1
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte, bstOrdered_node_iff]
      refine ⟨ih.1, ih.2, ho.2.1, fun x hx => ho.2.2.1 x ?_, ho.2.2.2⟩
      rw [← hksub]
      exact Finset.mem_union_right _ hx
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) ho.2.1 hkr
      have hksub := (keys_unzipAlg e op k (op acc rv) ho.2.1 hkr).1
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte, bstOrdered_node_iff]
      refine ⟨⟨ho.1, ih.1, ho.2.2.1, fun x hx => ho.2.2.2 x ?_⟩, ih.2⟩
      rw [← hksub]
      exact Finset.mem_union_left _ hx

/-- Unzipping preserves `AllRanks P` on both output spines. -/
theorem allRanks_unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) {P : ℕ → Prop}
    {t : ZipSegTree K A} (hp : AllRanks P t) (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    AllRanks P res.1 ∧ AllRanks P res.2.2.1 := by
  dsimp only
  have hent := entries_unzipAlg e op k acc hk
  rw [allRanks_iff_entries] at hp
  rw [allRanks_iff_entries, allRanks_iff_entries]
  refine ⟨fun p h => hp p ?_, fun p h => hp p ?_⟩
  · rw [← hent]; exact Finset.mem_union_left _ h
  · rw [← hent]; exact Finset.mem_union_right _ h

/-- Unzipping preserves `ZipRankValid` on both output spines. -/
theorem zipRankValid_unzipAlg (e : A) (op : A → A → A) (k : K) (acc : A) {t : ZipSegTree K A}
    (hz : ZipRankValid t) (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    ZipRankValid res.1 ∧ ZipRankValid res.2.2.1 := by
  induction t generalizing acc with
  | nil => simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) hzl hkl
      have hrl := (allRanks_unzipAlg e op k (op acc lv) harl hkl).2
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte, zipRankValid_node]
      exact ⟨ih.1, ih.2, hzr, hrl, harr⟩
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) hzr hkr
      have hrr := (allRanks_unzipAlg e op k (op acc rv) harr hkr).1
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte, zipRankValid_node]
      exact ⟨⟨hzl, ih.1, harl, hrr⟩, ih.2⟩

/-- The number of nodes traversed by Algorithm 1 equals the sum of the lengths of the
resulting left and right spines below the newly inserted node (`main.tex:815-823`). -/
theorem unzipPathLen_eq_spine_sum (e : A) (op : A → A → A) (k : K) (acc : A) {t : ZipSegTree K A}
    (hk : k ∉ t.keys) :
    let res := unzipAlg e op k acc t
    unzipPathLen k t = res.1.rightmostPath.length + res.2.2.1.leftmostPath.length := by
  induction t generalizing acc with
  | nil => simp [unzipAlg, unzipPathLen]
  | node v rk lv l rv r ihl ihr =>
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) hkl
      dsimp only [unzipAlg]
      simp only [unzipPathLen, hlt, ↓reduceIte, leftmostPath_node, List.length_cons]
      omega
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) hkr
      dsimp only [unzipAlg]
      simp only [unzipPathLen, hnotlt, hgt, ↓reduceIte, rightmostPath_node, List.length_cons]
      omega

/-- **Algorithm 1 Query-Preservation Theorem (`main.tex:673-697`)**: for any associative
monoid operation `(e, op)` and any Dedekind cut `c`, unzipping preserves the folded edge
annotation along `c`'s search path (sending `c k = true` to the left spine and `c k = false`
to the right spine). -/
theorem queryFold_unzipAlg (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hlid : ∀ x, op e x = x)
    (k : K) (acc : A) {t : ZipSegTree K A} (hk : k ∉ t.keys)
    {c : K → Bool} (hc : IsCut c) :
    let res := unzipAlg e op k acc t
    (c k = true → op res.2.1 (queryFold e op c res.1) = op acc (queryFold e op c t)) ∧
    (c k = false → op res.2.2.2 (queryFold e op c res.2.2.1) = op acc (queryFold e op c t)) := by
  induction t generalizing acc with
  | nil =>
    simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have ih := ihl (op acc lv) hkl
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte]
      constructor
      · intro hck
        have hcv : c v = true := hc (le_of_lt hlt) hck
        simp only [queryFold_node, hcv, ↓reduceIte]
        rw [ih.1 hck, hassoc]
      · intro hck
        rw [hlid]
        by_cases hcv : c v = true
        · simp only [queryFold_node, hcv, ↓reduceIte]
          rw [ih.2 hck, hassoc]
        · have hcvf : c v = false := Bool.eq_false_iff.mpr hcv
          simp only [queryFold_node, hcvf, Bool.false_eq_true, ↓reduceIte]
          rw [hassoc]
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have ih := ihr (op acc rv) hkr
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte]
      constructor
      · intro hck
        rw [hlid]
        by_cases hcv : c v = true
        · simp only [queryFold_node, hcv, ↓reduceIte]
          rw [hassoc]
        · have hcvf : c v = false := Bool.eq_false_iff.mpr hcv
          simp only [queryFold_node, hcvf, Bool.false_eq_true, ↓reduceIte]
          rw [ih.1 hck, hassoc]
      · intro hck
        have hcv : c v = false := hc.false_of_le (le_of_lt hgt) hck
        simp only [queryFold_node, hcv, Bool.false_eq_true, ↓reduceIte]
        rw [ih.2 hck, hassoc]

/-- Path-disjointness preservation for Algorithm 1 on set-valued annotations (`Finset I`). -/
theorem pathDisjoint_unzipAlg {I : Type*} [DecidableEq I] (k : K) (acc : Finset I)
    {t : ZipSegTree K (Finset I)} (hk : k ∉ t.keys)
    (hd : PathDisjoint t) (hacc : Disjoint acc (subtreeAnns t)) :
    let res := unzipAlg ∅ (· ∪ ·) k acc t
    PathDisjoint res.1 ∧ PathDisjoint res.2.2.1 ∧
    Disjoint res.2.1 (subtreeAnns res.1) ∧ Disjoint res.2.2.2 (subtreeAnns res.2.2.1) ∧
    res.2.1 ∪ subtreeAnns res.1 ⊆ acc ∪ subtreeAnns t ∧
    res.2.2.2 ∪ subtreeAnns res.2.2.1 ⊆ acc ∪ subtreeAnns t := by
  induction t generalizing acc with
  | nil =>
    simp [unzipAlg]
  | node v rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    have hacc_l : Disjoint acc (subtreeAnns l) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hacc
    have hacc_r : Disjoint acc (subtreeAnns r) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hacc
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · have hacc_lv : Disjoint (acc ∪ lv) (subtreeAnns l) :=
        Finset.disjoint_union_left.mpr ⟨hacc_l, hdlv⟩
      have ih := ihl (acc ∪ lv) hkl hdl hacc_lv
      rcases ih with ⟨hpl, hpr, hdla, hdra, hsubl, hsubr⟩
      dsimp only [unzipAlg]
      simp only [hlt, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
        Finset.empty_union, subtreeAnns_node]
      refine ⟨hpl, ⟨hpr, hdr, hdra, Finset.disjoint_union_left.mpr ⟨hacc_r, hdrv⟩⟩, hdla, ?_, ?_⟩
      · intro x hx
        have := hsubl hx
        simp only [Finset.mem_union] at this ⊢
        tauto
      · intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · have : x ∈ (acc ∪ lv) ∪ subtreeAnns l := hsubr (Finset.mem_union_left _ hx)
          simp only [Finset.mem_union] at this; tauto
        · tauto
        · have : x ∈ (acc ∪ lv) ∪ subtreeAnns l := hsubr (Finset.mem_union_right _ hx)
          simp only [Finset.mem_union] at this; tauto
        · tauto
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      have hacc_rv : Disjoint (acc ∪ rv) (subtreeAnns r) :=
        Finset.disjoint_union_left.mpr ⟨hacc_r, hdrv⟩
      have ih := ihr (acc ∪ rv) hkr hdr hacc_rv
      rcases ih with ⟨hpl, hpr, hdla, hdra, hsubl, hsubr⟩
      dsimp only [unzipAlg]
      simp only [hnotlt, hgt, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
        Finset.empty_union, subtreeAnns_node]
      refine ⟨⟨hdl, hpl, Finset.disjoint_union_left.mpr ⟨hacc_l, hdlv⟩, hdla⟩, hpr, hdra, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · tauto
        · have : x ∈ (acc ∪ rv) ∪ subtreeAnns r := hsubl (Finset.mem_union_left _ hx)
          simp only [Finset.mem_union] at this; tauto
        · tauto
        · have : x ∈ (acc ∪ rv) ∪ subtreeAnns r := hsubl (Finset.mem_union_right _ hx)
          simp only [Finset.mem_union] at this; tauto
      · intro x hx
        have := hsubr hx
        simp only [Finset.mem_union] at this ⊢
        tauto

/-- Insert `(k, rk)` into a zipping segment tree, descending until the rank placement point
and invoking `unzipAlg` (`main.tex:584-661`). -/
@[expose] def insertNodeAlg (e : A) (op : A → A → A) (k : K) (rk : ℕ) :
    ZipSegTree K A → ZipSegTree K A
  | .nil => .node k rk e .nil e .nil
  | .node v rkv lv l rv r =>
      if k < v then
        if rkv < rk then
          let res := unzipAlg e op k e (.node v rkv lv l rv r)
          .node k rk res.2.1 res.1 res.2.2.2 res.2.2.1
        else
          .node v rkv lv (insertNodeAlg e op k rk l) rv r
      else if v < k then
        if rkv ≤ rk then
          let res := unzipAlg e op k e (.node v rkv lv l rv r)
          .node k rk res.2.1 res.1 res.2.2.2 res.2.2.1
        else
          .node v rkv lv l rv (insertNodeAlg e op k rk r)
      else
        .node v rkv lv l rv r

/-- `insertNodeAlg` inserts `(k, rk)` into `t.entries` when `k ∉ t.keys`. -/
theorem entries_insertNodeAlg (e : A) (op : A → A → A) (k : K) (rk : ℕ) {t : ZipSegTree K A}
    (hk : k ∉ t.keys) :
    (insertNodeAlg e op k rk t).entries = insert (k, rk) t.entries := by
  induction t with
  | nil => simp [insertNodeAlg]
  | node v rkv lv l rv r ihl ihr =>
    have hkv : k ≠ v := fun h => hk (mem_keys_node.mpr (Or.inl h))
    have hkl : k ∉ l.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h)))
    have hkr : k ∉ r.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte]
        rw [entries_node, entries_unzipAlg e op k e hk]
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, entries_node, ihl hkl]
        ext p; simp; tauto
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte]
        rw [entries_node, entries_unzipAlg e op k e hk]
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, entries_node, ihr hkr]
        ext p; simp; tauto

/-- `insertNodeAlg` inserts `k` into `t.keys` when `k ∉ t.keys`. -/
theorem keys_insertNodeAlg (e : A) (op : A → A → A) (k : K) (rk : ℕ) {t : ZipSegTree K A}
    (hk : k ∉ t.keys) :
    (insertNodeAlg e op k rk t).keys = insert k t.keys := by
  rw [keys_eq_image_fst, entries_insertNodeAlg e op k rk hk, Finset.image_insert,
    ← keys_eq_image_fst]

/-- `insertNodeAlg` preserves `BSTOrdered`. -/
theorem bstOrdered_insertNodeAlg (e : A) (op : A → A → A) (k : K) (rk : ℕ) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (hk : k ∉ t.keys) :
    BSTOrdered (insertNodeAlg e op k rk t) := by
  induction t with
  | nil => simp [insertNodeAlg, bstOrdered_node_iff]
  | node v rkv lv l rv r ihl ihr =>
    have ho_node := ho
    rw [bstOrdered_node_iff] at ho
    have hkv : k ≠ v := fun h => hk (mem_keys_node.mpr (Or.inl h))
    have hkl : k ∉ l.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h)))
    have hkr : k ∉ r.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, bstOrdered_node_iff]
        have huo := bstOrdered_unzipAlg e op k e ho_node hk
        have huk := keys_unzipAlg e op k e ho_node hk
        exact ⟨huo.1, huo.2, huk.2.1, huk.2.2⟩
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, bstOrdered_node_iff]
        refine ⟨ihl ho.1 hkl, ho.2.1, ?_, ho.2.2.2⟩
        intro x hx
        rw [keys_insertNodeAlg e op k rk hkl, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hlt
        · exact ho.2.2.1 x hx
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, bstOrdered_node_iff]
        have huo := bstOrdered_unzipAlg e op k e ho_node hk
        have huk := keys_unzipAlg e op k e ho_node hk
        exact ⟨huo.1, huo.2, huk.2.1, huk.2.2⟩
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, bstOrdered_node_iff]
        refine ⟨ho.1, ihr ho.2.1 hkr, ho.2.2.1, ?_⟩
        intro x hx
        rw [keys_insertNodeAlg e op k rk hkr, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hgt
        · exact ho.2.2.2 x hx

/-- `insertNodeAlg` preserves `ZipRankValid`. -/
theorem zipRankValid_insertNodeAlg (e : A) (op : A → A → A) (k : K) (rk : ℕ) {t : ZipSegTree K A}
    (hz : ZipRankValid t) (hk : k ∉ t.keys) :
    ZipRankValid (insertNodeAlg e op k rk t) := by
  induction t with
  | nil => simp [insertNodeAlg, zipRankValid_node]
  | node v rkv lv l rv r ihl ihr =>
    have hz_node := hz
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, zipRankValid_node]
        have huz := zipRankValid_unzipAlg e op k e hz_node hk
        have hall : AllRanks (· < rk) (node v rkv lv l rv r) :=
          ⟨hr, harl.mono (fun _ hx => lt_of_le_of_lt hx hr),
            harr.mono (fun _ hx => lt_trans hx hr)⟩
        have haru := allRanks_unzipAlg e op k e hall hk
        exact ⟨huz.1, huz.2, haru.1.mono (fun _ hx => le_of_lt hx), haru.2⟩
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, zipRankValid_node]
        refine ⟨ihl hzl hkl, hzr, ?_, harr⟩
        rw [allRanks_iff_entries, entries_insertNodeAlg e op k rk hkl]
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · omega
        · exact allRanks_iff_entries.mp harl p hp
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, zipRankValid_node]
        have huz := zipRankValid_unzipAlg e op k e hz_node hk
        have hres_eq : unzipAlg e op k e (node v rkv lv l rv r) =
            let res := unzipAlg e op k (op e rv) r
            (node v rkv (op e lv) l res.2.1 res.1, e, res.2.2.1, res.2.2.2) := by
          simp [unzipAlg, hnotlt, hgt]
        have hall_le : AllRanks (· ≤ rk) (node v rkv lv l rv r) :=
          ⟨hr, harl.mono (fun _ hx => le_trans hx hr),
            harr.mono (fun _ hx => le_trans (le_of_lt hx) hr)⟩
        have harl' := (allRanks_unzipAlg e op k e hall_le hk).1
        have har_r : AllRanks (· < rk) r := harr.mono (fun _ hx => lt_of_lt_of_le hx hr)
        have harr' : AllRanks (· < rk) (unzipAlg e op k e (node v rkv lv l rv r)).2.2.1 := by
          rw [hres_eq]
          exact (allRanks_unzipAlg e op k (op e rv) har_r hkr).2
        exact ⟨huz.1, huz.2, harl', harr'⟩
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, zipRankValid_node]
        refine ⟨hzl, ihr hzr hkr, harl, ?_⟩
        rw [allRanks_iff_entries, entries_insertNodeAlg e op k rk hkr]
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · omega
        · exact allRanks_iff_entries.mp harr p hp

/-- **Node Insertion Query-Preservation Theorem**: inserting a border node `(k, rk)` via
`insertNodeAlg` leaves `queryFold e op c` unchanged for every Dedekind cut `c`. -/
theorem queryFold_insertNodeAlg (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hlid : ∀ x, op e x = x)
    (k : K) (rk : ℕ) {t : ZipSegTree K A} (hk : k ∉ t.keys)
    {c : K → Bool} (hc : IsCut c) :
    queryFold e op c (insertNodeAlg e op k rk t) = queryFold e op c t := by
  induction t with
  | nil =>
    by_cases hck : c k <;> simp [insertNodeAlg, hck, hlid]
  | node v rkv lv l rv r ihl ihr =>
    have hkv : k ≠ v := fun h => hk (mem_keys_node.mpr (Or.inl h))
    have hkl : k ∉ l.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h)))
    have hkr : k ∉ r.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte]
        rw [queryFold_node]
        have huq := queryFold_unzipAlg e op hassoc hlid k e hk hc
        cases hck : c k
        · simp only [Bool.false_eq_true, ↓reduceIte, huq.2 hck, hlid]
        · simp only [↓reduceIte, huq.1 hck, hlid]
      · simp only [insertNodeAlg, hlt, hr, ↓reduceIte, queryFold_node]
        by_cases hcv : c v <;> simp [hcv, ihl hkl]
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte]
        rw [queryFold_node]
        have huq := queryFold_unzipAlg e op hassoc hlid k e hk hc
        cases hck : c k
        · simp only [Bool.false_eq_true, ↓reduceIte, huq.2 hck, hlid]
        · simp only [↓reduceIte, huq.1 hck, hlid]
      · simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, queryFold_node]
        by_cases hcv : c v <;> simp [hcv, ihr hkr]

/-- `insertNodeAlg` preserves `PathDisjoint` and `subtreeAnns` inclusion for `Finset I`. -/
theorem pathDisjoint_insertNodeAlg {I : Type*} [DecidableEq I] (k : K) (rk : ℕ)
    {t : ZipSegTree K (Finset I)} (hk : k ∉ t.keys) (hd : PathDisjoint t) :
    PathDisjoint (insertNodeAlg ∅ (· ∪ ·) k rk t) ∧
    subtreeAnns (insertNodeAlg ∅ (· ∪ ·) k rk t) ⊆ subtreeAnns t := by
  induction t with
  | nil => simp [insertNodeAlg, pathDisjoint_node]
  | node v rkv lv l rv r ihl ihr =>
    have hd_node := hd
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    rcases not_mem_keys_split hk with ⟨hkv, hkl, hkr⟩
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · have hup := pathDisjoint_unzipAlg k ∅ hk hd_node (Finset.disjoint_empty_left _)
        rcases hup with ⟨hpl, hpr, hdla, hdra, hsubl, hsubr⟩
        simp only [insertNodeAlg, hlt, hr, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        refine ⟨⟨hpl, hpr, hdla, hdra⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · have := hsubl (Finset.mem_union_left _ hx); simpa using this
        · have := hsubr (Finset.mem_union_left _ hx); simpa using this
        · have := hsubl (Finset.mem_union_right _ hx); simpa using this
        · have := hsubr (Finset.mem_union_right _ hx); simpa using this
      · have ih := ihl hkl hdl
        simp only [insertNodeAlg, hlt, hr, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        refine ⟨⟨ih.1, hdr, Disjoint.mono_right ih.2 hdlv, hdrv⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr (ih.2 hx))
        · exact Or.inr hx
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · have hup := pathDisjoint_unzipAlg k ∅ hk hd_node (Finset.disjoint_empty_left _)
        rcases hup with ⟨hpl, hpr, hdla, hdra, hsubl, hsubr⟩
        simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        refine ⟨⟨hpl, hpr, hdla, hdra⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · have := hsubl (Finset.mem_union_left _ hx); simpa using this
        · have := hsubr (Finset.mem_union_left _ hx); simpa using this
        · have := hsubl (Finset.mem_union_right _ hx); simpa using this
        · have := hsubr (Finset.mem_union_right _ hx); simpa using this
      · have ih := ihr hkr hdr
        simp only [insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        refine ⟨⟨hdl, ih.1, hdlv, Disjoint.mono_right ih.2 hdrv⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (ih.2 hx)

/-- Literal Algorithm 1 (`main.tex:598-648`, with `parent ← n` restored so Step 3 links nodes
along the spine, but WITHOUT propagating the final `collected` set to the two newly vacated
bottom spine leaf edges): leaves detached bottom edges untouched as in Step 1/Steps 3–4. -/
@[expose] def unzipAlg1Literal {I : Type*} [DecidableEq I]
    (k : K) (acc : Finset I) :
    ZipSegTree K (Finset I) →
      ZipSegTree K (Finset I) × Finset I × ZipSegTree K (Finset I) × Finset I
  | .nil => (.nil, ∅, .nil, ∅)
  | .node v rk lv l rv r =>
      if k < v then
        let res := unzipAlg1Literal k (acc ∪ lv) l
        (res.1, res.2.1, .node v rk (match res.2.2.1 with | .nil => lv | _ => ∅)
          res.2.2.1 (acc ∪ rv) r, ∅)
      else if v < k then
        let res := unzipAlg1Literal k (acc ∪ rv) r
        (.node v rk (acc ∪ lv) l (match res.1 with | .nil => rv | _ => ∅) res.1,
          ∅, res.2.2.1, res.2.2.2)
      else
        (l, lv, r, rv)

end Unzip

/-- **Formalization Note Counterexample 1 (`main.tex:598-648`, Algorithm 1)**:
On the valid 2-node dynamic segment tree with border keys `2 < 5` storing the single interval
`I = [2, 5]` (id `0`) on edge `R→(2)`, inserting key `3` at the root via literal Algorithm 1
(without propagating final `collected` to the bottom spine leaf edges) drops `0` on the
interval `(3, 5)` (query cut `cutRight 3`), whereas repaired `unzipAlg` preserves `{0}`. -/
theorem alg1_literal_violates_weak_property :
    let t0 : ZipSegTree ℤ (Finset ℕ) :=
      .node 5 1 ∅ (.node 2 0 ∅ .nil {0} .nil) ∅ .nil
    BSTOrdered t0 ∧ ZipRankValid t0 ∧ PathDisjoint t0 ∧
    querySet (cutRight (3 : ℤ)) t0 = {0} ∧
    (let resLit := unzipAlg1Literal (3 : ℤ) ∅ t0
     let tLit := ZipSegTree.node 3 2 resLit.2.1 resLit.1 resLit.2.2.2 resLit.2.2.1
     querySet (cutRight (3 : ℤ)) tLit = ∅) ∧
    (let resRep := unzipAlg ∅ (· ∪ ·) (3 : ℤ) ∅ t0
     let tRep := ZipSegTree.node 3 2 resRep.2.1 resRep.1 resRep.2.2.2 resRep.2.2.1
     querySet (cutRight (3 : ℤ)) tRep = {0}) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bstOrdered_node_iff, keys_node]
  · simp [zipRankValid_node, allRanks_node]
  · simp [pathDisjoint_node, subtreeAnns_node]
  · decide
  · decide
  · decide

end ZipSegTree

end Papers.arxiv_2004_03206
