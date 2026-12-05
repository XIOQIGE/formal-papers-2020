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

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2004_03206.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Canonical Zip Tree Construction, Ancestor Criterion, and Spine Characterization

This module constructs the canonical history-independent zip tree associated with `n` strictly
ordered keys `x : Fin n → K` and rank assignment `r : Fin n → ℕ` (with rightmost-maximum
tie-breaking matching `ZipRankValid`), and proves exact combinatorial characterizations of:

* proper ancestors (`isProperAncestor_canonical_iff_left`, `isProperAncestor_canonical_iff_right`),
* node depths (`nodeDepth_canonical_eq_card`), and
* left and right spines below a node (`mem_leftSpineKeysAt_iff`, `mem_rightSpineKeysAt_iff`,
  `leftSpineLenAt_eq_card`, `rightSpineLenAt_eq_card`).

Via `ZipSegTree.shape_unique`, all depth and spine-length identities transfer verbatim to every
dynamically maintained zipping segment tree sharing the same `(key, rank)` entries.
-/

public section

namespace Papers.arxiv_2004_03206

open ZipSegTree

section SubtreeAndSpines

variable {K A : Type*} [LinearOrder K]

/-- Subtree rooted at key `k` in `t` (or `.nil` if `k` is absent). -/
@[expose] def subtreeAt (k : K) : ZipSegTree K A → ZipSegTree K A
  | .nil => .nil
  | .node v rk lv l rv r =>
      if k < v then subtreeAt k l
      else if v < k then subtreeAt k r
      else .node v rk lv l rv r

/-- Left spine strictly below node `k` (the nodes traversed on `l` by Algorithm 2). -/
@[expose] def leftSpineKeysAt (k : K) (t : ZipSegTree K A) : List K :=
  match subtreeAt k t with
  | .nil => []
  | .node _ _ _ l _ _ => l.rightmostPath

/-- Right spine strictly below node `k` (the nodes traversed on `r` by Algorithm 2). -/
@[expose] def rightSpineKeysAt (k : K) (t : ZipSegTree K A) : List K :=
  match subtreeAt k t with
  | .nil => []
  | .node _ _ _ _ _ r => r.leftmostPath

/-- Total zipped path length (`|leftSpineBelow| + |rightSpineBelow|`) when deleting node `k`
(`main.tex:815-823`). -/
@[expose] def zipPathLenAt (k : K) (t : ZipSegTree K A) : ℕ :=
  (leftSpineKeysAt k t).length + (rightSpineKeysAt k t).length

/-- `zipPathLenAt` equals the sum of the lengths of `leftSpineKeysAt` and `rightSpineKeysAt`. -/
theorem zipPathLenAt_eq_add (k : K) (t : ZipSegTree K A) :
    zipPathLenAt k t = (leftSpineKeysAt k t).length + (rightSpineKeysAt k t).length := rfl

@[simp] theorem zipPathLenAt_nil (k : K) :
    zipPathLenAt k (nil : ZipSegTree K A) = 0 := rfl

/-- At the matching root node, `zipPathLenAt` equals the sum of child spine lengths. -/
theorem zipPathLenAt_node_self (k : K) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    zipPathLenAt k (node k rk lv l rv r) = l.rightmostPath.length + r.leftmostPath.length := by
  simp [zipPathLenAt, leftSpineKeysAt, rightSpineKeysAt, subtreeAt]

/-- When `k < v`, `zipPathLenAt k` descends into the left subtree. -/
theorem zipPathLenAt_node_lt {k v : K} (h : k < v) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    zipPathLenAt k (node v rk lv l rv r) = zipPathLenAt k l := by
  simp [zipPathLenAt, leftSpineKeysAt, rightSpineKeysAt, subtreeAt, h]

/-- When `v < k`, `zipPathLenAt k` descends into the right subtree. -/
theorem zipPathLenAt_node_gt {k v : K} (h : v < k) (rk : ℕ) (lv : A) (l : ZipSegTree K A)
    (rv : A) (r : ZipSegTree K A) :
    zipPathLenAt k (node v rk lv l rv r) = zipPathLenAt k r := by
  simp [zipPathLenAt, leftSpineKeysAt, rightSpineKeysAt, subtreeAt, not_lt_of_gt h, h]

/-- When `subtreeAt k t` is a node with children `l, r`, `zipPathLenAt k t` equals
`l.rightmostPath.length + r.leftmostPath.length`. -/
theorem zipPathLenAt_eq_of_subtreeAt_node {k v : K} {rk : ℕ} {lv : A} {l : ZipSegTree K A}
    {rv : A} {r : ZipSegTree K A} {t : ZipSegTree K A}
    (h : subtreeAt k t = node v rk lv l rv r) :
    zipPathLenAt k t = l.rightmostPath.length + r.leftmostPath.length := by
  simp [zipPathLenAt, leftSpineKeysAt, rightSpineKeysAt, h]

/-- Two trees with identical `toRankedTree` have identical `nodeDepth`. -/
theorem nodeDepth_eq_of_toRankedTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toRankedTree = t₂.toRankedTree) (k : K) :
    nodeDepth k t₁ = nodeDepth k t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node _ _ _ _ _ _ => cases h
  | node v₁ rk₁ lv₁ l₁ rv₁ r₁ ihl ihr =>
    cases t₂ with
    | nil => cases h
    | node v₂ rk₂ lv₂ l₂ rv₂ r₂ =>
      simp only [toRankedTree_node, BinaryTree.node.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hl, hr⟩
      simp only [nodeDepth, ihl hl, ihr hr]

omit [LinearOrder K] in
/-- Two trees with identical `toRankedTree` have identical `rightmostPath`. -/
theorem rightmostPath_eq_of_toRankedTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toRankedTree = t₂.toRankedTree) :
    t₁.rightmostPath = t₂.rightmostPath := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node _ _ _ _ _ _ => cases h
  | node v₁ rk₁ lv₁ l₁ rv₁ r₁ _ ihr =>
    cases t₂ with
    | nil => cases h
    | node v₂ rk₂ lv₂ l₂ rv₂ r₂ =>
      simp only [toRankedTree_node, BinaryTree.node.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, _, hr⟩
      simp only [rightmostPath, ihr hr]

omit [LinearOrder K] in
/-- Two trees with identical `toRankedTree` have identical `leftmostPath`. -/
theorem leftmostPath_eq_of_toRankedTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toRankedTree = t₂.toRankedTree) :
    t₁.leftmostPath = t₂.leftmostPath := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node _ _ _ _ _ _ => cases h
  | node v₁ rk₁ lv₁ l₁ rv₁ r₁ ihl _ =>
    cases t₂ with
    | nil => cases h
    | node v₂ rk₂ lv₂ l₂ rv₂ r₂ =>
      simp only [toRankedTree_node, BinaryTree.node.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hl, _⟩
      simp only [leftmostPath, ihl hl]

/-- Two trees with identical `toRankedTree` have identical `leftSpineKeysAt`, `rightSpineKeysAt`,
and `zipPathLenAt`. -/
theorem spines_eq_of_toRankedTree_eq {B : Type*} {t₁ : ZipSegTree K A} {t₂ : ZipSegTree K B}
    (h : t₁.toRankedTree = t₂.toRankedTree) (k : K) :
    leftSpineKeysAt k t₁ = leftSpineKeysAt k t₂ ∧
    rightSpineKeysAt k t₁ = rightSpineKeysAt k t₂ ∧
    zipPathLenAt k t₁ = zipPathLenAt k t₂ := by
  have hsub : (subtreeAt k t₁).toRankedTree = (subtreeAt k t₂).toRankedTree := by
    induction t₁ generalizing t₂ with
    | nil =>
      cases t₂ with
      | nil => rfl
      | node _ _ _ _ _ _ => cases h
    | node v₁ rk₁ lv₁ l₁ rv₁ r₁ ihl ihr =>
      cases t₂ with
      | nil => cases h
      | node v₂ rk₂ lv₂ l₂ rv₂ r₂ =>
        simp only [toRankedTree_node, BinaryTree.node.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, hl, hr⟩
        simp only [subtreeAt]
        split_ifs
        · exact ihl hl
        · exact ihr hr
        · simp [toRankedTree_node, hl, hr]
  have hL : leftSpineKeysAt k t₁ = leftSpineKeysAt k t₂ := by
    unfold leftSpineKeysAt
    cases hs1 : subtreeAt k t₁ <;> cases hs2 : subtreeAt k t₂
    · rfl
    · rw [hs1, hs2] at hsub; cases hsub
    · rw [hs1, hs2] at hsub; cases hsub
    · rw [hs1, hs2] at hsub
      simp only [toRankedTree_node, BinaryTree.node.injEq] at hsub
      exact rightmostPath_eq_of_toRankedTree_eq hsub.2.1
  have hR : rightSpineKeysAt k t₁ = rightSpineKeysAt k t₂ := by
    unfold rightSpineKeysAt
    cases hs1 : subtreeAt k t₁ <;> cases hs2 : subtreeAt k t₂
    · rfl
    · rw [hs1, hs2] at hsub; cases hsub
    · rw [hs1, hs2] at hsub; cases hsub
    · rw [hs1, hs2] at hsub
      simp only [toRankedTree_node, BinaryTree.node.injEq] at hsub
      exact leftmostPath_eq_of_toRankedTree_eq hsub.2.2
  exact ⟨hL, hR, by simp [zipPathLenAt, hL, hR]⟩

/-- In a `BSTOrdered` tree, `rightmostPath` has no duplicate keys. -/
theorem rightmostPath_nodup {t : ZipSegTree K A} (ho : BSTOrdered t) :
    t.rightmostPath.Nodup := by
  induction t with
  | nil => simp [rightmostPath]
  | node k rk lv l rv r _ ihr =>
    rw [bstOrdered_node_iff] at ho
    simp only [rightmostPath, List.nodup_cons]
    exact ⟨fun hk => lt_irrefl k (ho.2.2.2 k (mem_keys_of_mem_rightmostPath hk)), ihr ho.2.1⟩

/-- In a `BSTOrdered` tree, `leftmostPath` has no duplicate keys. -/
theorem leftmostPath_nodup {t : ZipSegTree K A} (ho : BSTOrdered t) :
    t.leftmostPath.Nodup := by
  induction t with
  | nil => simp [leftmostPath]
  | node k rk lv l rv r ihl _ =>
    rw [bstOrdered_node_iff] at ho
    simp only [leftmostPath, List.nodup_cons]
    exact ⟨fun hk => lt_irrefl k (ho.2.2.1 k (mem_keys_of_mem_leftmostPath hk)), ihl ho.1⟩

/-- In a `BSTOrdered` tree, `subtreeAt k t` is also `BSTOrdered`. -/
theorem bstOrdered_subtreeAt {t : ZipSegTree K A} (ho : BSTOrdered t) (k : K) :
    (subtreeAt k t).BSTOrdered := by
  induction t with
  | nil => trivial
  | node v rk lv l rv r ihl ihr =>
    have ho_node := ho
    rw [bstOrdered_node_iff] at ho
    simp only [subtreeAt]
    split_ifs
    · exact ihl ho.1
    · exact ihr ho.2.1
    · exact ho_node

end SubtreeAndSpines

section CanonicalConstruction

variable {K : Type*} [LinearOrder K]

/-- Rightmost index maximizing `r` over the nonempty index range `[lo, hi)` (`lo < hi ≤ n`). -/
@[expose] def rightmostMaxIdx {n : ℕ} (r : Fin n → ℕ) (lo hi : ℕ)
    (hlt : lo < hi) (hhi : hi ≤ n) : Fin n :=
  if hstep : lo + 1 < hi then
    let rest := rightmostMaxIdx r (lo + 1) hi hstep hhi
    let cur : Fin n := ⟨lo, by omega⟩
    if r rest < r cur then cur else rest
  else
    ⟨lo, by omega⟩
termination_by hi - lo

/-- Bounds and rightmost-maximum optimality of `rightmostMaxIdx`. -/
theorem rightmostMaxIdx_spec {n : ℕ} (r : Fin n → ℕ) (lo hi : ℕ)
    (hlt : lo < hi) (hhi : hi ≤ n) :
    let p := rightmostMaxIdx r lo hi hlt hhi
    lo ≤ p.1 ∧ p.1 < hi ∧
    (∀ k : Fin n, lo ≤ k.1 → k.1 < p.1 → r k ≤ r p) ∧
    (∀ k : Fin n, p.1 < k.1 → k.1 < hi → r k < r p) := by
  rw [rightmostMaxIdx]
  by_cases hstep : lo + 1 < hi
  · simp only [hstep, ↓reduceDIte]
    have ih := rightmostMaxIdx_spec r (lo + 1) hi hstep hhi
    set rest := rightmostMaxIdx r (lo + 1) hi hstep hhi
    set cur : Fin n := ⟨lo, by omega⟩
    have hcur : cur.1 = lo := rfl
    by_cases hcmp : r rest < r cur
    · simp only [hcmp, ↓reduceIte]
      refine ⟨le_rfl, hlt, fun k h1 h2 => by omega, fun k h1 h2 => ?_⟩
      have hge : lo + 1 ≤ k.1 := by omega
      rcases lt_trichotomy k.1 rest.1 with hlt' | heq' | hgt'
      · exact lt_of_le_of_lt (ih.2.2.1 k hge hlt') hcmp
      · have : k = rest := Fin.ext heq'
        rw [this]; exact hcmp
      · exact lt_trans (ih.2.2.2 k hgt' h2) hcmp
    · simp only [hcmp, ↓reduceIte]
      have hle : r cur ≤ r rest := Nat.le_of_not_lt hcmp
      refine ⟨by omega, ih.2.1, fun k h1 h2 => ?_, ih.2.2.2⟩
      by_cases hklo : k.1 = lo
      · have : k = cur := Fin.ext hklo
        rw [this]; exact hle
      · exact ih.2.2.1 k (by omega) h2
  · simp only [hstep, ↓reduceDIte]
    refine ⟨le_rfl, hlt, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩
termination_by hi - lo

/-- Canonical rightmost-maximum zip tree over the index slice `[lo, hi)` of `x : Fin n → K`. -/
@[expose] def canonicalZipTreeSub {n : ℕ} (x : Fin n → K) (r : Fin n → ℕ)
    (lo hi : ℕ) (hhi : hi ≤ n) : ZipSegTree K Unit :=
  if hlt : lo < hi then
    let p := rightmostMaxIdx r lo hi hlt hhi
    have hp := rightmostMaxIdx_spec r lo hi hlt hhi
    .node (x p) (r p) ()
      (canonicalZipTreeSub x r lo p.1 (by omega)) ()
      (canonicalZipTreeSub x r (p.1 + 1) hi hhi)
  else
    .nil
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

/-- Canonical zip tree for strictly ordered keys `x : Fin n → K` and ranks `r : Fin n → ℕ`. -/
@[expose] def canonicalZipTree {n : ℕ} (x : Fin n → K) (r : Fin n → ℕ) : ZipSegTree K Unit :=
  canonicalZipTreeSub x r 0 n le_rfl

/-- Exact entries of `canonicalZipTreeSub`. -/
theorem entries_canonicalZipTreeSub {n : ℕ} (x : Fin n → K) (r : Fin n → ℕ)
    (lo hi : ℕ) (hhi : hi ≤ n) :
    (canonicalZipTreeSub x r lo hi hhi).entries =
      (Finset.univ.filter (fun i : Fin n => lo ≤ i.1 ∧ i.1 < hi)).image (fun i => (x i, r i)) := by
  rw [canonicalZipTreeSub]
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte, entries_node]
    have hp := rightmostMaxIdx_spec r lo hi hlt hhi
    set p := rightmostMaxIdx r lo hi hlt hhi
    have ihl := entries_canonicalZipTreeSub x r lo p.1 (by omega)
    have ihr := entries_canonicalZipTreeSub x r (p.1 + 1) hi hhi
    rw [ihl, ihr]
    ext q
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact ⟨p, ⟨hp.1, hp.2.1⟩, rfl⟩
      · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
      · exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      rcases lt_trichotomy i.1 p.1 with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨i, ⟨hi1, h1⟩, rfl⟩)
      · exact Or.inl (by rw [Fin.ext h2])
      · exact Or.inr (Or.inr ⟨i, ⟨by omega, hi2⟩, rfl⟩)
  · simp only [hlt, ↓reduceDIte, entries_nil]
    ext q
    simp only [Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, false_iff, not_exists, not_and]
    intro i hi1 hi2
    omega
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

/-- Exact keys of `canonicalZipTreeSub`. -/
theorem keys_canonicalZipTreeSub {n : ℕ} (x : Fin n → K) (r : Fin n → ℕ)
    (lo hi : ℕ) (hhi : hi ≤ n) :
    (canonicalZipTreeSub x r lo hi hhi).keys =
      (Finset.univ.filter (fun i : Fin n => lo ≤ i.1 ∧ i.1 < hi)).image x := by
  rw [keys_eq_image_fst, entries_canonicalZipTreeSub, Finset.image_image]
  rfl

/-- `canonicalZipTreeSub` is `BSTOrdered` when `x` is strictly increasing. -/
theorem bstOrdered_canonicalZipTreeSub {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n) :
    (canonicalZipTreeSub x r lo hi hhi).BSTOrdered := by
  rw [canonicalZipTreeSub]
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte, bstOrdered_node_iff]
    have hp := rightmostMaxIdx_spec r lo hi hlt hhi
    set p := rightmostMaxIdx r lo hi hlt hhi
    refine ⟨bstOrdered_canonicalZipTreeSub hx r lo p.1 (by omega),
      bstOrdered_canonicalZipTreeSub hx r (p.1 + 1) hi hhi, ?_, ?_⟩
    · intro y hy
      rw [keys_canonicalZipTreeSub] at hy
      rcases Finset.mem_image.mp hy with ⟨i, hi', rfl⟩
      exact hx (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi').2.2)
    · intro y hy
      rw [keys_canonicalZipTreeSub] at hy
      rcases Finset.mem_image.mp hy with ⟨i, hi', rfl⟩
      have := (Finset.mem_filter.mp hi').2.1
      exact hx (Fin.mk_lt_mk.mpr (by omega))
  · simp only [hlt, ↓reduceDIte, bstOrdered_nil]
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

/-- `canonicalZipTreeSub` satisfies `ZipRankValid`. -/
theorem zipRankValid_canonicalZipTreeSub {n : ℕ} (x : Fin n → K) (r : Fin n → ℕ)
    (lo hi : ℕ) (hhi : hi ≤ n) :
    (canonicalZipTreeSub x r lo hi hhi).ZipRankValid := by
  rw [canonicalZipTreeSub]
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte, ZipRankValid]
    have hp := rightmostMaxIdx_spec r lo hi hlt hhi
    set p := rightmostMaxIdx r lo hi hlt hhi
    refine ⟨zipRankValid_canonicalZipTreeSub x r lo p.1 (by omega),
      zipRankValid_canonicalZipTreeSub x r (p.1 + 1) hi hhi, ?_, ?_⟩
    · rw [allRanks_iff_entries, entries_canonicalZipTreeSub]
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, hi', rfl⟩
      have hbounds := (Finset.mem_filter.mp hi').2
      exact hp.2.2.1 i hbounds.1 hbounds.2
    · rw [allRanks_iff_entries, entries_canonicalZipTreeSub]
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, hi', rfl⟩
      have hbounds := (Finset.mem_filter.mp hi').2
      exact hp.2.2.2 i (by omega) hbounds.2
  · simp only [hlt, ↓reduceDIte, ZipRankValid]
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

/-- `canonicalZipTree` is `BSTOrdered`, `ZipRankValid`, and has exact entries `{(x i, r i)}`. -/
theorem canonicalZipTree_spec {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (r : Fin n → ℕ) :
    (canonicalZipTree x r).BSTOrdered ∧
    (canonicalZipTree x r).ZipRankValid ∧
    (canonicalZipTree x r).entries = Finset.univ.image (fun i => (x i, r i)) ∧
    (canonicalZipTree x r).keys = Finset.univ.image x := by
  refine ⟨bstOrdered_canonicalZipTreeSub hx r 0 n le_rfl,
    zipRankValid_canonicalZipTreeSub x r 0 n le_rfl, ?_, ?_⟩
  · rw [canonicalZipTree, entries_canonicalZipTreeSub]
    congr 1; ext i; simp
  · rw [canonicalZipTree, keys_canonicalZipTreeSub]
    congr 1; ext i; simp

/-- **History Independence Theorem**: any dynamically maintained `BSTOrdered` + `ZipRankValid`
zipping segment tree storing `(x i, r i)` has the exact same node depths and spine lengths as
`canonicalZipTree x r`. -/
theorem dynamic_matches_canonical {A : Type*} {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (hz : ZipRankValid t)
    (hent : t.entries = Finset.univ.image (fun i => (x i, r i))) (j : Fin n) :
    nodeDepth (x j) t = nodeDepth (x j) (canonicalZipTree x r) ∧
    leftSpineKeysAt (x j) t = leftSpineKeysAt (x j) (canonicalZipTree x r) ∧
    rightSpineKeysAt (x j) t = rightSpineKeysAt (x j) (canonicalZipTree x r) ∧
    zipPathLenAt (x j) t = zipPathLenAt (x j) (canonicalZipTree x r) := by
  have hcs := canonicalZipTree_spec hx r
  have hshape : t.toRankedTree = (canonicalZipTree x r).toRankedTree :=
    shape_unique ho hz hcs.1 hcs.2.1 (hent.trans hcs.2.2.1.symm)
  have hsp := spines_eq_of_toRankedTree_eq hshape (x j)
  exact ⟨nodeDepth_eq_of_toRankedTree_eq hshape (x j), hsp.1, hsp.2.1, hsp.2.2⟩

/-! ### Exact Combinatorial Ancestor Criterion -/

private theorem isProperAncestor_canonicalZipTreeSub_left {n : ℕ} {x : Fin n → K}
    (hx : StrictMono x) (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n)
    {i j : Fin n} (hi_lo : lo ≤ i.1) (hij : i < j) (hj_hi : j.1 < hi) :
    IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo hi hhi) ↔
      ∀ k : Fin n, i < k → k ≤ j → r k < r i := by
  have hlt : lo < hi := by have : i.1 < j.1 := hij; omega
  rw [canonicalZipTreeSub]
  simp only [hlt, ↓reduceDIte, IsProperAncestor]
  have hp := rightmostMaxIdx_spec r lo hi hlt hhi
  set p := rightmostMaxIdx r lo hi hlt hhi
  have hkeysL := keys_canonicalZipTreeSub x r lo p.1 (by omega)
  have hkeysR := keys_canonicalZipTreeSub x r (p.1 + 1) hi hhi
  rcases lt_trichotomy i.1 p.1 with hip | hip | hip
  · -- i < p
    have hnot_eq : x p ≠ x i := ne_of_gt (hx (Fin.mk_lt_mk.mpr hip))
    have hnotR : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r (p.1 + 1) hi hhi) := by
      intro hpa
      have hxi : x i ∈ (canonicalZipTreeSub x r (p.1 + 1) hi hhi).keys := by
        have hmem := mem_properAncestors_iff (a := x i)
          (bstOrdered_canonicalZipTreeSub hx r (p.1 + 1) hi hhi)
          (mem_keys_of_isProperAncestor_right hpa)
        exact properAncestors_subset_keys (x j) _ (hmem.mpr hpa)
      rw [hkeysR] at hxi
      rcases Finset.mem_image.mp hxi with ⟨m, hm, hxm⟩
      have hm_eq : m = i := hx.injective hxm
      have := (Finset.mem_filter.mp hm).2.1
      rw [hm_eq] at this; omega
    rcases lt_trichotomy j.1 p.1 with hjp | hjp | hjp
    · -- i < j < p: both lie in left subtree
      have ih := isProperAncestor_canonicalZipTreeSub_left hx r lo p.1 (by omega) hi_lo hij hjp
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact ih.mp hL
        · exact (hnotR hR).elim
      · intro hall; exact Or.inr (Or.inl (ih.mpr hall))
    · -- i < j = p: p separates i and j, and r i ≤ r p so RHS fails at k = p
      have hpeqj : p = j := Fin.ext hjp.symm
      have hnotL : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo p.1 (by omega)) := by
        intro hpa
        have hxj := mem_keys_of_isProperAncestor_right hpa
        rw [hkeysL] at hxj
        rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
        have hm_eq : m = j := hx.injective hxm
        have := (Finset.mem_filter.mp hm).2.2
        rw [hm_eq] at this; omega
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact (hnotL hL).elim
        · exact (hnotR hR).elim
      · intro hall
        have h1 : r p < r i := hall p (Fin.mk_lt_mk.mpr hip) (by rw [hpeqj])
        have h2 : r i ≤ r p := hp.2.2.1 i hi_lo hip
        omega
    · -- i < p < j: p separates i and j, and r i ≤ r p so RHS fails at k = p
      have hnotL : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo p.1 (by omega)) := by
        intro hpa
        have hxj := mem_keys_of_isProperAncestor_right hpa
        rw [hkeysL] at hxj
        rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
        have hm_eq : m = j := hx.injective hxm
        have := (Finset.mem_filter.mp hm).2.2
        rw [hm_eq] at this; omega
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact (hnotL hL).elim
        · exact (hnotR hR).elim
      · intro hall
        have h1 : r p < r i := hall p (Fin.mk_lt_mk.mpr hip) (Fin.mk_le_mk.mpr (le_of_lt hjp))
        have h2 : r i ≤ r p := hp.2.2.1 i hi_lo hip
        omega
  · -- i = p: x i is root, j > p lies in right subtree!
    have hpeqi : p = i := Fin.ext hip.symm
    have hxjR : x j ∈ (canonicalZipTreeSub x r (p.1 + 1) hi hhi).keys := by
      rw [hkeysR]
      have : i.1 < j.1 := hij
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hj_hi⟩, rfl⟩
    constructor
    · intro _ k hk1 hk2
      have hk_gt : p.1 < k.1 := by have : i.1 < k.1 := hk1; omega
      have hk_lt : k.1 < hi := by have : k.1 ≤ j.1 := hk2; omega
      rw [← hpeqi]
      exact hp.2.2.2 k hk_gt hk_lt
    · intro _
      exact Or.inl ⟨by change x p = x i; rw [hpeqi], Or.inr hxjR⟩
  · -- p < i < j: both lie in right subtree
    have hnot_eq : x p ≠ x i := ne_of_lt (hx (Fin.mk_lt_mk.mpr hip))
    have hnotL : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo p.1 (by omega)) := by
      intro hpa
      have hxj := mem_keys_of_isProperAncestor_right hpa
      rw [hkeysL] at hxj
      rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
      have hm_eq : m = j := hx.injective hxm
      have : i.1 < j.1 := hij
      have := (Finset.mem_filter.mp hm).2.2
      rw [hm_eq] at this; omega
    have ih := isProperAncestor_canonicalZipTreeSub_left hx r (p.1 + 1) hi hhi
      (by omega) hij hj_hi
    constructor
    · rintro (⟨h, _⟩ | hL | hR)
      · exact (hnot_eq h).elim
      · exact (hnotL hL).elim
      · exact ih.mp hR
    · intro hall; exact Or.inr (Or.inr (ih.mpr hall))
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

private theorem isProperAncestor_canonicalZipTreeSub_right {n : ℕ} {x : Fin n → K}
    (hx : StrictMono x) (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n)
    {i j : Fin n} (hj_lo : lo ≤ j.1) (hji : j < i) (hi_hi : i.1 < hi) :
    IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo hi hhi) ↔
      ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i := by
  have hlt : lo < hi := by have : j.1 < i.1 := hji; omega
  rw [canonicalZipTreeSub]
  simp only [hlt, ↓reduceDIte, IsProperAncestor]
  have hp := rightmostMaxIdx_spec r lo hi hlt hhi
  set p := rightmostMaxIdx r lo hi hlt hhi
  have hkeysL := keys_canonicalZipTreeSub x r lo p.1 (by omega)
  have hkeysR := keys_canonicalZipTreeSub x r (p.1 + 1) hi hhi
  rcases lt_trichotomy p.1 i.1 with hpi | hpi | hpi
  · -- p < i
    have hnot_eq : x p ≠ x i := ne_of_lt (hx (Fin.mk_lt_mk.mpr hpi))
    have hnotL : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r lo p.1 (by omega)) := by
      intro hpa
      have hxi : x i ∈ (canonicalZipTreeSub x r lo p.1 (by omega)).keys := by
        have hmem := mem_properAncestors_iff (a := x i)
          (bstOrdered_canonicalZipTreeSub hx r lo p.1 (by omega))
          (mem_keys_of_isProperAncestor_right hpa)
        exact properAncestors_subset_keys (x j) _ (hmem.mpr hpa)
      rw [hkeysL] at hxi
      rcases Finset.mem_image.mp hxi with ⟨m, hm, hxm⟩
      have hm_eq : m = i := hx.injective hxm
      have := (Finset.mem_filter.mp hm).2.2
      rw [hm_eq] at this; omega
    rcases lt_trichotomy p.1 j.1 with hpj | hpj | hpj
    · -- p < j < i: both in right subtree
      have ih := isProperAncestor_canonicalZipTreeSub_right hx r (p.1 + 1) hi hhi
        (by omega) hji hi_hi
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact (hnotL hL).elim
        · exact ih.mp hR
      · intro hall; exact Or.inr (Or.inr (ih.mpr hall))
    · -- p = j < i: r i < r p so RHS fails at k = p
      have hpeqj : p = j := Fin.ext hpj
      have hnotR : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r (p.1 + 1) hi hhi) := by
        intro hpa
        have hxj := mem_keys_of_isProperAncestor_right hpa
        rw [hkeysR] at hxj
        rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
        have hm_eq : m = j := hx.injective hxm
        have := (Finset.mem_filter.mp hm).2.1
        rw [hm_eq] at this; omega
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact (hnotL hL).elim
        · exact (hnotR hR).elim
      · intro hall
        have h1 : r p ≤ r i := hall p (by rw [hpeqj]) (Fin.mk_lt_mk.mpr hpi)
        have h2 : r i < r p := hp.2.2.2 i hpi hi_hi
        omega
    · -- j < p < i: r i < r p so RHS fails at k = p
      have hnotR : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r (p.1 + 1) hi hhi) := by
        intro hpa
        have hxj := mem_keys_of_isProperAncestor_right hpa
        rw [hkeysR] at hxj
        rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
        have hm_eq : m = j := hx.injective hxm
        have := (Finset.mem_filter.mp hm).2.1
        rw [hm_eq] at this; omega
      constructor
      · rintro (⟨h, _⟩ | hL | hR)
        · exact (hnot_eq h).elim
        · exact (hnotL hL).elim
        · exact (hnotR hR).elim
      · intro hall
        have h1 : r p ≤ r i := hall p (Fin.mk_le_mk.mpr (le_of_lt hpj)) (Fin.mk_lt_mk.mpr hpi)
        have h2 : r i < r p := hp.2.2.2 i hpi hi_hi
        omega
  · -- p = i: x i is root, j < p lies in left subtree!
    have hpeqi : p = i := Fin.ext hpi
    have hxjL : x j ∈ (canonicalZipTreeSub x r lo p.1 (by omega)).keys := by
      rw [hkeysL]
      have : j.1 < i.1 := hji
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lo, by omega⟩, rfl⟩
    constructor
    · intro _ k hk1 hk2
      have hk_lo : lo ≤ k.1 := by have : j.1 ≤ k.1 := hk1; omega
      have hk_lt : k.1 < p.1 := by have : k.1 < i.1 := hk2; omega
      rw [← hpeqi]
      exact hp.2.2.1 k hk_lo hk_lt
    · intro _
      exact Or.inl ⟨by change x p = x i; rw [hpeqi], Or.inl hxjL⟩
  · -- j < i < p: both lie in left subtree
    have hnot_eq : x p ≠ x i := ne_of_gt (hx (Fin.mk_lt_mk.mpr hpi))
    have hnotR : ¬ IsProperAncestor (x i) (x j) (canonicalZipTreeSub x r (p.1 + 1) hi hhi) := by
      intro hpa
      have hxj := mem_keys_of_isProperAncestor_right hpa
      rw [hkeysR] at hxj
      rcases Finset.mem_image.mp hxj with ⟨m, hm, hxm⟩
      have hm_eq : m = j := hx.injective hxm
      have : j.1 < i.1 := hji
      have := (Finset.mem_filter.mp hm).2.1
      rw [hm_eq] at this; omega
    have ih := isProperAncestor_canonicalZipTreeSub_right hx r lo p.1 (by omega)
      hj_lo hji hpi
    constructor
    · rintro (⟨h, _⟩ | hL | hR)
      · exact (hnot_eq h).elim
      · exact ih.mp hL
      · exact (hnotR hR).elim
    · intro hall; exact Or.inr (Or.inl (ih.mpr hall))
termination_by hi - lo
decreasing_by
  · have := hp.1; omega
  · have := hp.2.1; omega

/-- **Left Ancestor Criterion**: for `i < j`, `x i` is a proper ancestor of `x j` in
`canonicalZipTree x r` iff `r k < r i` for all `k ∈ (i, j]`. -/
theorem isProperAncestor_canonical_iff_left {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) {i j : Fin n} (hij : i < j) :
    IsProperAncestor (x i) (x j) (canonicalZipTree x r) ↔
      ∀ k : Fin n, i < k → k ≤ j → r k < r i :=
  isProperAncestor_canonicalZipTreeSub_left hx r 0 n le_rfl (Nat.zero_le _) hij j.2

/-- **Right Ancestor Criterion**: for `j < i`, `x i` is a proper ancestor of `x j` in
`canonicalZipTree x r` iff `r k ≤ r i` for all `k ∈ [j, i)`. -/
theorem isProperAncestor_canonical_iff_right {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) {i j : Fin n} (hji : j < i) :
    IsProperAncestor (x i) (x j) (canonicalZipTree x r) ↔
      ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i :=
  isProperAncestor_canonicalZipTreeSub_right hx r 0 n le_rfl (Nat.zero_le _) hji i.2

/-- Exact node depth expressed as a sum of left and right ancestor indicator counts. -/
theorem nodeDepth_canonical_eq_card {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) (j : Fin n) :
    nodeDepth (x j) (canonicalZipTree x r) =
      (Finset.univ.filter
        (fun i : Fin n => i < j ∧ ∀ k : Fin n, i < k → k ≤ j → r k < r i)).card +
      (Finset.univ.filter
        (fun i : Fin n => j < i ∧ ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i)).card := by
  have hcs := canonicalZipTree_spec hx r
  have hxj : x j ∈ (canonicalZipTree x r).keys := by
    rw [hcs.2.2.2]
    exact Finset.mem_image_of_mem x (Finset.mem_univ j)
  rw [nodeDepth_eq_card_properAncestors hcs.1 hxj]
  let sL := Finset.univ.filter (fun i : Fin n => i < j ∧ ∀ k : Fin n, i < k → k ≤ j → r k < r i)
  let sR := Finset.univ.filter (fun i : Fin n => j < i ∧ ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i)
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    exact lt_asymm (Finset.mem_filter.mp hiL).2.1 (Finset.mem_filter.mp hiR).2.1
  have heq : properAncestors (x j) (canonicalZipTree x r) = (sL ∪ sR).image x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · intro hy
      have hyk : y ∈ (canonicalZipTree x r).keys := properAncestors_subset_keys (x j) _ hy
      rw [hcs.2.2.2] at hyk
      rcases Finset.mem_image.mp hyk with ⟨i, _, rfl⟩
      have hpa : IsProperAncestor (x i) (x j) (canonicalZipTree x r) :=
        (mem_properAncestors_iff hcs.1 hxj).mp hy
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨i, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
          (isProperAncestor_canonical_iff_left hx r hij).mp hpa⟩), rfl⟩
      · exfalso
        have hnot : x i ∉ properAncestors (x i) (canonicalZipTree x r) := by
          have : ¬ IsProperAncestor (x i) (x i) (canonicalZipTree x r) := by
            clear hy hyk hpa hxj sL sR hdisj
            have ho := hcs.1
            generalize canonicalZipTree x r = t at ho
            induction t with
            | nil => exact id
            | node k _ _ l _ r ihl ihr =>
              rw [bstOrdered_node_iff] at ho
              rintro (⟨rfl, hl | hr⟩ | hl | hr)
              · exact lt_irrefl _ (ho.2.2.1 _ hl)
              · exact lt_irrefl _ (ho.2.2.2 _ hr)
              · exact ihl ho.1 hl
              · exact ihr ho.2.1 hr
          exact mt (mem_properAncestors_iff hcs.1 hxj).mp this
        exact hnot hy
      · exact ⟨i, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji,
          (isProperAncestor_canonical_iff_right hx r hji).mp hpa⟩), rfl⟩
    · rintro ⟨i, hiL | hiR, rfl⟩
      · rcases (Finset.mem_filter.mp hiL).2 with ⟨hij, hall⟩
        exact (mem_properAncestors_iff hcs.1 hxj).mpr
          ((isProperAncestor_canonical_iff_left hx r hij).mpr hall)
      · rcases (Finset.mem_filter.mp hiR).2 with ⟨hji, hall⟩
        exact (mem_properAncestors_iff hcs.1 hxj).mpr
          ((isProperAncestor_canonical_iff_right hx r hji).mpr hall)
  rw [heq, Finset.card_image_of_injective _ hx.injective, Finset.card_union_of_disjoint hdisj]

/-! ### Exact Combinatorial Spine Characterizations -/

private theorem mem_rightmostPath_canonicalZipTreeSub_iff {n : ℕ} {x : Fin n → K}
    (hx : StrictMono x) (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n)
    {i : Fin n} (hi_lo : lo ≤ i.1) (hi_hi : i.1 < hi) :
    x i ∈ (canonicalZipTreeSub x r lo hi hhi).rightmostPath ↔
      ∀ k : Fin n, i < k → k.1 < hi → r k < r i := by
  have hlt : lo < hi := by omega
  rw [canonicalZipTreeSub]
  simp only [hlt, ↓reduceDIte, rightmostPath, List.mem_cons]
  have hp := rightmostMaxIdx_spec r lo hi hlt hhi
  set p := rightmostMaxIdx r lo hi hlt hhi
  rcases lt_trichotomy i.1 p.1 with hip | hip | hip
  · -- i < p: x i ≠ x p and x i not in right subtree, and r i ≤ r p so RHS fails at p
    have hneq : x i ≠ x p := ne_of_lt (hx (Fin.mk_lt_mk.mpr hip))
    have hnotR : x i ∉ (canonicalZipTreeSub x r (p.1 + 1) hi hhi).rightmostPath := by
      intro hmem
      have hk := mem_keys_of_mem_rightmostPath hmem
      rw [keys_canonicalZipTreeSub] at hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, hxm⟩
      have hm_eq : m = i := hx.injective hxm
      have := (Finset.mem_filter.mp hm).2.1
      rw [hm_eq] at this; omega
    constructor
    · rintro (h | h)
      · exact (hneq h).elim
      · exact (hnotR h).elim
    · intro hall
      have h1 : r p < r i := hall p (Fin.mk_lt_mk.mpr hip) hp.2.1
      have h2 : r i ≤ r p := hp.2.2.1 i hi_lo hip
      omega
  · -- i = p: head of rightmostPath, and every k ∈ (p, hi) has r k < r p!
    have hpeqi : p = i := Fin.ext hip.symm
    constructor
    · intro _ k hk1 hk2
      rw [← hpeqi]
      have : p.1 < k.1 := by rw [hpeqi]; exact hk1
      exact hp.2.2.2 k this hk2
    · intro _; exact Or.inl (by rw [hpeqi])
  · -- p < i: recurse into right subtree
    have hneq : x i ≠ x p := ne_of_gt (hx (Fin.mk_lt_mk.mpr hip))
    have ih := mem_rightmostPath_canonicalZipTreeSub_iff hx r (p.1 + 1) hi hhi (by omega) hi_hi
    constructor
    · rintro (h | h)
      · exact (hneq h).elim
      · exact ih.mp h
    · intro hall; exact Or.inr (ih.mpr hall)
termination_by hi - lo
decreasing_by
  have := hp.1; omega

private theorem mem_leftmostPath_canonicalZipTreeSub_iff {n : ℕ} {x : Fin n → K}
    (hx : StrictMono x) (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n)
    {i : Fin n} (hi_lo : lo ≤ i.1) (hi_hi : i.1 < hi) :
    x i ∈ (canonicalZipTreeSub x r lo hi hhi).leftmostPath ↔
      ∀ k : Fin n, lo ≤ k.1 → k < i → r k ≤ r i := by
  have hlt : lo < hi := by omega
  rw [canonicalZipTreeSub]
  simp only [hlt, ↓reduceDIte, leftmostPath, List.mem_cons]
  have hp := rightmostMaxIdx_spec r lo hi hlt hhi
  set p := rightmostMaxIdx r lo hi hlt hhi
  rcases lt_trichotomy i.1 p.1 with hip | hip | hip
  · -- i < p: recurse into left subtree
    have hneq : x i ≠ x p := ne_of_lt (hx (Fin.mk_lt_mk.mpr hip))
    have ih := mem_leftmostPath_canonicalZipTreeSub_iff hx r lo p.1 (by omega) hi_lo hip
    constructor
    · rintro (h | h)
      · exact (hneq h).elim
      · exact ih.mp h
    · intro hall; exact Or.inr (ih.mpr hall)
  · -- i = p: head of leftmostPath, and every k ∈ [lo, p) has r k ≤ r p!
    have hpeqi : p = i := Fin.ext hip.symm
    constructor
    · intro _ k hk1 hk2
      rw [← hpeqi]
      have : k.1 < p.1 := by rw [hpeqi]; exact hk2
      exact hp.2.2.1 k hk1 this
    · intro _; exact Or.inl (by change x i = x p; rw [hpeqi])
  · -- p < i: x i ≠ x p and x i not in left subtree, and r i < r p so RHS fails at p
    have hneq : x i ≠ x p := ne_of_gt (hx (Fin.mk_lt_mk.mpr hip))
    have hnotL : x i ∉ (canonicalZipTreeSub x r lo p.1 (by omega)).leftmostPath := by
      intro hmem
      have hk := mem_keys_of_mem_leftmostPath hmem
      rw [keys_canonicalZipTreeSub] at hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, hxm⟩
      have hm_eq : m = i := hx.injective hxm
      have := (Finset.mem_filter.mp hm).2.2
      rw [hm_eq] at this; omega
    constructor
    · rintro (h | h)
      · exact (hneq h).elim
      · exact (hnotL h).elim
    · intro hall
      have h1 : r p ≤ r i := hall p hp.1 (Fin.mk_lt_mk.mpr hip)
      have h2 : r i < r p := hp.2.2.2 i hip hi_hi
      omega
termination_by hi - lo
decreasing_by
  have := hp.2.1; omega

private theorem subtreeAt_canonicalZipTreeSub {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) (lo hi : ℕ) (hhi : hi ≤ n) {j : Fin n} (hj_lo : lo ≤ j.1) (hj_hi : j.1 < hi) :
    ∃ (lo' hi' : ℕ) (_hlo' : lo ≤ lo') (hhi' : hi' ≤ hi) (_h1 : lo' ≤ j.1) (_h2 : j.1 < hi'),
      subtreeAt (x j) (canonicalZipTreeSub x r lo hi hhi) =
        .node (x j) (r j) ()
          (canonicalZipTreeSub x r lo' j.1 (by omega)) ()
          (canonicalZipTreeSub x r (j.1 + 1) hi' (by omega)) ∧
      (∀ k : Fin n, lo' ≤ k.1 → k.1 < j.1 → r k ≤ r j) ∧
      (∀ k : Fin n, j.1 < k.1 → k.1 < hi' → r k < r j) ∧
      (∀ h : lo < lo', r j < r ⟨lo' - 1, by omega⟩) ∧
      (∀ h : hi' < hi, r j ≤ r ⟨hi', by omega⟩) := by
  have hlt : lo < hi := by omega
  have hp := rightmostMaxIdx_spec r lo hi hlt hhi
  set p := rightmostMaxIdx r lo hi hlt hhi
  have hunfold : subtreeAt (x j) (canonicalZipTreeSub x r lo hi hhi) =
      if x j < x p then subtreeAt (x j) (canonicalZipTreeSub x r lo p.1 (by omega))
      else if x p < x j then subtreeAt (x j) (canonicalZipTreeSub x r (p.1 + 1) hi hhi)
      else .node (x p) (r p) () (canonicalZipTreeSub x r lo p.1 (by omega)) ()
        (canonicalZipTreeSub x r (p.1 + 1) hi hhi) := by
    rw [canonicalZipTreeSub]
    simp only [hlt, ↓reduceDIte, subtreeAt, p]
  rw [hunfold]
  rcases lt_trichotomy j.1 p.1 with hjp | hjp | hjp
  · have hxlt : x j < x p := hx (Fin.mk_lt_mk.mpr hjp)
    simp only [hxlt, ↓reduceIte]
    rcases subtreeAt_canonicalZipTreeSub hx r lo p.1 (by omega) hj_lo hjp with
      ⟨lo', hi', hlo', hhi', h1, h2, hsub, hL, hR, hbdL, hbdR⟩
    refine ⟨lo', hi', hlo', by omega, h1, h2, hsub, hL, hR, hbdL, ?_⟩
    intro hhi_lt
    by_cases hhi_p : hi' < p.1
    · exact hbdR hhi_p
    · have heq : hi' = p.1 := by omega
      have hfin : (⟨hi', by omega⟩ : Fin n) = p := Fin.ext heq
      rw [hfin]
      exact hp.2.2.1 j hj_lo hjp
  · have hpeqj : p = j := Fin.ext hjp.symm
    have hnot1 : ¬ x j < x p := by rw [hpeqj]; exact lt_irrefl _
    have hnot2 : ¬ x p < x j := by rw [hpeqj]; exact lt_irrefl _
    simp only [hnot1, hnot2, ↓reduceIte]
    refine ⟨lo, hi, le_rfl, le_rfl, hj_lo, hj_hi, ?_, ?_, ?_,
      fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
    · simp only [hpeqj]
    · simpa only [hpeqj] using hp.2.2.1
    · simpa only [hpeqj] using hp.2.2.2
  · have hxgt : x p < x j := hx (Fin.mk_lt_mk.mpr hjp)
    have hnotlt : ¬ x j < x p := not_lt_of_gt hxgt
    simp only [hnotlt, hxgt, ↓reduceIte]
    rcases subtreeAt_canonicalZipTreeSub hx r (p.1 + 1) hi hhi (by omega) hj_hi with
      ⟨lo', hi', hlo', hhi', h1, h2, hsub, hL, hR, hbdL, hbdR⟩
    refine ⟨lo', hi', by omega, hhi', h1, h2, hsub, hL, hR, ?_, hbdR⟩
    intro hlo_lt
    by_cases hlo_p : p.1 + 1 < lo'
    · exact hbdL hlo_p
    · have heq : lo' - 1 = p.1 := by omega
      have hfin : (⟨lo' - 1, by omega⟩ : Fin n) = p := Fin.ext heq
      rw [hfin]
      exact hp.2.2.2 j hjp hj_hi
termination_by hi - lo
decreasing_by
  · have := hp.2.1; omega
  · have := hp.1; omega

/-- **Left Spine Membership Criterion (`main.tex:395-398`, `815-823`)**: for `i < j`, `x i`
lies on the left spine strictly below `x j` in `canonicalZipTree x r` iff `r k < r i` for all
`k ∈ (i, j)` AND `r i ≤ r j`. -/
theorem mem_leftSpineKeysAt_canonical_iff {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) {i j : Fin n} (hij : i < j) :
    x i ∈ leftSpineKeysAt (x j) (canonicalZipTree x r) ↔
      (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j := by
  rcases subtreeAt_canonicalZipTreeSub hx r 0 n le_rfl (Nat.zero_le _) j.2 with
    ⟨lo', hi', _, _, h1, _, hsub, hL, _, hbdL, _⟩
  rw [leftSpineKeysAt, canonicalZipTree, hsub]
  dsimp only
  constructor
  · intro hmem
    have hkey := mem_keys_of_mem_rightmostPath hmem
    rw [keys_canonicalZipTreeSub] at hkey
    rcases Finset.mem_image.mp hkey with ⟨m, hm, hxm⟩
    have hm_eq : m = i := hx.injective hxm
    rw [hm_eq] at hm
    have hbounds := (Finset.mem_filter.mp hm).2
    have hrm := (mem_rightmostPath_canonicalZipTreeSub_iff hx r lo' j.1 (by omega)
      hbounds.1 hbounds.2).mp hmem
    exact ⟨fun k hk1 hk2 => hrm k hk1 hk2, hL i hbounds.1 hbounds.2⟩
  · rintro ⟨hall, hrij⟩
    have hi_ge : lo' ≤ i.1 := by
      by_contra hlt'
      have hlo_pos : 0 < lo' := by omega
      have hbd := hbdL hlo_pos
      let m : Fin n := ⟨lo' - 1, by omega⟩
      have hmi : i ≤ m := Fin.mk_le_mk.mpr (by omega)
      have hmj : m < j := Fin.mk_lt_mk.mpr (by omega)
      rcases eq_or_lt_of_le hmi with him_eq | him
      · rw [him_eq] at hrij
        have hbd' : r j < r m := hbd
        omega
      · have := hall m him hmj
        have hbd' : r j < r m := hbd
        omega
    exact (mem_rightmostPath_canonicalZipTreeSub_iff hx r lo' j.1 (by omega) hi_ge hij).mpr
      (fun k hk1 hk2 => hall k hk1 hk2)

/-- **Right Spine Membership Criterion (`main.tex:398-399`, `815-823`)**: for `j < i`, `x i`
lies on the right spine strictly below `x j` in `canonicalZipTree x r` iff `r k ≤ r i` for all
`k ∈ (j, i)` AND `r i < r j`. -/
theorem mem_rightSpineKeysAt_canonical_iff {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) {i j : Fin n} (hji : j < i) :
    x i ∈ rightSpineKeysAt (x j) (canonicalZipTree x r) ↔
      (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j := by
  rcases subtreeAt_canonicalZipTreeSub hx r 0 n le_rfl (Nat.zero_le _) j.2 with
    ⟨lo', hi', _, hhi', _, h2, hsub, _, hR, _, hbdR⟩
  rw [rightSpineKeysAt, canonicalZipTree, hsub]
  dsimp only
  constructor
  · intro hmem
    have hkey := mem_keys_of_mem_leftmostPath hmem
    rw [keys_canonicalZipTreeSub] at hkey
    rcases Finset.mem_image.mp hkey with ⟨m, hm, hxm⟩
    have hm_eq : m = i := hx.injective hxm
    rw [hm_eq] at hm
    have hbounds := (Finset.mem_filter.mp hm).2
    have hlm := (mem_leftmostPath_canonicalZipTreeSub_iff hx r (j.1 + 1) hi' (by omega)
      hbounds.1 hbounds.2).mp hmem
    exact ⟨fun k hk1 hk2 => hlm k (by have : j.1 < k.1 := hk1; omega) hk2,
      hR i (by omega) hbounds.2⟩
  · rintro ⟨hall, hrij⟩
    have hi_lt : i.1 < hi' := by
      by_contra hge'
      have hhi_lt : hi' < n := by omega
      have hbd := hbdR hhi_lt
      let m : Fin n := ⟨hi', by omega⟩
      have hjm : j < m := Fin.mk_lt_mk.mpr h2
      have hmi : m ≤ i := Fin.mk_le_mk.mpr (by omega)
      rcases eq_or_lt_of_le hmi with hmi_eq | hmi'
      · rw [← hmi_eq] at hrij
        have hbd' : r j ≤ r m := hbd
        omega
      · have := hall m hjm hmi'
        have hbd' : r j ≤ r m := hbd
        omega
    have hi_lo : j.1 + 1 ≤ i.1 := by have : j.1 < i.1 := hji; omega
    exact (mem_leftmostPath_canonicalZipTreeSub_iff hx r (j.1 + 1) hi' (by omega) hi_lo hi_lt).mpr
      (fun k hk1 hk2 => hall k (Fin.mk_lt_mk.mpr (by omega)) hk2)

/-- Exact length of the left spine below `x j` in `canonicalZipTree x r`. -/
theorem leftSpineLenAt_canonical_eq_card {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) (j : Fin n) :
    (leftSpineKeysAt (x j) (canonicalZipTree x r)).length =
      (Finset.univ.filter (fun i : Fin n =>
        i < j ∧ (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j)).card := by
  have hcs := canonicalZipTree_spec hx r
  have hsub_o : (subtreeAt (x j) (canonicalZipTree x r)).BSTOrdered :=
    bstOrdered_subtreeAt hcs.1 (x j)
  rcases subtreeAt_canonicalZipTreeSub hx r 0 n le_rfl (Nat.zero_le _) j.2 with
    ⟨lo', hi', _, _, _, _, hsub, _, _, _, _⟩
  have hnodup : (leftSpineKeysAt (x j) (canonicalZipTree x r)).Nodup := by
    rw [leftSpineKeysAt, canonicalZipTree, hsub]
    rw [canonicalZipTree, hsub, bstOrdered_node_iff] at hsub_o
    exact rightmostPath_nodup hsub_o.1
  rw [← List.toFinset_card_of_nodup hnodup]
  let S := Finset.univ.filter (fun i : Fin n =>
    i < j ∧ (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j)
  have heq : (leftSpineKeysAt (x j) (canonicalZipTree x r)).toFinset = S.image x := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hyk : y ∈ (canonicalZipTreeSub x r lo' j.1 (by omega)).keys := by
        rw [leftSpineKeysAt, canonicalZipTree, hsub] at hy
        exact mem_keys_of_mem_rightmostPath hy
      rw [keys_canonicalZipTreeSub] at hyk
      rcases Finset.mem_image.mp hyk with ⟨i, hi', rfl⟩
      have hij : i < j := Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi').2.2
      exact ⟨i, ⟨hij, (mem_leftSpineKeysAt_canonical_iff hx r hij).mp hy⟩, rfl⟩
    · rintro ⟨i, ⟨hij, hcond⟩, rfl⟩
      exact (mem_leftSpineKeysAt_canonical_iff hx r hij).mpr hcond
  rw [heq, Finset.card_image_of_injective _ hx.injective]

/-- Exact length of the right spine below `x j` in `canonicalZipTree x r`. -/
theorem rightSpineLenAt_canonical_eq_card {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (r : Fin n → ℕ) (j : Fin n) :
    (rightSpineKeysAt (x j) (canonicalZipTree x r)).length =
      (Finset.univ.filter (fun i : Fin n =>
        j < i ∧ (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j)).card := by
  have hcs := canonicalZipTree_spec hx r
  have hsub_o : (subtreeAt (x j) (canonicalZipTree x r)).BSTOrdered :=
    bstOrdered_subtreeAt hcs.1 (x j)
  rcases subtreeAt_canonicalZipTreeSub hx r 0 n le_rfl (Nat.zero_le _) j.2 with
    ⟨lo', hi', _, _, _, _, hsub, _, _, _, _⟩
  have hnodup : (rightSpineKeysAt (x j) (canonicalZipTree x r)).Nodup := by
    rw [rightSpineKeysAt, canonicalZipTree, hsub]
    rw [canonicalZipTree, hsub, bstOrdered_node_iff] at hsub_o
    exact leftmostPath_nodup hsub_o.2.1
  rw [← List.toFinset_card_of_nodup hnodup]
  let S := Finset.univ.filter (fun i : Fin n =>
    j < i ∧ (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j)
  have heq : (rightSpineKeysAt (x j) (canonicalZipTree x r)).toFinset = S.image x := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hyk : y ∈ (canonicalZipTreeSub x r (j.1 + 1) hi' (by omega)).keys := by
        rw [rightSpineKeysAt, canonicalZipTree, hsub] at hy
        exact mem_keys_of_mem_leftmostPath hy
      rw [keys_canonicalZipTreeSub] at hyk
      rcases Finset.mem_image.mp hyk with ⟨i, hi', rfl⟩
      have hji : j < i := Fin.mk_lt_mk.mpr (by have := (Finset.mem_filter.mp hi').2.1; omega)
      exact ⟨i, ⟨hji, (mem_rightSpineKeysAt_canonical_iff hx r hji).mp hy⟩, rfl⟩
    · rintro ⟨i, ⟨hji, hcond⟩, rfl⟩
      exact (mem_rightSpineKeysAt_canonical_iff hx r hji).mpr hcond
  rw [heq, Finset.card_image_of_injective _ hx.injective]

end CanonicalConstruction

end Papers.arxiv_2004_03206
