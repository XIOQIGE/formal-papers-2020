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

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Static Segment Trees and Elementary Intervals

This module formalizes Section 2.2 (`main.tex:427-493`) of Lukas Barth and Dorothea Wagner,
*Zipping Segment Trees* (`arXiv:2004.03206`, SEA 2020): elementary intervals induced by
ordered endpoints, static segment trees, and the theorem that every static segment tree
satisfies the exact-once weak segment tree property (`main.tex:485-493`).

## Main definitions

* `elementaryInterval`: the `2m + 1` elementary intervals
  `(-∞, x_1), [x_1, x_1], (x_1, x_2), ..., [x_m, x_m], (x_m, ∞)` (`main.tex:442`).
* `StaticSegTree`: full binary tree whose leaves carry sets and whose internal nodes carry
  the union (`span`) of their descendant leaves (`main.tex:444-460`).
* `StaticSegTree.canonicalPathCount`: number of nodes along a query's search path carrying
  the canonical segment-tree annotation for an interval `I` (`main.tex:462-464`).
* `StaticSegTree.ofNonemptyList`: balanced binary tree builder over any nonempty list of sets.

## Main results

* `elementaryInterval_pairwise_disjoint`, `iUnion_elementaryInterval`: elementary intervals
  partition `Set.univ`.
* `elementaryInterval_subset_or_disjoint_Icc`: every closed interval `[x_i, x_j]` is resolved
  by the elementary intervals.
* `StaticSegTree.canonicalPathCount_weak_property`: static segment trees satisfy the
  exact-once weak segment tree property (`main.tex:485-493`).
* `staticSegTree_figure1_witness`: non-degenerate 3-interval witness matching Figure 1
  (`dsts:fig:segtree`, `main.tex:449-478`).
-/

public section

namespace Papers.arxiv_2004_03206

section ElementaryIntervals

variable {α : Type*} [LinearOrder α]

/-- The `2m + 1` elementary intervals induced by `m` strictly increasing endpoints
`xs : Fin m → α` (`main.tex:441-444`):
- `0` maps to `(-∞, x_0)` (or `Set.univ` when `m = 0`),
- odd index `2i + 1` maps to `[x_i, x_i] = {x_i}`,
- interior even index `2(i + 1)` (with `i + 1 < m`) maps to `(x_i, x_{i+1})`,
- last even index `2m` (when `m > 0`) maps to `(x_{m-1}, ∞)`. -/
@[expose] def elementaryInterval {m : ℕ} (xs : Fin m → α) (k : Fin (2 * m + 1)) : Set α :=
  if h0 : m = 0 then Set.univ
  else if hodd : k.1 % 2 = 1 then
    Set.Icc (xs ⟨k.1 / 2, by omega⟩) (xs ⟨k.1 / 2, by omega⟩)
  else if hk0 : k.1 = 0 then
    Set.Iio (xs ⟨0, by omega⟩)
  else if hkm : k.1 = 2 * m then
    Set.Ioi (xs ⟨m - 1, by omega⟩)
  else
    Set.Ioo (xs ⟨k.1 / 2 - 1, by omega⟩) (xs ⟨k.1 / 2, by omega⟩)

/-- Upper comparison bound: every point in `elementaryInterval xs k` lies strictly left of
every point in `elementaryInterval xs l` whenever `k < l` and `xs` is strictly increasing. -/
theorem elementaryInterval_lt_of_lt {m : ℕ} {xs : Fin m → α} (hxs : StrictMono xs)
    {k l : Fin (2 * m + 1)} (hkl : k < l) {x y : α}
    (hx : x ∈ elementaryInterval xs k) (hy : y ∈ elementaryInterval xs l) : x < y := by
  have hlt : k.1 < l.1 := hkl
  have hm : m ≠ 0 := by omega
  unfold elementaryInterval at hx hy
  simp only [hm, ↓reduceDIte] at hx hy
  by_cases hko : k.1 % 2 = 1
  · simp only [hko, ↓reduceDIte, Set.mem_Icc] at hx
    have hxeq : x = xs ⟨k.1 / 2, by omega⟩ := le_antisymm hx.2 hx.1
    rw [hxeq]
    by_cases hlo : l.1 % 2 = 1
    · simp only [hlo, ↓reduceDIte, Set.mem_Icc] at hy
      have hyeq : y = xs ⟨l.1 / 2, by omega⟩ := le_antisymm hy.2 hy.1
      rw [hyeq]
      exact hxs (show (⟨k.1 / 2, by omega⟩ : Fin m) < ⟨l.1 / 2, by omega⟩ by
        exact Fin.mk_lt_mk.mpr (by omega))
    · simp only [hlo, ↓reduceDIte] at hy
      have hl0 : l.1 ≠ 0 := by omega
      simp only [hl0, ↓reduceDIte] at hy
      by_cases hlm : l.1 = 2 * m
      · simp only [hlm, ↓reduceDIte, Set.mem_Ioi] at hy
        exact lt_of_le_of_lt
          (hxs.monotone (show (⟨k.1 / 2, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))) hy
      · simp only [hlm, ↓reduceDIte, Set.mem_Ioo] at hy
        exact lt_of_le_of_lt
          (hxs.monotone (show (⟨k.1 / 2, by omega⟩ : Fin m) ≤ ⟨l.1 / 2 - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))) hy.1
  · simp only [hko, ↓reduceDIte] at hx
    have hk_not_last : k.1 ≠ 2 * m := by omega
    have hx_lt : x < xs ⟨k.1 / 2, by omega⟩ := by
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceDIte, Set.mem_Iio] at hx
        simpa [hk0] using hx
      · simp only [hk0, hk_not_last, ↓reduceDIte, Set.mem_Ioo] at hx
        exact hx.2
    by_cases hlo : l.1 % 2 = 1
    · simp only [hlo, ↓reduceDIte, Set.mem_Icc] at hy
      have hyeq : y = xs ⟨l.1 / 2, by omega⟩ := le_antisymm hy.2 hy.1
      rw [hyeq]
      exact lt_of_lt_of_le hx_lt
        (hxs.monotone (show (⟨k.1 / 2, by omega⟩ : Fin m) ≤ ⟨l.1 / 2, by omega⟩ by
          exact Fin.mk_le_mk.mpr (by omega)))
    · simp only [hlo, ↓reduceDIte] at hy
      have hl0 : l.1 ≠ 0 := by omega
      simp only [hl0, ↓reduceDIte] at hy
      by_cases hlm : l.1 = 2 * m
      · simp only [hlm, ↓reduceDIte, Set.mem_Ioi] at hy
        exact lt_trans hx_lt (lt_of_le_of_lt
          (hxs.monotone (show (⟨k.1 / 2, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))) hy)
      · simp only [hlm, ↓reduceDIte, Set.mem_Ioo] at hy
        exact lt_trans hx_lt (lt_of_le_of_lt
          (hxs.monotone (show (⟨k.1 / 2, by omega⟩ : Fin m) ≤ ⟨l.1 / 2 - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))) hy.1)

/-- Elementary intervals are pairwise disjoint (`main.tex:441-444`). -/
theorem elementaryInterval_pairwise_disjoint {m : ℕ} {xs : Fin m → α} (hxs : StrictMono xs) :
    Pairwise (fun k l : Fin (2 * m + 1) =>
      Disjoint (elementaryInterval xs k) (elementaryInterval xs l)) := by
  intro k l hne
  rw [Set.disjoint_left]
  intro x hxk hxl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl x (elementaryInterval_lt_of_lt hxs hlt hxk hxl)
  · exact lt_irrefl x (elementaryInterval_lt_of_lt hxs hgt hxl hxk)

/-- Every point `x : α` lies in some elementary interval (`main.tex:441-444`). -/
theorem exists_mem_elementaryInterval {m : ℕ} (xs : Fin m → α) (x : α) :
    ∃ k : Fin (2 * m + 1), x ∈ elementaryInterval xs k := by
  classical
  by_cases hm : m = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [elementaryInterval, hm]
  · by_cases hlt0 : x < xs ⟨0, by omega⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [elementaryInterval, hm, hlt0]
    · by_cases hgtlast : xs ⟨m - 1, by omega⟩ < x
      · refine ⟨⟨2 * m, by omega⟩, ?_⟩
        have hne0 : 2 * m ≠ 0 := by omega
        simp [elementaryInterval, hm, hne0, hgtlast]
      · have hex : ∃ j : ℕ, ∃ hj : j < m, x ≤ xs ⟨j, hj⟩ :=
          ⟨m - 1, by omega, le_of_not_gt hgtlast⟩
        let j := Nat.find hex
        have hj_spec : ∃ hj : j < m, x ≤ xs ⟨j, hj⟩ := Nat.find_spec hex
        rcases hj_spec with ⟨hj_lt, hj_le⟩
        by_cases heq : x = xs ⟨j, hj_lt⟩
        · refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
          have hodd : (2 * j + 1) % 2 = 1 := by omega
          have hdiv : (2 * j + 1) / 2 = j := by omega
          unfold elementaryInterval
          simp only [hm, hodd, ↓reduceDIte, Set.mem_Icc]
          exact ⟨by simpa [hdiv] using le_of_eq heq.symm, by simpa [hdiv] using le_of_eq heq⟩
        · have hxlt : x < xs ⟨j, hj_lt⟩ := lt_of_le_of_ne hj_le heq
          have hj_pos : 0 < j := by
            by_contra hj0
            have hj_eq : j = 0 := by omega
            have : xs ⟨j, hj_lt⟩ = xs ⟨0, by omega⟩ := congrArg xs (Fin.ext hj_eq)
            exact hlt0 (this ▸ hxlt)
          have hprev : xs ⟨j - 1, by omega⟩ < x := by
            have hnot := Nat.find_min hex (show j - 1 < j by omega)
            push Not at hnot
            exact hnot (by omega)
          refine ⟨⟨2 * j, by omega⟩, ?_⟩
          have heven : ¬ (2 * j) % 2 = 1 := by omega
          have hne0 : 2 * j ≠ 0 := by omega
          have hnem : 2 * j ≠ 2 * m := by omega
          have hdiv : 2 * j / 2 = j := by omega
          unfold elementaryInterval
          simp only [hm, heven, hne0, hnem, ↓reduceDIte, Set.mem_Ioo]
          exact ⟨by simpa [hdiv] using hprev, by simpa [hdiv] using hxlt⟩

/-- The union of all `2m + 1` elementary intervals is `Set.univ`. -/
theorem iUnion_elementaryInterval {m : ℕ} (xs : Fin m → α) :
    (⋃ k : Fin (2 * m + 1), elementaryInterval xs k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_elementaryInterval xs x

/-- Every elementary interval is either contained in `[x_i, x_j]` or disjoint from it
(`main.tex:441-467`). -/
theorem elementaryInterval_subset_or_disjoint_Icc {m : ℕ} {xs : Fin m → α} (hxs : StrictMono xs)
    (i j : Fin m) (k : Fin (2 * m + 1)) :
    elementaryInterval xs k ⊆ Set.Icc (xs i) (xs j) ∨
      Disjoint (elementaryInterval xs k) (Set.Icc (xs i) (xs j)) := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.2)
  have hmem_pt : ∀ idx : Fin m,
      xs idx ∈ elementaryInterval xs ⟨2 * idx.1 + 1, by omega⟩ := by
    intro idx
    unfold elementaryInterval
    have hodd : (2 * idx.1 + 1) % 2 = 1 := by omega
    have hdiv : (2 * idx.1 + 1) / 2 = idx.1 := by omega
    simp only [hm, hodd, ↓reduceDIte, Set.mem_Icc]
    exact ⟨by simp [hdiv], by simp [hdiv]⟩
  by_cases hlt : k.1 < 2 * i.1 + 1
  · right
    rw [Set.disjoint_left]
    intro x hxk hxI
    have hxlt : x < xs i :=
      elementaryInterval_lt_of_lt hxs (Fin.mk_lt_mk.mpr hlt) hxk (hmem_pt i)
    exact not_lt_of_ge hxI.1 hxlt
  · by_cases hgt : 2 * j.1 + 1 < k.1
    · right
      rw [Set.disjoint_left]
      intro x hxk hxI
      have hxgt : xs j < x :=
        elementaryInterval_lt_of_lt hxs (Fin.mk_lt_mk.mpr hgt) (hmem_pt j) hxk
      exact not_lt_of_ge hxI.2 hxgt
    · left
      intro x hxk
      have hlo : 2 * i.1 + 1 ≤ k.1 := by omega
      have hhi : k.1 ≤ 2 * j.1 + 1 := by omega
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hlo with heq | hlt'
        · have hk_eq : k = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext heq.symm
          rw [hk_eq] at hxk
          unfold elementaryInterval at hxk
          have hodd : (2 * i.1 + 1) % 2 = 1 := by omega
          have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
          simp only [hm, hodd, ↓reduceDIte, Set.mem_Icc] at hxk
          simpa [hdiv] using hxk.1
        · exact le_of_lt (elementaryInterval_lt_of_lt hxs (Fin.mk_lt_mk.mpr hlt') (hmem_pt i) hxk)
      · rcases eq_or_lt_of_le hhi with heq | hlt'
        · have hk_eq : k = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext heq
          rw [hk_eq] at hxk
          unfold elementaryInterval at hxk
          have hodd : (2 * j.1 + 1) % 2 = 1 := by omega
          have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
          simp only [hm, hodd, ↓reduceDIte, Set.mem_Icc] at hxk
          simpa [hdiv] using hxk.2
        · exact le_of_lt (elementaryInterval_lt_of_lt hxs (Fin.mk_lt_mk.mpr hlt') hxk (hmem_pt j))

end ElementaryIntervals

section StaticTree

/-- Static segment tree whose leaves hold elementary intervals and whose inner nodes represent
the union of their descendant leaf intervals (`main.tex:444-468`). -/
inductive StaticSegTree (α : Type*) where
  | leaf (interval : Set α) : StaticSegTree α
  | inner (left right : StaticSegTree α) : StaticSegTree α

namespace StaticSegTree

variable {α : Type*}

/-- Associated interval of a node: the union of all leaf intervals in its subtree
(`main.tex:457-460`). -/
@[expose] def span : StaticSegTree α → Set α
  | .leaf S => S
  | .inner l r => l.span ∪ r.span

/-- Structural disjointness invariant: every internal node splits into disjoint left and right
subtrees. -/
@[expose] def DisjointLeaves : StaticSegTree α → Prop
  | .leaf _ => True
  | .inner l r => DisjointLeaves l ∧ DisjointLeaves r ∧ Disjoint l.span r.span

/-- Every leaf interval in `t` is either contained in `I` or disjoint from `I`. -/
@[expose] def LeavesResolved (I : Set α) : StaticSegTree α → Prop
  | .leaf S => S ⊆ I ∨ Disjoint S I
  | .inner l r => LeavesResolved I l ∧ LeavesResolved I r

/-- Number of nodes along the root-to-leaf search path for `q` carrying the canonical
segment-tree annotation for interval `I` (`main.tex:462-464`): a node `v` is annotated iff
`v.span ⊆ I` while its parent's span is not contained in `I` (tracked via `parentContained`). -/
noncomputable def canonicalPathCount (I : Set α) (q : α) (parentContained : Prop) :
    StaticSegTree α → ℕ
  | .leaf S =>
      let _ := Classical.dec (S ⊆ I ∧ ¬ parentContained)
      if S ⊆ I ∧ ¬ parentContained then 1 else 0
  | .inner l r =>
      let _ := Classical.dec ((l.span ∪ r.span) ⊆ I ∧ ¬ parentContained)
      let _ := Classical.dec (q ∈ l.span)
      (if (l.span ∪ r.span) ⊆ I ∧ ¬ parentContained then 1 else 0) +
      (if q ∈ l.span then canonicalPathCount I q ((l.span ∪ r.span) ⊆ I) l
        else canonicalPathCount I q ((l.span ∪ r.span) ⊆ I) r)

private theorem canonicalPathCount_aux {t : StaticSegTree α} {I : Set α} {q : α}
    {parentContained : Prop}
    (hd : DisjointLeaves t) (hr : LeavesResolved I t) (hq : q ∈ t.span)
    (hpar : parentContained → t.span ⊆ I) :
    canonicalPathCount I q parentContained t =
      let _ := Classical.dec (q ∈ I ∧ ¬ parentContained)
      if q ∈ I ∧ ¬ parentContained then 1 else 0 := by
  classical
  induction t generalizing parentContained with
  | leaf S =>
    simp only [canonicalPathCount]
    rcases hr with hsub | hdisj
    · have hqI : q ∈ I := hsub hq
      by_cases hp : parentContained <;> simp [hsub, hqI, hp]
    · have hqNotI : q ∉ I := Set.disjoint_left.mp hdisj hq
      have hnotSub : ¬ S ⊆ I := fun hsub => hqNotI (hsub hq)
      simp [hnotSub, hqNotI]
  | inner l r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rcases hr with ⟨hrl, hrr⟩
    simp only [canonicalPathCount]
    by_cases hsub : (l.span ∪ r.span) ⊆ I
    · have hsubL : l.span ⊆ I := Set.Subset.trans Set.subset_union_left hsub
      have hsubR : r.span ⊆ I := Set.Subset.trans Set.subset_union_right hsub
      have hqI : q ∈ I := hsub hq
      by_cases hql : q ∈ l.span
      · have ih := ihl (parentContained := (l.span ∪ r.span) ⊆ I) hdl hrl hql (fun _ => hsubL)
        simp only [hql, ↓reduceIte]
        rw [ih]
        by_cases hp : parentContained <;> simp [hsub, hp, hqI]
      · have hqr : q ∈ r.span := hq.resolve_left hql
        have ih := ihr (parentContained := (l.span ∪ r.span) ⊆ I) hdr hrr hqr (fun _ => hsubR)
        simp only [hql, ↓reduceIte]
        rw [ih]
        by_cases hp : parentContained <;> simp [hsub, hp, hqI]
    · have hnotp : ¬ parentContained := fun hp => hsub (hpar hp)
      by_cases hql : q ∈ l.span
      · have ih := ihl (parentContained := (l.span ∪ r.span) ⊆ I) hdl hrl hql
          (fun h => (hsub h).elim)
        simp only [hql, ↓reduceIte]
        rw [ih]
        simp [hsub, hnotp]
      · have hqr : q ∈ r.span := hq.resolve_left hql
        have ih := ihr (parentContained := (l.span ∪ r.span) ⊆ I) hdr hrr hqr
          (fun h => (hsub h).elim)
        simp only [hql, ↓reduceIte]
        rw [ih]
        simp [hsub, hnotp]

/-- **Static segment trees satisfy the weak segment tree property (`main.tex:485-493`)**:
for any valid static segment tree resolving `I` and any query point `q ∈ t.span`, the
root-to-leaf search path for `q` contains **exactly one** node canonically annotated with `I`
if `q ∈ I`, and **zero** annotated nodes if `q ∉ I`. -/
theorem canonicalPathCount_weak_property {t : StaticSegTree α} {I : Set α} {q : α}
    (hd : DisjointLeaves t) (hr : LeavesResolved I t) (hq : q ∈ t.span) :
    (q ∈ I → canonicalPathCount I q False t = 1) ∧
    (q ∉ I → canonicalPathCount I q False t = 0) := by
  have h := canonicalPathCount_aux hd hr hq (fun hf => False.elim hf)
  classical
  constructor
  · intro hqI; simp [h, hqI]
  · intro hqNotI; simp [h, hqNotI]

/-- Build a static segment tree by folding a nonempty list of leaf sets into a binary tree. -/
@[expose] def ofNonemptyList : (l : List (Set α)) → l ≠ [] → StaticSegTree α
  | [S], _ => .leaf S
  | S :: T :: rest, _ => .inner (.leaf S) (ofNonemptyList (T :: rest) (by simp))

/-- The span of `ofNonemptyList l hne` is the union of all sets in `l`. -/
theorem span_ofNonemptyList (l : List (Set α)) (hne : l ≠ []) :
    (ofNonemptyList l hne).span = ⋃ S ∈ l, S := by
  match l with
  | [] => exact (hne rfl).elim
  | [S] => simp [ofNonemptyList, span]
  | S :: T :: rest =>
    rw [ofNonemptyList, span, span_ofNonemptyList (T :: rest) (by simp)]
    ext x
    simp [span]

/-- `ofNonemptyList` preserves pairwise disjointness of leaves. -/
theorem disjointLeaves_ofNonemptyList (l : List (Set α)) (hne : l ≠ [])
    (hdisj : l.Pairwise Disjoint) :
    DisjointLeaves (ofNonemptyList l hne) := by
  match l with
  | [] => exact (hne rfl).elim
  | [S] => simp [ofNonemptyList, DisjointLeaves]
  | S :: T :: rest =>
    rw [List.pairwise_cons] at hdisj
    refine ⟨trivial, disjointLeaves_ofNonemptyList (T :: rest) (by simp) hdisj.2, ?_⟩
    rw [span, span_ofNonemptyList (T :: rest) (by simp)]
    rw [Set.disjoint_iUnion₂_right]
    exact fun U hU => hdisj.1 U hU

/-- `ofNonemptyList` preserves `LeavesResolved`. -/
theorem leavesResolved_ofNonemptyList {I : Set α} (l : List (Set α)) (hne : l ≠ [])
    (hres : ∀ S ∈ l, S ⊆ I ∨ Disjoint S I) :
    LeavesResolved I (ofNonemptyList l hne) := by
  match l with
  | [] => exact (hne rfl).elim
  | [S] =>
    exact hres S (by simp)
  | S :: T :: rest =>
    exact ⟨hres S (by simp),
      leavesResolved_ofNonemptyList (T :: rest) (by simp)
        (fun U hU => hres U (List.mem_cons_of_mem S hU))⟩

/-- Static segment tree built over the `2m + 1` elementary intervals of strictly increasing
endpoints `xs : Fin m → α` (`main.tex:444-468`). -/
@[expose] def ofEndpoints [LinearOrder α] {m : ℕ} (xs : Fin m → α) : StaticSegTree α :=
  ofNonemptyList (List.ofFn (elementaryInterval xs)) (by simp)

/-- Every static segment tree built over `xs` covers `Set.univ` with pairwise disjoint leaves
and satisfies the weak segment tree property for every closed interval `[xs i, xs j]`. -/
theorem ofEndpoints_weak_property [LinearOrder α] {m : ℕ} {xs : Fin m → α}
    (hxs : StrictMono xs) (i j : Fin m) (q : α) :
    (q ∈ Set.Icc (xs i) (xs j) →
      canonicalPathCount (Set.Icc (xs i) (xs j)) q False (ofEndpoints xs) = 1) ∧
    (q ∉ Set.Icc (xs i) (xs j) →
      canonicalPathCount (Set.Icc (xs i) (xs j)) q False (ofEndpoints xs) = 0) := by
  have hd : DisjointLeaves (ofEndpoints xs) := by
    refine disjointLeaves_ofNonemptyList _ _ ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact elementaryInterval_pairwise_disjoint hxs
      (Fin.ne_of_val_ne (Nat.ne_of_lt hab))
  have hr : LeavesResolved (Set.Icc (xs i) (xs j)) (ofEndpoints xs) := by
    refine leavesResolved_ofNonemptyList _ _ ?_
    intro S hS
    rw [List.mem_ofFn] at hS
    rcases hS with ⟨k, rfl⟩
    exact elementaryInterval_subset_or_disjoint_Icc hxs i j k
  have hspan : (ofEndpoints xs).span = Set.univ := by
    rw [ofEndpoints, span_ofNonemptyList]
    ext x
    simp only [Set.mem_iUnion, List.mem_ofFn, Set.mem_univ, iff_true]
    rcases exists_mem_elementaryInterval xs x with ⟨k, hk⟩
    exact ⟨elementaryInterval xs k, ⟨k, rfl⟩, hk⟩
  exact canonicalPathCount_weak_property hd hr (by rw [hspan]; trivial)

end StaticSegTree

/-- Concrete 3-interval witness matching Figure 1 (`dsts:fig:segtree`, `main.tex:449-478`):
6 distinct endpoints `x_1 < ... < x_6` (`1 < 2 < 3 < 4 < 5 < 6`), interval `B = [x_2, x_4]`,
and queries inside (`q = 3`) and outside (`q = 5`) `B`. -/
theorem staticSegTree_figure1_witness :
    let xs : Fin 6 → ℤ := fun k => (k.1 : ℤ) + 1
    let T := StaticSegTree.ofEndpoints xs
    let B : Set ℤ := Set.Icc (xs ⟨1, by omega⟩) (xs ⟨3, by omega⟩)
    StaticSegTree.canonicalPathCount B 3 False T = 1 ∧
    StaticSegTree.canonicalPathCount B 5 False T = 0 := by
  dsimp only
  let xs : Fin 6 → ℤ := fun k => (k.1 : ℤ) + 1
  have hxs : StrictMono xs := by
    intro a b hab
    change (a.1 : ℤ) + 1 < (b.1 : ℤ) + 1
    have : a.1 < b.1 := hab
    omega
  refine ⟨(StaticSegTree.ofEndpoints_weak_property hxs ⟨1, by omega⟩ ⟨3, by omega⟩ 3).1 ?_,
    (StaticSegTree.ofEndpoints_weak_property hxs ⟨1, by omega⟩ ⟨3, by omega⟩ 5).2 ?_⟩
  · change (2 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 4; omega
  · change ¬ ((2 : ℤ) ≤ 5 ∧ (5 : ℤ) ≤ 4); omega

end StaticTree

end Papers.arxiv_2004_03206
