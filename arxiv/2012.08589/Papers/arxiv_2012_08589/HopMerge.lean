module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Tedja, "Sorting Lists with Equal
   Keys Using Mergesort in Linear Time", arXiv:2012.08589, https://arxiv.org/abs/2012.08589.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2012_08589.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Hop-Pointer Linked-List Merge and Lemma 5.1 (Section 5 & Appendix A, Algorithm 3)

This module formalizes hop-pointer merging from Section 5 (`main.tex:76-103`) and Appendix A
(, `main.tex:314-360`) of Albert Tedja, *Sorting Lists with Equal Keys Using
Mergesort in Linear Time* (`arXiv:2012.08589`).

## Main definitions

- `segMerge`: pure functional segment-level merge on `List (HopSegment n)`.
- `hopMergeLoop`: exact `while` loop of Algorithm 3 (`main.tex:333-355`) operating in-place on
  `LinkState n` inside `TimeM StepCost`.
- `hopMergeLiteral`: literal Algorithm 3 (`main.tex:318-358`) using `a.value ≤ b.value` in the
  initial head selection (`main.tex:324-330`).
- `hopMerge`: repaired Algorithm 3 using the same three-way `< / > / =` branch at the head
  selection as in the loop body (`main.tex:334-350`), splicing equal-key head segments.

## Main results

- `hopMerge_spec` & `lemma_5_1_merge_cost`: full specification of repaired Algorithm 3,
  establishing preservation of `RepStrictHopChain`, key-stability, frame invariance outside
  `L₁ ++ L₂`, and Lemma 5.1 (, `main.tex:89-96`): merging two sorted strict
  hop-lists with `p` and `q` distinct keys takes at most `p + q - 1` key comparisons and
  `≤ p + q` elementary steps (`O(p + q)`).
- `lemma_5_1_merge_isBigO`: asymptotic `Asymptotics.IsBigO` formulation of Lemma 5.1 (`O(p + q)`)
  directly on the actual `hopMerge` execution cost.
- `distinctKeyCount_hopMerge_le`: distinct keys `k` of `L₃ = merge(L₁, L₂)` satisfy `k ≤ p + q`
  (`main.tex:98`).
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Helper lemmas for `NextChainTo` -/

/-- If `st'` agrees with `st` on the `next` pointer of every node of `L` except possibly its
last node, then `L` still forms a `NextChainTo` in `st'` ending at `st'.next (L.getLast hne)`. -/
theorem NextChainTo.congr_init {n : ℕ} {st st' : LinkState n} {hd t : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st hd t L) (hne : L ≠ [])
    (heq : ∀ i ∈ L, i ≠ L.getLast hne → st'.next i = st.next i) :
    NextChainTo st' hd (st'.next (L.getLast hne)) L := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons u t rest hu _ ih =>
    cases rest with
    | nil =>
      exact .cons u (st'.next u) [] hu (.nil _)
    | cons v vs =>
      have hne' : v :: vs ≠ [] := List.cons_ne_nil v vs
      have hlast_eq : (u :: v :: vs).getLast hne = (v :: vs).getLast hne' := rfl
      have hu_ne : u ≠ (u :: v :: vs).getLast hne := by
        intro hEq
        exact hu (hEq ▸ List.getLast_mem hne')
      have hnext_u : st'.next u = st.next u := heq u List.mem_cons_self hu_ne
      refine .cons u (st'.next ((u :: v :: vs).getLast hne)) (v :: vs) hu ?_
      rw [hnext_u, hlast_eq]
      exact ih hne' (fun i hi hne_i ↦ heq i (List.mem_cons_of_mem u hi) (by rwa [hlast_eq]))

/-- Uniqueness of the node list traced by an acyclic `NextChain`. -/
theorem NextChain.unique {n : ℕ} {st : LinkState n} {hd : Option (Fin n)}
    {L₁ L₂ : List (Fin n)} (h₁ : NextChain st hd L₁) (h₂ : NextChain st hd L₂) :
    L₁ = L₂ := by
  induction L₁ generalizing hd L₂ with
  | nil =>
    have hhd : hd = none := NextChainTo.nil_iff.mp h₁
    subst hhd
    cases L₂ with
    | nil => rfl
    | cons u rest => exact absurd (NextChainTo.head_eq h₂) (by simp)
  | cons u rest ih =>
    rcases NextChainTo.cons_iff.mp h₁ with ⟨rfl, _, hrest₁⟩
    cases L₂ with
    | nil => exact absurd (NextChainTo.nil_iff.mp h₂) (by simp)
    | cons v rest₂ =>
      rcases NextChainTo.cons_iff.mp h₂ with ⟨huv, _, hrest₂⟩
      cases huv
      exact congrArg (u :: ·) (ih hrest₁ hrest₂)

/-! ### Pure functional segment-list merge -/

/-- Pure segment-level merge of two sorted lists of hop segments, coalescing adjacent equal-key
segments with `HopSegment.append` (preserving left-before-right stability). -/
@[expose] def segMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    List (HopSegment n) → List (HopSegment n) → List (HopSegment n)
  | [], bs => bs
  | sa :: as, [] => sa :: as
  | sa :: as, sb :: bs =>
    if sa.segKey val key < sb.segKey val key then
      sa :: segMerge val key as (sb :: bs)
    else if sb.segKey val key < sa.segKey val key then
      sb :: segMerge val key (sa :: as) bs
    else
      sa.append sb :: segMerge val key as bs

@[simp] theorem segMerge_nil_left {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (bs : List (HopSegment n)) :
    segMerge val key [] bs = bs := by
  simp [segMerge]

@[simp] theorem segMerge_nil_right {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (as : List (HopSegment n)) :
    segMerge val key as [] = as := by
  cases as <;> simp [segMerge]

theorem segMerge_cons_cons_eq {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {sa sb : HopSegment n}
    (as bs : List (HopSegment n)) (heq : sa.segKey val key = sb.segKey val key) :
    segMerge val key (sa :: as) (sb :: bs) = sa.append sb :: segMerge val key as bs := by
  simp [segMerge, heq]

/-- Number of segments produced by `segMerge` is at most `as.length + bs.length` (`main.tex:98`). -/
theorem segMerge_length_le {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (as bs : List (HopSegment n)) :
    (segMerge val key as bs).length ≤ as.length + bs.length := by
  induction as generalizing bs with
  | nil => simp
  | cons sa as ih =>
    induction bs with
    | nil => simp
    | cons sb bs ihb =>
      simp only [segMerge]
      split_ifs
      · have := ih (sb :: bs); simp only [List.length_cons] at this ⊢; omega
      · simp only [List.length_cons] at ihb ⊢; omega
      · have := ih bs; simp only [List.length_cons] at this ⊢; omega

/-- Every segment key appearing in `segMerge as bs` comes from either `as` or `bs`. -/
theorem mem_segKey_segMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {as bs : List (HopSegment n)} {s : HopSegment n}
    (hs : s ∈ segMerge val key as bs) :
    (∃ t ∈ as, t.segKey val key = s.segKey val key) ∨
    (∃ t ∈ bs, t.segKey val key = s.segKey val key) := by
  induction as generalizing bs with
  | nil => exact Or.inr ⟨s, by simpa using hs, rfl⟩
  | cons sa as ih =>
    induction bs with
    | nil => exact Or.inl ⟨s, by simpa using hs, rfl⟩
    | cons sb bs ihb =>
      simp only [segMerge] at hs
      split_ifs at hs
      · rcases List.mem_cons.mp hs with h | hs'
        · exact Or.inl ⟨sa, List.mem_cons_self, h ▸ rfl⟩
        · rcases ih hs' with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
          · exact Or.inl ⟨t, List.mem_cons_of_mem sa ht, h⟩
          · exact Or.inr ⟨t, ht, h⟩
      · rcases List.mem_cons.mp hs with h | hs'
        · exact Or.inr ⟨sb, List.mem_cons_self, h ▸ rfl⟩
        · rcases ihb hs' with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
          · exact Or.inl ⟨t, ht, h⟩
          · exact Or.inr ⟨t, List.mem_cons_of_mem sb ht, h⟩
      · rcases List.mem_cons.mp hs with h | hs'
        · exact Or.inl ⟨sa, List.mem_cons_self, by rw [h]; rfl⟩
        · rcases ih hs' with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
          · exact Or.inl ⟨t, List.mem_cons_of_mem sa ht, h⟩
          · exact Or.inr ⟨t, List.mem_cons_of_mem sb ht, h⟩

/-- `segMerge` preserves strict key ordering (`Pairwise (<)`). -/
theorem segMerge_pairwise_lt {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {as bs : List (HopSegment n)}
    (ha : as.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key))
    (hb : bs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key)) :
    (segMerge val key as bs).Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key) := by
  induction as generalizing bs with
  | nil => simpa using hb
  | cons sa as ih =>
    induction bs with
    | nil => simpa using ha
    | cons sb bs ihb =>
      have ha_c := List.pairwise_cons.mp ha
      have hb_c := List.pairwise_cons.mp hb
      simp only [segMerge]
      by_cases hlt : sa.segKey val key < sb.segKey val key
      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ih ha_c.2 hb⟩
        intro s hs
        rcases mem_segKey_segMerge val key hs with ⟨t, ht, htk⟩ | ⟨t, ht, htk⟩
        · rw [← htk]; exact ha_c.1 t ht
        · rw [← htk]
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hlt
          · exact lt_trans hlt (hb_c.1 t ht')
      · by_cases hgt : sb.segKey val key < sa.segKey val key
        · simp only [hlt, hgt, ↓reduceIte, List.pairwise_cons]
          refine ⟨?_, ihb hb_c.2⟩
          intro s hs
          rcases mem_segKey_segMerge val key hs with ⟨t, ht, htk⟩ | ⟨t, ht, htk⟩
          · rw [← htk]
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hgt
            · exact lt_trans hgt (ha_c.1 t ht')
          · rw [← htk]; exact hb_c.1 t ht
        · have heq : sa.segKey val key = sb.segKey val key :=
            le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          simp only [hlt, hgt, ↓reduceIte, List.pairwise_cons]
          refine ⟨?_, ih ha_c.2 hb_c.2⟩
          intro s hs
          change sa.segKey val key < s.segKey val key
          rcases mem_segKey_segMerge val key hs with ⟨t, ht, htk⟩ | ⟨t, ht, htk⟩
          · rw [← htk]; exact ha_c.1 t ht
          · rw [← htk, heq]; exact hb_c.1 t ht

/-- Flattening `segMerge as bs` yields a permutation of `flattenSegs as ++ flattenSegs bs`. -/
theorem flattenSegs_segMerge_perm {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (as bs : List (HopSegment n)) :
    (flattenSegs (segMerge val key as bs)).Perm (flattenSegs as ++ flattenSegs bs) := by
  induction as generalizing bs with
  | nil => simp
  | cons sa as ih =>
    induction bs with
    | nil => simp
    | cons sb bs ihb =>
      simp only [segMerge]
      split_ifs
      · simp only [flattenSegs_cons, List.append_assoc]
        exact List.Perm.append_left sa.nodes (ih (sb :: bs))
      · simp only [flattenSegs_cons]
        have hstep : (sb.nodes ++ flattenSegs (segMerge val key (sa :: as) bs)).Perm
            (sb.nodes ++ ((sa.nodes ++ flattenSegs as) ++ flattenSegs bs)) :=
          List.Perm.append_left sb.nodes ihb
        have hswap : (sb.nodes ++ ((sa.nodes ++ flattenSegs as) ++ flattenSegs bs)).Perm
            ((sa.nodes ++ flattenSegs as) ++ (sb.nodes ++ flattenSegs bs)) := by
          have h1 := List.perm_append_comm (l₁ := sb.nodes) (l₂ := sa.nodes ++ flattenSegs as)
          rw [← List.append_assoc]
          exact (List.Perm.append_right (flattenSegs bs) h1).trans
            (by rw [List.append_assoc])
        exact hstep.trans hswap
      · simp only [flattenSegs_cons, HopSegment.append_nodes]
        have hstep : ((sa.nodes ++ sb.nodes) ++ flattenSegs (segMerge val key as bs)).Perm
            ((sa.nodes ++ sb.nodes) ++ (flattenSegs as ++ flattenSegs bs)) :=
          List.Perm.append_left (sa.nodes ++ sb.nodes) (ih bs)
        have hswap : ((sa.nodes ++ sb.nodes) ++ (flattenSegs as ++ flattenSegs bs)).Perm
            ((sa.nodes ++ flattenSegs as) ++ (sb.nodes ++ flattenSegs bs)) := by
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left sa.nodes ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right (flattenSegs bs)
            (List.perm_append_comm (l₁ := sb.nodes) (l₂ := flattenSegs as))
        exact hstep.trans hswap

/-- Key-stability of `segMerge`: for strictly key-ordered valid segment lists, merging preserves
the exact relative order of elements within every equal-key class (`main.tex:226`). -/
theorem filter_flattenSegs_segMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {st : LinkState n}
    {as bs : List (HopSegment n)}
    (ha_v : ∀ s ∈ as, s.Valid st val key) (hb_v : ∀ s ∈ bs, s.Valid st val key)
    (ha_pw : as.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key))
    (hb_pw : bs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key))
    (k : κ) :
    ((flattenSegs (segMerge val key as bs)).map val).filter (fun x ↦ decide (key x = k)) =
    (((flattenSegs as ++ flattenSegs bs).map val).filter (fun x ↦ decide (key x = k))) := by
  induction as generalizing bs with
  | nil => simp
  | cons sa as ih =>
    induction bs with
    | nil => simp
    | cons sb bs ihb =>
      have hsa_v := ha_v sa List.mem_cons_self
      have has_v : ∀ s ∈ as, s.Valid st val key := fun s hs ↦ ha_v s (List.mem_cons_of_mem sa hs)
      have hsb_v := hb_v sb List.mem_cons_self
      have hbs_v : ∀ s ∈ bs, s.Valid st val key := fun s hs ↦ hb_v s (List.mem_cons_of_mem sb hs)
      have ha_c := List.pairwise_cons.mp ha_pw
      have hb_c := List.pairwise_cons.mp hb_pw
      simp only [segMerge]
      by_cases hlt : sa.segKey val key < sb.segKey val key
      · simp only [hlt, ↓reduceIte, flattenSegs_cons, List.map_append, List.filter_append]
        rw [ih has_v hb_v ha_c.2 hb_pw]
        simp only [flattenSegs_cons, List.map_append, List.filter_append, List.append_assoc]
      · by_cases hgt : sb.segKey val key < sa.segKey val key
        · simp only [hlt, hgt, ↓reduceIte, flattenSegs_cons, List.map_append, List.filter_append]
          rw [ihb hbs_v hb_c.2]
          simp only [flattenSegs_cons, List.map_append, List.filter_append]
          by_cases hbk : sb.segKey val key = k
          · have hno : ((sa.nodes ++ flattenSegs as).map val).filter
                (fun x ↦ decide (key x = k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [List.mem_map, List.mem_append] at hx
              rcases hx with ⟨u, hu | hu, rfl⟩
              · have hkey : key (val u) = sa.segKey val key := hsa_v.key_eq hu
                have hne : key (val u) ≠ k := by rw [hkey, ← hbk]; exact ne_of_gt hgt
                simp [hne]
              · rw [mem_flattenSegs_iff] at hu
                rcases hu with ⟨t, ht, hut⟩
                have hkey : key (val u) = t.segKey val key := (has_v t ht).key_eq hut
                have hne : key (val u) ≠ k := by
                  rw [hkey, ← hbk]; exact ne_of_gt (lt_trans hgt (ha_c.1 t ht))
                simp [hne]
            simp only [List.map_append, List.filter_append] at hno ⊢
            rw [hno, List.nil_append, List.nil_append]
          · have hno_b : (sb.nodes.map val).filter (fun x ↦ decide (key x = k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [List.mem_map] at hx
              rcases hx with ⟨u, hu, rfl⟩
              have hkey : key (val u) = sb.segKey val key := hsb_v.key_eq hu
              simp [hkey, hbk]
            rw [hno_b, List.nil_append, List.nil_append]
        · have heq : sa.segKey val key = sb.segKey val key :=
            le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          simp only [hlt, hgt, ↓reduceIte, flattenSegs_cons, HopSegment.append_nodes,
            List.map_append, List.filter_append]
          rw [ih has_v hbs_v ha_c.2 hb_c.2]
          simp only [List.map_append, List.filter_append]
          by_cases hbk : sb.segKey val key = k
          · have hno_as : ((flattenSegs as).map val).filter (fun x ↦ decide (key x = k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [List.mem_map] at hx
              rcases hx with ⟨u, hu, rfl⟩
              rw [mem_flattenSegs_iff] at hu
              rcases hu with ⟨t, ht, hut⟩
              have hkey : key (val u) = t.segKey val key := (has_v t ht).key_eq hut
              have hne : key (val u) ≠ k := by
                rw [hkey, ← hbk, ← heq]; exact ne_of_gt (ha_c.1 t ht)
              simp [hne]
            rw [hno_as, List.nil_append, List.append_nil, List.append_assoc]
          · have hno_b : (sb.nodes.map val).filter (fun x ↦ decide (key x = k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [List.mem_map] at hx
              rcases hx with ⟨u, hu, rfl⟩
              have hkey : key (val u) = sb.segKey val key := hsb_v.key_eq hu
              simp [hkey, hbk]
            rw [hno_b, List.append_nil, List.nil_append, List.append_assoc]

/-! ### Algorithm 3: Hop-Pointer Merge (`main.tex:314-360`) -/

/-- Main `while` loop of Algorithm 3 (`main.tex:333-355`): advances segment-by-segment using
`hop` pointers (`a.hop.next`, `b.hop.next`), splicing equal-key segments in `O(1)` pointer
updates. -/
@[expose] def hopMergeLoop {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ℕ → LinkState n → Fin n → Option (Fin n) → Option (Fin n) → TimeM StepCost (LinkState n)
  | 0, st, _, _, _ => pure st
  | fuel + 1, st, p, a, b =>
    match a, b with
    | none, b => do
        StepCost.tickOp
        pure (st.setNext p b)
    | some ua, none => do
        StepCost.tickOp
        pure (st.setNext p (some ua))
    | some ua, some ub => do
        StepCost.tickCmp
        if key (val ua) < key (val ub) then
          let aEnd := st.hop ua
          let aNext := st.next aEnd
          let st' := st.setNext p (some ua)
          hopMergeLoop val key fuel st' aEnd aNext (some ub)
        else if key (val ub) < key (val ua) then
          let bEnd := st.hop ub
          let bNext := st.next bEnd
          let st' := st.setNext p (some ub)
          hopMergeLoop val key fuel st' bEnd (some ua) bNext
        else
          let aEnd := st.hop ua
          let bEnd := st.hop ub
          let tmp := st.next aEnd
          let bNext := st.next bEnd
          let st₁ := st.setNext p (some ua)
          let st₂ := st₁.setNext aEnd (some ub)
          let st₃ := st₂.setHop ua bEnd
          hopMergeLoop val key fuel st₃ bEnd tmp bNext

/-- Repaired Algorithm 3 (, `main.tex:318-358` with three-way `< / > / =`
at lines 324–330): splices equal-key head segments so the maximal hop-pointer segment invariant
(`main.tex:77`) is preserved across all merges. -/
@[expose] def hopMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n)
    (a b : Option (Fin n)) : TimeM StepCost (Option (Fin n) × LinkState n) :=
  match a, b with
  | none, b => pure (b, st)
  | some ua, none => pure (some ua, st)
  | some ua, some ub => do
      StepCost.tickCmp
      if key (val ua) < key (val ub) then
        let aEnd := st.hop ua
        let st' ← hopMergeLoop val key n st aEnd (st.next aEnd) (some ub)
        pure (some ua, st')
      else if key (val ub) < key (val ua) then
        let bEnd := st.hop ub
        let st' ← hopMergeLoop val key n st bEnd (some ua) (st.next bEnd)
        pure (some ub, st')
      else
        let aEnd := st.hop ua
        let bEnd := st.hop ub
        let tmp := st.next aEnd
        let bNext := st.next bEnd
        let st₁ := st.setNext aEnd (some ub)
        let st₂ := st₁.setHop ua bEnd
        let st' ← hopMergeLoop val key n st₂ bEnd tmp bNext
        pure (some ua, st')

/-- Literal Algorithm 3 (, `main.tex:318-358` verbatim): uses
`a.value ≤ b.value` at lines 324–330 without merging equal-key head segments. -/
@[expose] def hopMergeLiteral {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n)
    (a b : Option (Fin n)) : TimeM StepCost (Option (Fin n) × LinkState n) :=
  match a, b with
  | none, b => pure (b, st)
  | some ua, none => pure (some ua, st)
  | some ua, some ub => do
      StepCost.tickCmp
      if key (val ua) ≤ key (val ub) then
        let aEnd := st.hop ua
        let st' ← hopMergeLoop val key n st aEnd (st.next aEnd) (some ub)
        pure (some ua, st')
      else
        let bEnd := st.hop ub
        let st' ← hopMergeLoop val key n st bEnd (some ua) (st.next bEnd)
        pure (some ub, st')

theorem hopMergeLoop_succ_none_left {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (f : ℕ) (st : LinkState n) (p : Fin n) (b : Option (Fin n)) :
    hopMergeLoop val key (f + 1) st p none b = (do
      StepCost.tickOp
      pure (st.setNext p b)) := rfl

theorem hopMergeLoop_succ_some_some_eq {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (f : ℕ) (st : LinkState n) (p ua ub : Fin n)
    (heq : key (val ua) = key (val ub)) :
    hopMergeLoop val key (f + 1) st p (some ua) (some ub) = (do
      StepCost.tickCmp
      let aEnd := st.hop ua
      let bEnd := st.hop ub
      let tmp := st.next aEnd
      let bNext := st.next bEnd
      let st₁ := st.setNext p (some ua)
      let st₂ := st₁.setNext aEnd (some ub)
      let st₃ := st₂.setHop ua bEnd
      hopMergeLoop val key f st₃ bEnd tmp bNext) := by
  simp [hopMergeLoop, heq]

theorem hopMergeLiteral_some_some_le {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n) (ua ub : Fin n)
    (hle : key (val ua) ≤ key (val ub)) :
    hopMergeLiteral val key st (some ua) (some ub) = (do
      StepCost.tickCmp
      let aEnd := st.hop ua
      let st' ← hopMergeLoop val key n st aEnd (st.next aEnd) (some ub)
      pure (some ua, st')) := by
  simp [hopMergeLiteral, hle]

/-! ### Exact loop invariant for `hopMergeLoop` -/

/-- Exact specification of `hopMergeLoop`: refines `segMerge` on any pair of disjoint weak
hop-chains, modifies only `p :: (L₁ ++ L₂)` (and never modifies `st.hop p`), preserves validity
of every output segment, and performs at most `as.length + bs.length - 1` comparisons. -/
theorem hopMergeLoop_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ∀ (fuel : ℕ) (st : LinkState n) (p : Fin n)
      (a b : Option (Fin n)) (as bs : List (HopSegment n)),
      RepWeakHopChain st val key a as →
      RepWeakHopChain st val key b bs →
      List.Disjoint (flattenSegs as) (flattenSegs bs) →
      p ∉ flattenSegs as →
      p ∉ flattenSegs bs →
      as.length + bs.length < fuel →
      let res := hopMergeLoop val key fuel st p a b
      let M := segMerge val key as bs
      NextChain res.ret (some p) (p :: flattenSegs M) ∧
      (∀ s ∈ M, s.Valid res.ret val key) ∧
      st.ModifiesOnly res.ret (p :: (flattenSegs as ++ flattenSegs bs)) ∧
      res.ret.hop p = st.hop p ∧
      res.time.comparisons ≤ as.length + bs.length - 1 ∧
      res.time.steps = res.time.comparisons + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ f ih =>
    intro st p a b as bs hA hB hdisj hpA hpB hfuel
    cases as with
    | nil =>
      have ha : a = none := NextChainTo.nil_iff.mp hA.nextChain
      subst ha
      dsimp only
      simp only [hopMergeLoop, segMerge_nil_left, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_pure, StepCost.time_tickOp, add_zero, StepCost.op_comparisons,
        StepCost.op_steps, List.length_nil, zero_add]
      have hagB : st.AgreeOn (st.setNext p b) (flattenSegs bs) :=
        (LinkState.modifiesOnly_setNext st p b (List.mem_singleton_self p)).agreeOn_of_disjoint
          (fun x hx hxb ↦ hpB (by simp only [List.mem_singleton] at hx; exact hx ▸ hxb))
      have hB' := hB.of_agreeOn hagB
      refine ⟨.cons p none (flattenSegs bs) hpB
          (by simp only [LinkState.setNext_next_self]; exact hB'.nextChain),
        fun s hs ↦ hB'.valid hs,
        LinkState.modifiesOnly_setNext st p b List.mem_cons_self, rfl, Nat.zero_le _, trivial⟩
    | cons sa as' =>
      cases bs with
      | nil =>
        have hb : b = none := NextChainTo.nil_iff.mp hB.nextChain
        subst hb
        rcases hA.cons_next_hop with ⟨rfl, _, _, _⟩
        dsimp only
        simp only [hopMergeLoop, segMerge_nil_right, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_pure, StepCost.time_tickOp, add_zero,
          StepCost.op_comparisons, StepCost.op_steps]
        have hagA : st.AgreeOn (st.setNext p (some sa.head)) (flattenSegs (sa :: as')) :=
          (LinkState.modifiesOnly_setNext st p (some sa.head)
            (List.mem_singleton_self p)).agreeOn_of_disjoint
            (fun x hx hxa ↦ hpA (by simp only [List.mem_singleton] at hx; exact hx ▸ hxa))
        have hA' := hA.of_agreeOn hagA
        refine ⟨.cons p none (flattenSegs (sa :: as')) hpA
            (by simp only [LinkState.setNext_next_self]; exact hA'.nextChain),
          fun s hs ↦ hA'.valid hs,
          LinkState.modifiesOnly_setNext st p (some sa.head) List.mem_cons_self, rfl,
          Nat.zero_le _, trivial⟩
      | cons sb bs' =>
        rcases hA.cons_next_hop with ⟨rfl, hsa_ch, has'_w, hdisj_sa_as'⟩
        rcases hB.cons_next_hop with ⟨rfl, hsb_ch, hbs'_w, hdisj_sb_bs'⟩
        have hsa_v : sa.Valid st val key := hA.valid List.mem_cons_self
        have hsb_v : sb.Valid st val key := hB.valid List.mem_cons_self
        have hp_sa : p ∉ sa.nodes :=
          fun h ↦ hpA (by rw [flattenSegs_cons]; exact List.mem_append_left _ h)
        have hp_as' : p ∉ flattenSegs as' :=
          fun h ↦ hpA (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
        have hp_sb : p ∉ sb.nodes :=
          fun h ↦ hpB (by rw [flattenSegs_cons]; exact List.mem_append_left _ h)
        have hp_bs' : p ∉ flattenSegs bs' :=
          fun h ↦ hpB (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
        have hdisj_sa_B : List.Disjoint sa.nodes (flattenSegs (sb :: bs')) :=
          fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_left _ hx) hxb
        have hdisj_A_sb : List.Disjoint (flattenSegs (sa :: as')) sb.nodes :=
          fun x hxa hxb ↦ hdisj hxa (by rw [flattenSegs_cons]; exact List.mem_append_left _ hxb)
        have hdisj_as'_B : List.Disjoint (flattenSegs as') (flattenSegs (sb :: bs')) :=
          fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hx) hxb
        have hdisj_A_bs' : List.Disjoint (flattenSegs (sa :: as')) (flattenSegs bs') :=
          fun x hxa hx ↦ hdisj hxa (by rw [flattenSegs_cons]; exact List.mem_append_right _ hx)
        have hdisj_as'_bs' : List.Disjoint (flattenSegs as') (flattenSegs bs') :=
          fun x hxa hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxa)
            (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb)
        by_cases hlt : key (val sa.head) < key (val sb.head)
        · -- Case `<`: attach segment `sa` and advance `p` to `sa.last`
          let st₁ := st.setNext p (some sa.head)
          have hmod_p : st.ModifiesOnly st₁ [p] :=
            LinkState.modifiesOnly_setNext st p (some sa.head) (List.mem_singleton_self p)
          have has'₁ : RepWeakHopChain st₁ val key (st.next (st.hop sa.head)) as' :=
            has'_w.of_agreeOn (hmod_p.agreeOn_of_disjoint
              (fun x hx hxa ↦ hp_as' (by simp only [List.mem_singleton] at hx; exact hx ▸ hxa)))
          have hB₁ : RepWeakHopChain st₁ val key (some sb.head) (sb :: bs') :=
            hB.of_agreeOn (hmod_p.agreeOn_of_disjoint
              (fun x hx hxb ↦ hpB (by simp only [List.mem_singleton] at hx; exact hx ▸ hxb)))
          have hlast_not_as' : sa.last ∉ flattenSegs as' :=
            fun h ↦ hdisj_sa_as' sa.last_mem_nodes h
          have hlast_not_B : sa.last ∉ flattenSegs (sb :: bs') :=
            fun h ↦ hdisj_sa_B sa.last_mem_nodes h
          have hfuel' : as'.length + (sb :: bs').length < f := by
            simp only [List.length_cons] at hfuel ⊢; omega
          have hsub := ih st₁ sa.last (st.next (st.hop sa.head)) (some sb.head) as' (sb :: bs')
            has'₁ hB₁ hdisj_as'_B hlast_not_as' hlast_not_B hfuel'
          rcases hsub with ⟨hch, hval, hmod, hhop_last, hcmp, hst⟩
          let stEnd := (hopMergeLoop val key f st₁ sa.last
            (st.next (st.hop sa.head)) (some sb.head)).ret
          have hp_not_sub : p ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
            simp only [List.mem_cons, List.mem_append, not_or]
            exact ⟨fun h ↦ hp_sa (h ▸ sa.last_mem_nodes), hp_as', hpB⟩
          have hp_next : stEnd.next p = some sa.head := by
            rw [hmod.next_eq hp_not_sub]; simp [st₁]
          have hp_hop : stEnd.hop p = st.hop p := by
            rw [hmod.hop_eq hp_not_sub]
            rfl
          have hsa_ch' : NextChainTo stEnd (some sa.head) (stEnd.next sa.last) sa.nodes := by
            refine hsa_ch.congr_init sa.nodes_ne_nil ?_
            intro i hi hne_last
            have hi_not_sub : i ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨hne_last, fun hm ↦ hdisj_sa_as' hi hm, fun hm ↦ hdisj_sa_B hi hm⟩
            rw [hmod.next_eq hi_not_sub]
            exact LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp_sa (h ▸ hi))
          have hsa_v' : sa.Valid stEnd val key := by
            rw [HopSegment.valid_iff]
            refine ⟨fun u hu ↦ hsa_v.key_eq hu, ?_⟩
            by_cases hhl : sa.head = sa.last
            · calc stEnd.hop sa.head = stEnd.hop sa.last := by rw [hhl]
                _ = st₁.hop sa.last := hhop_last
                _ = st.hop sa.head := by simp [st₁, hhl]
                _ = sa.last := hsa_v.hop_eq
            · have hhead_not_sub :
                  sa.head ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
                simp only [List.mem_cons, List.mem_append, not_or]
                exact ⟨hhl, fun hm ↦ hdisj_sa_as' sa.head_mem_nodes hm,
                  fun hm ↦ hdisj_sa_B sa.head_mem_nodes hm⟩
              rw [hmod.hop_eq hhead_not_sub]
              exact hsa_v.hop_eq
          rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
          have hdisj_sa_M : List.Disjoint sa.nodes
              (flattenSegs (segMerge val key as' (sb :: bs'))) := by
            intro x hx hxm
            have hmem := (flattenSegs_segMerge_perm val key as' (sb :: bs')).subset hxm
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hdisj_sa_as' hx h1
            · exact hdisj_sa_B hx h2
          have hchain_all : NextChain stEnd (some sa.head)
              (sa.nodes ++ flattenSegs (segMerge val key as' (sb :: bs'))) :=
            hsa_ch'.append hM_ch hdisj_sa_M
          have hp_not_all : p ∉ sa.nodes ++ flattenSegs (segMerge val key as' (sb :: bs')) := by
            intro hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hp_sa h1
            · rcases List.mem_append.mp
                ((flattenSegs_segMerge_perm val key as' (sb :: bs')).subset h2) with ha | hb
              · exact hp_as' ha
              · exact hpB hb
          have hmod_all : st.ModifiesOnly stEnd
              (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) := by
            have h1 : st.ModifiesOnly st₁
                (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
              LinkState.modifiesOnly_setNext st p (some sa.head) List.mem_cons_self
            have h2 : st₁.ModifiesOnly stEnd
                (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
              hmod.mono (fun x hx ↦ by
                simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
                rcases hx with rfl | h1 | h2
                · exact Or.inr (Or.inl (Or.inl sa.last_mem_nodes))
                · exact Or.inr (Or.inl (Or.inr h1))
                · exact Or.inr (Or.inr h2))
            exact h1.trans h2
          dsimp only
          have hlt_s : sa.segKey val key < sb.segKey val key := by
            rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
          simp only [hopMergeLoop, hlt, hlt_s, ↓reduceIte, segMerge,
            hsa_v.hop_eq, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickCmp,
            StepCost.add_comparisons, StepCost.add_steps, StepCost.cmp_comparisons,
            StepCost.cmp_steps, flattenSegs_cons]
          have hres_eq : (hopMergeLoop val key f st₁ sa.last
              (st.next sa.last) (some sb.head)) =
            (hopMergeLoop val key f st₁ sa.last
              (st.next (st.hop sa.head)) (some sb.head)) := by rw [hsa_v.hop_eq]
          rw [hres_eq]
          refine ⟨.cons p none _ hp_not_all (by rw [hp_next]; exact hchain_all), ?_,
            hmod_all, hp_hop, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hsa_v'
            · exact hval s hs'
          · dsimp only [st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
          · dsimp only [st₁] at hst ⊢; omega
        · by_cases hgt : key (val sb.head) < key (val sa.head)
          · -- Case `>`: attach segment `sb` and advance `p` to `sb.last`
            let st₁ := st.setNext p (some sb.head)
            have hmod_p : st.ModifiesOnly st₁ [p] :=
              LinkState.modifiesOnly_setNext st p (some sb.head) (List.mem_singleton_self p)
            have hA₁ : RepWeakHopChain st₁ val key (some sa.head) (sa :: as') :=
              hA.of_agreeOn (hmod_p.agreeOn_of_disjoint
                (fun x hx hxa ↦ hpA (by simp only [List.mem_singleton] at hx; exact hx ▸ hxa)))
            have hbs'₁ : RepWeakHopChain st₁ val key (st.next (st.hop sb.head)) bs' :=
              hbs'_w.of_agreeOn (hmod_p.agreeOn_of_disjoint
                (fun x hx hxb ↦ hp_bs' (by simp only [List.mem_singleton] at hx; exact hx ▸ hxb)))
            have hlast_not_A : sb.last ∉ flattenSegs (sa :: as') :=
              fun h ↦ hdisj_A_sb h sb.last_mem_nodes
            have hlast_not_bs' : sb.last ∉ flattenSegs bs' :=
              fun h ↦ hdisj_sb_bs' sb.last_mem_nodes h
            have hfuel' : (sa :: as').length + bs'.length < f := by
              simp only [List.length_cons] at hfuel ⊢; omega
            have hsub := ih st₁ sb.last (some sa.head) (st.next (st.hop sb.head)) (sa :: as') bs'
              hA₁ hbs'₁ hdisj_A_bs' hlast_not_A hlast_not_bs' hfuel'
            rcases hsub with ⟨hch, hval, hmod, hhop_last, hcmp, hst⟩
            let stEnd := (hopMergeLoop val key f st₁ sb.last
              (some sa.head) (st.next (st.hop sb.head))).ret
            have hp_not_sub : p ∉ sb.last :: (flattenSegs (sa :: as') ++ flattenSegs bs') := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨fun h ↦ hp_sb (h ▸ sb.last_mem_nodes), hpA, hp_bs'⟩
            have hp_next : stEnd.next p = some sb.head := by
              rw [hmod.next_eq hp_not_sub]; simp [st₁]
            have hp_hop : stEnd.hop p = st.hop p := by
              rw [hmod.hop_eq hp_not_sub]
              rfl
            have hsb_ch' : NextChainTo stEnd (some sb.head) (stEnd.next sb.last) sb.nodes := by
              refine hsb_ch.congr_init sb.nodes_ne_nil ?_
              intro i hi hne_last
              have hi_not_sub : i ∉ sb.last :: (flattenSegs (sa :: as') ++ flattenSegs bs') := by
                simp only [List.mem_cons, List.mem_append, not_or]
                exact ⟨hne_last, fun hm ↦ hdisj_A_sb hm hi, fun hm ↦ hdisj_sb_bs' hi hm⟩
              rw [hmod.next_eq hi_not_sub]
              exact LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp_sb (h ▸ hi))
            have hsb_v' : sb.Valid stEnd val key := by
              rw [HopSegment.valid_iff]
              refine ⟨fun u hu ↦ hsb_v.key_eq hu, ?_⟩
              by_cases hhl : sb.head = sb.last
              · calc stEnd.hop sb.head = stEnd.hop sb.last := by rw [hhl]
                  _ = st₁.hop sb.last := hhop_last
                  _ = st.hop sb.head := by simp [st₁, hhl]
                  _ = sb.last := hsb_v.hop_eq
              · have hhead_not_sub :
                    sb.head ∉ sb.last :: (flattenSegs (sa :: as') ++ flattenSegs bs') := by
                  simp only [List.mem_cons, List.mem_append, not_or]
                  exact ⟨hhl, fun hm ↦ hdisj_A_sb hm sb.head_mem_nodes,
                    fun hm ↦ hdisj_sb_bs' sb.head_mem_nodes hm⟩
                rw [hmod.hop_eq hhead_not_sub]
                exact hsb_v.hop_eq
            rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
            have hdisj_sb_M : List.Disjoint sb.nodes
                (flattenSegs (segMerge val key (sa :: as') bs')) := by
              intro x hx hxm
              have hmem := (flattenSegs_segMerge_perm val key (sa :: as') bs').subset hxm
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hdisj_A_sb h1 hx
              · exact hdisj_sb_bs' hx h2
            have hchain_all : NextChain stEnd (some sb.head)
                (sb.nodes ++ flattenSegs (segMerge val key (sa :: as') bs')) :=
              hsb_ch'.append hM_ch hdisj_sb_M
            have hp_not_all : p ∉ sb.nodes ++ flattenSegs (segMerge val key (sa :: as') bs') := by
              intro hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hp_sb h1
              · rcases List.mem_append.mp
                  ((flattenSegs_segMerge_perm val key (sa :: as') bs').subset h2) with ha | hb
                · exact hpA ha
                · exact hp_bs' hb
            have hmod_all : st.ModifiesOnly stEnd
                (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) := by
              have h1 : st.ModifiesOnly st₁
                  (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
                LinkState.modifiesOnly_setNext st p (some sb.head) List.mem_cons_self
              have h2 : st₁.ModifiesOnly stEnd
                  (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
                hmod.mono (fun x hx ↦ by
                  simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
                  rcases hx with rfl | h1 | h2
                  · exact Or.inr (Or.inr (Or.inl sb.last_mem_nodes))
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inr h2)))
              exact h1.trans h2
            dsimp only
            have hlt_s : ¬ sa.segKey val key < sb.segKey val key := by
              rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
            have hgt_s : sb.segKey val key < sa.segKey val key := by
              rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
            simp only [hopMergeLoop, hlt, hgt, hlt_s, hgt_s, ↓reduceIte, segMerge,
              hsb_v.hop_eq, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickCmp,
              StepCost.add_comparisons, StepCost.add_steps, StepCost.cmp_comparisons,
              StepCost.cmp_steps, flattenSegs_cons]
            have hres_eq : (hopMergeLoop val key f st₁ sb.last
                (some sa.head) (st.next sb.last)) =
              (hopMergeLoop val key f st₁ sb.last
                (some sa.head) (st.next (st.hop sb.head))) := by rw [hsb_v.hop_eq]
            rw [hres_eq]
            refine ⟨.cons p none _ hp_not_all (by rw [hp_next]; exact hchain_all), ?_,
              hmod_all, hp_hop, ?_, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hsb_v'
              · exact hval s hs'
            · dsimp only [st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
            · dsimp only [st₁] at hst ⊢; omega
          · -- Case `=`: splice `sa` and `sb` into `sa.append sb` (`main.tex:342-350`)
            have heq : key (val sa.head) = key (val sb.head) :=
              le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            let st₁ := st.setNext p (some sa.head)
            let st₂ := st₁.setNext sa.last (some sb.head)
            let st₃ := st₂.setHop sa.head sb.last
            have hmod_123 : st.ModifiesOnly st₃ (p :: sa.nodes) := by
              have h1 : st.ModifiesOnly st₁ (p :: sa.nodes) :=
                LinkState.modifiesOnly_setNext st p (some sa.head) List.mem_cons_self
              have h2 : st₁.ModifiesOnly st₂ (p :: sa.nodes) :=
                LinkState.modifiesOnly_setNext st₁ sa.last (some sb.head)
                  (List.mem_cons_of_mem p sa.last_mem_nodes)
              have h3 : st₂.ModifiesOnly st₃ (p :: sa.nodes) :=
                LinkState.modifiesOnly_setHop st₂ sa.head sb.last
                  (List.mem_cons_of_mem p sa.head_mem_nodes)
              exact (h1.trans h2).trans h3
            have has'₃ : RepWeakHopChain st₃ val key (st.next (st.hop sa.head)) as' := by
              refine has'_w.of_agreeOn (hmod_123.agreeOn_of_disjoint ?_)
              intro x hx hxa
              rcases List.mem_cons.mp hx with rfl | hx_sa
              · exact hp_as' hxa
              · exact hdisj_sa_as' hx_sa hxa
            have hbs'₃ : RepWeakHopChain st₃ val key (st.next (st.hop sb.head)) bs' := by
              refine hbs'_w.of_agreeOn (hmod_123.agreeOn_of_disjoint ?_)
              intro x hx hxb
              rcases List.mem_cons.mp hx with rfl | hx_sa
              · exact hp_bs' hxb
              · exact hdisj_sa_B hx_sa (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb)
            have hblast_not_as' : sb.last ∉ flattenSegs as' :=
              fun h ↦ hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
                sb.last_mem_nodes
            have hblast_not_bs' : sb.last ∉ flattenSegs bs' :=
              fun h ↦ hdisj_sb_bs' sb.last_mem_nodes h
            have hfuel' : as'.length + bs'.length < f := by
              simp only [List.length_cons] at hfuel ⊢; omega
            have hsub := ih st₃ sb.last (st.next (st.hop sa.head)) (st.next (st.hop sb.head))
              as' bs' has'₃ hbs'₃ hdisj_as'_bs' hblast_not_as' hblast_not_bs' hfuel'
            rcases hsub with ⟨hch, hval, hmod, _, hcmp, hst⟩
            let stEnd := (hopMergeLoop val key f st₃ sb.last
              (st.next (st.hop sa.head)) (st.next (st.hop sb.head))).ret
            have hp_not_sub : p ∉ sb.last :: (flattenSegs as' ++ flattenSegs bs') := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨fun h ↦ hp_sb (h ▸ sb.last_mem_nodes), hp_as', hp_bs'⟩
            have hp_ne_salast : p ≠ sa.last := fun h ↦ hp_sa (h ▸ sa.last_mem_nodes)
            have hp_ne_sahead : p ≠ sa.head := fun h ↦ hp_sa (h ▸ sa.head_mem_nodes)
            have hp_next : stEnd.next p = some sa.head := by
              rw [hmod.next_eq hp_not_sub]
              simp only [st₃, st₂, st₁, LinkState.setHop_next,
                LinkState.setNext_next_of_ne _ _ hp_ne_salast, LinkState.setNext_next_self]
            have hp_hop : stEnd.hop p = st.hop p := by
              rw [hmod.hop_eq hp_not_sub]
              simp only [st₃, st₂, st₁, LinkState.setHop_hop_of_ne _ _ hp_ne_sahead,
                LinkState.setNext_hop]
            have hdisj_sa_sb : List.Disjoint sa.nodes sb.nodes :=
              fun x hxa hxb ↦ hdisj_sa_B hxa
                (by rw [flattenSegs_cons]; exact List.mem_append_left _ hxb)
            have hsa_not_sub : ∀ i ∈ sa.nodes,
                i ∉ sb.last :: (flattenSegs as' ++ flattenSegs bs') := by
              intro i hi
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨fun h ↦ hdisj_sa_sb hi (h ▸ sb.last_mem_nodes),
                fun h ↦ hdisj_sa_as' hi h,
                fun h ↦ hdisj_sa_B hi (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)⟩
            have hsa_ch' : NextChainTo stEnd (some sa.head) (some sb.head) sa.nodes := by
              have hsalast_next : stEnd.next sa.last = some sb.head := by
                rw [hmod.next_eq (hsa_not_sub sa.last sa.last_mem_nodes)]
                simp [st₃, st₂]
              rw [← hsalast_next]
              refine hsa_ch.congr_init sa.nodes_ne_nil ?_
              intro i hi hne_last
              have hne_last' : i ≠ sa.last := hne_last
              have hne_p : i ≠ p := fun h ↦ hp_sa (h ▸ hi)
              rw [hmod.next_eq (hsa_not_sub i hi)]
              simp only [st₃, st₂, st₁, LinkState.setHop_next,
                LinkState.setNext_next_of_ne _ _ hne_last',
                LinkState.setNext_next_of_ne _ _ hne_p]
            have hsb_ch' : NextChainTo stEnd (some sb.head) (stEnd.next sb.last) sb.nodes := by
              refine hsb_ch.congr_init sb.nodes_ne_nil ?_
              intro i hi hne_last
              have hi_not_sub : i ∉ sb.last :: (flattenSegs as' ++ flattenSegs bs') := by
                simp only [List.mem_cons, List.mem_append, not_or]
                exact ⟨hne_last,
                  fun hm ↦ hdisj_A_sb
                    (by rw [flattenSegs_cons]; exact List.mem_append_right _ hm) hi,
                  fun hm ↦ hdisj_sb_bs' hi hm⟩
              rw [hmod.next_eq hi_not_sub]
              have hi_not_psa : i ∉ p :: sa.nodes := by
                simp only [List.mem_cons, not_or]
                exact ⟨fun h ↦ hp_sb (h ▸ hi), fun h ↦ hdisj_sa_sb h hi⟩
              exact hmod_123.next_eq hi_not_psa
            have hsab_ch : NextChainTo stEnd (some sa.head) (stEnd.next sb.last)
                (sa.append sb).nodes := by
              rw [HopSegment.append_nodes]
              exact hsa_ch'.append hsb_ch' hdisj_sa_sb
            have hsab_v : (sa.append sb).Valid stEnd val key := by
              rw [HopSegment.valid_iff]
              refine ⟨?_, ?_⟩
              · intro u hu
                rw [HopSegment.append_nodes, List.mem_append] at hu
                rcases hu with hua | hub
                · exact hsa_v.key_eq hua
                · change key (val u) = key (val sa.head)
                  rw [heq]
                  exact hsb_v.key_eq hub
              · rw [HopSegment.append_head, HopSegment.append_last,
                  hmod.hop_eq (hsa_not_sub sa.head sa.head_mem_nodes)]
                simp [st₃]
            rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
            have hdisj_sab_M : List.Disjoint (sa.append sb).nodes
                (flattenSegs (segMerge val key as' bs')) := by
              intro x hx hxm
              have hmem := (flattenSegs_segMerge_perm val key as' bs').subset hxm
              rw [HopSegment.append_nodes, List.mem_append] at hx
              rcases hx with hxa | hxb
              · rcases List.mem_append.mp hmem with h1 | h2
                · exact hdisj_sa_as' hxa h1
                · exact hdisj_sa_B hxa (by rw [flattenSegs_cons]; exact List.mem_append_right _ h2)
              · rcases List.mem_append.mp hmem with h1 | h2
                · exact hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ h1) hxb
                · exact hdisj_sb_bs' hxb h2
            have hchain_all : NextChain stEnd (some sa.head)
                ((sa.append sb).nodes ++ flattenSegs (segMerge val key as' bs')) :=
              hsab_ch.append hM_ch hdisj_sab_M
            have hp_not_all : p ∉ (sa.append sb).nodes ++
                flattenSegs (segMerge val key as' bs') := by
              intro hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · rw [HopSegment.append_nodes, List.mem_append] at h1
                rcases h1 with ha | hb
                · exact hp_sa ha
                · exact hp_sb hb
              · rcases List.mem_append.mp
                  ((flattenSegs_segMerge_perm val key as' bs').subset h2) with ha | hb
                · exact hp_as' ha
                · exact hp_bs' hb
            have hmod_all : st.ModifiesOnly stEnd
                (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) := by
              have h1 : st.ModifiesOnly st₃
                  (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
                hmod_123.mono (fun x hx ↦ by
                  simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
                  tauto)
              have h2 : st₃.ModifiesOnly stEnd
                  (p :: (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs'))) :=
                hmod.mono (fun x hx ↦ by
                  simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
                  rcases hx with rfl | h1 | h2
                  · exact Or.inr (Or.inr (Or.inl sb.last_mem_nodes))
                  · exact Or.inr (Or.inl (Or.inr h1))
                  · exact Or.inr (Or.inr (Or.inr h2)))
              exact h1.trans h2
            dsimp only
            have hlt_s : ¬ sa.segKey val key < sb.segKey val key := by
              rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
            have hgt_s : ¬ sb.segKey val key < sa.segKey val key := by
              rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
            simp only [hopMergeLoop, hlt, hgt, hlt_s, hgt_s, ↓reduceIte, segMerge,
              hsa_v.hop_eq, hsb_v.hop_eq, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickCmp,
              StepCost.add_comparisons, StepCost.add_steps, StepCost.cmp_comparisons,
              StepCost.cmp_steps, flattenSegs_cons]
            have hres_eq : (hopMergeLoop val key f st₃ sb.last
                (st.next sa.last) (st.next sb.last)) =
              (hopMergeLoop val key f st₃ sb.last
                (st.next (st.hop sa.head)) (st.next (st.hop sb.head))) := by
              rw [hsa_v.hop_eq, hsb_v.hop_eq]
            rw [hres_eq]
            refine ⟨.cons p none _ hp_not_all (by rw [hp_next]; exact hchain_all), ?_,
              hmod_all, hp_hop, ?_, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hsab_v
              · exact hval s hs'
            · dsimp only [st₃, st₂, st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
            · dsimp only [st₃, st₂, st₁] at hst ⊢; omega

/-! ### Complete specification of Repaired Algorithm 3 and Lemma 5.1 -/

/-- Complete specification of repaired Algorithm 3 (`hopMerge`, repairing lines 324–330 of
`main.tex:314-360`): given two disjoint strict hop-chains `as` and `bs`, `hopMerge`:
1. builds `segMerge val key as bs` in-place preserving `RepStrictHopChain`;
2. modifies only nodes in `flattenSegs as ++ flattenSegs bs` (frame property);
3. performs at most `as.length + bs.length - 1` key comparisons and `≤ comparisons + 1` steps. -/
theorem hopMerge_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {st : LinkState n}
    {a b : Option (Fin n)} {as bs : List (HopSegment n)}
    (hA : RepStrictHopChain st val key a as)
    (hB : RepStrictHopChain st val key b bs)
    (hdisj : List.Disjoint (flattenSegs as) (flattenSegs bs)) :
    let res := hopMerge val key st a b
    let M := segMerge val key as bs
    RepStrictHopChain res.ret.2 val key res.ret.1 M ∧
    st.ModifiesOnly res.ret.2 (flattenSegs as ++ flattenSegs bs) ∧
    res.time.comparisons ≤ as.length + bs.length - 1 ∧
    res.time.steps ≤ res.time.comparisons + 1 := by
  cases as with
  | nil =>
    have ha : a = none := NextChainTo.nil_iff.mp hA.nextChain
    subst ha
    dsimp only
    simp only [hopMerge, segMerge_nil_left, TimeM.ret_pure, TimeM.time_pure,
      StepCost.zero_comparisons, StepCost.zero_steps]
    exact ⟨hB, LinkState.ModifiesOnly.refl st _, Nat.zero_le _, by omega⟩
  | cons sa as' =>
    cases bs with
    | nil =>
      have hb : b = none := NextChainTo.nil_iff.mp hB.nextChain
      subst hb
      rcases hA.cons_next_hop with ⟨rfl, _, _, _⟩
      dsimp only
      simp only [hopMerge, segMerge_nil_right, TimeM.ret_pure, TimeM.time_pure,
        StepCost.zero_comparisons, StepCost.zero_steps]
      exact ⟨hA, LinkState.ModifiesOnly.refl st _, Nat.zero_le _, by omega⟩
    | cons sb bs' =>
      rcases hA.cons_next_hop with ⟨rfl, hsa_ch, has'_s, hdisj_sa_as'⟩
      rcases hB.cons_next_hop with ⟨rfl, hsb_ch, hbs'_s, hdisj_sb_bs'⟩
      have hsa_v : sa.Valid st val key := hA.valid List.mem_cons_self
      have hsb_v : sb.Valid st val key := hB.valid List.mem_cons_self
      have hdisj_sa_B : List.Disjoint sa.nodes (flattenSegs (sb :: bs')) :=
        fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_left _ hx) hxb
      have hdisj_A_sb : List.Disjoint (flattenSegs (sa :: as')) sb.nodes :=
        fun x hxa hxb ↦ hdisj hxa (by rw [flattenSegs_cons]; exact List.mem_append_left _ hxb)
      have hdisj_as'_B : List.Disjoint (flattenSegs as') (flattenSegs (sb :: bs')) :=
        fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hx) hxb
      have hdisj_A_bs' : List.Disjoint (flattenSegs (sa :: as')) (flattenSegs bs') :=
        fun x hxa hx ↦ hdisj hxa (by rw [flattenSegs_cons]; exact List.mem_append_right _ hx)
      have hdisj_as'_bs' : List.Disjoint (flattenSegs as') (flattenSegs bs') :=
        fun x hxa hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxa)
          (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb)
      have hlen_le : (sa :: as').length + (sb :: bs').length ≤ n := by
        have hnd : (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')).Nodup :=
          List.nodup_append.mpr
            ⟨hA.nextChain.nodup, hB.nextChain.nodup, List.disjoint_iff_ne.mp hdisj⟩
        have hcard := List.toFinset_card_of_nodup hnd
        have hfin : (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')).toFinset.card ≤
            Fintype.card (Fin n) := Finset.card_le_univ _
        have hnodes_le :
            (flattenSegs (sa :: as')).length + (flattenSegs (sb :: bs')).length ≤ n := by
          rw [← List.length_append, ← hcard]
          simpa [Fintype.card_fin] using hfin
        have h1 := length_le_flattenSegs_length (sa :: as')
        have h2 := length_le_flattenSegs_length (sb :: bs')
        omega
      have hpw_M : (segMerge val key (sa :: as') (sb :: bs')).Pairwise
          (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key) :=
        segMerge_pairwise_lt val key hA.pairwise hB.pairwise
      by_cases hlt : key (val sa.head) < key (val sb.head)
      · have hfuel : as'.length + (sb :: bs').length < n := by
          simp only [List.length_cons] at hlen_le ⊢; omega
        have hsub := hopMergeLoop_spec val key n st sa.last (st.next (st.hop sa.head))
          (some sb.head) as' (sb :: bs') has'_s.toWeak hB.toWeak hdisj_as'_B
          (fun h ↦ hdisj_sa_as' sa.last_mem_nodes h)
          (fun h ↦ hdisj_sa_B sa.last_mem_nodes h) hfuel
        rcases hsub with ⟨hch, hval, hmod, hhop_last, hcmp, hst⟩
        let stEnd := (hopMergeLoop val key n st sa.last
          (st.next (st.hop sa.head)) (some sb.head)).ret
        have hsa_ch' : NextChainTo stEnd (some sa.head) (stEnd.next sa.last) sa.nodes := by
          refine hsa_ch.congr_init sa.nodes_ne_nil ?_
          intro i hi hne_last
          have hi_not_sub : i ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
            simp only [List.mem_cons, List.mem_append, not_or]
            exact ⟨hne_last, fun hm ↦ hdisj_sa_as' hi hm, fun hm ↦ hdisj_sa_B hi hm⟩
          exact hmod.next_eq hi_not_sub
        have hsa_v' : sa.Valid stEnd val key := by
          rw [HopSegment.valid_iff]
          refine ⟨fun u hu ↦ hsa_v.key_eq hu, ?_⟩
          by_cases hhl : sa.head = sa.last
          · calc stEnd.hop sa.head = stEnd.hop sa.last := by rw [hhl]
              _ = st.hop sa.last := hhop_last
              _ = st.hop sa.head := by rw [hhl]
              _ = sa.last := hsa_v.hop_eq
          · have hhead_not_sub :
                sa.head ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨hhl, fun hm ↦ hdisj_sa_as' sa.head_mem_nodes hm,
                fun hm ↦ hdisj_sa_B sa.head_mem_nodes hm⟩
            rw [hmod.hop_eq hhead_not_sub]; exact hsa_v.hop_eq
        rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
        have hdisj_sa_M : List.Disjoint sa.nodes
            (flattenSegs (segMerge val key as' (sb :: bs'))) := by
          intro x hx hxm
          rcases List.mem_append.mp
              ((flattenSegs_segMerge_perm val key as' (sb :: bs')).subset hxm) with h1 | h2
          · exact hdisj_sa_as' hx h1
          · exact hdisj_sa_B hx h2
        have hmod_all : st.ModifiesOnly stEnd
            (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')) :=
          hmod.mono (fun x hx ↦ by
            simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
            rcases hx with rfl | h1 | h2
            · exact Or.inl (Or.inl sa.last_mem_nodes)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2)
        dsimp only
        simp only [hopMerge, hlt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_pure, add_zero, StepCost.time_tickCmp, StepCost.add_comparisons,
          StepCost.add_steps, StepCost.cmp_comparisons, StepCost.cmp_steps, hsa_v.hop_eq]
        have hres_eq : hopMergeLoop val key n st sa.last (st.next sa.last) (some sb.head) =
            hopMergeLoop val key n st sa.last (st.next (st.hop sa.head)) (some sb.head) := by
          rw [hsa_v.hop_eq]
        rw [hres_eq]
        refine ⟨?_, hmod_all, ?_, ?_⟩
        · rw [repStrictHopChain_iff]
          have hM_eq : segMerge val key (sa :: as') (sb :: bs') =
              sa :: segMerge val key as' (sb :: bs') := by
            have hlt_s : sa.segKey val key < sb.segKey val key := by
              rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
            simp only [segMerge, hlt_s, ↓reduceIte]
          refine ⟨by rw [hM_eq, flattenSegs_cons]; exact hsa_ch'.append hM_ch hdisj_sa_M, ?_, hpw_M⟩
          rw [hM_eq]
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hsa_v'
          · exact hval s hs'
        · simp only [List.length_cons] at hcmp ⊢; omega
        · omega
      · by_cases hgt : key (val sb.head) < key (val sa.head)
        · have hfuel : (sa :: as').length + bs'.length < n := by
            simp only [List.length_cons] at hlen_le ⊢; omega
          have hsub := hopMergeLoop_spec val key n st sb.last (some sa.head)
            (st.next (st.hop sb.head)) (sa :: as') bs' hA.toWeak hbs'_s.toWeak hdisj_A_bs'
            (fun h ↦ hdisj_A_sb h sb.last_mem_nodes)
            (fun h ↦ hdisj_sb_bs' sb.last_mem_nodes h) hfuel
          rcases hsub with ⟨hch, hval, hmod, hhop_last, hcmp, hst⟩
          let stEnd := (hopMergeLoop val key n st sb.last
            (some sa.head) (st.next (st.hop sb.head))).ret
          have hsb_ch' : NextChainTo stEnd (some sb.head) (stEnd.next sb.last) sb.nodes := by
            refine hsb_ch.congr_init sb.nodes_ne_nil ?_
            intro i hi hne_last
            have hi_not_sub : i ∉ sb.last :: (flattenSegs (sa :: as') ++ flattenSegs bs') := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨hne_last, fun hm ↦ hdisj_A_sb hm hi, fun hm ↦ hdisj_sb_bs' hi hm⟩
            exact hmod.next_eq hi_not_sub
          have hsb_v' : sb.Valid stEnd val key := by
            rw [HopSegment.valid_iff]
            refine ⟨fun u hu ↦ hsb_v.key_eq hu, ?_⟩
            by_cases hhl : sb.head = sb.last
            · calc stEnd.hop sb.head = stEnd.hop sb.last := by rw [hhl]
                _ = st.hop sb.last := hhop_last
                _ = st.hop sb.head := by rw [hhl]
                _ = sb.last := hsb_v.hop_eq
            · have hhead_not_sub :
                  sb.head ∉ sb.last :: (flattenSegs (sa :: as') ++ flattenSegs bs') := by
                simp only [List.mem_cons, List.mem_append, not_or]
                exact ⟨hhl, fun hm ↦ hdisj_A_sb hm sb.head_mem_nodes,
                  fun hm ↦ hdisj_sb_bs' sb.head_mem_nodes hm⟩
              rw [hmod.hop_eq hhead_not_sub]; exact hsb_v.hop_eq
          rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
          have hdisj_sb_M : List.Disjoint sb.nodes
              (flattenSegs (segMerge val key (sa :: as') bs')) := by
            intro x hx hxm
            rcases List.mem_append.mp
                ((flattenSegs_segMerge_perm val key (sa :: as') bs').subset hxm) with h1 | h2
            · exact hdisj_A_sb h1 hx
            · exact hdisj_sb_bs' hx h2
          have hmod_all : st.ModifiesOnly stEnd
              (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')) :=
            hmod.mono (fun x hx ↦ by
              simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
              rcases hx with rfl | h1 | h2
              · exact Or.inr (Or.inl sb.last_mem_nodes)
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2))
          dsimp only
          simp only [hopMerge, hlt, hgt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_pure, add_zero, StepCost.time_tickCmp,
            StepCost.add_comparisons, StepCost.add_steps, StepCost.cmp_comparisons,
            StepCost.cmp_steps, hsb_v.hop_eq]
          have hres_eq : hopMergeLoop val key n st sb.last (some sa.head) (st.next sb.last) =
              hopMergeLoop val key n st sb.last (some sa.head) (st.next (st.hop sb.head)) := by
            rw [hsb_v.hop_eq]
          rw [hres_eq]
          refine ⟨?_, hmod_all, ?_, ?_⟩
          · rw [repStrictHopChain_iff]
            have hM_eq : segMerge val key (sa :: as') (sb :: bs') =
                sb :: segMerge val key (sa :: as') bs' := by
              have hlt_s : ¬ sa.segKey val key < sb.segKey val key := by
                rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
              have hgt_s : sb.segKey val key < sa.segKey val key := by
                rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
              simp only [segMerge, hlt_s, hgt_s, ↓reduceIte]
            refine ⟨by rw [hM_eq, flattenSegs_cons]; exact hsb_ch'.append hM_ch hdisj_sb_M,
              ?_, hpw_M⟩
            rw [hM_eq]
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hsb_v'
            · exact hval s hs'
          · simp only [List.length_cons] at hcmp ⊢; omega
          · omega
        · -- Repaired `=` case at head: splice `sa` and `sb` into `sa.append sb`
          have heq : key (val sa.head) = key (val sb.head) :=
            le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          let st₁ := st.setNext sa.last (some sb.head)
          let st₂ := st₁.setHop sa.head sb.last
          have hmod_12 : st.ModifiesOnly st₂ sa.nodes :=
            (LinkState.modifiesOnly_setNext st sa.last (some sb.head) sa.last_mem_nodes).trans
              (LinkState.modifiesOnly_setHop st₁ sa.head sb.last sa.head_mem_nodes)
          have has'₂ : RepWeakHopChain st₂ val key (st.next (st.hop sa.head)) as' :=
            has'_s.toWeak.of_agreeOn (hmod_12.agreeOn_of_disjoint hdisj_sa_as')
          have hbs'₂ : RepWeakHopChain st₂ val key (st.next (st.hop sb.head)) bs' :=
            hbs'_s.toWeak.of_agreeOn (hmod_12.agreeOn_of_disjoint
              (fun x hxa hxb ↦ hdisj_sa_B hxa
                (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb)))
          have hfuel : as'.length + bs'.length < n := by
            simp only [List.length_cons] at hlen_le ⊢; omega
          have hsub := hopMergeLoop_spec val key n st₂ sb.last
            (st.next (st.hop sa.head)) (st.next (st.hop sb.head)) as' bs'
            has'₂ hbs'₂ hdisj_as'_bs'
            (fun h ↦ hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
              sb.last_mem_nodes)
            (fun h ↦ hdisj_sb_bs' sb.last_mem_nodes h) hfuel
          rcases hsub with ⟨hch, hval, hmod, _, hcmp, hst⟩
          let stEnd := (hopMergeLoop val key n st₂ sb.last
            (st.next (st.hop sa.head)) (st.next (st.hop sb.head))).ret
          have hdisj_sa_sb : List.Disjoint sa.nodes sb.nodes :=
            fun x hxa hxb ↦ hdisj_sa_B hxa
              (by rw [flattenSegs_cons]; exact List.mem_append_left _ hxb)
          have hsa_not_sub : ∀ i ∈ sa.nodes,
              i ∉ sb.last :: (flattenSegs as' ++ flattenSegs bs') := by
            intro i hi
            simp only [List.mem_cons, List.mem_append, not_or]
            exact ⟨fun h ↦ hdisj_sa_sb hi (h ▸ sb.last_mem_nodes),
              fun h ↦ hdisj_sa_as' hi h,
              fun h ↦ hdisj_sa_B hi (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)⟩
          have hsa_ch' : NextChainTo stEnd (some sa.head) (some sb.head) sa.nodes := by
            have hsalast_next : stEnd.next sa.last = some sb.head := by
              rw [hmod.next_eq (hsa_not_sub sa.last sa.last_mem_nodes)]
              simp [st₂, st₁]
            rw [← hsalast_next]
            refine hsa_ch.congr_init sa.nodes_ne_nil ?_
            intro i hi hne_last
            have hne_last' : i ≠ sa.last := hne_last
            rw [hmod.next_eq (hsa_not_sub i hi)]
            simp only [st₂, st₁, LinkState.setHop_next,
              LinkState.setNext_next_of_ne _ _ hne_last']
          have hsb_ch' : NextChainTo stEnd (some sb.head) (stEnd.next sb.last) sb.nodes := by
            refine hsb_ch.congr_init sb.nodes_ne_nil ?_
            intro i hi hne_last
            have hi_not_sub : i ∉ sb.last :: (flattenSegs as' ++ flattenSegs bs') := by
              simp only [List.mem_cons, List.mem_append, not_or]
              exact ⟨hne_last,
                fun hm ↦ hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ hm) hi,
                fun hm ↦ hdisj_sb_bs' hi hm⟩
            rw [hmod.next_eq hi_not_sub]
            exact hmod_12.next_eq (fun h ↦ hdisj_sa_sb h hi)
          have hsab_ch : NextChainTo stEnd (some sa.head) (stEnd.next sb.last)
              (sa.append sb).nodes := by
            rw [HopSegment.append_nodes]
            exact hsa_ch'.append hsb_ch' hdisj_sa_sb
          have hsab_v : (sa.append sb).Valid stEnd val key := by
            rw [HopSegment.valid_iff]
            refine ⟨?_, ?_⟩
            · intro u hu
              rw [HopSegment.append_nodes, List.mem_append] at hu
              rcases hu with hua | hub
              · exact hsa_v.key_eq hua
              · change key (val u) = key (val sa.head)
                rw [heq]
                exact hsb_v.key_eq hub
            · rw [HopSegment.append_head, HopSegment.append_last,
                hmod.hop_eq (hsa_not_sub sa.head sa.head_mem_nodes)]
              simp [st₂]
          rcases NextChainTo.cons_iff.mp hch with ⟨_, _, hM_ch⟩
          have hdisj_sab_M : List.Disjoint (sa.append sb).nodes
              (flattenSegs (segMerge val key as' bs')) := by
            intro x hx hxm
            have hmem := (flattenSegs_segMerge_perm val key as' bs').subset hxm
            rw [HopSegment.append_nodes, List.mem_append] at hx
            rcases hx with hxa | hxb
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact hdisj_sa_as' hxa h1
              · exact hdisj_sa_B hxa (by rw [flattenSegs_cons]; exact List.mem_append_right _ h2)
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ h1) hxb
              · exact hdisj_sb_bs' hxb h2
          have hmod_all : st.ModifiesOnly stEnd
              (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')) := by
            have h1 : st.ModifiesOnly st₂
                (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')) :=
              hmod_12.mono (fun x hx ↦ by
                simp only [List.mem_append, flattenSegs_cons]; exact Or.inl (Or.inl hx))
            have h2 : st₂.ModifiesOnly stEnd
                (flattenSegs (sa :: as') ++ flattenSegs (sb :: bs')) :=
              hmod.mono (fun x hx ↦ by
                simp only [List.mem_cons, List.mem_append, flattenSegs_cons] at hx ⊢
                rcases hx with rfl | h1 | h2
                · exact Or.inr (Or.inl sb.last_mem_nodes)
                · exact Or.inl (Or.inr h1)
                · exact Or.inr (Or.inr h2))
            exact h1.trans h2
          dsimp only
          simp only [hopMerge, hlt, hgt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_pure, add_zero, StepCost.time_tickCmp,
            StepCost.add_comparisons, StepCost.add_steps, StepCost.cmp_comparisons,
            StepCost.cmp_steps, hsa_v.hop_eq, hsb_v.hop_eq]
          have hres_eq : hopMergeLoop val key n st₂ sb.last (st.next sa.last) (st.next sb.last) =
              hopMergeLoop val key n st₂ sb.last
                (st.next (st.hop sa.head)) (st.next (st.hop sb.head)) := by
            rw [hsa_v.hop_eq, hsb_v.hop_eq]
          rw [hres_eq]
          refine ⟨?_, hmod_all, ?_, ?_⟩
          · rw [repStrictHopChain_iff]
            have hM_eq : segMerge val key (sa :: as') (sb :: bs') =
                sa.append sb :: segMerge val key as' bs' := by
              have hlt_s : ¬ sa.segKey val key < sb.segKey val key := by
                rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
              have hgt_s : ¬ sb.segKey val key < sa.segKey val key := by
                rwa [← hsa_v.key_eq sa.head_mem_nodes, ← hsb_v.key_eq sb.head_mem_nodes]
              simp only [segMerge, hlt_s, hgt_s, ↓reduceIte]
            refine ⟨by rw [hM_eq, flattenSegs_cons]; exact hsab_ch.append hM_ch hdisj_sab_M,
              ?_, hpw_M⟩
            rw [hM_eq]
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hsab_v
            · exact hval s hs'
          · dsimp only [st₂, st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
          · dsimp only [st₂, st₁] at hst ⊢; omega

/-- **Lemma 5.1 (, `main.tex:89-96`)**: Let `p` and `q` be the number of
distinct keys in sorted lists `L₁` and `L₂` represented with hop pointers (`RepStrictHopChain`).
Then merging `L₁` and `L₂` using repaired Algorithm 3 (`hopMerge`) uses at most `p + q - 1`
key comparisons and at most `p + q` total operations, preserving `RepStrictHopChain` and
key-stability; and the resulting list `L₃` has `k ≤ p + q` distinct keys (`main.tex:98`). -/
theorem lemma_5_1_merge_cost {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {st : LinkState n}
    {a b : Option (Fin n)} {as bs : List (HopSegment n)}
    (hA : RepStrictHopChain st val key a as)
    (hB : RepStrictHopChain st val key b bs)
    (hdisj : List.Disjoint (flattenSegs as) (flattenSegs bs)) :
    let p := distinctKeyCount key ((flattenSegs as).map val)
    let q := distinctKeyCount key ((flattenSegs bs).map val)
    let res := hopMerge val key st a b
    let M := segMerge val key as bs
    RepStrictHopChain res.ret.2 val key res.ret.1 M ∧
    IsStableSorted key ((flattenSegs as ++ flattenSegs bs).map val) ((flattenSegs M).map val) ∧
    distinctKeyCount key ((flattenSegs M).map val) ≤ p + q ∧
    res.time.comparisons ≤ p + q - 1 ∧
    res.time.steps ≤ p + q := by
  have hp : as.length = distinctKeyCount key ((flattenSegs as).map val) :=
    hA.segs_length_eq_distinctKeyCount
  have hq : bs.length = distinctKeyCount key ((flattenSegs bs).map val) :=
    hB.segs_length_eq_distinctKeyCount
  have hspec := hopMerge_spec val key hA hB hdisj
  rcases hspec with ⟨hstrict, _, hcmp, hst⟩
  have hperm : ((flattenSegs (segMerge val key as bs)).map val).Perm
      ((flattenSegs as ++ flattenSegs bs).map val) :=
    (flattenSegs_segMerge_perm val key as bs).map val
  have hstab : ∀ k : κ,
      ((flattenSegs (segMerge val key as bs)).map val).filter (fun x ↦ decide (key x = k)) =
      ((flattenSegs as ++ flattenSegs bs).map val).filter (fun x ↦ decide (key x = k)) :=
    filter_flattenSegs_segMerge val key (fun _ hs ↦ hA.valid hs) (fun _ hs ↦ hB.valid hs)
      hA.pairwise hB.pairwise
  have hk_le : distinctKeyCount key ((flattenSegs (segMerge val key as bs)).map val) ≤
      distinctKeyCount key ((flattenSegs as).map val) +
      distinctKeyCount key ((flattenSegs bs).map val) := by
    rw [← hstrict.segs_length_eq_distinctKeyCount, ← hp, ← hq]
    exact segMerge_length_le val key as bs
  refine ⟨hstrict, IsStableSorted.mk hperm hstrict.toWeak.sorted_keys hstab, hk_le,
    by rw [← hp, ← hq]; exact hcmp, ?_⟩
  cases as with
  | nil =>
    have ha : a = none := NextChainTo.nil_iff.mp hA.nextChain
    subst ha
    simp [hopMerge]
  | cons sa as' =>
    cases bs with
    | nil =>
      have hb : b = none := NextChainTo.nil_iff.mp hB.nextChain
      subst hb
      rcases hA.cons_next_hop with ⟨rfl, _, _, _⟩
      simp [hopMerge]
    | cons sb bs' =>
      rw [← hp, ← hq]
      simp only [List.length_cons] at hcmp hst ⊢
      omega


/-- Distinct keys `k` of `L₃ = merge(L₁, L₂)` satisfy `k ≤ p + q` (`main.tex:98`). -/
theorem distinctKeyCount_hopMerge_le {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {st : LinkState n}
    {a b : Option (Fin n)} {as bs : List (HopSegment n)}
    (hA : RepStrictHopChain st val key a as)
    (hB : RepStrictHopChain st val key b bs)
    (hdisj : List.Disjoint (flattenSegs as) (flattenSegs bs)) :
    distinctKeyCount key ((flattenSegs (segMerge val key as bs)).map val) ≤
      distinctKeyCount key ((flattenSegs as).map val) +
      distinctKeyCount key ((flattenSegs bs).map val) :=
  (lemma_5_1_merge_cost val key hA hB hdisj).2.2.1

/-- Asymptotic `O(p + q)` statement of Lemma 5.1 (, `main.tex:89-96`) directly
for the actual `hopMerge` operation and comparison costs across any family of valid disjoint
strict hop-list merge instances. -/
theorem lemma_5_1_merge_isBigO {ι : Type*} (l : Filter ι)
    {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (n : ι → ℕ) (val : ∀ i, Fin (n i) → α)
    (st : ∀ i, LinkState (n i)) (a b : ∀ i, Option (Fin (n i)))
    (as bs : ∀ i, List (HopSegment (n i)))
    (hA : ∀ i, RepStrictHopChain (st i) (val i) key (a i) (as i))
    (hB : ∀ i, RepStrictHopChain (st i) (val i) key (b i) (bs i))
    (hdisj : ∀ i, List.Disjoint (flattenSegs (as i)) (flattenSegs (bs i))) :
    (fun i ↦ ((hopMerge (val i) key (st i) (a i) (b i)).time.comparisons : ℝ)) =O[l]
      (fun i ↦ ((distinctKeyCount key ((flattenSegs (as i)).map (val i)) +
        distinctKeyCount key ((flattenSegs (bs i)).map (val i)) : ℕ) : ℝ)) ∧
    (fun i ↦ ((hopMerge (val i) key (st i) (a i) (b i)).time.steps : ℝ)) =O[l]
      (fun i ↦ ((distinctKeyCount key ((flattenSegs (as i)).map (val i)) +
        distinctKeyCount key ((flattenSegs (bs i)).map (val i)) : ℕ) : ℝ)) := by
  constructor <;> rw [Asymptotics.isBigO_iff] <;> refine ⟨1, Filter.Eventually.of_forall fun i ↦ ?_⟩
  · simp only [Real.norm_natCast, one_mul, Nat.cast_le]
    have h := (lemma_5_1_merge_cost (val i) key (hA i) (hB i) (hdisj i)).2.2.2.1
    omega
  · simp only [Real.norm_natCast, one_mul, Nat.cast_le]
    exact (lemma_5_1_merge_cost (val i) key (hA i) (hB i) (hdisj i)).2.2.2.2

end Papers.arxiv_2012_08589
