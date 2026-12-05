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
public import Papers.arxiv_2012_08589.Baseline
public import Papers.arxiv_2012_08589.Defs
public import Papers.arxiv_2012_08589.HopMerge
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Counterexamples for Literal Algorithm 3 (`main.tex:318-358`)

This module formalizes three concrete, compiling counterexamples demonstrating why the
two-way head comparison `if a.value ≤ b.value` at lines 324–330 of Algorithm 3
(, `main.tex:314-360`) in Albert Tedja, *Sorting Lists with Equal Keys Using
Mergesort in Linear Time* (`arXiv:2012.08589`) must be replaced with the three-way `< / > / =`
case split used in lines 334–350 (our repaired `hopMerge` in `HopMerge.lean`):

## Main results

- `hopMergeLiteral_violates_strict_invariant`: merging `[1]` and `[1]` via literal Algorithm 3
  leaves `hop 0 = 0 ≠ 1`, violating the maximal hop-pointer segment invariant (`main.tex:77`).
- `hopMergesortLiteral_not_stable`: running bottom-up mergesort (`Algorithm 2`) with literal
  Algorithm 3 on the 5-element equal-key list `[(1,0), (1,1), (1,2), (1,3), (1,4)]` produces
  `[(1,0), (1,1), (1,2), (1,4), (1,3)]`, reversing the relative order of `(1,3)` and `(1,4)` and
  violating stability (`main.tex:226`).
- `hopMergeLiteral_iterated_unbounded`: iterating balanced merges of `2 ^ d` equal keys (`k = 1`)
  via literal Algorithm 3 produces `d + 1` hop segments, so merging two height-`d` sorted outputs
  (`p = q = 1` distinct keys) performs `d + 1` key comparisons (unbounded in `p + q = 2`,
  violating Lemma 5.1 / `main.tex:100` on iterated outputs).
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Counterexample 1: Failure of the maximal hop-pointer segment invariant -/

/-- Counterexample 1 (`main.tex:77`, `main.tex:324-330`):
merging two 1-node strict hop-lists `[1]` and `[1]` via literal Algorithm 3 (`hopMergeLiteral`)
produces `[1, 1]` with `hop 0 = 0 ≠ 1`, so no `RepStrictHopChain` exists for the output. -/
theorem hopMergeLiteral_violates_strict_invariant :
    let val : Fin 2 → ℕ := fun _ ↦ 1
    let st₀ : LinkState 2 := ⟨fun _ ↦ none, fun i ↦ i⟩
    let res := hopMergeLiteral val id st₀ (some ⟨0, by decide⟩) (some ⟨1, by decide⟩)
    RepStrictHopChain st₀ val id (some ⟨0, by decide⟩) [HopSegment.singleton ⟨0, by decide⟩] ∧
    RepStrictHopChain st₀ val id (some ⟨1, by decide⟩) [HopSegment.singleton ⟨1, by decide⟩] ∧
    NextChain res.ret.2 res.ret.1 [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    res.ret.2.hop ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    ¬ ∃ segs : List (HopSegment 2), RepStrictHopChain res.ret.2 val id res.ret.1 segs := by
  let val : Fin 2 → ℕ := fun _ ↦ 1
  let st₀ : LinkState 2 := ⟨fun _ ↦ none, fun i ↦ i⟩
  let u0 : Fin 2 := ⟨0, by decide⟩
  let u1 : Fin 2 := ⟨1, by decide⟩
  have hA : RepStrictHopChain st₀ val id (some u0) [HopSegment.singleton u0] :=
    repStrictHopChain_singleton st₀ val id u0 rfl rfl
  have hB : RepStrictHopChain st₀ val id (some u1) [HopSegment.singleton u1] :=
    repStrictHopChain_singleton st₀ val id u1 rfl rfl
  have hret1 : (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.1 = some u0 := by decide
  have hnext0 :
      (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.2.next u0 = some u1 := by decide
  have hnext1 :
      (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.2.next u1 = none := by decide
  have hhop0 : (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.2.hop u0 = u0 := by decide
  have hch : NextChain (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.2
      (hopMergeLiteral val id st₀ (some u0) (some u1)).ret.1 [u0, u1] := by
    rw [hret1]
    refine .cons u0 none [u1] (by decide) ?_
    rw [hnext0]
    refine .cons u1 none [] (by simp) ?_
    rw [hnext1]
    exact .nil none
  refine ⟨hA, hB, hch, hhop0, ?_⟩
  rintro ⟨segs, hstrict⟩
  have hflat : flattenSegs segs = [u0, u1] := NextChain.unique hstrict.nextChain hch
  cases segs with
  | nil => simp at hflat
  | cons s₁ rest =>
    cases rest with
    | nil =>
      have hs₁_nodes : s₁.nodes = [u0, u1] := by simpa [flattenSegs_singleton] using hflat
      have hs₁_head : s₁.head = u0 := HopSegment.head_eq_of_nodes_eq hs₁_nodes
      have hs₁_last : s₁.last = u1 :=
        HopSegment.last_eq_of_nodes_eq hs₁_nodes (List.cons_ne_nil u0 [u1])
      have hvalid := (hstrict.valid List.mem_cons_self).hop_eq
      rw [hs₁_head, hs₁_last, hhop0] at hvalid
      exact (by decide : u0 ≠ u1) hvalid
    | cons s₂ rest' =>
      have hpw := (List.pairwise_cons.mp hstrict.pairwise).1 s₂ List.mem_cons_self
      simp [HopSegment.segKey_const] at hpw

/-! ### Counterexample 2: Stability failure of literal Algorithm 3 on 5 equal-key elements -/

/-- Bottom-up mergesort (Algorithm 2) calling literal Algorithm 3 (`hopMergeLiteral`). -/
@[expose] def hopSortListLiteral {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    TimeM StepCost (Option (Fin xs.length) × LinkState xs.length × ℕ) :=
  bottomUpMergesortWith (hopMergeLiteral (valOfList xs) key)
    (LinkState.init xs.length) (LinkState.initHead xs.length)

/-- Counterexample 2 (Stability failure of literal Algorithm 3, `main.tex:226`, `main.tex:324-330`):
running Algorithm 2 with literal Algorithm 3 on the 5-element equal-key sequence
`[(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]` (keyed by `Prod.fst`) outputs
`[(1, 0), (1, 1), (1, 2), (1, 4), (1, 3)]`, placing `(1, 4)` before `(1, 3)` and violating
`IsStableSorted`. -/
theorem hopMergesortLiteral_not_stable :
    let xs : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]
    let res := hopSortListLiteral Prod.fst xs
    let outIdx : List (Fin xs.length) :=
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩]
    NextChain res.ret.2.1 res.ret.1 outIdx ∧
    outIdx.map (valOfList xs) = [(1, 0), (1, 1), (1, 2), (1, 4), (1, 3)] ∧
    ¬ IsStableSorted Prod.fst xs (outIdx.map (valOfList xs)) := by
  let xs : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]
  let res := hopSortListLiteral Prod.fst xs
  let i0 : Fin 5 := ⟨0, by decide⟩
  let i1 : Fin 5 := ⟨1, by decide⟩
  let i2 : Fin 5 := ⟨2, by decide⟩
  let i3 : Fin 5 := ⟨3, by decide⟩
  let i4 : Fin 5 := ⟨4, by decide⟩
  have hhd : res.ret.1 = some i0 := by decide
  have hn0 : res.ret.2.1.next i0 = some i1 := by decide
  have hn1 : res.ret.2.1.next i1 = some i2 := by decide
  have hn2 : res.ret.2.1.next i2 = some i4 := by decide
  have hn4 : res.ret.2.1.next i4 = some i3 := by decide
  have hn3 : res.ret.2.1.next i3 = none := by decide
  have hch : NextChain res.ret.2.1 res.ret.1 [i0, i1, i2, i4, i3] := by
    rw [hhd]
    refine .cons i0 none [i1, i2, i4, i3] (by decide) ?_
    rw [hn0]
    refine .cons i1 none [i2, i4, i3] (by decide) ?_
    rw [hn1]
    refine .cons i2 none [i4, i3] (by decide) ?_
    rw [hn2]
    refine .cons i4 none [i3] (by decide) ?_
    rw [hn4]
    refine .cons i3 none [] (by simp) ?_
    rw [hn3]
    exact .nil none
  have hmap : [i0, i1, i2, i4, i3].map (valOfList xs) =
      [(1, 0), (1, 1), (1, 2), (1, 4), (1, 3)] := rfl
  refine ⟨hch, hmap, ?_⟩
  intro hstab
  have hf := hstab.filter_eq 1
  rw [hmap] at hf
  exact (by decide :
    ([(1, 0), (1, 1), (1, 2), (1, 4), (1, 3)] : List (ℕ × ℕ)).filter
      (fun x ↦ decide (x.1 = 1)) ≠
    xs.filter (fun x ↦ decide (x.1 = 1))) hf

/-! ### Counterexample 3: Unbounded per-merge cost on iterated literal outputs -/

private theorem hopMergeLoop_allEqual_exact {n : ℕ} {κ : Type*} [LinearOrder κ]
    (c : κ) :
    ∀ (r : ℕ) (fuel : ℕ) (st : LinkState n) (p : Fin n)
      (a b : Option (Fin n)) (as bs : List (HopSegment n)),
      as.length = r →
      bs.length = r + 1 →
      RepWeakHopChain st (fun _ : Fin n ↦ c) id a as →
      RepWeakHopChain st (fun _ : Fin n ↦ c) id b bs →
      List.Disjoint (flattenSegs as) (flattenSegs bs) →
      p ∉ flattenSegs as →
      p ∉ flattenSegs bs →
      2 * r + 1 < fuel →
      let res := hopMergeLoop (fun _ : Fin n ↦ c) id fuel st p a b
      (segMerge (fun _ : Fin n ↦ c) id as bs).length = r + 1 ∧
      res.time.comparisons = r := by
  intro r
  induction r with
  | zero =>
    intro fuel st p a b as bs has hbs hA _ _ _ _ hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases as with
      | cons _ _ => simp at has
      | nil =>
        have ha : a = none := NextChainTo.nil_iff.mp hA.nextChain
        subst ha
        simp [hopMergeLoop_succ_none_left, hbs]
  | succ r ih =>
    intro fuel st p a b as bs has hbs hA hB hdisj hpA hpB hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases as with
      | nil => simp at has
      | cons sa as' =>
        cases bs with
        | nil => simp at hbs
        | cons sb bs' =>
          rcases hA.cons_next_hop with ⟨rfl, _, has'_w, hdisj_sa_as'⟩
          rcases hB.cons_next_hop with ⟨rfl, _, hbs'_w, hdisj_sb_bs'⟩
          have hsa_v := hA.valid List.mem_cons_self
          have hsb_v := hB.valid List.mem_cons_self
          let st₁ := st.setNext p (some sa.head)
          let st₂ := st₁.setNext sa.last (some sb.head)
          let st₃ := st₂.setHop sa.head sb.last
          have hmod_123 : st.ModifiesOnly st₃ (p :: sa.nodes) :=
            ((LinkState.modifiesOnly_setNext st p (some sa.head) List.mem_cons_self).trans
              (LinkState.modifiesOnly_setNext st₁ sa.last (some sb.head)
                (List.mem_cons_of_mem p sa.last_mem_nodes))).trans
              (LinkState.modifiesOnly_setHop st₂ sa.head sb.last
                (List.mem_cons_of_mem p sa.head_mem_nodes))
          have hp_as' : p ∉ flattenSegs as' :=
            fun h ↦ hpA (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
          have hp_bs' : p ∉ flattenSegs bs' :=
            fun h ↦ hpB (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
          have hdisj_sa_B : List.Disjoint sa.nodes (flattenSegs (sb :: bs')) :=
            fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_left _ hx) hxb
          have hdisj_A_sb : List.Disjoint (flattenSegs (sa :: as')) sb.nodes :=
            fun x hxa hxb ↦ hdisj hxa (by rw [flattenSegs_cons]; exact List.mem_append_left _ hxb)
          have has'₃ : RepWeakHopChain st₃ (fun _ ↦ c) id (st.next (st.hop sa.head)) as' :=
            has'_w.of_agreeOn (hmod_123.agreeOn_of_disjoint (fun x hx hxa ↦ by
              rcases List.mem_cons.mp hx with rfl | hx_sa
              · exact hp_as' hxa
              · exact hdisj_sa_as' hx_sa hxa))
          have hbs'₃ : RepWeakHopChain st₃ (fun _ ↦ c) id (st.next (st.hop sb.head)) bs' :=
            hbs'_w.of_agreeOn (hmod_123.agreeOn_of_disjoint (fun x hx hxb ↦ by
              rcases List.mem_cons.mp hx with rfl | hx_sa
              · exact hp_bs' hxb
              · exact hdisj_sa_B hx_sa
                  (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb)))
          have has'_len : as'.length = r := by simp only [List.length_cons] at has; omega
          have hbs'_len : bs'.length = r + 1 := by simp only [List.length_cons] at hbs; omega
          have hsub := ih f st₃ sb.last (st.next (st.hop sa.head)) (st.next (st.hop sb.head))
            as' bs' has'_len hbs'_len has'₃ hbs'₃
            (fun x hxa hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxa)
              (by rw [flattenSegs_cons]; exact List.mem_append_right _ hxb))
            (fun h ↦ hdisj_A_sb (by rw [flattenSegs_cons]; exact List.mem_append_right _ h)
              sb.last_mem_nodes)
            (fun h ↦ hdisj_sb_bs' sb.last_mem_nodes h) (by omega)
          dsimp only
          rw [hopMergeLoop_succ_some_some_eq (fun _ : Fin n ↦ c) id f st p sa.head sb.head rfl,
            segMerge_cons_cons_eq (fun _ : Fin n ↦ c) id (sa := sa) (sb := sb) as' bs' rfl]
          simp only [List.length_cons, TimeM.time_bind, StepCost.time_tickCmp,
            StepCost.add_comparisons, StepCost.cmp_comparisons, hsa_v.hop_eq, hsb_v.hop_eq]
          have hres_eq : hopMergeLoop (fun _ : Fin n ↦ c) id f st₃ sb.last
              (st.next sa.last) (st.next sb.last) =
            hopMergeLoop (fun _ : Fin n ↦ c) id f st₃ sb.last
              (st.next (st.hop sa.head)) (st.next (st.hop sb.head)) := by
            rw [hsa_v.hop_eq, hsb_v.hop_eq]
          rw [hres_eq]
          exact ⟨by omega, by omega⟩

/-- Merging two disjoint `m`-segment (`m ≥ 1`) all-equal-key weak hop-chains via literal
Algorithm 3 (`hopMergeLiteral`) yields a weak hop-chain with **exact** segment count `m + 1`
and performs **exact** comparison count `m`. -/
theorem hopMergeLiteral_allEqual_exact {n : ℕ} {κ : Type*} [LinearOrder κ]
    (c : κ) {st : LinkState n} {a b : Option (Fin n)} {as bs : List (HopSegment n)}
    {m : ℕ} (hm : 1 ≤ m) (has : as.length = m) (hbs : bs.length = m)
    (hA : RepWeakHopChain st (fun _ : Fin n ↦ c) id a as)
    (hB : RepWeakHopChain st (fun _ : Fin n ↦ c) id b bs)
    (hdisj : List.Disjoint (flattenSegs as) (flattenSegs bs)) :
    let res := hopMergeLiteral (fun _ : Fin n ↦ c) id st a b
    ∃ outSegs : List (HopSegment n),
      RepWeakHopChain res.ret.2 (fun _ : Fin n ↦ c) id res.ret.1 outSegs ∧
      (flattenSegs outSegs).Perm (flattenSegs as ++ flattenSegs bs) ∧
      st.ModifiesOnly res.ret.2 (flattenSegs as ++ flattenSegs bs) ∧
      outSegs.length = m + 1 ∧
      res.time.comparisons = m := by
  cases as with
  | nil => simp at has; omega
  | cons sa as' =>
    cases bs with
    | nil => simp at hbs; omega
    | cons sb bs' =>
      rcases hA.cons_next_hop with ⟨rfl, hsa_ch, has'_w, hdisj_sa_as'⟩
      rcases hB.cons_next_hop with ⟨rfl, _, _, _⟩
      have hsa_v := hA.valid List.mem_cons_self
      have hdisj_sa_B : List.Disjoint sa.nodes (flattenSegs (sb :: bs')) :=
        fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_left _ hx) hxb
      have hdisj_as'_B : List.Disjoint (flattenSegs as') (flattenSegs (sb :: bs')) :=
        fun x hx hxb ↦ hdisj (by rw [flattenSegs_cons]; exact List.mem_append_right _ hx) hxb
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
      have hfuel : as'.length + (sb :: bs').length < n := by
        simp only [List.length_cons] at hlen_le ⊢; omega
      have hsub := hopMergeLoop_spec (fun _ : Fin n ↦ c) id n st sa.last
        (st.next (st.hop sa.head)) (some sb.head) as' (sb :: bs')
        has'_w hB hdisj_as'_B
        (fun h ↦ hdisj_sa_as' sa.last_mem_nodes h)
        (fun h ↦ hdisj_sa_B sa.last_mem_nodes h) hfuel
      rcases hsub with ⟨hch, hval, hmod, hhop_last, _, _⟩
      have hexact := hopMergeLoop_allEqual_exact (n := n) c (m - 1) n st sa.last
        (st.next (st.hop sa.head)) (some sb.head) as' (sb :: bs')
        (by simp only [List.length_cons] at has; omega)
        (by omega) has'_w hB hdisj_as'_B
        (fun h ↦ hdisj_sa_as' sa.last_mem_nodes h)
        (fun h ↦ hdisj_sa_B sa.last_mem_nodes h)
        (by simp only [List.length_cons] at has hbs hlen_le; omega)
      let stEnd := (hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
        (st.next (st.hop sa.head)) (some sb.head)).ret
      have hsa_ch' : NextChainTo stEnd (some sa.head) (stEnd.next sa.last) sa.nodes := by
        refine hsa_ch.congr_init sa.nodes_ne_nil ?_
        intro i hi hne_last
        have hi_not_sub : i ∉ sa.last :: (flattenSegs as' ++ flattenSegs (sb :: bs')) := by
          simp only [List.mem_cons, List.mem_append, not_or]
          exact ⟨hne_last, fun hm ↦ hdisj_sa_as' hi hm, fun hm ↦ hdisj_sa_B hi hm⟩
        exact hmod.next_eq hi_not_sub
      have hsa_v' : sa.Valid stEnd (fun _ ↦ c) id := by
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
          (flattenSegs (segMerge (fun _ : Fin n ↦ c) id as' (sb :: bs'))) := by
        intro x hx hxm
        rcases List.mem_append.mp
            ((flattenSegs_segMerge_perm (fun _ : Fin n ↦ c) id as' (sb :: bs')).subset hxm)
          with h1 | h2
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
      refine ⟨sa :: segMerge (fun _ : Fin n ↦ c) id as' (sb :: bs'), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hopMergeLiteral_some_some_le (fun _ : Fin n ↦ c) id st sa.head sb.head (le_refl c)]
        simp only [TimeM.ret_bind, TimeM.ret_pure, hsa_v.hop_eq]
        have hres_eq : hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next sa.last) (some sb.head) =
          hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next (st.hop sa.head)) (some sb.head) := by rw [hsa_v.hop_eq]
        rw [hres_eq, repWeakHopChain_iff]
        refine ⟨by rw [flattenSegs_cons]; exact hsa_ch'.append hM_ch hdisj_sa_M, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hsa_v'
          · exact hval s hs'
        · exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_refl c
      · rw [flattenSegs_cons, flattenSegs_cons, List.append_assoc]
        exact List.Perm.append_left sa.nodes
          (flattenSegs_segMerge_perm (fun _ : Fin n ↦ c) id as' (sb :: bs'))
      · rw [hopMergeLiteral_some_some_le (fun _ : Fin n ↦ c) id st sa.head sb.head (le_refl c)]
        simp only [TimeM.ret_bind, TimeM.ret_pure, hsa_v.hop_eq]
        have hres_eq : hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next sa.last) (some sb.head) =
          hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next (st.hop sa.head)) (some sb.head) := by rw [hsa_v.hop_eq]
        rw [hres_eq]
        exact hmod_all
      · simp only [List.length_cons, hexact.1]; omega
      · rw [hopMergeLiteral_some_some_le (fun _ : Fin n ↦ c) id st sa.head sb.head (le_refl c)]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, StepCost.time_tickCmp,
          StepCost.add_comparisons, StepCost.cmp_comparisons, hsa_v.hop_eq]
        have hres_eq : hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next sa.last) (some sb.head) =
          hopMergeLoop (fun _ : Fin n ↦ c) id n st sa.last
            (st.next (st.hop sa.head)) (some sb.head) := by rw [hsa_v.hop_eq]
        rw [hres_eq, hexact.2]
        omega

/-- Balanced bottom-up binary-tree merge of `2 ^ d` singleton nodes `[base, ..., base + 2^d - 1]`
using literal Algorithm 3 (`hopMergeLiteral`). -/
@[expose] def balancedLiteralMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    (d : ℕ) → (base : ℕ) → base + 2 ^ d ≤ n → LinkState n →
    TimeM StepCost (Option (Fin n) × LinkState n)
  | 0, base, hle, st =>
    let u : Fin n := ⟨base, by omega⟩
    pure (some u, (st.setNext u none).setHop u u)
  | d + 1, base, hle, st => do
      let (hd₁, st₁) ← balancedLiteralMerge val key d base (by rw [Nat.pow_succ] at hle; omega) st
      let (hd₂, st₂) ← balancedLiteralMerge val key d (base + 2 ^ d)
        (by rw [Nat.pow_succ] at hle; omega) st₁
      hopMergeLiteral val key st₂ hd₁ hd₂

private def finRangeBlock {n : ℕ} (base len : ℕ) (hle : base + len ≤ n) : List (Fin n) :=
  (List.finRange len).map (fun i ↦ ⟨base + i.val, by omega⟩)

private theorem mem_finRangeBlock {n : ℕ} {base len : ℕ} {hle : base + len ≤ n} {u : Fin n} :
    u ∈ finRangeBlock base len hle ↔ base ≤ u.val ∧ u.val < base + len := by
  simp only [finRangeBlock, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt base⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨u.val - base, by omega⟩, Fin.ext (by dsimp; omega)⟩

private theorem balancedLiteralMerge_allOnes {n : ℕ} :
    ∀ (d base : ℕ) (hle : base + 2 ^ d ≤ n) (st : LinkState n),
      let res := balancedLiteralMerge (fun _ : Fin n ↦ (1 : ℕ)) id d base hle st
      ∃ outSegs : List (HopSegment n),
        RepWeakHopChain res.ret.2 (fun _ : Fin n ↦ (1 : ℕ)) id res.ret.1 outSegs ∧
        (flattenSegs outSegs).Perm (finRangeBlock base (2 ^ d) hle) ∧
        st.ModifiesOnly res.ret.2 (finRangeBlock base (2 ^ d) hle) ∧
        outSegs.length = d + 1 := by
  intro d
  induction d with
  | zero =>
    intro base hle st
    let u : Fin n := ⟨base, by omega⟩
    let st' := (st.setNext u none).setHop u u
    have hch : RepStrictHopChain st' (fun _ : Fin n ↦ (1 : ℕ)) id (some u)
        [HopSegment.singleton u] :=
      repStrictHopChain_singleton st' (fun _ ↦ 1) id u (by simp [st']) (by simp [st'])
    refine ⟨[HopSegment.singleton u], hch.toWeak, ?_, ?_, rfl⟩
    · have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
      simp only [flattenSegs_cons, flattenSegs_nil, List.append_nil, HopSegment.singleton_nodes,
        finRangeBlock, Nat.pow_zero, hfr1, List.map_singleton, Nat.add_zero]
      exact List.Perm.refl _
    · have hu_mem : u ∈ finRangeBlock base (2 ^ 0) hle :=
        mem_finRangeBlock.mpr ⟨le_rfl, by simp [u]⟩
      exact (LinkState.modifiesOnly_setNext st u none hu_mem).trans
        (LinkState.modifiesOnly_setHop (st.setNext u none) u u hu_mem)
  | succ d ih =>
    intro base hle st
    have hle1 : base + 2 ^ d ≤ n := by rw [Nat.pow_succ] at hle; omega
    have hle2 : base + 2 ^ d + 2 ^ d ≤ n := by rw [Nat.pow_succ] at hle; omega
    have h1 := ih base hle1 st
    rcases h1 with ⟨segs₁, hw₁, hperm₁, hmod₁, hlen₁⟩
    let r₁ := balancedLiteralMerge (fun _ : Fin n ↦ (1 : ℕ)) id d base hle1 st
    have h2 := ih (base + 2 ^ d) hle2 r₁.ret.2
    rcases h2 with ⟨segs₂, hw₂, hperm₂, hmod₂, hlen₂⟩
    let r₂ := balancedLiteralMerge (fun _ : Fin n ↦ (1 : ℕ)) id d (base + 2 ^ d) hle2 r₁.ret.2
    have hdisj_blk : List.Disjoint (finRangeBlock base (2 ^ d) hle1)
        (finRangeBlock (base + 2 ^ d) (2 ^ d) hle2) := by
      intro u hu1 hu2
      rw [mem_finRangeBlock] at hu1 hu2
      omega
    have hw₁' : RepWeakHopChain r₂.ret.2 (fun _ : Fin n ↦ (1 : ℕ)) id r₁.ret.1 segs₁ := by
      refine hw₁.of_agreeOn (hmod₂.agreeOn_of_disjoint ?_)
      intro x hx2 hx1
      exact hdisj_blk (hperm₁.subset hx1) hx2
    have hdisj_segs : List.Disjoint (flattenSegs segs₁) (flattenSegs segs₂) :=
      fun x hx1 hx2 ↦ hdisj_blk (hperm₁.subset hx1) (hperm₂.subset hx2)
    have hmerge := hopMergeLiteral_allEqual_exact (1 : ℕ) (Nat.succ_pos d) hlen₁ hlen₂
      hw₁' hw₂ hdisj_segs
    rcases hmerge with ⟨outSegs, hw_out, hperm_out, hmod_out, hlen_out, _⟩
    have hblk_perm : (finRangeBlock base (2 ^ d) hle1 ++
        finRangeBlock (base + 2 ^ d) (2 ^ d) hle2).Perm (finRangeBlock base (2 ^ (d + 1)) hle) := by
      have hnd1 : (finRangeBlock base (2 ^ d) hle1).Nodup :=
        (List.nodup_finRange _).map (fun a b hab ↦ Fin.ext (by simp at hab; omega))
      have hnd2 : (finRangeBlock (base + 2 ^ d) (2 ^ d) hle2).Nodup :=
        (List.nodup_finRange _).map (fun a b hab ↦ Fin.ext (by simp at hab; omega))
      have hndL : (finRangeBlock base (2 ^ d) hle1 ++
          finRangeBlock (base + 2 ^ d) (2 ^ d) hle2).Nodup :=
        List.nodup_append.mpr ⟨hnd1, hnd2, List.disjoint_iff_ne.mp hdisj_blk⟩
      have hndR : (finRangeBlock base (2 ^ (d + 1)) hle).Nodup :=
        (List.nodup_finRange _).map (fun a b hab ↦ Fin.ext (by simp at hab; omega))
      refine (List.perm_ext_iff_of_nodup hndL hndR).mpr fun u ↦ ?_
      simp only [List.mem_append, mem_finRangeBlock, Nat.pow_succ]
      omega
    have hsub1 : ∀ x ∈ finRangeBlock base (2 ^ d) hle1,
        x ∈ finRangeBlock base (2 ^ (d + 1)) hle :=
      fun x hx ↦ hblk_perm.subset (List.mem_append_left _ hx)
    have hsub2 : ∀ x ∈ finRangeBlock (base + 2 ^ d) (2 ^ d) hle2,
        x ∈ finRangeBlock base (2 ^ (d + 1)) hle :=
      fun x hx ↦ hblk_perm.subset (List.mem_append_right _ hx)
    have hsub_segs : ∀ x ∈ flattenSegs segs₁ ++ flattenSegs segs₂,
        x ∈ finRangeBlock base (2 ^ (d + 1)) hle := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hsub1 x (hperm₁.subset hx1)
      · exact hsub2 x (hperm₂.subset hx2)
    dsimp only [balancedLiteralMerge]
    simp only [TimeM.ret_bind]
    refine ⟨outSegs, hw_out,
      hperm_out.trans ((hperm₁.append hperm₂).trans hblk_perm),
      ((hmod₁.mono hsub1).trans (hmod₂.mono hsub2)).trans (hmod_out.mono hsub_segs),
      hlen_out⟩

/-- Counterexample 3 (Per-merge `O(p + q)` breakdown of literal Algorithm 3 on iterated outputs,
`main.tex:89-100`, `main.tex:324-330`): for every `d : ℕ`, merging two sorted outputs of
height-`d` balanced literal Algorithm 3 on all-`1` inputs — each containing only `p = q = 1`
distinct key — requires **exactly `d + 1` key comparisons**, violating any uniform `O(p + q)`
bound on subsequent merges (`main.tex:100`) as `d` grows. -/
theorem hopMergeLiteral_iterated_unbounded (d : ℕ) :
    let val : Fin (2 ^ (d + 1)) → ℕ := fun _ ↦ 1
    let r₁ := balancedLiteralMerge val id d 0 (by rw [Nat.pow_succ]; omega)
      (LinkState.init (2 ^ (d + 1)))
    let r₂ := balancedLiteralMerge val id d (2 ^ d) (by rw [Nat.pow_succ]; omega) r₁.ret.2
    let res := hopMergeLiteral val id r₂.ret.2 r₁.ret.1 r₂.ret.1
    ∃ segs₁ segs₂ : List (HopSegment (2 ^ (d + 1))),
      RepWeakHopChain r₂.ret.2 val id r₁.ret.1 segs₁ ∧
      RepWeakHopChain r₂.ret.2 val id r₂.ret.1 segs₂ ∧
      distinctKeyCount id ((flattenSegs segs₁).map val) = 1 ∧
      distinctKeyCount id ((flattenSegs segs₂).map val) = 1 ∧
      res.time.comparisons = d + 1 := by
  intro val r₁ r₂ res
  have hle1 : 0 + 2 ^ d ≤ 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  have hle2 : 2 ^ d + 2 ^ d ≤ 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  rcases balancedLiteralMerge_allOnes d 0 hle1 (LinkState.init (2 ^ (d + 1))) with
    ⟨segs₁, hw₁, hperm₁, _, hlen₁⟩
  rcases balancedLiteralMerge_allOnes d (2 ^ d) hle2 r₁.ret.2 with
    ⟨segs₂, hw₂, hperm₂, hmod₂, hlen₂⟩
  have hdisj_blk : List.Disjoint (finRangeBlock 0 (2 ^ d) hle1)
      (finRangeBlock (2 ^ d) (2 ^ d) hle2) := by
    intro u hu1 hu2; rw [mem_finRangeBlock] at hu1 hu2; omega
  have hw₁' : RepWeakHopChain r₂.ret.2 val id r₁.ret.1 segs₁ :=
    hw₁.of_agreeOn (hmod₂.agreeOn_of_disjoint (fun x hx2 hx1 ↦ hdisj_blk (hperm₁.subset hx1) hx2))
  have hdisj_segs : List.Disjoint (flattenSegs segs₁) (flattenSegs segs₂) :=
    fun x hx1 hx2 ↦ hdisj_blk (hperm₁.subset hx1) (hperm₂.subset hx2)
  have hmerge := hopMergeLiteral_allEqual_exact (1 : ℕ) (Nat.succ_pos d) hlen₁ hlen₂
    hw₁' hw₂ hdisj_segs
  rcases hmerge with ⟨_, _, _, _, _, hcmp⟩
  have hdk : ∀ (L : List (Fin (2 ^ (d + 1)))), L ≠ [] → distinctKeyCount id (L.map val) = 1 := by
    intro L hne
    exact distinctKeyCount_const id (fun h ↦ hne (List.map_eq_nil_iff.mp h)) (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
  have hne₁ : flattenSegs segs₁ ≠ [] := by
    have hlen := length_le_flattenSegs_length segs₁
    intro hnil; rw [hnil] at hlen; simp [hlen₁] at hlen
  have hne₂ : flattenSegs segs₂ ≠ [] := by
    have hlen := length_le_flattenSegs_length segs₂
    intro hnil; rw [hnil] at hlen; simp [hlen₂] at hlen
  exact ⟨segs₁, segs₂, hw₁', hw₂, hdk _ hne₁, hdk _ hne₂, hcmp⟩

end Papers.arxiv_2012_08589
