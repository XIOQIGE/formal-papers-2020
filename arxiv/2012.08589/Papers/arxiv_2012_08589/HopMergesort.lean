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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2012_08589.Baseline
public import Papers.arxiv_2012_08589.Defs
public import Papers.arxiv_2012_08589.HopMerge
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimized Bottom-Up Mergesort with Hop Pointers (Sections 5, 6 & 8; Appendix A)

This module connects Algorithm 2's binary-counter bottom-up driver (`bottomUpMergesortWith`)
with repaired Algorithm 3 (`hopMerge`) to formalize the full optimized linked-list mergesort
of Albert Tedja, *Sorting Lists with Equal Keys Using Mergesort in Linear Time*
(`arXiv:2012.08589`, `main.tex:76-141`, `main.tex:224-228`, `main.tex:278-360`).

## Main definitions

- `hopMergesort`: bottom-up linked-list mergesort using repaired Algorithm 3 (`hopMerge`).
- `hopSortList`: top-level hop-pointer mergesort operating on `LinkState xs.length`.

## Main results

- `hopTreePotential_le`: for all `k, h : ℕ`,
  `treePotential (fun j ↦ 2 * min (2 ^ j) k) h ≤ (Nat.clog 2 k + 2) * 2 ^ h`.
- `hopDrain_sum_le`: for any strictly increasing bit list `L` (`L.SortedLT`) and any `k : ℕ`,
  `(L.map (fun h ↦ 2 * min (2 ^ h) k)).sum ≤ 2 * (L.map (2 ^ ·)).sum`.
- `hopSortList_correct`: full correctness, maximal hop-pointer invariant (`RepStrictHopChain`),
  key-stability (`IsStableSorted`, `main.tex:226`), stack-depth bound `≤ d` for `xs.length < 2 ^ d`
  (`main.tex:65`), and non-asymptotic worst-case complexity bounds for **every** `n` and `k`:
  - `comparisons ≤ n * Nat.clog 2 k + 4 * n`,
  - `steps ≤ n * Nat.clog 2 k + 8 * n`.
- `hopSortList_countDistinct`: running `countDistinctByHops` on the sorted output returns
  `distinctKeyCount key xs` in `distinctKeyCount key xs` steps (`main.tex:228`).
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Top-level optimized bottom-up mergesort with hop pointers -/

/-- Optimized Bottom-Up Mergesort with Hop Pointers (Algorithm 2 driving repaired Algorithm 3,
`main.tex:102`, `main.tex:281-360`). -/
@[expose] def hopMergesort {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n) (hd : Option (Fin n)) :
    TimeM StepCost (Option (Fin n) × LinkState n × ℕ) :=
  bottomUpMergesortWith (hopMerge val key) st hd

/-- Run optimized bottom-up hop-pointer mergesort on a concrete list `xs : List α`. -/
@[expose] def hopSortList {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    TimeM StepCost (Option (Fin xs.length) × LinkState xs.length × ℕ) :=
  hopMergesort (valOfList xs) key (LinkState.init xs.length) (LinkState.initHead xs.length)

/-! ### Arithmetic bounds for Phase-1 tree potential and Phase-2 stack drain -/

private theorem le_two_pow_clog (k : ℕ) : k ≤ 2 ^ Nat.clog 2 k := by
  cases k with
  | zero => simp
  | succ k' => exact Nat.le_pow_clog (by decide : 1 < 2) (k' + 1)

private theorem succ_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

private theorem hopTreePotential_le_of_le (k h : ℕ) :
    treePotential (fun j ↦ 2 * min (2 ^ j) k) h ≤ h * 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [treePotential_succ, Nat.pow_succ]
    have hmin : min (2 ^ h) k ≤ 2 ^ h := Nat.min_le_left _ _
    have hmul : (h + 1) * (2 ^ h * 2) = 2 * (h * 2 ^ h) + 2 * 2 ^ h := by ring
    omega

private theorem hopTreePotential_add_le_of_ge (k : ℕ) :
    ∀ h : ℕ, Nat.clog 2 k ≤ h →
      treePotential (fun j ↦ 2 * min (2 ^ j) k) h + 2 * k ≤ (Nat.clog 2 k + 2) * 2 ^ h := by
  intro h
  induction h with
  | zero =>
    intro hle
    have hc0 : Nat.clog 2 k = 0 := Nat.le_zero.mp hle
    have hk : k ≤ 1 := by simpa [hc0] using le_two_pow_clog k
    simp [hc0]
    omega
  | succ h ih =>
    intro hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have h1 := hopTreePotential_le_of_le k (h + 1)
      have h2 : k ≤ 2 ^ (h + 1) := by rw [← heq]; exact le_two_pow_clog k
      have hmul : (Nat.clog 2 k + 2) * 2 ^ (h + 1) = (h + 1) * 2 ^ (h + 1) + 2 * 2 ^ (h + 1) := by
        rw [← heq]; ring
      omega
    · have hih := ih (by omega)
      rw [treePotential_succ, Nat.pow_succ]
      have hmin : min (2 ^ h) k ≤ k := Nat.min_le_right _ _
      have hmul : (Nat.clog 2 k + 2) * (2 ^ h * 2) = 2 * ((Nat.clog 2 k + 2) * 2 ^ h) := by ring
      omega

/-- Exact Phase-1 tree-potential bound for hop-pointer mergesort: for every `k, h : ℕ`,
a perfect binary merge tree of size `2 ^ h` over keys drawn from a `k`-key universe performs
at most `(⌈log₂ k⌉ + 2) * 2 ^ h` comparisons. -/
theorem hopTreePotential_le (k h : ℕ) :
    treePotential (fun j ↦ 2 * min (2 ^ j) k) h ≤ (Nat.clog 2 k + 2) * 2 ^ h := by
  by_cases hle : h ≤ Nat.clog 2 k
  · calc treePotential (fun j ↦ 2 * min (2 ^ j) k) h
        ≤ h * 2 ^ h := hopTreePotential_le_of_le k h
      _ ≤ (Nat.clog 2 k + 2) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
  · have hge := hopTreePotential_add_le_of_ge k h (by omega)
    omega

/-- Exact Phase-2 stack-drain bound for hop-pointer mergesort: for any strictly increasing list
`L` of bit exponents (`L.SortedLT`) and any key-count bound `k`,
`∑_{h ∈ L} 2 * min(2^h, k) ≤ 2 * ∑_{h ∈ L} 2^h`. -/
theorem hopDrain_sum_le (k : ℕ) {L : List ℕ} (hsorted : L.SortedLT) :
    (L.map (fun h ↦ 2 * min (2 ^ h) k)).sum ≤ 2 * (L.map (2 ^ ·)).sum := by
  let c := Nat.clog 2 k
  let Llt := L.filter (fun h ↦ decide (h < c))
  let Lge := L.filter (fun h ↦ decide (c ≤ h))
  have hpart_min :
      (L.map (fun h ↦ 2 * min (2 ^ h) k)).sum =
      (Llt.map (fun h ↦ 2 * min (2 ^ h) k)).sum + (Lge.map (fun h ↦ 2 * min (2 ^ h) k)).sum := by
    clear hsorted
    induction L with
    | nil => simp [Llt, Lge]
    | cons a rest ih =>
      simp only [Llt, Lge, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
      by_cases hlt : a < c
      · have hnge : ¬ c ≤ a := by omega
        simp only [decide_eq_true hlt, decide_eq_false hnge, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        omega
      · have hge : c ≤ a := by omega
        simp only [decide_eq_false hlt, decide_eq_true hge, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        omega
  have hpart_pow :
      (L.map (2 ^ ·)).sum = (Llt.map (2 ^ ·)).sum + (Lge.map (2 ^ ·)).sum := by
    clear hsorted hpart_min
    induction L with
    | nil => simp [Llt, Lge]
    | cons a rest ih =>
      simp only [Llt, Lge, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
      by_cases hlt : a < c
      · have hnge : ¬ c ≤ a := by omega
        simp only [decide_eq_true hlt, decide_eq_false hnge, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        omega
      · have hge : c ≤ a := by omega
        simp only [decide_eq_false hlt, decide_eq_true hge, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        omega
  have hlt_bound : (Llt.map (fun h ↦ 2 * min (2 ^ h) k)).sum ≤ 2 * (Llt.map (2 ^ ·)).sum := by
    clear hsorted hpart_min hpart_pow
    induction Llt with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have : min (2 ^ a) k ≤ 2 ^ a := Nat.min_le_left _ _
      omega
  have hge_bound : (Lge.map (fun h ↦ 2 * min (2 ^ h) k)).sum ≤ 2 * (Lge.map (2 ^ ·)).sum := by
    cases hLge : Lge with
    | nil => simp
    | cons g0 gRest =>
      have hge_sorted : (g0 :: gRest).SortedLT := by
        rw [← hLge, List.sortedLT_iff_pairwise]
        exact (List.sortedLT_iff_pairwise.mp hsorted).filter _
      have hge_nd : (g0 :: gRest).Nodup := hge_sorted.nodup
      have hne : g0 :: gRest ≠ [] := List.cons_ne_nil g0 gRest
      let M := (g0 :: gRest).getLast hne
      have hM_mem : M ∈ g0 :: gRest := List.getLast_mem hne
      have hM_ge_c : c ≤ M := by
        have hmem_f : M ∈ Lge := by rw [hLge]; exact hM_mem
        exact of_decide_eq_true (List.mem_filter.mp hmem_f).2
      have h_all_bounds : ∀ h ∈ g0 :: gRest, c ≤ h ∧ h ≤ M := by
        intro h hh
        have hmem_f : h ∈ Lge := by rw [hLge]; exact hh
        have hc_le : c ≤ h := of_decide_eq_true (List.mem_filter.mp hmem_f).2
        refine ⟨hc_le, ?_⟩
        rcases List.getElem_of_mem hh with ⟨idx, hidx, rfl⟩
        have hM_eq : M = (g0 :: gRest)[(g0 :: gRest).length - 1]'(by simp) := by
          simp [M, List.getLast_eq_getElem]
        rw [hM_eq]
        exact hge_sorted.getElem_le_getElem_iff.mpr (by omega)
      have hlen_le : (g0 :: gRest).length ≤ M - c + 1 := by
        have hsub : (g0 :: gRest).toFinset ⊆ Finset.Icc c M := by
          intro h hh
          rw [List.mem_toFinset] at hh
          exact Finset.mem_Icc.mpr (h_all_bounds h hh)
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hge_nd, Nat.card_Icc] at hcard
        omega
      have hsum_min_le : ((g0 :: gRest).map (fun h ↦ 2 * min (2 ^ h) k)).sum ≤
          (g0 :: gRest).length * (2 * k) := by
        clear hLge hge_sorted hge_nd hne M hM_mem hM_ge_c h_all_bounds hlen_le
        induction (g0 :: gRest) with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have : min (2 ^ a) k ≤ k := Nat.min_le_right _ _
          have : (rest.length + 1) * (2 * k) = rest.length * (2 * k) + 2 * k := by ring
          omega
      have hpow_M_le : 2 ^ M ≤ ((g0 :: gRest).map (2 ^ ·)).sum := by
        have hmem_pow : 2 ^ M ∈ (g0 :: gRest).map (2 ^ ·) :=
          List.mem_map.mpr ⟨M, hM_mem, rfl⟩
        exact List.le_sum_of_mem hmem_pow
      have hkc : k ≤ 2 ^ c := le_two_pow_clog k
      have hlen_pow : (g0 :: gRest).length ≤ 2 ^ (M - c) :=
        le_trans hlen_le (succ_le_two_pow (M - c))
      have hpow_mul : 2 ^ (M - c) * (2 * 2 ^ c) = 2 * 2 ^ M := by
        calc 2 ^ (M - c) * (2 * 2 ^ c)
            = 2 * (2 ^ (M - c) * 2 ^ c) := by ring
          _ = 2 * 2 ^ (M - c + c) := by rw [← Nat.pow_add]
          _ = 2 * 2 ^ M := by rw [Nat.sub_add_cancel hM_ge_c]
      have hmul_le : (g0 :: gRest).length * (2 * k) ≤ 2 ^ (M - c) * (2 * 2 ^ c) :=
        Nat.mul_le_mul hlen_pow (by omega)
      omega
  omega

/-! ### Stack-invariant and complexity proof for Hop-Pointer Bottom-Up Mergesort -/

private abbrev HopStackChains {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n)
    (stack : List (Option (Fin n))) (entries : List (List (HopSegment n))) : Prop :=
  List.Forall₂ (fun hd segs ↦ RepStrictHopChain st val key hd segs) stack entries

private theorem hopStackChains_of_agreeOn {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {val : Fin n → α} {key : α → κ} {st₁ st₂ : LinkState n}
    {stack : List (Option (Fin n))} {entries : List (List (HopSegment n))}
    (h : HopStackChains val key st₁ stack entries)
    (hag : st₁.AgreeOn st₂ (entries.map flattenSegs).flatten) :
    HopStackChains val key st₂ stack entries := by
  induction h with
  | nil => exact .nil
  | cons hab hrest ih =>
    refine .cons (hab.of_agreeOn (hag.mono fun x hx ↦ ?_))
      (ih (hag.mono fun x hx ↦ ?_))
    · rw [List.map_cons, List.flatten_cons]; exact List.mem_append_left _ hx
    · rw [List.map_cons, List.flatten_cons]; exact List.mem_append_right _ hx

private theorem pairwise_disjoint_flatten_cons' {α : Type*} {L : List α} {Ls : List (List α)}
    (h : (L :: Ls).flatten.Nodup) :
    L.Nodup ∧ Ls.flatten.Nodup ∧ List.Disjoint L Ls.flatten := by
  rw [List.flatten_cons, List.nodup_append] at h
  exact ⟨h.1, h.2.1, List.disjoint_iff_ne.mpr h.2.2⟩

private theorem mergeCarry_hop_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (K : ℕ)
    (hK : distinctKeyCount key ((List.finRange n).map val) ≤ K) :
    ∀ (t : ℕ) (b : ℕ) (st : LinkState n)
      (stack : List (Option (Fin n))) (cur : Option (Fin n))
      (hi : List ℕ) (entries : List (List (HopSegment n)))
      (curS : List (HopSegment n)) (lvl : ℕ),
      trailingOnes b = t →
      entries.map (fun s ↦ (flattenSegs s).length) =
        (List.range t).map (fun j ↦ 2 ^ (lvl + j)) ++ hi.map (2 ^ ·) →
      HopStackChains val key st stack entries →
      RepStrictHopChain st val key cur curS →
      (flattenSegs curS).length = 2 ^ lvl →
      (flattenSegs curS :: entries.map flattenSegs).flatten.Nodup →
      let res := mergeCarry (hopMerge val key) st b stack cur
      ∃ (restE : List (List (HopSegment n))) (mergedS : List (HopSegment n)),
        restE.map (fun s ↦ (flattenSegs s).length) = hi.map (2 ^ ·) ∧
        HopStackChains val key res.ret.2.2 res.ret.1 restE ∧
        RepStrictHopChain res.ret.2.2 val key res.ret.2.1 mergedS ∧
        (flattenSegs mergedS).length = 2 ^ (lvl + t) ∧
        (flattenSegs mergedS :: restE.map flattenSegs).flatten.Nodup ∧
        (flattenSegs mergedS).Perm
          (((entries.take t).reverse.map flattenSegs).flatten ++ flattenSegs curS) ∧
        (∀ k : κ,
          ((flattenSegs mergedS).map val).filter (fun x ↦ decide (key x = k)) =
          ((((entries.take t).reverse.map flattenSegs).flatten ++ flattenSegs curS).map val).filter
            (fun x ↦ decide (key x = k))) ∧
        restE = entries.drop t ∧
        st.ModifiesOnly res.ret.2.2
          (((entries.take t).map flattenSegs).flatten ++ flattenSegs curS) ∧
        res.time.comparisons ≤
          ((List.range t).map (fun j ↦ 2 * min (2 ^ (lvl + j)) K)).sum ∧
        res.time.steps ≤ res.time.comparisons + 2 * t := by
  intro t
  induction t with
  | zero =>
    intro b st stack cur hi entries curS lvl ht hbits hchains hcur hcur_len hnd
    have heven : b % 2 = 0 := by
      by_contra hne
      have hodd : b % 2 = 1 := by omega
      rw [trailingOnes_odd hodd] at ht
      omega
    rw [mergeCarry_even _ st heven stack cur]
    simp only [TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
    refine ⟨entries, curS, by simpa using hbits, hchains, hcur, by simpa using hcur_len, hnd,
      by simp, by simp, by simp, LinkState.ModifiesOnly.refl st _, Nat.zero_le _, Nat.zero_le _⟩
  | succ t ih =>
    intro b st stack cur hi entries curS lvl ht hbits hchains hcur hcur_len hnd
    have hodd : b % 2 = 1 := by
      by_contra hne
      have hev : b % 2 = 0 := by omega
      rw [trailingOnes_even hev] at ht
      omega
    have ht_div : trailingOnes (b / 2) = t := by
      rw [trailingOnes_odd hodd] at ht
      omega
    cases hchains with
    | nil =>
      simp [List.range_succ_eq_map] at hbits
    | @cons aHd aS restStack restEntries ha hrest_chains =>
      have hbits_cons : (flattenSegs aS).length = 2 ^ lvl ∧
          restEntries.map (fun s ↦ (flattenSegs s).length) =
            (List.range t).map (fun j ↦ 2 ^ (lvl + 1 + j)) ++ hi.map (2 ^ ·) := by
        rw [List.range_succ_eq_map] at hbits
        simp only [List.map_cons, List.cons_append, List.map_map, Function.comp_def,
          Nat.add_zero] at hbits
        rcases List.cons.inj hbits with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro j _
        congr 1
        omega
      have hnd' := pairwise_disjoint_flatten_cons' hnd
      have hnd'' := pairwise_disjoint_flatten_cons' (by simpa [List.map_cons] using hnd'.2.1)
      have hdisj_ac : List.Disjoint (flattenSegs aS) (flattenSegs curS) := by
        intro x hxa hxc
        exact hnd'.2.2 hxc
          (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_left _ hxa)
      have hmerge := hopMerge_spec val key ha hcur hdisj_ac
      rcases hmerge with ⟨hm_s, hm_mod, hm_cmp, hm_st⟩
      let resM := hopMerge val key st aHd cur
      let M := segMerge val key aS curS
      have hM_perm : (flattenSegs M).Perm (flattenSegs aS ++ flattenSegs curS) :=
        flattenSegs_segMerge_perm val key aS curS
      have hM_len : (flattenSegs M).length = 2 ^ (lvl + 1) := by
        rw [hM_perm.length_eq, List.length_append, hbits_cons.1, hcur_len, Nat.pow_succ]
        omega
      have hdisj_M_rest : List.Disjoint (flattenSegs M) (restEntries.map flattenSegs).flatten := by
        intro x hx hxr
        rcases List.mem_append.mp (hM_perm.subset hx) with hxa | hxc
        · exact hnd''.2.2 hxa hxr
        · exact hnd'.2.2 hxc
            (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_right _ hxr)
      have hnd_M_rest : (flattenSegs M :: restEntries.map flattenSegs).flatten.Nodup := by
        rw [List.flatten_cons, List.nodup_append]
        exact ⟨hm_s.nextChain.nodup, hnd''.2.1, List.disjoint_iff_ne.mp hdisj_M_rest⟩
      have hag_rest : st.AgreeOn resM.ret.2 (restEntries.map flattenSegs).flatten := by
        apply hm_mod.agreeOn_of_disjoint
        intro x hx hxr
        rcases List.mem_append.mp hx with hxa | hxc
        · exact hnd''.2.2 hxa hxr
        · exact hnd'.2.2 hxc
            (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_right _ hxr)
      have hrest_chains' : HopStackChains val key resM.ret.2 restStack restEntries :=
        hopStackChains_of_agreeOn hrest_chains hag_rest
      have hsub := ih (b / 2) resM.ret.2 restStack resM.ret.1 hi restEntries M (lvl + 1)
        ht_div hbits_cons.2 hrest_chains' hm_s hM_len hnd_M_rest
      rcases hsub with ⟨restE, mergedS, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rw [mergeCarry_odd _ st hodd aHd restStack cur]
      simp only [TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
        StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
      refine ⟨restE, mergedS, h2, h3, h4, ?_, h6, ?_, ?_, by simpa using h9, ?_, ?_, ?_⟩
      · rw [h5]; congr 1; omega
      · have htake : (((aS :: restEntries).take (t + 1)).reverse.map flattenSegs).flatten ++
              flattenSegs curS =
            ((restEntries.take t).reverse.map flattenSegs).flatten ++
              (flattenSegs aS ++ flattenSegs curS) := by
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        rw [htake]
        exact h7.trans (List.Perm.append_left _ hM_perm)
      · intro k
        rw [h8 k]
        have htake : (((aS :: restEntries).take (t + 1)).reverse.map flattenSegs).flatten ++
              flattenSegs curS =
            ((restEntries.take t).reverse.map flattenSegs).flatten ++
              (flattenSegs aS ++ flattenSegs curS) := by
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        rw [htake, List.map_append, List.map_append, List.filter_append, List.filter_append]
        congr 1
        exact filter_flattenSegs_segMerge val key (fun _ hs ↦ ha.valid hs)
          (fun _ hs ↦ hcur.valid hs) ha.pairwise hcur.pairwise k
      · have hmod1 : st.ModifiesOnly resM.ret.2
            ((((aS :: restEntries).take (t + 1)).map flattenSegs).flatten ++ flattenSegs curS) :=
          hm_mod.mono (fun x hx ↦ by
            simp only [List.take_succ_cons, List.map_cons, List.flatten_cons,
              List.mem_append] at hx ⊢
            tauto)
        have hmod2 : resM.ret.2.ModifiesOnly
            (mergeCarry (hopMerge val key) resM.ret.2 (b / 2) restStack resM.ret.1).ret.2.2
            ((((aS :: restEntries).take (t + 1)).map flattenSegs).flatten ++ flattenSegs curS) :=
          h10.mono (fun x hx ↦ by
            simp only [List.take_succ_cons, List.map_cons, List.flatten_cons,
              List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact Or.inl (Or.inr h)
            · rcases List.mem_append.mp (hM_perm.subset h) with ha' | hc'
              · exact Or.inl (Or.inl ha')
              · exact Or.inr hc')
        exact hmod1.trans hmod2
      · have ha_len_le : aS.length ≤ min (2 ^ lvl) K := by
          rw [ha.segs_length_eq_distinctKeyCount]
          refine le_min ?_ ?_
          · calc distinctKeyCount key ((flattenSegs aS).map val)
                ≤ ((flattenSegs aS).map val).length := distinctKeyCount_le_length key _
              _ = 2 ^ lvl := by rw [List.length_map, hbits_cons.1]
          · calc distinctKeyCount key ((flattenSegs aS).map val)
                ≤ distinctKeyCount key ((List.finRange n).map val) :=
                  distinctKeyCount_le_of_subset key (fun x hx ↦ by
                    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
              _ ≤ K := hK
        have hcur_len_le : curS.length ≤ min (2 ^ lvl) K := by
          rw [hcur.segs_length_eq_distinctKeyCount]
          refine le_min ?_ ?_
          · calc distinctKeyCount key ((flattenSegs curS).map val)
                ≤ ((flattenSegs curS).map val).length := distinctKeyCount_le_length key _
              _ = 2 ^ lvl := by rw [List.length_map, hcur_len]
          · calc distinctKeyCount key ((flattenSegs curS).map val)
                ≤ distinctKeyCount key ((List.finRange n).map val) :=
                  distinctKeyCount_le_of_subset key (fun x hx ↦ by
                    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
              _ ≤ K := hK
        have hcm1 : resM.time.comparisons ≤ 2 * min (2 ^ lvl) K := by
          dsimp only [resM]; omega
        have hsum : ((List.range (t + 1)).map (fun j ↦ 2 * min (2 ^ (lvl + j)) K)).sum =
            2 * min (2 ^ lvl) K +
              ((List.range t).map (fun j ↦ 2 * min (2 ^ (lvl + 1 + j)) K)).sum := by
          rw [List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Nat.add_zero]
          congr 1
          congr 1
          apply List.map_congr_left
          intro j _
          congr 2
          congr 1
          omega
        rw [hsum]
        dsimp only [resM] at hcm1 h11 ⊢
        omega
      · dsimp only [resM] at hm_st h12 ⊢
        omega

private theorem insertLoop_hop_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (K : ℕ)
    (hK : distinctKeyCount key ((List.finRange n).map val) ≤ K) :
    ∀ (fuel : ℕ) (st : LinkState n) (hd : Option (Fin n)) (rem : List (Fin n))
      (stack : List (Option (Fin n))) (entries : List (List (HopSegment n)))
      (c maxD : ℕ) (pref : List (Fin n)),
      rem.length ≤ fuel →
      NextChain st hd rem →
      (∀ u ∈ rem, st.hop u = u) →
      entries.map (fun s ↦ (flattenSegs s).length) = c.bitIndices.map (2 ^ ·) →
      HopStackChains val key st stack entries →
      (rem :: entries.map flattenSegs).flatten.Nodup →
      (entries.reverse.map flattenSegs).flatten.Perm pref →
      (∀ k : κ,
        ((entries.reverse.map flattenSegs).flatten.map val).filter (fun x ↦ decide (key x = k)) =
        (pref.map val).filter (fun x ↦ decide (key x = k))) →
      let res := insertLoop (hopMerge val key) fuel st hd stack c maxD
      ∃ (outE : List (List (HopSegment n))),
        outE.map (fun s ↦ (flattenSegs s).length) = (c + rem.length).bitIndices.map (2 ^ ·) ∧
        HopStackChains val key res.ret.2.1 res.ret.1 outE ∧
        (outE.map flattenSegs).flatten.Nodup ∧
        (outE.reverse.map flattenSegs).flatten.Perm (pref ++ rem) ∧
        (∀ k : κ,
          ((outE.reverse.map flattenSegs).flatten.map val).filter (fun x ↦ decide (key x = k)) =
          ((pref ++ rem).map val).filter (fun x ↦ decide (key x = k))) ∧
        (∀ d : ℕ, c + rem.length < 2 ^ d → maxD ≤ d → res.ret.2.2 ≤ d) ∧
        ((c.bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum +
            res.time.comparisons ≤
          ((c + rem.length).bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum) ∧
        (res.time.steps + 2 * (c + rem.length).bitIndices.length ≤
          res.time.comparisons + 2 * c.bitIndices.length + 3 * rem.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hd rem stack entries c maxD pref hfuel hrem _ hbits hchains hnd hperm hstab
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    subst hnil
    simp only [insertLoop_zero, List.length_nil, add_zero, List.append_nil, TimeM.ret_pure,
      TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
    refine ⟨entries, hbits, hchains, (pairwise_disjoint_flatten_cons' hnd).2.1, hperm, hstab,
      fun _ _ hmax ↦ hmax, le_rfl, by omega⟩
  | succ f ih =>
    intro st hd rem stack entries c maxD pref hfuel hrem hrem_hop hbits hchains hnd hperm hstab
    cases rem with
    | nil =>
      have hhd : hd = none := NextChainTo.nil_iff.mp hrem
      subst hhd
      simp only [insertLoop_succ_none, List.length_nil, add_zero, List.append_nil, TimeM.ret_pure,
        TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
      refine ⟨entries, hbits, hchains, (pairwise_disjoint_flatten_cons' hnd).2.1, hperm, hstab,
        fun _ _ hmax ↦ hmax, le_rfl, by omega⟩
    | cons u rest =>
      rcases NextChainTo.cons_iff.mp hrem with ⟨rfl, hu_rest, hrest⟩
      have hnd_top := pairwise_disjoint_flatten_cons' hnd
      have hu_entries : u ∉ (entries.map flattenSegs).flatten :=
        fun hm ↦ hnd_top.2.2 List.mem_cons_self hm
      let st₁ := st.setNext u none
      have hrest₁ : NextChain st₁ (st.next u) rest :=
        hrest.congr (fun i hi ↦
          (LinkState.setNext_next_of_ne st none (fun h : i = u ↦ hu_rest (h ▸ hi))).symm)
      have hchains₁ : HopStackChains val key st₁ stack entries := by
        refine hopStackChains_of_agreeOn hchains ?_
        refine (LinkState.modifiesOnly_setNext st u none
          (List.mem_singleton_self u)).agreeOn_of_disjoint ?_
        intro x hx hxe
        exact hu_entries (by simp only [List.mem_singleton] at hx; exact hx ▸ hxe)
      have hu_strict : RepStrictHopChain st₁ val key (some u) [HopSegment.singleton u] :=
        repStrictHopChain_singleton st₁ val key u (by simp [st₁])
          (by simp only [st₁, LinkState.setNext_hop]; exact hrem_hop u List.mem_cons_self)
      have hnd_u_entries : (flattenSegs [HopSegment.singleton u] ::
          entries.map flattenSegs).flatten.Nodup := by
        simp only [flattenSegs_cons, flattenSegs_nil, List.append_nil, HopSegment.singleton_nodes,
          List.flatten_cons, List.nodup_append]
        exact ⟨List.nodup_singleton u, hnd_top.2.1, fun x hx y hy heq ↦
          hu_entries (by simp only [List.mem_singleton] at hx; exact hx ▸ heq ▸ hy)⟩
      rcases bitIndices_succ_decomp c with ⟨hi, hbits_c, hbits_succ⟩
      have hbits' : entries.map (fun s ↦ (flattenSegs s).length) =
          (List.range (trailingOnes c)).map (fun j ↦ 2 ^ (0 + j)) ++ hi.map (2 ^ ·) := by
        rw [hbits, hbits_c, List.map_append]
        simp
      have hcarry := mergeCarry_hop_spec val key K hK (trailingOnes c) c st₁ stack (some u) hi
        entries [HopSegment.singleton u] 0 rfl hbits' hchains₁ hu_strict (by simp) hnd_u_entries
      rcases hcarry with ⟨restE, mergedS, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      let resC := mergeCarry (hopMerge val key) st₁ c stack (some u)
      have hdisj_mod_rest : List.Disjoint
          (((entries.take (trailingOnes c)).map flattenSegs).flatten ++
            flattenSegs [HopSegment.singleton u]) rest := by
        intro x hx hxr
        rcases List.mem_append.mp hx with hxe | hxu
        · rcases List.mem_flatten.mp hxe with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
          exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
            (List.mem_flatten.mpr ⟨flattenSegs s,
              List.mem_map.mpr ⟨s, List.mem_of_mem_take hs, rfl⟩, hxl⟩)
        · simp only [flattenSegs_cons, flattenSegs_nil, List.append_nil,
            HopSegment.singleton_nodes, List.mem_singleton] at hxu
          exact hu_rest (hxu ▸ hxr)
      have hag_rest : st₁.AgreeOn resC.ret.2.2 rest := h10.agreeOn_of_disjoint hdisj_mod_rest
      have hrest₂ : NextChain resC.ret.2.2 (st.next u) rest := hrest₁.of_agreeOn hag_rest
      have hrest_hop₂ : ∀ v ∈ rest, resC.ret.2.2.hop v = v := by
        intro v hv
        rw [← hag_rest.hop_eq hv]
        exact hrem_hop v (List.mem_cons_of_mem u hv)
      have hnd_next : (rest :: (mergedS :: restE).map flattenSegs).flatten.Nodup := by
        rw [List.map_cons, List.flatten_cons, List.nodup_append]
        refine ⟨hrest.nodup, h6, List.disjoint_iff_ne.mp ?_⟩
        intro x hxr hxm
        rw [List.flatten_cons, List.mem_append] at hxm
        rcases hxm with hx_merged | hx_restE
        · rcases List.mem_append.mp (h7.subset hx_merged) with hxe | hxu
          · rcases List.mem_flatten.mp hxe with ⟨l, hl, hxl⟩
            rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
            have hs' : s ∈ entries.take (trailingOnes c) := List.mem_reverse.mp hs
            exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
              (List.mem_flatten.mpr ⟨flattenSegs s,
                List.mem_map.mpr ⟨s, List.mem_of_mem_take hs', rfl⟩, hxl⟩)
          · simp only [flattenSegs_cons, flattenSegs_nil, List.append_nil,
              HopSegment.singleton_nodes, List.mem_singleton] at hxu
            exact hu_rest (hxu ▸ hxr)
        · rw [h9] at hx_restE
          rcases List.mem_flatten.mp hx_restE with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
          exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
            (List.mem_flatten.mpr ⟨flattenSegs s,
              List.mem_map.mpr ⟨s, List.mem_of_mem_drop hs, rfl⟩, hxl⟩)
      have hchains_next : HopStackChains val key resC.ret.2.2 (resC.ret.2.1 :: resC.ret.1)
          (mergedS :: restE) :=
        .cons h4 h3
      have hbits_next : (mergedS :: restE).map (fun s ↦ (flattenSegs s).length) =
          (c + 1).bitIndices.map (2 ^ ·) := by
        rw [hbits_succ]
        simp only [List.map_cons, h2, h5, zero_add]
      have hsplit_entries :
          ((entries.drop (trailingOnes c)).reverse.map flattenSegs).flatten ++
            ((entries.take (trailingOnes c)).reverse.map flattenSegs).flatten =
          (entries.reverse.map flattenSegs).flatten := by
        rw [← List.flatten_append, ← List.map_append, ← List.reverse_append, List.take_append_drop]
      have hperm_next :
          ((mergedS :: restE).reverse.map flattenSegs).flatten.Perm (pref ++ [u]) := by
        rw [List.reverse_cons, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, h9]
        have hu_flat : flattenSegs [HopSegment.singleton u] = [u] := rfl
        have hstep1 : (((entries.drop (trailingOnes c)).reverse.map flattenSegs).flatten ++
              flattenSegs mergedS).Perm
            (((entries.drop (trailingOnes c)).reverse.map flattenSegs).flatten ++
              (((entries.take (trailingOnes c)).reverse.map flattenSegs).flatten ++ [u])) :=
          List.Perm.append_left _ (hu_flat ▸ h7)
        have hstep2 : (((entries.drop (trailingOnes c)).reverse.map flattenSegs).flatten ++
            (((entries.take (trailingOnes c)).reverse.map flattenSegs).flatten ++ [u])) =
            (entries.reverse.map flattenSegs).flatten ++ [u] := by
          rw [← List.append_assoc, hsplit_entries]
        exact (hstep2 ▸ hstep1).trans (List.Perm.append_right [u] hperm)
      have hstab_next : ∀ k : κ,
          (((mergedS :: restE).reverse.map flattenSegs).flatten.map val).filter
            (fun x ↦ decide (key x = k)) =
          ((pref ++ [u]).map val).filter (fun x ↦ decide (key x = k)) := by
        intro k
        have hu_flat : flattenSegs [HopSegment.singleton u] = [u] := rfl
        rw [List.reverse_cons, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, h9, List.map_append, List.filter_append, h8 k, hu_flat,
          List.map_append, List.filter_append, ← List.append_assoc,
          ← List.filter_append, ← List.map_append, hsplit_entries, hstab k,
          List.map_append, List.filter_append]
      have hlen_stack'' : (resC.ret.2.1 :: resC.ret.1).length = (c + 1).bitIndices.length := by
        have hlen1 := hchains_next.length_eq
        have hlen2 := congrArg List.length hbits_next
        simp only [List.length_map] at hlen2
        omega
      have hsub := ih resC.ret.2.2 (st.next u) rest (resC.ret.2.1 :: resC.ret.1) (mergedS :: restE)
        (c + 1) (max maxD (resC.ret.2.1 :: resC.ret.1).length) (pref ++ [u])
        (by simp only [List.length_cons] at hfuel; omega) hrest₂ hrest_hop₂ hbits_next hchains_next
        hnd_next hperm_next hstab_next
      rcases hsub with ⟨outE, o2, o3, o4, o5, o6, o7, o8, o9⟩
      simp only [insertLoop_succ_some, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
        StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
      have hadd_eq : c + (u :: rest).length = c + 1 + rest.length := by
        simp only [List.length_cons]; omega
      have happ_eq : pref ++ u :: rest = pref ++ [u] ++ rest := by simp
      refine ⟨outE, by rw [hadd_eq]; exact o2, o3, o4, by rw [happ_eq]; exact o5,
        by rw [happ_eq]; exact o6, ?_, ?_, ?_⟩
      · intro d hlt hmax_le
        have hlt' : c + 1 + rest.length < 2 ^ d := by omega
        have hlt_c1 : c + 1 < 2 ^ d := by omega
        have hlen_le_d : (resC.ret.2.1 :: resC.ret.1).length ≤ d := by
          rw [hlen_stack'']
          exact bitIndices_length_le_of_lt_two_pow hlt_c1
        exact o7 d hlt' (max_le hmax_le hlen_le_d)
      · rw [hadd_eq]
        have htele := treePotential_telescope (fun j ↦ 2 * min (2 ^ j) K) (trailingOnes c)
        have hpot_step :
            (c.bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum +
              ((List.range (trailingOnes c)).map (fun j ↦ 2 * min (2 ^ (0 + j)) K)).sum =
            ((c + 1).bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum := by
          rw [hbits_c, hbits_succ, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have hsimp : (List.range (trailingOnes c)).map (fun j ↦ 2 * min (2 ^ (0 + j)) K) =
              (List.range (trailingOnes c)).map (fun j ↦ 2 * min (2 ^ j) K) := by
            apply List.map_congr_left; intro j _; simp
          rw [hsimp]
          omega
        have ho8' : ((c + 1).bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum +
            (insertLoop (hopMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.comparisons ≤
            ((c + 1 + rest.length).bitIndices.map
              (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum := o8
        have h11' : resC.time.comparisons ≤
            ((List.range (trailingOnes c)).map (fun j ↦ 2 * min (2 ^ (0 + j)) K)).sum := h11
        linarith
      · rw [hadd_eq]
        have hbit_len_step :
            (c + 1).bitIndices.length + trailingOnes c = c.bitIndices.length + 1 := by
          rw [hbits_c, hbits_succ, List.length_append, List.length_range, List.length_cons]
          omega
        have h12' : resC.time.steps ≤ resC.time.comparisons + 2 * trailingOnes c := h12
        have ho9' : (insertLoop (hopMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.steps +
            2 * (c + 1 + rest.length).bitIndices.length ≤
            (insertLoop (hopMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.comparisons +
            2 * (c + 1).bitIndices.length + 3 * rest.length := o9
        have hlen_c : (u :: rest).length = rest.length + 1 := rfl
        rw [hlen_c]
        linarith

private theorem drainStack_hop_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (K : ℕ)
    (hK : distinctKeyCount key ((List.finRange n).map val) ≤ K) :
    ∀ (rest : List (Option (Fin n))) (restBits : List ℕ) (restE : List (List (HopSegment n)))
      (st : LinkState n) (cur : Option (Fin n)) (curS : List (HopSegment n)),
      restE.map (fun s ↦ (flattenSegs s).length) = restBits.map (2 ^ ·) →
      restBits.SortedLT →
      0 < (flattenSegs curS).length →
      (∀ h ∈ restBits, (flattenSegs curS).length < 2 ^ h) →
      HopStackChains val key st rest restE →
      RepStrictHopChain st val key cur curS →
      (flattenSegs curS :: restE.map flattenSegs).flatten.Nodup →
      let res := drainStack (hopMerge val key) st rest cur
      ∃ (outSegs : List (HopSegment n)),
        RepStrictHopChain res.ret.2 val key res.ret.1 outSegs ∧
        (flattenSegs outSegs).Perm ((restE.reverse.map flattenSegs).flatten ++ flattenSegs curS) ∧
        (∀ k : κ,
          ((flattenSegs outSegs).map val).filter (fun x ↦ decide (key x = k)) =
          (((restE.reverse.map flattenSegs).flatten ++ flattenSegs curS).map val).filter
            (fun x ↦ decide (key x = k))) ∧
        res.time.comparisons ≤ (restBits.map (fun h ↦ 2 * min (2 ^ h) K)).sum ∧
        res.time.steps ≤ res.time.comparisons + 2 * rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro restBits restE st cur curS hbits _ _ _ hchains hcur _
    cases hchains with
    | nil =>
      cases restBits with
      | cons _ _ => simp at hbits
      | nil =>
        simp only [drainStack_nil, TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons,
          StepCost.zero_steps]
        exact ⟨curS, hcur, by simp, by simp, Nat.zero_le _, by omega⟩
  | cons aHd restTail ih =>
    intro restBits restE st cur curS hbits hsorted hcur_pos hcur_lt hchains hcur hnd
    cases hchains with
    | @cons _ aS _ restETail ha htail_chains =>
      cases restBits with
      | nil => simp at hbits
      | cons h restBitsTail =>
        simp only [List.map_cons] at hbits
        rcases List.cons.inj hbits with ⟨ha_len, hbits_tail⟩
        have hsorted_cons := List.sortedLT_cons.mp hsorted
        have hnd' := pairwise_disjoint_flatten_cons' hnd
        have hnd'' := pairwise_disjoint_flatten_cons' (by simpa [List.map_cons] using hnd'.2.1)
        have hdisj_ac : List.Disjoint (flattenSegs aS) (flattenSegs curS) := by
          intro x hxa hxc
          exact hnd'.2.2 hxc
            (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_left _ hxa)
        have hmerge := hopMerge_spec val key ha hcur hdisj_ac
        rcases hmerge with ⟨hm_s, hm_mod, hm_cmp, hm_st⟩
        let resM := hopMerge val key st aHd cur
        let M := segMerge val key aS curS
        have hM_perm : (flattenSegs M).Perm (flattenSegs aS ++ flattenSegs curS) :=
          flattenSegs_segMerge_perm val key aS curS
        have hM_len : (flattenSegs M).length = 2 ^ h + (flattenSegs curS).length := by
          rw [hM_perm.length_eq, List.length_append, ha_len]
        have hdisj_M_tail :
            List.Disjoint (flattenSegs M) (restETail.map flattenSegs).flatten := by
          intro x hx hxr
          rcases List.mem_append.mp (hM_perm.subset hx) with hxa | hxc
          · exact hnd''.2.2 hxa hxr
          · exact hnd'.2.2 hxc
              (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_right _ hxr)
        have hnd_M_tail : (flattenSegs M :: restETail.map flattenSegs).flatten.Nodup := by
          rw [List.flatten_cons, List.nodup_append]
          exact ⟨hm_s.nextChain.nodup, hnd''.2.1, List.disjoint_iff_ne.mp hdisj_M_tail⟩
        have hag_tail : st.AgreeOn resM.ret.2 (restETail.map flattenSegs).flatten := by
          apply hm_mod.agreeOn_of_disjoint
          intro x hx hxr
          rcases List.mem_append.mp hx with hxa | hxc
          · exact hnd''.2.2 hxa hxr
          · exact hnd'.2.2 hxc
              (by rw [List.map_cons, List.flatten_cons]; exact List.mem_append_right _ hxr)
        have htail_chains' : HopStackChains val key resM.ret.2 restTail restETail :=
          hopStackChains_of_agreeOn htail_chains hag_tail
        have hM_lt : ∀ h' ∈ restBitsTail, (flattenSegs M).length < 2 ^ h' := by
          intro h' hh'
          have hlt_h : h < h' := hsorted_cons.1 h' hh'
          have hcur_lt_h : (flattenSegs curS).length < 2 ^ h := hcur_lt h List.mem_cons_self
          have hpow : 2 ^ (h + 1) ≤ 2 ^ h' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [hM_len]
          rw [Nat.pow_succ] at hpow
          omega
        have hsub := ih restBitsTail restETail resM.ret.2 resM.ret.1 M
          hbits_tail hsorted_cons.2 (by rw [hM_len]; omega) hM_lt htail_chains' hm_s hnd_M_tail
        rcases hsub with ⟨outSegs, o1, o2, o3, o4, o5⟩
        simp only [drainStack_cons, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
          StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
        refine ⟨outSegs, o1, ?_, ?_, ?_, ?_⟩
        · rw [List.reverse_cons, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton, List.append_assoc]
          exact o2.trans (List.Perm.append_left _ hM_perm)
        · intro k
          have hrev : ((aS :: restETail).reverse.map flattenSegs).flatten ++ flattenSegs curS =
              (restETail.reverse.map flattenSegs).flatten ++
                (flattenSegs aS ++ flattenSegs curS) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [o3 k, hrev, List.map_append, List.map_append, List.filter_append, List.filter_append]
          congr 1
          exact filter_flattenSegs_segMerge val key (fun _ hs ↦ ha.valid hs)
            (fun _ hs ↦ hcur.valid hs) ha.pairwise hcur.pairwise k
        · have ha_len_le : aS.length ≤ min (2 ^ h) K := by
            rw [ha.segs_length_eq_distinctKeyCount]
            refine le_min ?_ ?_
            · calc distinctKeyCount key ((flattenSegs aS).map val)
                  ≤ ((flattenSegs aS).map val).length := distinctKeyCount_le_length key _
                _ = 2 ^ h := by rw [List.length_map, ha_len]
            · calc distinctKeyCount key ((flattenSegs aS).map val)
                  ≤ distinctKeyCount key ((List.finRange n).map val) :=
                    distinctKeyCount_le_of_subset key (fun x hx ↦ by
                      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                      exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
                _ ≤ K := hK
          have hcur_len_le : curS.length ≤ min (2 ^ h) K := by
            rw [hcur.segs_length_eq_distinctKeyCount]
            have hcur_lt_h : (flattenSegs curS).length < 2 ^ h := hcur_lt h List.mem_cons_self
            refine le_min ?_ ?_
            · calc distinctKeyCount key ((flattenSegs curS).map val)
                  ≤ ((flattenSegs curS).map val).length := distinctKeyCount_le_length key _
                _ ≤ 2 ^ h := by rw [List.length_map]; omega
            · calc distinctKeyCount key ((flattenSegs curS).map val)
                  ≤ distinctKeyCount key ((List.finRange n).map val) :=
                    distinctKeyCount_le_of_subset key (fun x hx ↦ by
                      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                      exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
                _ ≤ K := hK
          simp only [List.map_cons, List.sum_cons]
          dsimp only [resM] at hm_cmp o4 ⊢
          omega
        · simp only [List.length_cons]
          dsimp only [resM] at hm_st o5 ⊢
          omega

/-- Complete correctness, strict hop-pointer invariant, key-stability, stack-depth bound, and
non-asymptotic worst-case complexity of `hopSortList` (`arXiv:2012.08589`, Abstract, Sections 3,
5, 6, 8, Appendix A): for **every** input list `xs` of length `n` with `k = distinctKeyCount key xs`
distinct keys:
1. the output satisfies `RepStrictHopChain` (maximal equal-key segments);
2. the represented sequence satisfies `IsStableSorted key xs out`;
3. stack depth never exceeds `d` whenever `n < 2 ^ d`;
4. key comparisons are at most `n * Nat.clog 2 k + 4 * n`;
5. total elementary operations are at most `n * Nat.clog 2 k + 8 * n`. -/
theorem hopSortList_correct {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    let res := hopSortList key xs
    let k := distinctKeyCount key xs
    ∃ outSegs : List (HopSegment xs.length),
      RepStrictHopChain res.ret.2.1 (valOfList xs) key res.ret.1 outSegs ∧
      IsStableSorted key xs ((flattenSegs outSegs).map (valOfList xs)) ∧
      (∀ d : ℕ, xs.length < 2 ^ d → res.ret.2.2 ≤ d) ∧
      res.time.comparisons ≤ xs.length * Nat.clog 2 k + 4 * xs.length ∧
      res.time.steps ≤ xs.length * Nat.clog 2 k + 8 * xs.length := by
  unfold hopSortList hopMergesort
  cases hxs : xs with
  | nil =>
    simp only [List.length_nil, LinkState.initHead_zero, bottomUpMergesortWith_none,
      TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
    exact ⟨[], repStrictHopChain_nil _ _ _, isStableSorted_nil key,
      fun _ _ ↦ Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | cons x rest =>
    cases hrest : rest with
    | nil =>
      have hhd1 : LinkState.initHead [x].length = some ⟨0, Nat.zero_lt_one⟩ :=
        LinkState.initHead_of_pos Nat.zero_lt_one
      have hnxt1 : (LinkState.init [x].length).next ⟨0, Nat.zero_lt_one⟩ = none :=
        LinkState.init_next_of_not_lt ⟨0, Nat.zero_lt_one⟩ (by decide)
      rw [hhd1, bottomUpMergesortWith_some_none _ _ hnxt1]
      simp only [List.length_singleton, TimeM.ret_pure, TimeM.time_pure,
        StepCost.zero_comparisons, StepCost.zero_steps]
      refine ⟨[HopSegment.singleton ⟨0, Nat.zero_lt_one⟩], ?_, ?_, fun _ _ ↦ Nat.zero_le _,
        by omega, by omega⟩
      · exact repStrictHopChain_singleton _ _ _ ⟨0, Nat.zero_lt_one⟩ hnxt1 rfl
      · simpa [flattenSegs_singleton, HopSegment.singleton_nodes, valOfList_singleton] using
          isStableSorted_singleton key x
    | cons y rest' =>
      set L := x :: y :: rest' with hL_def
      let K := distinctKeyCount key L
      have hK : distinctKeyCount key ((List.finRange L.length).map (valOfList L)) ≤ K := by
        rw [map_valOfList_finRange]
      have hlen2 : 2 ≤ L.length := by simp [L]
      have h0lt : 0 < L.length := by omega
      have h1lt : 1 < L.length := by omega
      have hinit_hd : LinkState.initHead L.length = some ⟨0, h0lt⟩ :=
        LinkState.initHead_of_pos h0lt
      have hinit_next0 : (LinkState.init L.length).next ⟨0, h0lt⟩ = some ⟨1, h1lt⟩ :=
        LinkState.init_next_of_lt ⟨0, h0lt⟩ h1lt
      rw [hinit_hd, bottomUpMergesortWith_some_some _ _ hinit_next0]
      dsimp only
      have hinit_ch : NextChain (LinkState.init L.length) (some ⟨0, h0lt⟩)
          (List.finRange L.length) := by
        simpa [hinit_hd] using init_nextChain L.length
      have hnd_init : ((List.finRange L.length) ::
          ([] : List (List (HopSegment L.length))).map flattenSegs).flatten.Nodup := by
        simpa using List.nodup_finRange L.length
      have hins := insertLoop_hop_spec (valOfList L) key K hK L.length (LinkState.init L.length)
        (some ⟨0, h0lt⟩) (List.finRange L.length) [] [] 0 0 []
        (by simp) hinit_ch (fun _ _ ↦ rfl) (by simp) .nil hnd_init (by simp) (by simp)
      rcases hins with ⟨outE, o2, o3, o4, o5, o6, o7, o8, o9⟩
      simp only [List.length_finRange, zero_add, List.nil_append, Nat.bitIndices_zero,
        List.map_nil, List.sum_nil, List.length_nil, mul_zero, add_zero] at o2 o5 o6 o7 o8 o9
      let resI := insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
        (some ⟨0, h0lt⟩) [] 0 0
      have hbits_ne : L.length.bitIndices ≠ [] := by
        intro hnil
        have hsum := Nat.sum_map_two_pow_bitIndices L.length
        rw [hnil] at hsum
        simp at hsum
      cases hbi : L.length.bitIndices with
      | nil => exact (hbits_ne hbi).elim
      | cons b0 restBits =>
        cases hstk : resI.ret.1 with
        | nil =>
          have hnilE : outE = [] := by
            have := o3.length_eq
            rw [hstk] at this
            exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
          rw [hnilE, hbi] at o2; simp at o2
        | cons topHd restStk =>
          cases houtE : outE with
          | nil => rw [houtE, hbi] at o2; simp at o2
          | cons topE restE =>
            rw [houtE, hbi] at o2
            simp only [List.map_cons] at o2
            rcases List.cons.inj o2 with ⟨htop_len, hrest_bits⟩
            have hsorted_all : (b0 :: restBits).SortedLT := hbi ▸ Nat.bitIndices_sorted
            have hsorted_cons := List.sortedLT_cons.mp hsorted_all
            have ho3' : HopStackChains (valOfList L) key resI.ret.2.1 (topHd :: restStk)
                (topE :: restE) := by
              rw [← hstk, ← houtE]; exact o3
            cases ho3' with
            | cons htop_s hrest_chains =>
              have htop_lt : ∀ h' ∈ restBits, (flattenSegs topE).length < 2 ^ h' := by
                intro h' hh'
                rw [htop_len]
                exact Nat.pow_lt_pow_right (by decide : 1 < 2) (hsorted_cons.1 h' hh')
              have hdrain := drainStack_hop_spec (valOfList L) key K hK restStk restBits restE
                resI.ret.2.1 topHd topE hrest_bits hsorted_cons.2
                (by rw [htop_len]; exact Nat.one_le_two_pow) htop_lt
                hrest_chains htop_s (by rw [← List.map_cons, ← houtE]; exact o4)
              rcases hdrain with ⟨outSegs, d1, d2, d3, d4, d5⟩
              simp only [resI] at hstk d1 d2 d3 d4 d5 ⊢
              simp only [TimeM.ret_bind, hstk, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
                StepCost.time_tickOp, StepCost.add_comparisons, StepCost.add_steps,
                StepCost.op_comparisons, StepCost.op_steps, add_zero]
              have hrev_eq : (restE.reverse.map flattenSegs).flatten ++ flattenSegs topE =
                  (outE.reverse.map flattenSegs).flatten := by
                rw [houtE, List.reverse_cons, List.map_append, List.flatten_append,
                  List.map_singleton, List.flatten_singleton]
              have hout_perm : (flattenSegs outSegs).Perm (List.finRange L.length) := by
                rw [hrev_eq] at d2
                exact d2.trans o5
              have hmap_perm : ((flattenSegs outSegs).map (valOfList L)).Perm L := by
                simpa using hout_perm.map (valOfList L)
              have hstab_all : ∀ k : κ,
                  (((flattenSegs outSegs).map (valOfList L)).filter (fun a ↦ decide (key a = k))) =
                  L.filter (fun a ↦ decide (key a = k)) := by
                intro k
                rw [d3 k, hrev_eq, o6 k, map_valOfList_finRange]
              have hphase1 :
                  (L.length.bitIndices.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum ≤
                  (Nat.clog 2 K + 2) * L.length := by
                have hsum_le : ∀ (B : List ℕ),
                    (B.map (treePotential (fun j ↦ 2 * min (2 ^ j) K))).sum ≤
                    (Nat.clog 2 K + 2) * (B.map (2 ^ ·)).sum := by
                  intro B
                  induction B with
                  | nil => simp
                  | cons h' t' iht =>
                    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
                    have := hopTreePotential_le K h'
                    omega
                have h := hsum_le L.length.bitIndices
                rwa [Nat.sum_map_two_pow_bitIndices] at h
              have hphase2 :
                  (restBits.map (fun h ↦ 2 * min (2 ^ h) K)).sum ≤ 2 * L.length := by
                have h1 := hopDrain_sum_le K hsorted_cons.2
                have hsum_all : ((b0 :: restBits).map (2 ^ ·)).sum = L.length := by
                  rw [← hbi]; exact Nat.sum_map_two_pow_bitIndices L.length
                simp only [List.map_cons, List.sum_cons] at hsum_all
                omega
              have hcmp_total :
                  (insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
                    (some ⟨0, h0lt⟩) [] 0 0).time.comparisons +
                  (0 + (drainStack (hopMerge (valOfList L) key)
                    (insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.comparisons) ≤
                  L.length * Nat.clog 2 K + 4 * L.length := by
                have hmul_comm : (Nat.clog 2 K + 2) * L.length =
                    L.length * Nat.clog 2 K + 2 * L.length := by ring
                have hd4' : (drainStack (hopMerge (valOfList L) key)
                      (insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
                        (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.comparisons ≤
                    (restBits.map (fun h ↦ 2 * min (2 ^ h) K)).sum := d4
                omega
              have hbit_len_eq : restStk.length + 1 = L.length.bitIndices.length := by
                have hlen1 := hrest_chains.length_eq
                have hlen2 := congrArg List.length hrest_bits
                simp only [List.length_map] at hlen2
                rw [hbi]
                simp only [List.length_cons]
                omega
              refine ⟨outSegs, d1, IsStableSorted.mk hmap_perm d1.toWeak.sorted_keys hstab_all,
                fun d hlt ↦ o7 d hlt (Nat.zero_le _), hcmp_total, ?_⟩
              have hd5' : (drainStack (hopMerge (valOfList L) key)
                    (insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.steps ≤
                  (drainStack (hopMerge (valOfList L) key)
                    (insertLoop (hopMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.comparisons +
                  2 * restStk.length := d5
              linarith

/-- Non-asymptotic comparison complexity of `hopSortList` (`arXiv:2012.08589`, Abstract &
Section 6): for every list `xs` of length `n` with `k` distinct keys, at most
`n * ⌈log₂ k⌉ + 4 * n` key comparisons are performed. -/
theorem hopSortList_comparisons_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (hopSortList key xs).time.comparisons ≤
      xs.length * Nat.clog 2 (distinctKeyCount key xs) + 4 * xs.length :=
  let ⟨_, _, _, _, hcmp, _⟩ := hopSortList_correct key xs
  hcmp

/-- Non-asymptotic total operation complexity of `hopSortList` (`arXiv:2012.08589`, Abstract &
Section 6): for every list `xs` of length `n` with `k` distinct keys, at most
`n * ⌈log₂ k⌉ + 8 * n` elementary operations (comparisons, pointer updates, stack ops, loop
steps) are performed. -/
theorem hopSortList_steps_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (hopSortList key xs).time.steps ≤
      xs.length * Nat.clog 2 (distinctKeyCount key xs) + 8 * xs.length :=
  let ⟨_, _, _, _, _, hst⟩ := hopSortList_correct key xs
  hst

/-- Stack-depth guarantee of Section 3 (`main.tex:65`) for `hopSortList`: for any input of
length `≤ 2 ^ d - 1` (`< 2 ^ d`), the stack never exceeds depth `d`. -/
theorem hopSortList_stack_depth_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α)
    {d : ℕ} (hlen : xs.length < 2 ^ d) :
    (hopSortList key xs).ret.2.2 ≤ d :=
  let ⟨_, _, _, hdepth, _, _⟩ := hopSortList_correct key xs
  hdepth d hlen

/-- Unique-key counting in `O(k)` after sorting (Section 8, `main.tex:228`): traversing the
hop-pointer output of `hopSortList` returns the exact number of distinct keys `k` in `k`
hop steps and `0` key comparisons. -/
theorem hopSortList_countDistinct {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    let res := hopSortList key xs
    let cnt := countDistinctByHops res.ret.2.1 res.ret.1
    cnt.ret = distinctKeyCount key xs ∧
    cnt.time.comparisons = 0 ∧
    cnt.time.steps = distinctKeyCount key xs := by
  rcases hopSortList_correct key xs with ⟨outSegs, hstrict, hstab, _, _, _⟩
  have hspec := countDistinctByHops_spec hstrict
  have hdk : distinctKeyCount key ((flattenSegs outSegs).map (valOfList xs)) =
      distinctKeyCount key xs :=
    distinctKeyCount_perm key hstab.perm
  simpa [hdk] using hspec

end Papers.arxiv_2012_08589
