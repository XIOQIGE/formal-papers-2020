module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DMerge
import Mathlib.Tactic.Linarith

/-!
# Block Split Primitive for Dynamic 1D Partitions

This module defines and verifies `rawSplitBlockM`, which splits a contiguous block `(k, id)` of
size `s ≥ 2` into two halves `(k, id)` of size `s / 2` and `(kMid, nextId)` of size `s - s / 2`
in `O(log n)` worst-case time using `btRankM` + `btSelectM` on `elemTree`.

## Main definitions

* `rawSplitBlockM`: splits block `i` of size `s ≥ 2` in `O(log n)` time.

## Main results

* `rawSplitBlockM_spec`: preserves `StructValid`, transforms `blockSizes` via `listSplitAt`,
  leaves all other blocks' `blockElems` untouched, and runs in `O(log n)` ticks.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section BlockSplit

variable {α : Type} [LinearOrder α]

/-- Helper: filtering a strictly increasing list by `< l[t]` equals `l.take t`. -/
private theorem filter_lt_getElem_eq_take :
    ∀ (l : List α) (t : ℕ) (ht : t < l.length),
      l.Pairwise (· < ·) → l.filter (fun y ↦ decide (y < l[t])) = l.take t
  | [], _, ht, _ => (Nat.not_lt_zero _ ht).elim
  | a :: rest, 0, _, hpw => by
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hpw
    have hself : decide (a < a) = false := decide_eq_false (lt_irrefl a)
    simp only [List.getElem_cons_zero, List.filter_cons, hself, List.take_zero]
    exact List.filter_eq_nil_iff.mpr fun y hy ↦ by
      simp [not_lt.mpr (ha y hy).le]
  | a :: rest, t + 1, ht, hpw => by
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
    have ht' : t < rest.length := by simpa using ht
    have halt : decide (a < rest[t]) = true := decide_eq_true (ha rest[t] (List.getElem_mem ht'))
    simp only [List.getElem_cons_succ, List.filter_cons, halt, List.take_succ_cons]
    exact congrArg (a :: ·) (filter_lt_getElem_eq_take rest t ht' hrest)

/-- Helper: filtering a strictly increasing list by `≥ l[t]` equals `l.drop t`. -/
private theorem filter_ge_getElem_eq_drop :
    ∀ (l : List α) (t : ℕ) (ht : t < l.length),
      l.Pairwise (· < ·) → l.filter (fun y ↦ decide (l[t] ≤ y)) = l.drop t
  | [], _, ht, _ => (Nat.not_lt_zero _ ht).elim
  | a :: rest, 0, _, hpw => by
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hpw
    simp only [List.getElem_cons_zero, List.filter_cons, le_rfl, decide_true, List.drop_zero]
    exact congrArg (a :: ·) (List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (ha y hy).le)
  | a :: rest, t + 1, ht, hpw => by
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
    have ht' : t < rest.length := by simpa using ht
    have hage : decide (rest[t] ≤ a) = false :=
      decide_eq_false (not_le.mpr (ha rest[t] (List.getElem_mem ht')))
    simp only [List.getElem_cons_succ, List.filter_cons, hage, List.drop_succ_cons]
    exact filter_ge_getElem_eq_drop rest t ht' hrest

/-- Helper: inserting `(kMid, v)` with `l[i].1 < kMid` and `(i + 1 < l.length → kMid < l[i + 1].1)`
into a strictly key-sorted association list produces `l.insertIdx (i + 1) (kMid, v)`. -/
private theorem sortedAssoc_insert_between {β : Type} :
    ∀ (l : List (α × β)) (i : ℕ) (hi : i < l.length) (kMid : α) (v : β),
      l.Pairwise (fun a b ↦ a.1 < b.1) →
      l[i].1 < kMid →
      (∀ hi1 : i + 1 < l.length, kMid < l[i + 1].1) →
      SortedAssoc.insert kMid v l = l.insertIdx (i + 1) (kMid, v)
  | [], _, hi, _, _, _, _, _ => (Nat.not_lt_zero _ hi).elim
  | a :: rest, 0, _, kMid, v, hpw, hlt, hgt => by
    rw [SortedAssoc.insert_cons]
    have hnotlt : ¬(kMid < a.1) := not_lt.mpr hlt.le
    have hne : kMid ≠ a.1 := ne_of_gt hlt
    simp only [hnotlt, hne, ↓reduceIte, List.insertIdx_succ_cons, List.insertIdx_zero]
    cases rest with
    | nil => simp [SortedAssoc.insert_nil]
    | cons b bs =>
      have hkb : kMid < b.1 := hgt (by simp)
      rw [SortedAssoc.insert_cons]
      simp [hkb]
  | a :: rest, i + 1, hi, kMid, v, hpw, hlt, hgt => by
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
    have hi' : i < rest.length := by simpa using hi
    have ha_lt : a.1 < kMid := (ha rest[i] (List.getElem_mem hi')).trans hlt
    have hnotlt : ¬(kMid < a.1) := not_lt.mpr ha_lt.le
    have hne : kMid ≠ a.1 := ne_of_gt ha_lt
    rw [SortedAssoc.insert_cons]
    simp only [hnotlt, hne, ↓reduceIte, List.insertIdx_succ_cons]
    exact congrArg (a :: ·)
      (sortedAssoc_insert_between rest i hi' kMid v hrest hlt (fun h1 ↦ hgt (by simpa using h1)))

/-- Helper: update the left neighbor entry in `pairPQ` during `rawSplitBlockM`. -/
private def splitPQ1M (predOpt : Option (α × ℕ)) (id s s1 : ℕ)
    (idInfo : BTree ℕ (α × ℕ)) (pairPQ : BTree PQKey ℕ) : TimeM ℕ (BTree PQKey ℕ) :=
  match predOpt with
  | none => pure pairPQ
  | some (_, idP) => do
    match ← btLookupM idP idInfo with
    | none => pure pairPQ
    | some (_, sP) => do
      let t ← btEraseM ⟨max sP s, idP⟩ pairPQ
      btInsertM ⟨max sP s1, idP⟩ id t

/-- Helper: update the right neighbor entry in `pairPQ` during `rawSplitBlockM`. -/
private def splitPQ2M (succOpt : Option (α × ℕ)) (id idNew s s2 : ℕ)
    (idInfo : BTree ℕ (α × ℕ)) (pq1 : BTree PQKey ℕ) : TimeM ℕ (BTree PQKey ℕ) :=
  match succOpt with
  | none => pure pq1
  | some (_, idN) => do
    match ← btLookupM idN idInfo with
    | none => pure pq1
    | some (_, sN) => do
      let t ← btEraseM ⟨max s sN, id⟩ pq1
      btInsertM ⟨max s2 sN, idNew⟩ idN t

/-- Primitive 4: split block `(k, id)` of size `s ≥ 2` into two halves `(k, id)` (size `s / 2`)
and `(kMid, nextId)` (size `s - s / 2`), returning `(st', nextId)`. -/
def rawSplitBlockM (k : α) (id s : ℕ) (st : DynPartition1D α) :
    TimeM ℕ (DynPartition1D α × ℕ) := do
  let s1 := s / 2
  let s2 := s - s1
  let r ← btRankM k st.elemTree
  match ← btSelectM (r + s1) st.elemTree with
  | none => pure (st, st.nextId)
  | some (kMid, ()) =>
    let idNew := st.nextId
    let predOpt ← btPredM k st.blockTree
    let succOpt ← btSuccM k st.blockTree
    let blockTree' ← btInsertM kMid idNew st.blockTree
    let id1 ← btInsertM id (k, s1) st.idInfo
    let idInfo' ← btInsertM idNew (kMid, s2) id1
    let sp1 ← btEraseM ⟨s, id⟩ st.sizePQ
    let sp2 ← btInsertM ⟨s1, id⟩ () sp1
    let sizePQ' ← btInsertM ⟨s2, idNew⟩ () sp2
    let pq1 ← splitPQ1M predOpt id s s1 st.idInfo st.pairPQ
    let pq2 ← splitPQ2M succOpt id idNew s s2 st.idInfo pq1
    let pairPQ' ← btInsertM ⟨max s1 s2, id⟩ idNew pq2
    pure ({ st with
      blockTree := blockTree'
      idInfo := idInfo'
      sizePQ := sizePQ'
      pairPQ := pairPQ'
      nextId := idNew + 1 }, idNew)

private theorem blocks_id_inj {st : DynPartition1D α} (h : st.StructValid)
    (j₁ j₂ : ℕ) (h1 : j₁ < st.blocks.length) (h2 : j₂ < st.blocks.length)
    (heq : st.blocks[j₁].2 = st.blocks[j₂].2) : j₁ = j₂ := by
  have hmap : (st.blocks.map Prod.snd)[j₁]'(by simpa using h1) =
      (st.blocks.map Prod.snd)[j₂]'(by simpa using h2) := by simpa using heq
  exact (List.Nodup.getElem_inj_iff h.ids_nodup).mp hmap

private abbrev SplitPQ1Spec (st : DynPartition1D α) (i s1 : ℕ)
    (pq1M : TimeM ℕ (BTree PQKey ℕ)) : Prop :=
  pq1M.ret.IsWF 2 ∧ pq1M.ret.size ≤ st.size + 1 ∧
  (∀ (key : PQKey) (id2 : ℕ), pq1M.ret.lookup key = some id2 ↔
    (∃ (j : ℕ) (hj : j + 1 < st.blocks.length),
      key = ⟨max (blockSlice st.elems st.blocks j).length
        (if j + 1 = i then s1 else (blockSlice st.elems st.blocks (j + 1)).length),
        st.blocks[j].2⟩ ∧
      id2 = st.blocks[j + 1].2)) ∧
  pq1M.time ≤ 56 * (Nat.log 2 (st.size + 2) + 1)

/-- Specification of `splitPQ1M`: updates the left neighbor pair `(i - 1, i)` in `pairPQ`. -/
private theorem splitPQ1M_spec {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length) (s1 : ℕ) :
    let k := st.blocks[i].1
    let id := st.blocks[i].2
    let s := (blockSlice st.elems st.blocks i).length
    let pq1M := splitPQ1M (btPredM k st.blockTree).ret id s s1 st.idInfo st.pairPQ
    SplitPQ1Spec st i s1 pq1M := by
  intro k id s pq1M
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hpp_sz : st.pairPQ.size ≤ st.size := h.pairPQ_size_le
  have hids_inj := blocks_id_inj h
  have hpred := btPredM_spec h.block_wf k
  have hpred_val : (btPredM k st.blockTree).ret =
      if hi0 : 0 < i then some st.blocks[i - 1] else none := by
    rw [hpred.1]; exact pred?_blockTree_at h hi
  by_cases hi0 : 0 < i
  · have him : i - 1 < st.blocks.length := by omega
    set idP := st.blocks[i - 1].2
    set sP := (blockSlice st.elems st.blocks (i - 1)).length
    have hpr : (btPredM k st.blockTree).ret = some (st.blocks[i - 1].1, idP) := by
      simp only [hpred_val, hi0, ↓reduceDIte, idP, Prod.mk.eta]
    have hlu := btLookupM_spec h.idInfo_wf idP
    have hlu_eq : (btLookupM idP st.idInfo).ret = some (st.blocks[i - 1].1, sP) := by
      rw [hlu.1]
      exact (h.idInfo_spec idP st.blocks[i - 1].1 sP).mpr ⟨i - 1, him, rfl, rfl⟩
    have her := btEraseM_spec h.pairPQ_wf ⟨max sP s, idP⟩
    have hins := btInsertM_spec her.2.1 ⟨max sP s1, idP⟩ id
    have hret : pq1M.ret = (btInsertM ⟨max sP s1, idP⟩ id
        (btEraseM ⟨max sP s, idP⟩ st.pairPQ).ret).ret := by
      simp only [pq1M, splitPQ1M, hpr, TimeM.ret_bind, hlu_eq]
    have htim : pq1M.time = (btLookupM idP st.idInfo).time +
        ((btEraseM ⟨max sP s, idP⟩ st.pairPQ).time +
          (btInsertM ⟨max sP s1, idP⟩ id (btEraseM ⟨max sP s, idP⟩ st.pairPQ).ret).time) := by
      simp only [pq1M, splitPQ1M, hpr, TimeM.time_bind, hlu_eq]
    have her_sz : (btEraseM ⟨max sP s, idP⟩ st.pairPQ).ret.size ≤ st.size := by
      rw [her.1]
      have hle : (BTree.erase 2 ⟨max sP s, idP⟩ st.pairPQ).size ≤ st.pairPQ.size := by
        simp only [BTree.size, BTree.toList_erase h.pairPQ_wf, SortedAssoc.erase_def]
        exact List.length_filter_le _ _
      exact hle.trans hpp_sz
    refine ⟨hret ▸ hins.2.1, ?_, ?_, ?_⟩
    · rw [hret, hins.1]; have := btree_size_insert_le her.2.1 ⟨max sP s1, idP⟩ id; omega
    · intro key id2
      rw [hret, hins.1, BTree.lookup_insert her.2.1, her.1, BTree.lookup_erase h.pairPQ_wf]
      by_cases h1 : key = ⟨max sP s1, idP⟩
      · subst h1
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro h2; subst h2
          refine ⟨i - 1, by omega, ?_, ?_⟩
          · simp only [show i - 1 + 1 = i by omega, ↓reduceIte]; rfl
          · simp only [show i - 1 + 1 = i by omega]; rfl
        · rintro ⟨j, hj, hkey, hid2⟩
          have hji : j = i - 1 := hids_inj j (i - 1) (by omega) him (congrArg PQKey.id hkey).symm
          subst hji
          simp only [show i - 1 + 1 = i by omega] at hid2
          exact hid2.symm
      · by_cases h2 : key = ⟨max sP s, idP⟩
        · subst h2
          simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨j, hj, hkey, _⟩
          have hji : j = i - 1 := hids_inj j (i - 1) (by omega) him (congrArg PQKey.id hkey).symm
          subst hji
          simp only [show i - 1 + 1 = i by omega, ↓reduceIte] at hkey
          exact h1 hkey
        · simp only [h1, h2, ↓reduceIte, h.pairPQ_spec]
          constructor
          · rintro ⟨j, hj, hkey, hid2⟩
            have hne : j + 1 ≠ i := fun h0 ↦ h2 (by
              have hjeq : j = i - 1 := by omega
              subst hjeq
              simpa [show i - 1 + 1 = i by omega, s, sP, idP] using hkey)
            exact ⟨j, hj, by simp [hne, hkey], hid2⟩
          · rintro ⟨j, hj, hkey, hid2⟩
            have hne : j + 1 ≠ i := fun h0 ↦ h1 (by
              have hjeq : j = i - 1 := by omega
              subst hjeq
              simpa [show i - 1 + 1 = i by omega, sP, idP] using hkey)
            exact ⟨j, hj, by simpa [hne] using hkey, hid2⟩
    · rw [htim]
      have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have hl2 : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have hl3 : Nat.log 2 ((btEraseM ⟨max sP s, idP⟩ st.pairPQ).ret.size + 1) ≤
          Nat.log 2 (st.size + 2) := Nat.log_mono_right (by omega)
      have t1 := hlu.2; have t2 := her.2.2; have t3 := hins.2.2; omega
  · have hpr : (btPredM k st.blockTree).ret = none := by simp only [hpred_val, hi0, ↓reduceDIte]
    have hret : pq1M.ret = st.pairPQ := by simp [pq1M, splitPQ1M, hpr]
    have htim : pq1M.time = 0 := by simp [pq1M, splitPQ1M, hpr]
    refine ⟨hret ▸ h.pairPQ_wf, by rw [hret]; omega, ?_, by omega⟩
    intro key id2
    rw [hret, h.pairPQ_spec]
    constructor
    · rintro ⟨j, hj, hkey, hid2⟩
      exact ⟨j, hj, by simp [show j + 1 ≠ i by omega, hkey], hid2⟩
    · rintro ⟨j, hj, hkey, hid2⟩
      exact ⟨j, hj, by simpa [show j + 1 ≠ i by omega] using hkey, hid2⟩

/-- Specification of `splitPQ2M`: replaces the old right neighbor pair `(i, i + 1)` with
`(i + 1, i + 2)` in `pairPQ` after splitting block `i`. -/
private theorem splitPQ2M_spec {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length) (kMid : α) (s1 s2 : ℕ) (bs' : List (α × ℕ))
    (hbs'_len : bs'.length = st.blocks.length + 1)
    (hbs'_get : ∀ (j : ℕ) (hj : j < bs'.length),
      bs'[j] = if j ≤ i then st.blocks[if j ≤ i then j else 0]'(by split_ifs <;> omega)
        else if j = i + 1 then (kMid, st.nextId)
        else st.blocks[j - 1]'(by omega))
    (hslice_lt : ∀ (j : ℕ), j < i → blockSlice st.elems bs' j = blockSlice st.elems st.blocks j)
    (hslice_gt : ∀ (j : ℕ), i + 1 < j → j < bs'.length →
      blockSlice st.elems bs' j = blockSlice st.elems st.blocks (j - 1))
    (hlen_i : (blockSlice st.elems bs' i).length = s1)
    (hlen_i1 : (blockSlice st.elems bs' (i + 1)).length = s2) :
    let k := st.blocks[i].1
    let id := st.blocks[i].2
    let s := (blockSlice st.elems st.blocks i).length
    let idNew := st.nextId
    let pq1M := splitPQ1M (btPredM k st.blockTree).ret id s s1 st.idInfo st.pairPQ
    let pq2M := splitPQ2M (btSuccM k st.blockTree).ret id idNew s s2 st.idInfo pq1M.ret
    pq2M.ret.IsWF 2 ∧ pq2M.ret.size ≤ st.size + 2 ∧
    (∀ (key : PQKey) (id2 : ℕ), pq2M.ret.lookup key = some id2 ↔
      (∃ (j : ℕ) (hj : j + 1 < bs'.length), j ≠ i ∧
        key = ⟨max (blockSlice st.elems bs' j).length
          (blockSlice st.elems bs' (j + 1)).length, bs'[j].2⟩ ∧
        id2 = bs'[j + 1].2)) ∧
    pq2M.time ≤ 112 * (Nat.log 2 (st.size + 2) + 1) := by
  intro k id s idNew pq1M pq2M
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hlog_add : Nat.log 2 (st.size + 3) ≤ Nat.log 2 (st.size + 2) + 1 := by
    have hle : st.size + 3 ≤ (st.size + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  have hids_inj := blocks_id_inj h
  have hidNew_ne : ∀ (j : ℕ) (hj : j < st.blocks.length), st.blocks[j].2 ≠ idNew := fun j hj ↦
    ne_of_lt (h.ids_lt_next _ (List.getElem_mem hj))
  have hsucc := btSuccM_spec h.block_wf k
  have hsucc_val : (btSuccM k st.blockTree).ret =
      if hi1 : i + 1 < st.blocks.length then some st.blocks[i + 1] else none := by
    rw [hsucc.1, succ?_blockTree_at h hi]
    split_ifs with hi1
    · exact List.getElem?_eq_getElem hi1
    · exact List.getElem?_eq_none (not_lt.mp hi1)
  have hpq1 : SplitPQ1Spec st i s1 pq1M := splitPQ1M_spec h hi s1
  by_cases hi1 : i + 1 < st.blocks.length
  · set idN := st.blocks[i + 1].2
    set sN := (blockSlice st.elems st.blocks (i + 1)).length
    have hsu : (btSuccM k st.blockTree).ret = some (st.blocks[i + 1].1, idN) := by
      simp only [hsucc_val, hi1, ↓reduceDIte, idN, Prod.mk.eta]
    have hlu := btLookupM_spec h.idInfo_wf idN
    have hlu_eq : (btLookupM idN st.idInfo).ret = some (st.blocks[i + 1].1, sN) := by
      rw [hlu.1]
      exact (h.idInfo_spec idN st.blocks[i + 1].1 sN).mpr ⟨i + 1, hi1, rfl, rfl⟩
    have her := btEraseM_spec hpq1.1 ⟨max s sN, id⟩
    have hins := btInsertM_spec her.2.1 ⟨max s2 sN, idNew⟩ idN
    have hret : pq2M.ret = (btInsertM ⟨max s2 sN, idNew⟩ idN
        (btEraseM ⟨max s sN, id⟩ pq1M.ret).ret).ret := by
      simp only [pq2M, splitPQ2M, hsu, TimeM.ret_bind, hlu_eq]
    have htim : pq2M.time = (btLookupM idN st.idInfo).time +
        ((btEraseM ⟨max s sN, id⟩ pq1M.ret).time +
          (btInsertM ⟨max s2 sN, idNew⟩ idN
            (btEraseM ⟨max s sN, id⟩ pq1M.ret).ret).time) := by
      simp only [pq2M, splitPQ2M, hsu, TimeM.time_bind, hlu_eq]
    have her_sz : (btEraseM ⟨max s sN, id⟩ pq1M.ret).ret.size ≤ st.size + 1 := by
      rw [her.1]
      have hle : (BTree.erase 2 ⟨max s sN, id⟩ pq1M.ret).size ≤ pq1M.ret.size := by
        simp only [BTree.size, BTree.toList_erase hpq1.1, SortedAssoc.erase_def]
        exact List.length_filter_le _ _
      exact hle.trans hpq1.2.1
    refine ⟨hret ▸ hins.2.1, ?_, ?_, ?_⟩
    · rw [hret, hins.1]; have := btree_size_insert_le her.2.1 ⟨max s2 sN, idNew⟩ idN; omega
    · intro key id2
      rw [hret, hins.1, BTree.lookup_insert her.2.1, her.1, BTree.lookup_erase hpq1.1]
      by_cases h1 : key = ⟨max s2 sN, idNew⟩
      · subst h1
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro h2; subst h2
          refine ⟨i + 1, by omega, by omega, ?_, ?_⟩
          · have h2 := hslice_gt (i + 2) (by omega) (by omega)
            have hg1 := hbs'_get (i + 1) (by omega)
            simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg1
            simp only [show i + 2 - 1 = i + 1 by omega] at h2
            rw [hlen_i1, h2, hg1]
          · have hg2 := hbs'_get (i + 2) (by omega)
            simp only [show ¬(i + 2 ≤ i) by omega, show i + 2 ≠ i + 1 by omega, ↓reduceIte,
              show i + 2 - 1 = i + 1 by omega] at hg2
            exact hg2.symm ▸ rfl
        · rintro ⟨j, hj, hji, hkey, hid2⟩
          have hg1 := hbs'_get j (by omega)
          have hid_eq : idNew = bs'[j].2 := congrArg PQKey.id hkey
          rw [hg1] at hid_eq
          have hj_eq : j = i + 1 := by
            by_cases hc1 : j ≤ i
            · simp only [hc1, ↓reduceIte] at hid_eq
              exact (hidNew_ne j (by omega) hid_eq.symm).elim
            · by_cases hc2 : j = i + 1
              · exact hc2
              · simp only [hc1, hc2, ↓reduceIte] at hid_eq
                exact (hidNew_ne (j - 1) (by omega) hid_eq.symm).elim
          subst hj_eq
          have hg2 := hbs'_get (i + 2) (by omega)
          simp only [show ¬(i + 2 ≤ i) by omega, show i + 2 ≠ i + 1 by omega, ↓reduceIte,
            show i + 2 - 1 = i + 1 by omega] at hg2
          rw [hid2, hg2]
      · by_cases h2 : key = ⟨max s sN, id⟩
        · subst h2
          simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨j, hj, hji, hkey, _⟩
          have hg1 := hbs'_get j (by omega)
          have hid_eq : id = bs'[j].2 := congrArg PQKey.id hkey
          rw [hg1] at hid_eq
          by_cases hc1 : j ≤ i
          · simp only [hc1, ↓reduceIte] at hid_eq
            have := hids_inj i j hi (by omega) hid_eq; omega
          · by_cases hc2 : j = i + 1
            · simp only [hc2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hid_eq
              exact hidNew_ne i hi hid_eq
            · simp only [hc1, hc2, ↓reduceIte] at hid_eq
              have := hids_inj i (j - 1) hi (by omega) hid_eq; omega
        · simp only [h1, h2, ↓reduceIte, hpq1.2.2.1]
          constructor
          · rintro ⟨j, hj, hkey, hid2⟩
            have hji : j ≠ i := fun h0 ↦ h2 (by
              subst h0
              simpa [show j + 1 ≠ j by omega, s, sN, id] using hkey)
            by_cases hlt : j < i
            · refine ⟨j, by omega, by omega, ?_, ?_⟩
              · have hg1 := hbs'_get j (by omega)
                simp only [show j ≤ i by omega, ↓reduceIte] at hg1
                rw [hslice_lt j hlt, hg1, hkey]
                by_cases hj1 : j + 1 = i
                · subst hj1; simp only [↓reduceIte, hlen_i]
                · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
              · have hg2 := hbs'_get (j + 1) (by omega)
                simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
                rw [hg2, hid2]
            · have hgt : i < j := by omega
              refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
              · have h1 := hslice_gt (j + 1) (by omega) (by omega)
                have h2 := hslice_gt (j + 2) (by omega) (by omega)
                have hg1 := hbs'_get (j + 1) (by omega)
                simp only [show ¬(j + 1 ≤ i) by omega, show j + 1 ≠ i + 1 by omega, ↓reduceIte,
                  show j + 1 - 1 = j by omega] at hg1
                simp only [show j + 1 - 1 = j by omega] at h1
                simp only [show j + 2 - 1 = j + 1 by omega] at h2
                simp only [show j + 1 ≠ i by omega, ↓reduceIte] at hkey
                rw [h1, h2, hg1, hkey]
              · have hg2 := hbs'_get (j + 2) (by omega)
                simp only [show ¬(j + 2 ≤ i) by omega, show j + 2 ≠ i + 1 by omega, ↓reduceIte,
                  show j + 2 - 1 = j + 1 by omega] at hg2
                rw [hg2, hid2]
          · rintro ⟨j, hj, hji, hkey, hid2⟩
            by_cases hlt : j < i
            · refine ⟨j, by omega, ?_, ?_⟩
              · have hg1 := hbs'_get j (by omega)
                simp only [show j ≤ i by omega, ↓reduceIte] at hg1
                rw [hkey, hslice_lt j hlt, hg1]
                by_cases hj1 : j + 1 = i
                · subst hj1; simp only [↓reduceIte, hlen_i]
                · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
              · have hg2 := hbs'_get (j + 1) (by omega)
                simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
                rw [hid2, hg2]
            · by_cases hj1 : j = i + 1
              · subst hj1
                exfalso; apply h1
                have h2 := hslice_gt (i + 2) (by omega) (by omega)
                have hg1 := hbs'_get (i + 1) (by omega)
                simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg1
                simp only [show i + 2 - 1 = i + 1 by omega] at h2
                rw [hkey, hlen_i1, h2, hg1]
              · have hgt : i + 1 < j := by omega
                refine ⟨j - 1, by omega, ?_, ?_⟩
                · have h1 := hslice_gt j hgt (by omega)
                  have h2 := hslice_gt (j + 1) (by omega) (by omega)
                  have hg1 := hbs'_get j (by omega)
                  simp only [show ¬(j ≤ i) by omega, hj1, ↓reduceIte] at hg1
                  simp only [show j + 1 - 1 = j by omega] at h2
                  simp only [show j - 1 + 1 = j by omega, show j ≠ i by omega, ↓reduceIte]
                  rw [hkey, h1, h2, hg1]
                · have hg2 := hbs'_get (j + 1) (by omega)
                  simp only [show ¬(j + 1 ≤ i) by omega, show j + 1 ≠ i + 1 by omega, ↓reduceIte,
                    show j + 1 - 1 = j by omega] at hg2
                  simp only [show j - 1 + 1 = j by omega]
                  rw [hid2, hg2]
    · rw [htim]
      have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have hl2 : Nat.log 2 (pq1M.ret.size + 1) ≤ Nat.log 2 (st.size + 3) :=
        Nat.log_mono_right (by have := hpq1.2.1; omega)
      have hl3 : Nat.log 2 ((btEraseM ⟨max s sN, id⟩ pq1M.ret).ret.size + 1) ≤
          Nat.log 2 (st.size + 3) := Nat.log_mono_right (by omega)
      have t1 := hlu.2; have t2 := her.2.2; have t3 := hins.2.2; omega
  · have hsu : (btSuccM k st.blockTree).ret = none := by simp only [hsucc_val, hi1, ↓reduceDIte]
    have hret : pq2M.ret = pq1M.ret := by simp [pq2M, splitPQ2M, hsu]
    have htim : pq2M.time = 0 := by simp [pq2M, splitPQ2M, hsu]
    refine ⟨hret ▸ hpq1.1, by rw [hret]; have := hpq1.2.1; omega, ?_, by omega⟩
    intro key id2
    rw [hret, hpq1.2.2.1]
    constructor
    · rintro ⟨j, hj, hkey, hid2⟩
      have hlt : j < i := by omega
      refine ⟨j, by omega, by omega, ?_, ?_⟩
      · have hg1 := hbs'_get j (by omega)
        simp only [show j ≤ i by omega, ↓reduceIte] at hg1
        rw [hslice_lt j hlt, hg1, hkey]
        by_cases hj1 : j + 1 = i
        · subst hj1; simp only [↓reduceIte, hlen_i]
        · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
      · have hg2 := hbs'_get (j + 1) (by omega)
        simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
        rw [hg2, hid2]
    · rintro ⟨j, hj, hji, hkey, hid2⟩
      have hlt : j < i := by omega
      refine ⟨j, by omega, ?_, ?_⟩
      · have hg1 := hbs'_get j (by omega)
        simp only [show j ≤ i by omega, ↓reduceIte] at hg1
        rw [hkey, hslice_lt j hlt, hg1]
        by_cases hj1 : j + 1 = i
        · subst hj1; simp only [↓reduceIte, hlen_i]
        · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
      · have hg2 := hbs'_get (j + 1) (by omega)
        simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
        rw [hid2, hg2]

/-- Exact specification of `rawSplitBlockM`: splits block `i` of size `s ≥ 2` into two halves
`(k, id)` and `(kMid, st.nextId)`, preserving `StructValid`, `elems`, and `size`, setting
`blockSizes = listSplitAt st.blockSizes i`, keeping all other blocks' `blockElems` identical,
and running in `≤ 440 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem rawSplitBlockM_spec {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length)
    (hs2 : 2 ≤ (blockSlice st.elems st.blocks i).length) :
    let k := st.blocks[i].1
    let id := st.blocks[i].2
    let s := (blockSlice st.elems st.blocks i).length
    let (st', idNew) := (rawSplitBlockM k id s st).ret
    st'.StructValid ∧
    st'.elemTree = st.elemTree ∧
    idNew = st.nextId ∧
    st'.nextId = st.nextId + 1 ∧
    st'.blockSizes = listSplitAt st.blockSizes i ∧
    st'.activeIds = st.activeIds.insertIdx (i + 1) st.nextId ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
      st'.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    (rawSplitBlockM k id s st).time ≤ 440 * (Nat.log 2 (st.size + 2) + 1) := by
  set k := st.blocks[i].1
  set id := st.blocks[i].2
  set s := (blockSlice st.elems st.blocks i).length
  set s1 := s / 2
  set s2 := s - s1
  set idNew := st.nextId
  have hs1_pos : 0 < s1 := by omega
  have hs1_lt : s1 < s := by omega
  have hbt_sz : st.blockTree.size ≤ st.size := h.blockCount_le_size
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hsp_sz : st.sizePQ.size ≤ st.size := h.sizePQ_size_le
  have hlog_add : Nat.log 2 (st.size + 3) ≤ Nat.log 2 (st.size + 2) + 1 := by
    have hle : st.size + 3 ≤ (st.size + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  have hlog_add2 : Nat.log 2 (st.size + 4) ≤ Nat.log 2 (st.size + 2) + 1 := by
    have hle : st.size + 4 ≤ (st.size + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  have hids_inj := blocks_id_inj h
  have hidNew_ne : ∀ (j : ℕ) (hj : j < st.blocks.length), st.blocks[j].2 ≠ idNew := by
    intro j hj
    exact ne_of_lt (h.ids_lt_next _ (List.getElem_mem hj))
  -- Identify kMid via btRankM + btSelectM and elems_getElem?_rank_add.
  have hrank := btRankM_spec h.elem_wf k
  set r := (btRankM k st.elemTree).ret
  have hr_eq : r = (st.elems.filter (fun x ↦ decide (x < k))).length := by
    rw [hrank.1]; exact btree_rank_eq_filter_keys h.elem_wf k
  have hsel := btSelectM_spec h.elem_wf (r + s1)
  set sl := blockSlice st.elems st.blocks i
  have hsl_len : sl.length = s := rfl
  set kMid := sl[s1]'hs1_lt
  have hget_key : st.elems[r + s1]? = some kMid := by
    rw [hr_eq]
    exact elems_getElem?_rank_add h.elems_pairwise h.block_wf.sorted h.block_keys_sub h.head_eq
      hi hs1_lt
  have hsel_eq : (btSelectM (r + s1) st.elemTree).ret = some (kMid, ()) := by
    rw [hsel.1]
    have hmap : (st.elemTree.toList[r + s1]?).map Prod.fst = some kMid := by
      rw [btree_getElem?_keys]; exact hget_key
    cases hopt : st.elemTree.toList[r + s1]? with
    | none => rw [hopt] at hmap; cases hmap
    | some p =>
      rcases p with ⟨a, ⟨⟩⟩
      rw [hopt] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      rw [hmap]
  -- Ordering properties of kMid.
  have hsl_pw : sl.Pairwise (· < ·) := by
    simp only [sl, blockSlice_eq, List.getElem?_eq_getElem hi]
    exact h.elems_pairwise.filter _
  have hkMid_sl : kMid ∈ sl := List.getElem_mem hs1_lt
  have hkMid_mem : kMid ∈ st.elems := by
    simp only [sl, blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hkMid_sl
    exact hkMid_sl.1
  have hk_mem_sl : k ∈ sl := by
    simp only [sl, blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨h.block_keys_sub _ (List.getElem_mem hi), le_rfl, ?_⟩
    by_cases hi1 : i + 1 < st.blocks.length
    · rw [List.getElem?_eq_getElem hi1]
      exact decide_eq_true (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1)
        hi hi1 (by omega))
    · rw [List.getElem?_eq_none (not_lt.mp hi1)]
  have hsl0_eq : sl[0]'(by omega) = k := by
    have hle1 : k ≤ sl[0]'(by omega) := by
      have hm : sl[0]'(by omega) ∈ blockSlice st.elems st.blocks i := List.getElem_mem (by omega)
      simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hm
      exact hm.2.1
    have hle2 : sl[0]'(by omega) ≤ k := by
      have hhd : sl.head? = some (sl[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact head_le_of_pairwise hsl_pw hhd k hk_mem_sl
    exact le_antisymm hle2 hle1
  have hk_lt_kMid : k < kMid := by
    rw [← hsl0_eq]
    exact List.pairwise_iff_getElem.mp hsl_pw 0 s1 (by omega) hs1_lt hs1_pos
  have hkMid_lt_next : ∀ hi1 : i + 1 < st.blocks.length, kMid < st.blocks[i + 1].1 := by
    intro hi1
    simp only [sl, blockSlice_eq, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hkMid_sl
    exact hkMid_sl.2.2
  -- Block tree after inserting (kMid, idNew).
  set bs' := st.blocks.insertIdx (i + 1) (kMid, idNew)
  have hpred := btPredM_spec h.block_wf k
  have hsucc := btSuccM_spec h.block_wf k
  have hbt_ins := btInsertM_spec h.block_wf kMid idNew
  have hbs'_eq : (btInsertM kMid idNew st.blockTree).ret.toList = bs' := by
    rw [hbt_ins.1, BTree.toList_insert h.block_wf]
    exact sortedAssoc_insert_between st.blocks i hi kMid idNew h.block_wf.sorted.pairwise
      hk_lt_kMid hkMid_lt_next
  have hbs'_len : bs'.length = st.blocks.length + 1 := by
    simp only [bs', List.length_insertIdx_of_le_length (by omega : i + 1 ≤ st.blocks.length)]
  have hbs'_get : ∀ (j : ℕ) (hj : j < bs'.length),
      bs'[j] = if j ≤ i then st.blocks[if j ≤ i then j else 0]'(by split_ifs <;> omega)
        else if j = i + 1 then (kMid, idNew)
        else st.blocks[j - 1]'(by omega) := by
    intro j hj
    simp only [bs']
    by_cases h1 : j ≤ i
    · simp only [h1, ↓reduceIte]
      exact List.getElem_insertIdx_of_lt (by omega) _
    · by_cases h2 : j = i + 1
      · subst h2
        simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
        exact List.getElem_insertIdx_self (by omega)
      · simp only [h1, h2, ↓reduceIte]
        exact List.getElem_insertIdx_of_gt (by omega) _
  -- Block slice characterizations for bs'.
  have hslice_lt : ∀ (j : ℕ), j < i →
      blockSlice st.elems bs' j = blockSlice st.elems st.blocks j := by
    intro j hj
    have hg0 : bs'[j]? = some st.blocks[j] := by
      rw [List.getElem?_eq_getElem (by omega : j < bs'.length), hbs'_get j (by omega)]
      simp only [show j ≤ i by omega, ↓reduceIte]
    have hg1 : bs'[j + 1]? = some st.blocks[j + 1] := by
      rw [List.getElem?_eq_getElem (by omega : j + 1 < bs'.length), hbs'_get (j + 1) (by omega)]
      simp only [show j + 1 ≤ i by omega, ↓reduceIte]
    simp only [blockSlice_eq, hg0, hg1, List.getElem?_eq_getElem (by omega : j < st.blocks.length),
      List.getElem?_eq_getElem (by omega : j + 1 < st.blocks.length)]
  have hslice_gt : ∀ (j : ℕ), i + 1 < j → j < bs'.length →
      blockSlice st.elems bs' j = blockSlice st.elems st.blocks (j - 1) := by
    intro j hgt hj
    have hg0 : bs'[j]? = some st.blocks[j - 1] := by
      rw [List.getElem?_eq_getElem hj, hbs'_get j hj]
      simp only [show ¬(j ≤ i) by omega, show j ≠ i + 1 by omega, ↓reduceIte]
    have hg1 : bs'[j + 1]? = st.blocks[j]? := by
      by_cases hj1 : j < st.blocks.length
      · rw [List.getElem?_eq_getElem (by omega : j + 1 < bs'.length),
          hbs'_get (j + 1) (by omega), List.getElem?_eq_getElem hj1]
        simp only [show ¬(j + 1 ≤ i) by omega, show j + 1 ≠ i + 1 by omega, ↓reduceIte,
          show j + 1 - 1 = j by omega]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (not_lt.mp hj1)]
    have hjm : j - 1 + 1 = j := by omega
    simp only [blockSlice_eq, hg0, hg1, hjm,
      List.getElem?_eq_getElem (by omega : j - 1 < st.blocks.length)]
  have hslice_i : blockSlice st.elems bs' i = sl.take s1 := by
    have hg0 : bs'[i]? = some (k, id) := by
      rw [List.getElem?_eq_getElem (by omega : i < bs'.length), hbs'_get i (by omega)]
      simp only [le_rfl, ↓reduceIte]; rfl
    have hg1 : bs'[i + 1]? = some (kMid, idNew) := by
      rw [List.getElem?_eq_getElem (by omega : i + 1 < bs'.length), hbs'_get (i + 1) (by omega)]
      simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
    rw [← filter_lt_getElem_eq_take sl s1 hs1_lt hsl_pw]
    change blockSlice st.elems bs' i =
      (blockSlice st.elems st.blocks i).filter (fun x ↦ decide (x < kMid))
    simp only [blockSlice_eq, hg0, hg1, List.getElem?_eq_getElem hi, List.filter_filter]
    refine List.filter_congr fun y _ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases hi1 : i + 1 < st.blocks.length
    · simp only [List.getElem?_eq_getElem hi1, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (hkMid_lt_next hi1)⟩,
        fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩
    · simp only [List.getElem?_eq_none (not_lt.mp hi1), and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hslice_i1 : blockSlice st.elems bs' (i + 1) = sl.drop s1 := by
    have hg0 : bs'[i + 1]? = some (kMid, idNew) := by
      rw [List.getElem?_eq_getElem (by omega : i + 1 < bs'.length), hbs'_get (i + 1) (by omega)]
      simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
    have hg1 : bs'[i + 2]? = st.blocks[i + 1]? := by
      by_cases hi1 : i + 1 < st.blocks.length
      · rw [List.getElem?_eq_getElem (by omega : i + 2 < bs'.length),
          hbs'_get (i + 2) (by omega), List.getElem?_eq_getElem hi1]
        simp only [show ¬(i + 2 ≤ i) by omega, show i + 2 ≠ i + 1 by omega, ↓reduceIte,
          show i + 2 - 1 = i + 1 by omega]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (not_lt.mp hi1)]
    rw [← filter_ge_getElem_eq_drop sl s1 hs1_lt hsl_pw]
    change blockSlice st.elems bs' (i + 1) =
      (blockSlice st.elems st.blocks i).filter (fun x ↦ decide (kMid ≤ x))
    simp only [blockSlice_eq, hg0, hg1, List.getElem?_eq_getElem hi, List.filter_filter]
    refine List.filter_congr fun y _ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases hi1 : i + 1 < st.blocks.length
    · simp only [List.getElem?_eq_getElem hi1, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hk_lt_kMid.le.trans h1, h2⟩,
        fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    · simp only [List.getElem?_eq_none (not_lt.mp hi1), and_true]
      exact ⟨fun h1 ↦ ⟨h1, hk_lt_kMid.le.trans h1⟩, fun ⟨h1, _⟩ ↦ h1⟩
  have hlen_i : (blockSlice st.elems bs' i).length = s1 := by
    rw [hslice_i, List.length_take, hsl_len]; omega
  have hlen_i1 : (blockSlice st.elems bs' (i + 1)).length = s2 := by
    rw [hslice_i1, List.length_drop, hsl_len]
  -- Auxiliary tree updates.
  have hid1 := btInsertM_spec h.idInfo_wf id (k, s1)
  have hid2 := btInsertM_spec hid1.2.1 idNew (kMid, s2)
  have hid1_sz : (btInsertM id (k, s1) st.idInfo).ret.size ≤ st.size + 1 := by
    rw [hid1.1]; have := btree_size_insert_le h.idInfo_wf id (k, s1); omega
  have hsp1 := btEraseM_spec h.sizePQ_wf ⟨s, id⟩
  have hsp2 := btInsertM_spec hsp1.2.1 ⟨s1, id⟩ ()
  have hsp3 := btInsertM_spec hsp2.2.1 ⟨s2, idNew⟩ ()
  have hsp1_sz : (btEraseM ⟨s, id⟩ st.sizePQ).ret.size ≤ st.size := by
    rw [hsp1.1]
    have hle : (BTree.erase 2 ⟨s, id⟩ st.sizePQ).size ≤ st.sizePQ.size := by
      simp only [BTree.size, BTree.toList_erase h.sizePQ_wf, SortedAssoc.erase_def]
      exact List.length_filter_le _ _
    exact hle.trans hsp_sz
  have hsp2_sz : (btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).ret.size ≤
      st.size + 1 := by
    rw [hsp2.1]; have := btree_size_insert_le hsp1.2.1 ⟨s1, id⟩ (); omega
  -- PairPQ stage 1: update left neighbor pair (i - 1, i) if 0 < i.
  set pq1M : TimeM ℕ (BTree PQKey ℕ) :=
    splitPQ1M (btPredM k st.blockTree).ret id s s1 st.idInfo st.pairPQ
  have hpq1 : SplitPQ1Spec st i s1 pq1M := splitPQ1M_spec h hi s1
  -- PairPQ stage 2: replace old right neighbor pair (i, i + 1) with (i + 1, i + 2) in bs'.
  set pq2M : TimeM ℕ (BTree PQKey ℕ) :=
    splitPQ2M (btSuccM k st.blockTree).ret id idNew s s2 st.idInfo pq1M.ret
  have hpq2 : pq2M.ret.IsWF 2 ∧ pq2M.ret.size ≤ st.size + 2 ∧
      (∀ (key : PQKey) (id2 : ℕ), pq2M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < bs'.length), j ≠ i ∧
          key = ⟨max (blockSlice st.elems bs' j).length
            (blockSlice st.elems bs' (j + 1)).length, bs'[j].2⟩ ∧
          id2 = bs'[j + 1].2)) ∧
      pq2M.time ≤ 112 * (Nat.log 2 (st.size + 2) + 1) :=
    splitPQ2M_spec h hi kMid s1 s2 bs' hbs'_len hbs'_get hslice_lt hslice_gt hlen_i hlen_i1
  -- PairPQ stage 3: insert new internal pair (i, i + 1) = (id, idNew).
  have hpq3_ins := btInsertM_spec hpq2.1 ⟨max s1 s2, id⟩ idNew
  -- Assemble m.ret and StructValid!
  have hm_ret : (rawSplitBlockM k id s st).ret =
      ({ st with
        blockTree := (btInsertM kMid idNew st.blockTree).ret
        idInfo := (btInsertM idNew (kMid, s2) (btInsertM id (k, s1) st.idInfo).ret).ret
        sizePQ := (btInsertM ⟨s2, idNew⟩ ()
          (btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).ret).ret
        pairPQ := (btInsertM ⟨max s1 s2, id⟩ idNew pq2M.ret).ret
        nextId := idNew + 1 }, idNew) := by
    simp only [rawSplitBlockM, TimeM.ret_bind, TimeM.ret_pure, r, s1, s2, hsel_eq, idNew, pq1M,
      pq2M]
  set st' := (rawSplitBlockM k id s st).ret.1
  have hst'_eq : st' = { st with
      blockTree := (btInsertM kMid idNew st.blockTree).ret
      idInfo := (btInsertM idNew (kMid, s2) (btInsertM id (k, s1) st.idInfo).ret).ret
      sizePQ := (btInsertM ⟨s2, idNew⟩ ()
        (btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).ret).ret
      pairPQ := (btInsertM ⟨max s1 s2, id⟩ idNew pq2M.ret).ret
      nextId := idNew + 1 } := congrArg Prod.fst hm_ret
  have hst'_blocks : st'.blocks = bs' := by rw [hst'_eq]; exact hbs'_eq
  have hst'_elems : st'.elems = st.elems := by rw [hst'_eq]; rfl
  have hvalid : st'.StructValid := by
    refine
      { elem_wf := by rw [hst'_eq]; exact h.elem_wf
        block_wf := by rw [hst'_eq]; exact hbt_ins.2.1
        idInfo_wf := by rw [hst'_eq]; exact hid2.2.1
        sizePQ_wf := by rw [hst'_eq]; exact hsp3.2.1
        pairPQ_wf := by rw [hst'_eq]; exact hpq3_ins.2.1
        block_keys_sub := by
          intro p hp
          rw [hst'_blocks] at hp
          rw [hst'_elems]
          obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
          rw [← hpj, hbs'_get j hj]
          split_ifs
          · exact h.block_keys_sub _ (List.getElem_mem _)
          · exact hkMid_mem
          · exact h.block_keys_sub _ (List.getElem_mem _)
        head_eq := by
          rw [hst'_blocks, hst'_elems, ← h.head_eq]
          have hpos' : 0 < bs'.length := by omega
          have hpos : 0 < st.blocks.length := by omega
          rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos',
            List.getElem?_eq_getElem hpos, hbs'_get 0 hpos']
          simp only [Nat.zero_le, ↓reduceIte]
        ids_nodup := by
          rw [hst'_blocks]
          refine List.nodup_iff_injective_getElem.mpr fun ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq ↦ Fin.ext ?_
          dsimp only
          rw [List.length_map] at hj1 hj2
          simp only [List.getElem_map] at heq
          rw [hbs'_get j1 hj1, hbs'_get j2 hj2] at heq
          by_cases c1 : j1 ≤ i <;> by_cases c2 : j2 ≤ i
          · simp only [c1, c2, ↓reduceIte] at heq
            exact hids_inj j1 j2 (by omega) (by omega) heq
          · by_cases d2 : j2 = i + 1
            · simp only [c1, d2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at heq
              exact (hidNew_ne j1 (by omega) heq).elim
            · simp only [c1, c2, d2, ↓reduceIte] at heq
              have := hids_inj j1 (j2 - 1) (by omega) (by omega) heq; omega
          · by_cases d1 : j1 = i + 1
            · simp only [c2, d1, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at heq
              exact (hidNew_ne j2 (by omega) heq.symm).elim
            · simp only [c1, c2, d1, ↓reduceIte] at heq
              have := hids_inj (j1 - 1) j2 (by omega) (by omega) heq; omega
          · by_cases d1 : j1 = i + 1 <;> by_cases d2 : j2 = i + 1
            · omega
            · simp only [c2, d1, d2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at heq
              exact (hidNew_ne (j2 - 1) (by omega) heq.symm).elim
            · simp only [c1, d1, d2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at heq
              exact (hidNew_ne (j1 - 1) (by omega) heq).elim
            · simp only [c1, c2, d1, d2, ↓reduceIte] at heq
              have := hids_inj (j1 - 1) (j2 - 1) (by omega) (by omega) heq; omega
        ids_lt_next := by
          intro p hp
          rw [hst'_blocks] at hp
          rw [hst'_eq]
          obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
          rw [← hpj, hbs'_get j hj]
          split_ifs
          · exact Nat.lt_succ_of_lt (h.ids_lt_next _ (List.getElem_mem _))
          · exact Nat.lt_succ_self idNew
          · exact Nat.lt_succ_of_lt (h.ids_lt_next _ (List.getElem_mem _))
        idInfo_spec := by
          intro id' k' s'
          rw [hst'_blocks, hst'_elems, hst'_eq]
          dsimp only
          rw [hid2.1, BTree.lookup_insert hid1.2.1, hid1.1, BTree.lookup_insert h.idInfo_wf]
          by_cases h1 : id' = idNew
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩
              refine ⟨i + 1, by omega, ?_, hlen_i1.symm⟩
              rw [hbs'_get (i + 1) (by omega)]; simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
            · rintro ⟨j, hj, hbj, rfl⟩
              have hg := hbs'_get j hj
              rw [hbj] at hg
              by_cases c1 : j ≤ i
              · simp only [c1, ↓reduceIte] at hg
                exact (hidNew_ne j (by omega) (congrArg Prod.snd hg).symm).elim
              · by_cases c2 : j = i + 1
                · subst j
                  simp only [c1, ↓reduceIte] at hg
                  exact ⟨(congrArg Prod.fst hg).symm, hlen_i1.symm⟩
                · simp only [c1, c2, ↓reduceIte] at hg
                  exact (hidNew_ne (j - 1) (by omega) (congrArg Prod.snd hg).symm).elim
          · by_cases h2 : id' = id
            · subst h2
              simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                refine ⟨i, by omega, ?_, hlen_i.symm⟩
                rw [hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
              · rintro ⟨j, hj, hbj, rfl⟩
                have hg := hbs'_get j hj
                rw [hbj] at hg
                by_cases c1 : j ≤ i
                · simp only [c1, ↓reduceIte] at hg
                  have hji := hids_inj i j hi (by omega) (by simpa [id] using congrArg Prod.snd hg)
                  subst j
                  exact ⟨(congrArg Prod.fst hg).symm, hlen_i.symm⟩
                · by_cases c2 : j = i + 1
                  · simp only [c2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg
                    exact (h1 (congrArg Prod.snd hg)).elim
                  · simp only [c1, c2, ↓reduceIte] at hg
                    have := hids_inj i (j - 1) hi (by omega)
                      (by simpa [id] using congrArg Prod.snd hg)
                    omega
            · simp only [h1, h2, ↓reduceIte, h.idInfo_spec]
              constructor
              · rintro ⟨j, hj, hbj, rfl⟩
                have hji : j ≠ i := fun h0 ↦ h2 (by subst h0; exact (congrArg Prod.snd hbj).symm)
                by_cases hlt : j < i
                · refine ⟨j, by omega, ?_, by rw [hslice_lt j hlt]⟩
                  rw [hbs'_get j (by omega)]; simp [show j ≤ i by omega, hbj]
                · refine ⟨j + 1, by omega, ?_, ?_⟩
                  · rw [hbs'_get (j + 1) (by omega)]
                    simp only [show ¬(j + 1 ≤ i) by omega, show j + 1 ≠ i + 1 by omega,
                      ↓reduceIte, show j + 1 - 1 = j by omega, hbj]
                  · rw [hslice_gt (j + 1) (by omega) (by omega), show j + 1 - 1 = j by omega]
              · rintro ⟨j, hj, hbj, rfl⟩
                have hg := hbs'_get j hj
                rw [hbj] at hg
                by_cases hlt : j < i
                · simp only [show j ≤ i by omega, ↓reduceIte] at hg
                  exact ⟨j, by omega, hg.symm, congrArg List.length (hslice_lt j hlt)⟩
                · by_cases hjeq : j = i
                  · subst j
                    simp only [le_rfl, ↓reduceIte] at hg
                    exact (h2 (congrArg Prod.snd hg)).elim
                  · by_cases hj1 : j = i + 1
                    · subst j
                      simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg
                      exact (h1 (congrArg Prod.snd hg)).elim
                    · simp only [show ¬(j ≤ i) by omega, hj1, ↓reduceIte] at hg
                      exact ⟨j - 1, by omega, hg.symm,
                        congrArg List.length (hslice_gt j (by omega) hj)⟩
        sizePQ_spec := by
          intro key
          rw [hst'_blocks, hst'_elems, hst'_eq]
          dsimp only
          rw [hsp3.1, BTree.lookup_insert hsp2.2.1, hsp2.1, BTree.lookup_insert hsp1.2.1,
            hsp1.1, BTree.lookup_erase h.sizePQ_wf]
          by_cases h1 : key = ⟨s2, idNew⟩
          · subst h1
            simp only [↓reduceIte, Option.isSome_some, true_iff]
            refine ⟨i + 1, by omega, ?_⟩
            rw [hlen_i1, hbs'_get (i + 1) (by omega)]
            simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
          · by_cases h2 : key = ⟨s1, id⟩
            · subst h2
              simp only [h1, ↓reduceIte, Option.isSome_some, true_iff]
              refine ⟨i, by omega, ?_⟩
              rw [hlen_i, hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
            · by_cases h3 : key = ⟨s, id⟩
              · subst h3
                simp only [h1, h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
                  not_exists]
                intro j hj hkey
                have hg := hbs'_get j hj
                have hid_eq : id = bs'[j].2 := congrArg PQKey.id hkey
                rw [hg] at hid_eq
                by_cases c1 : j ≤ i
                · simp only [c1, ↓reduceIte] at hid_eq
                  have hji := hids_inj i j hi (by omega) hid_eq
                  subst j
                  have hval : s = s1 := by
                    have := congrArg PQKey.val hkey; simpa [hlen_i] using this
                  omega
                · by_cases c2 : j = i + 1
                  · simp only [c2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hid_eq
                    exact hidNew_ne i hi hid_eq
                  · simp only [c1, c2, ↓reduceIte] at hid_eq
                    have := hids_inj i (j - 1) hi (by omega) hid_eq; omega
              · simp only [h1, h2, h3, ↓reduceIte, h.sizePQ_spec]
                constructor
                · rintro ⟨j, hj, rfl⟩
                  have hji : j ≠ i := fun h0 ↦ h3 (by subst h0; rfl)
                  by_cases hlt : j < i
                  · refine ⟨j, by omega, ?_⟩
                    rw [hslice_lt j hlt, hbs'_get j (by omega)]; simp [show j ≤ i by omega]
                  · refine ⟨j + 1, by omega, ?_⟩
                    rw [hslice_gt (j + 1) (by omega) (by omega), hbs'_get (j + 1) (by omega)]
                    simp only [show ¬(j + 1 ≤ i) by omega, show j + 1 ≠ i + 1 by omega,
                      ↓reduceIte, show j + 1 - 1 = j by omega]
                · rintro ⟨j, hj, rfl⟩
                  by_cases hlt : j < i
                  · refine ⟨j, by omega, ?_⟩
                    rw [hslice_lt j hlt, hbs'_get j (by omega)]; simp [show j ≤ i by omega]
                  · by_cases hjeq : j = i
                    · subst j
                      exfalso; apply h2
                      rw [hlen_i, hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
                    · by_cases hj1 : j = i + 1
                      · subst j
                        exfalso; apply h1
                        rw [hlen_i1, hbs'_get (i + 1) (by omega)]
                        simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
                      · refine ⟨j - 1, by omega, ?_⟩
                        rw [hslice_gt j (by omega) hj, hbs'_get j hj]
                        simp [show ¬(j ≤ i) by omega, hj1]
        pairPQ_spec := by
          intro key id2
          have hpq_eq : st'.pairPQ = (btInsertM ⟨max s1 s2, id⟩ idNew pq2M.ret).ret := by
            rw [hst'_eq]
          rw [hpq_eq, hst'_elems]
          have hbs_rw := congrArg (fun (b : List (α × ℕ)) ↦
            ∃ j, ∃ (hj : j + 1 < b.length),
              key = ⟨max (blockSlice st.elems b j).length
                (blockSlice st.elems b (j + 1)).length, b[j].2⟩ ∧
              id2 = b[j + 1].2) hst'_blocks
          rw [eq_iff_iff.mp hbs_rw, hpq3_ins.1, BTree.lookup_insert hpq2.1]
          by_cases h1 : key = ⟨max s1 s2, id⟩
          · subst h1
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · intro h2; subst h2
              refine ⟨i, by omega, ?_, ?_⟩
              · rw [hlen_i, hlen_i1, hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
              · rw [hbs'_get (i + 1) (by omega)]; simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
            · rintro ⟨j, hj, hkey, hid2⟩
              have hg1 := hbs'_get j (by omega)
              have hid_eq : id = bs'[j].2 := congrArg PQKey.id hkey
              rw [hg1] at hid_eq
              have hji : j = i := by
                by_cases c1 : j ≤ i
                · simp only [c1, ↓reduceIte] at hid_eq
                  exact (hids_inj i j hi (by omega) hid_eq).symm
                · by_cases c2 : j = i + 1
                  · simp only [c2, show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hid_eq
                    exact (hidNew_ne i hi hid_eq).elim
                  · simp only [c1, c2, ↓reduceIte] at hid_eq
                    have := hids_inj i (j - 1) hi (by omega) hid_eq; omega
              subst j
              have hg2 := hbs'_get (i + 1) (by omega)
              simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg2
              rw [hid2, hg2]
          · simp only [h1, ↓reduceIte, hpq2.2.2.1]
            constructor
            · rintro ⟨j, hj, _, hkey, hid2⟩; exact ⟨j, hj, hkey, hid2⟩
            · rintro ⟨j, hj, hkey, hid2⟩
              refine ⟨j, hj, fun hji ↦ h1 ?_, hkey, hid2⟩
              subst j
              rw [hkey, hlen_i, hlen_i1, hbs'_get i (by omega)]
              simp only [le_rfl, ↓reduceIte]; rfl }
  have hidNew_ret : (rawSplitBlockM k id s st).ret.2 = idNew := congrArg Prod.snd hm_ret
  dsimp only
  change st'.StructValid ∧ st'.elemTree = st.elemTree ∧ (rawSplitBlockM k id s st).ret.2 = idNew ∧
    st'.nextId = idNew + 1 ∧ st'.blockSizes = listSplitAt st.blockSizes i ∧
    st'.activeIds = st.activeIds.insertIdx (i + 1) idNew ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
      st'.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    (rawSplitBlockM k id s st).time ≤ 440 * (Nat.log 2 (st.size + 2) + 1)
  refine ⟨hvalid, by rw [hst'_eq], hidNew_ret, by rw [hst'_eq], ?_, ?_, ?_, ?_⟩
  · have hi' : i < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
    apply List.ext_getElem
    · rw [listSplitAt_length st.blockSizes i hi']
      simp only [DynPartition1D.blockSizes_eq, List.length_map, List.length_range, hst'_blocks,
        hbs'_len]
    · intro j hj1 hj2
      rw [listSplitAt_getElem st.blockSizes i j hi' hj2]
      have hj' : j < bs'.length := by simpa [DynPartition1D.blockSizes_eq, hst'_blocks] using hj1
      simp only [DynPartition1D.blockSizes_eq, List.getElem_map, List.getElem_range, hst'_blocks,
        hst'_elems]
      by_cases h1 : j < i
      · simp only [h1, ↓reduceDIte, hslice_lt j h1]
      · by_cases h2 : j = i
        · subst j; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, hlen_i, s1, s]
        · by_cases h3 : j = i + 1
          · subst j
            simp only [show ¬(i + 1 < i) by omega, show i + 1 ≠ i by omega, ↓reduceDIte,
              ↓reduceIte, hlen_i1, s2, s1, s]
          · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, hslice_gt j (by omega) hj']
  · simp only [DynPartition1D.activeIds_eq, hst'_blocks, bs', List.map_insertIdx]
  · intro j hj hji
    by_cases hlt : j < i
    · have hj' : j < st'.blocks.length := by rw [hst'_blocks]; omega
      have hbj : st'.blocks[j]'hj' = st.blocks[j] := by
        simp only [hst'_blocks, hbs'_get j (by omega), show j ≤ i by omega, ↓reduceIte]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hst'_blocks, hst'_elems]
      exact hslice_lt j hlt
    · have hj' : j + 1 < st'.blocks.length := by rw [hst'_blocks]; omega
      have hbj : st'.blocks[j + 1]'hj' = st.blocks[j] := by
        simp only [hst'_blocks, hbs'_get (j + 1) (by omega), show ¬(j + 1 ≤ i) by omega,
          show j + 1 ≠ i + 1 by omega, ↓reduceIte, show j + 1 - 1 = j by omega]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hst'_blocks, hst'_elems]
      rw [hslice_gt (j + 1) (by omega) (by omega), show j + 1 - 1 = j by omega]
  · simp only [rawSplitBlockM, TimeM.time_bind, TimeM.time_pure, r, s1, hsel_eq, add_zero]
    have h0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by simp [DynPartition1D.size_eq])
    have h1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h3 : Nat.log 2 ((btInsertM id (k, s1) st.idInfo).ret.size + 1) ≤
        Nat.log 2 (st.size + 3) := Nat.log_mono_right (by omega)
    have h4 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h5 : Nat.log 2 ((btEraseM ⟨s, id⟩ st.sizePQ).ret.size + 1) ≤
        Nat.log 2 (st.size + 2) := Nat.log_mono_right (by omega)
    have h6 : Nat.log 2 ((btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).ret.size + 1) ≤
        Nat.log 2 (st.size + 3) := Nat.log_mono_right (by omega)
    have h7 : Nat.log 2 (pq2M.ret.size + 1) ≤ Nat.log 2 (st.size + 4) :=
      Nat.log_mono_right (by have := hpq2.2.1; omega)
    have ht_rank := hrank.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h0 1))
    have ht_sel : (btSelectM (r + s1) st.elemTree).time ≤ 12 * (Nat.log 2 (st.size + 2) + 1) := by
      have := hsel.2; omega
    have ht_pred := hpred.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_succ := hsucc.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_bt := hbt_ins.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h1 1))
    have ht_id1 := hid1.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h2 1))
    have ht_id2 := hid2.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h3 1))
    have ht_sp1 := hsp1.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h4 1))
    have ht_sp2 := hsp2.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h5 1))
    have ht_sp3 := hsp3.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h6 1))
    have ht_pq1 := hpq1.2.2.2
    have ht_pq2 := hpq2.2.2.2
    have ht_pq3 := hpq3_ins.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h7 1))
    change (btRankM k st.elemTree).time + ((btSelectM (r + s1) st.elemTree).time +
      ((btPredM k st.blockTree).time + ((btSuccM k st.blockTree).time +
      ((btInsertM kMid idNew st.blockTree).time + ((btInsertM id (k, s1) st.idInfo).time +
      ((btInsertM idNew (kMid, s2) (btInsertM id (k, s1) st.idInfo).ret).time +
      ((btEraseM ⟨s, id⟩ st.sizePQ).time +
      ((btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).time +
      ((btInsertM ⟨s2, idNew⟩ ()
        (btInsertM ⟨s1, id⟩ () (btEraseM ⟨s, id⟩ st.sizePQ).ret).ret).time +
      (pq1M.time + (pq2M.time + (btInsertM ⟨max s1 s2, id⟩ idNew pq2M.ret).time))))))))))) ≤
      440 * (Nat.log 2 (st.size + 2) + 1)
    have hsum : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 L L1 L2 : ℕ),
        L1 ≤ L + 1 → L2 ≤ L + 1 →
        a1 ≤ 8 * (L + 1) → a2 ≤ 12 * (L + 1) → a3 ≤ 8 * (L + 1) → a4 ≤ 8 * (L + 1) →
        a5 ≤ 16 * (L + 1) → a6 ≤ 16 * (L + 1) → a7 ≤ 16 * (L1 + 1) → a8 ≤ 24 * (L + 1) →
        a9 ≤ 16 * (L + 1) → a10 ≤ 16 * (L1 + 1) → a11 ≤ 56 * (L + 1) → a12 ≤ 112 * (L + 1) →
        a13 ≤ 16 * (L2 + 1) →
        a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + (a12 + a13))))))))))) ≤
          440 * (L + 1) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    exact hsum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlog_add hlog_add2 ht_rank ht_sel ht_pred ht_succ
      ht_bt ht_id1 ht_id2 ht_sp1 ht_sp2 ht_sp3 ht_pq1 ht_pq2 ht_pq3

/-- `rawSplitBlockM` preserves `growing` and `lastChangeN`. -/
theorem rawSplitBlockM_growing_lastChangeN (k : α) (id s : ℕ) (st : DynPartition1D α) :
    (rawSplitBlockM k id s st).ret.1.growing = st.growing ∧
    (rawSplitBlockM k id s st).ret.1.lastChangeN = st.lastChangeN := by
  simp only [rawSplitBlockM, TimeM.ret_bind]
  cases (btSelectM ((btRankM k st.elemTree).ret + s / 2) st.elemTree).ret with
  | none => simp
  | some p => rcases p with ⟨_, ⟨⟩⟩; simp

end BlockSplit

end Papers.arxiv_2007_08123
