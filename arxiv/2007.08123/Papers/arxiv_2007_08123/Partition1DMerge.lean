module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DDelete
public import Papers.arxiv_2007_08123.ConcaveBlock
import Mathlib.Tactic.Linarith

/-!
# Block Merge Primitive for Dynamic 1D Partitions

This module defines and verifies `rawMergeBlocksM`, which merges two consecutive contiguous blocks
`(kL, idL)` (of size `sL`) and `(kR, idR)` (of size `sR`) into a single block `(kL, idL)` of size
`sL + sR` in `O(log n)` worst-case time while updating all five B-trees of `DynPartition1D`.

## Main definitions

* `rawMergeBlocksM`: merges adjacent blocks `i` and `i + 1` in `O(log n)` time.

## Main results

* `rawMergeBlocksM_spec`: preserves `StructValid`, transforms `blockSizes` via `listMergeAt`,
  leaves all other blocks' `blockElems` untouched, and runs in `O(log n)` ticks.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section BlockMerge

/-- Helper: if `R` is the disjoint union of `P` and `Q` on `l`, then
`(l.filter R).length = (l.filter P).length + (l.filter Q).length`. -/
private theorem length_filter_disj_or {α : Type} (l : List α) (P Q R : α → Bool)
    (hiff : ∀ x ∈ l, (R x = true ↔ P x = true ∨ Q x = true) ∧ ¬(P x = true ∧ Q x = true)) :
    (l.filter R).length = (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hrec := ih (fun x hx ↦ hiff x (List.mem_cons_of_mem a hx))
    have ⟨hR, hdisj⟩ := hiff a List.mem_cons_self
    simp only [List.filter_cons]
    cases hPa : P a <;> cases hQa : Q a <;> cases hRa : R a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
    · exfalso; rcases hR.mp hRa with h | h <;> simp_all
    · exfalso; have := hR.mpr (Or.inr hQa); simp_all
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exfalso; have := hR.mpr (Or.inl hPa); simp_all
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exfalso; exact hdisj ⟨hPa, hQa⟩
    · exfalso; exact hdisj ⟨hPa, hQa⟩

variable {α : Type} [LinearOrder α]

/-- Helper: inserting into a well-formed B-tree increases `size` by at most `1`. -/
theorem btree_size_insert_le {β : Type} {tr : BTree α β} (h : tr.IsWF 2) (k : α) (v : β) :
    (BTree.insert 2 k v tr).size ≤ tr.size + 1 := by
  rw [← BTree.length_toList, BTree.toList_insert h, ← BTree.length_toList]
  have go : ∀ (l : List (α × β)), (SortedAssoc.insert k v l).length ≤ l.length + 1 := by
    intro l
    induction l with
    | nil => simp [SortedAssoc.insert_nil]
    | cons p rest ih =>
      rw [SortedAssoc.insert_cons]
      split_ifs <;> simp only [List.length_cons] <;> omega
  exact go tr.toList

/-- Primitive 3: merge adjacent blocks `(kL, idL)` (size `sL`) and `(kR, idR)` (size `sR`) into
the single block `(kL, idL)` of size `sL + sR`. -/
def rawMergeBlocksM (kL : α) (idL sL : ℕ) (kR : α) (idR sR : ℕ)
    (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α) := do
  let predOpt ← btPredM kL st.blockTree
  let succOpt ← btSuccM kR st.blockTree
  let blockTree' ← btEraseM kR st.blockTree
  let id1 ← btEraseM idR st.idInfo
  let idInfo' ← btInsertM idL (kL, sL + sR) id1
  let sp1 ← btEraseM ⟨sL, idL⟩ st.sizePQ
  let sp2 ← btEraseM ⟨sR, idR⟩ sp1
  let sizePQ' ← btInsertM ⟨sL + sR, idL⟩ () sp2
  let pq1 ← btEraseM ⟨max sL sR, idL⟩ st.pairPQ
  let pq2 ← (
    match predOpt with
    | none => pure pq1
    | some (_, idP) => do
      match ← btLookupM idP st.idInfo with
      | none => pure pq1
      | some (_, sP) => do
        let pq1' ← btEraseM ⟨max sP sL, idP⟩ pq1
        btInsertM ⟨max sP (sL + sR), idP⟩ idL pq1')
  let pairPQ' ← (
    match succOpt with
    | none => pure pq2
    | some (_, idN) => do
      match ← btLookupM idN st.idInfo with
      | none => pure pq2
      | some (_, sN) => do
        let pq2' ← btEraseM ⟨max sR sN, idR⟩ pq2
        btInsertM ⟨max (sL + sR) sN, idL⟩ idN pq2')
  pure { st with
    blockTree := blockTree'
    idInfo := idInfo'
    sizePQ := sizePQ'
    pairPQ := pairPQ' }

/-- Exact specification of `rawMergeBlocksM`: merges blocks `i` and `i + 1` in `st`, preserving
`StructValid`, `elems`, `size`, and `nextId`, setting `blockSizes = listMergeAt st.blockSizes i`,
keeping all other blocks' `blockElems` identical, and running in
`≤ 360 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem rawMergeBlocksM_spec {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi1 : i + 1 < st.blocks.length) :
    let hi : i < st.blocks.length := by omega
    let kL := st.blocks[i].1
    let idL := st.blocks[i].2
    let sL := (blockSlice st.elems st.blocks i).length
    let kR := st.blocks[i + 1].1
    let idR := st.blocks[i + 1].2
    let sR := (blockSlice st.elems st.blocks (i + 1)).length
    let m := rawMergeBlocksM kL idL sL kR idR sR st
    m.ret.StructValid ∧
    m.ret.elemTree = st.elemTree ∧
    m.ret.blocks = st.blocks.eraseIdx (i + 1) ∧
    m.ret.nextId = st.nextId ∧
    m.ret.blockSizes = listMergeAt st.blockSizes i ∧
    m.ret.activeIds = st.activeIds.eraseIdx (i + 1) ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i → j ≠ i + 1 →
      m.ret.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    m.time ≤ 360 * (Nat.log 2 (st.size + 2) + 1) := by
  have hi : i < st.blocks.length := by omega
  set kL := st.blocks[i].1
  set idL := st.blocks[i].2
  set sL := (blockSlice st.elems st.blocks i).length
  set kR := st.blocks[i + 1].1
  set idR := st.blocks[i + 1].2
  set sR := (blockSlice st.elems st.blocks (i + 1)).length
  set bs' := st.blocks.eraseIdx (i + 1)
  set m := rawMergeBlocksM kL idL sL kR idR sR st
  have hbt_sz : st.blockTree.size ≤ st.size := h.blockCount_le_size
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hsp_sz : st.sizePQ.size ≤ st.size := h.sizePQ_size_le
  have hpp_sz : st.pairPQ.size ≤ st.size := h.pairPQ_size_le
  have hlog_add : Nat.log 2 (st.size + 3) ≤ Nat.log 2 (st.size + 2) + 1 := by
    have hle : st.size + 3 ≤ (st.size + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  have hids_inj : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < st.blocks.length) (h2 : j₂ < st.blocks.length),
      st.blocks[j₁].2 = st.blocks[j₂].2 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hmap : (st.blocks.map Prod.snd)[j₁]'(by simpa using h1) =
        (st.blocks.map Prod.snd)[j₂]'(by simpa using h2) := by simpa using heq
    exact (List.Nodup.getElem_inj_iff h.ids_nodup).mp hmap
  have hidLR : idL ≠ idR := fun heq ↦ by have := hids_inj i (i + 1) hi hi1 heq; omega
  have hpred := btPredM_spec h.block_wf kL
  have hsucc := btSuccM_spec h.block_wf kR
  have hpred_val : (btPredM kL st.blockTree).ret =
      if hi0 : 0 < i then some st.blocks[i - 1] else none := by
    rw [hpred.1]; exact pred?_blockTree_at h hi
  have hsucc_val : (btSuccM kR st.blockTree).ret =
      if hi2 : i + 2 < st.blocks.length then some st.blocks[i + 2] else none := by
    rw [hsucc.1, succ?_blockTree_at h hi1]
    split_ifs with hi2
    · exact List.getElem?_eq_getElem hi2
    · exact List.getElem?_eq_none (not_lt.mp hi2)
  have hbt_er := btEraseM_spec h.block_wf kR
  have hbs'_eq : (btEraseM kR st.blockTree).ret.toList = bs' := by
    rw [hbt_er.1]; exact toList_erase_at h.block_wf hi1
  have hbs'_len : bs'.length = st.blocks.length - 1 := List.length_eraseIdx_of_lt hi1
  have hbs'_get : ∀ (j : ℕ) (hj : j < bs'.length),
      bs'[j] = st.blocks[if j ≤ i then j else j + 1]'(by split_ifs <;> omega) := by
    intro j hj
    simp only [bs']
    split_ifs with hle
    · exact List.getElem_eraseIdx_of_lt hj (by omega)
    · exact List.getElem_eraseIdx_of_ge hj (by omega)
  -- Block slice characterizations for bs'.
  have hslice_lt : ∀ (j : ℕ), j < i →
      blockSlice st.elems bs' j = blockSlice st.elems st.blocks j := by
    intro j hj
    have hj_er : j < bs'.length := by omega
    have hj1_er : j + 1 < bs'.length := by omega
    have hg0 : bs'[j]? = some st.blocks[j] := by
      rw [List.getElem?_eq_getElem hj_er, hbs'_get j hj_er]
      simp only [show j ≤ i by omega, ↓reduceIte]
    have hg1 : bs'[j + 1]? = some st.blocks[j + 1] := by
      rw [List.getElem?_eq_getElem hj1_er, hbs'_get (j + 1) hj1_er]
      simp only [show j + 1 ≤ i by omega, ↓reduceIte]
    simp only [blockSlice_eq, hg0, hg1, List.getElem?_eq_getElem (by omega : j < st.blocks.length),
      List.getElem?_eq_getElem (by omega : j + 1 < st.blocks.length)]
  have hslice_gt : ∀ (j : ℕ), i < j → j < bs'.length →
      blockSlice st.elems bs' j = blockSlice st.elems st.blocks (j + 1) := by
    intro j hgt hj
    have hg0 : bs'[j]? = some st.blocks[j + 1] := by
      rw [List.getElem?_eq_getElem hj, hbs'_get j hj]
      simp only [show ¬(j ≤ i) by omega, ↓reduceIte]
    have hg1 : bs'[j + 1]? = st.blocks[j + 2]? := by
      by_cases hj2 : j + 2 < st.blocks.length
      · rw [List.getElem?_eq_getElem (by omega : j + 1 < bs'.length),
          hbs'_get (j + 1) (by omega), List.getElem?_eq_getElem hj2]
        simp only [show ¬(j + 1 ≤ i) by omega, ↓reduceIte]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (not_lt.mp hj2)]
    simp only [blockSlice_eq, hg0, hg1, List.getElem?_eq_getElem (by omega : j +
      1 < st.blocks.length)]
  have hslice_i : (blockSlice st.elems bs' i).length = sL + sR := by
    have hi_er : i < bs'.length := by omega
    have hg0 : bs'[i]? = some st.blocks[i] := by
      rw [List.getElem?_eq_getElem hi_er, hbs'_get i hi_er]
      simp only [le_rfl, ↓reduceIte]
    have hg1 : bs'[i + 1]? = st.blocks[i + 2]? := by
      by_cases hi2 : i + 2 < st.blocks.length
      · rw [List.getElem?_eq_getElem (by omega : i + 1 < bs'.length),
          hbs'_get (i + 1) (by omega), List.getElem?_eq_getElem hi2]
        simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (not_lt.mp hi2)]
    have hkLR : kL < kR :=
      List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega)
    simp only [blockSlice_eq, hg0, hg1, sL, sR, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi1]
    refine length_filter_disj_or st.elems _ _ _ fun y _ ↦ ?_
    by_cases hi2 : i + 2 < st.blocks.length
    · have hkRN : kR < st.blocks[i + 2].1 :=
        List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i + 1) (i + 2) hi1 hi2 (by omega)
      rw [List.getElem?_eq_getElem hi2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · constructor
        · rintro ⟨h1, h2⟩
          by_cases hy : y < kR
          · exact Or.inl ⟨h1, hy⟩
          · exact Or.inr ⟨not_lt.mp hy, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hkRN⟩
          · exact ⟨hkLR.le.trans h1, h2⟩
      · rintro ⟨⟨_, hlt⟩, ⟨hge, _⟩⟩
        exact not_le.mpr hlt hge
    · rw [List.getElem?_eq_none (not_lt.mp hi2)]
      simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · constructor
        · intro h1
          by_cases hy : y < kR
          · exact Or.inl ⟨h1, hy⟩
          · exact Or.inr (not_lt.mp hy)
        · rintro (⟨h1, _⟩ | h1)
          · exact h1
          · exact hkLR.le.trans h1
      · rintro ⟨⟨_, hlt⟩, hge⟩
        exact not_le.mpr hlt hge
  -- Auxiliary tree updates.
  have hid1 := btEraseM_spec h.idInfo_wf idR
  have hid2 := btInsertM_spec hid1.2.1 idL (kL, sL + sR)
  have hid1_sz : (btEraseM idR st.idInfo).ret.size ≤ st.size := by
    rw [hid1.1]
    have hle : (BTree.erase 2 idR st.idInfo).size ≤ st.idInfo.size := by
      simp only [BTree.size, BTree.toList_erase h.idInfo_wf, SortedAssoc.erase_def]
      exact List.length_filter_le _ _
    exact hle.trans hid_sz
  have hsp1 := btEraseM_spec h.sizePQ_wf ⟨sL, idL⟩
  have hsp2 := btEraseM_spec hsp1.2.1 ⟨sR, idR⟩
  have hsp3 := btInsertM_spec hsp2.2.1 ⟨sL + sR, idL⟩ ()
  have hsp1_sz : (btEraseM ⟨sL, idL⟩ st.sizePQ).ret.size ≤ st.size := by
    rw [hsp1.1]
    have hle : (BTree.erase 2 ⟨sL, idL⟩ st.sizePQ).size ≤ st.sizePQ.size := by
      simp only [BTree.size, BTree.toList_erase h.sizePQ_wf, SortedAssoc.erase_def]
      exact List.length_filter_le _ _
    exact hle.trans hsp_sz
  have hsp2_sz : (btEraseM ⟨sR, idR⟩ (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).ret.size ≤ st.size := by
    rw [hsp2.1]
    have hle : (BTree.erase 2 ⟨sR, idR⟩ (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).size ≤
        (btEraseM ⟨sL, idL⟩ st.sizePQ).ret.size := by
      simp only [BTree.size, BTree.toList_erase hsp1.2.1, SortedAssoc.erase_def]
      exact List.length_filter_le _ _
    exact hle.trans hsp1_sz
  -- PairPQ stage 1: erase (i, i + 1).
  have hpq1_spec := btEraseM_spec h.pairPQ_wf ⟨max sL sR, idL⟩
  set pq1 := (btEraseM ⟨max sL sR, idL⟩ st.pairPQ).ret
  have hpq1_sz : pq1.size ≤ st.size := by
    rw [hpq1_spec.1]
    have hle : (BTree.erase 2 ⟨max sL sR, idL⟩ st.pairPQ).size ≤ st.pairPQ.size := by
      simp only [BTree.size, BTree.toList_erase h.pairPQ_wf, SortedAssoc.erase_def]
      exact List.length_filter_le _ _
    exact hle.trans hpp_sz
  have hpq1_lu : ∀ (key : PQKey) (id2 : ℕ), pq1.lookup key = some id2 ↔
      (∃ (j : ℕ) (hj : j + 1 < st.blocks.length), j ≠ i ∧
        key = ⟨max (blockSlice st.elems st.blocks j).length
          (blockSlice st.elems st.blocks (j + 1)).length, st.blocks[j].2⟩ ∧
        id2 = st.blocks[j + 1].2) := by
    intro key id2
    rw [hpq1_spec.1, BTree.lookup_erase h.pairPQ_wf]
    by_cases hkeq : key = ⟨max sL sR, idL⟩
    · subst hkeq
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨j, hj, hji, hkey, _⟩
      exact hji (hids_inj j i (by omega) hi (congrArg PQKey.id hkey).symm)
    · simp only [hkeq, ↓reduceIte, h.pairPQ_spec]
      constructor
      · rintro ⟨j, hj, hkey, hid2⟩
        exact ⟨j, hj, fun hji ↦ hkeq (by subst hji; exact hkey), hkey, hid2⟩
      · rintro ⟨j, hj, _, hkey, hid2⟩
        exact ⟨j, hj, hkey, hid2⟩
  -- PairPQ stage 2: update left neighbor pair (i - 1, i) if 0 < i.
  set pq2M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btPredM kL st.blockTree).ret with
    | none => pure pq1
    | some (_, idP) => do
      match ← btLookupM idP st.idInfo with
      | none => pure pq1
      | some (_, sP) => do
        let pq1' ← btEraseM ⟨max sP sL, idP⟩ pq1
        btInsertM ⟨max sP (sL + sR), idP⟩ idL pq1'
  have hpq2 : pq2M.ret.IsWF 2 ∧ pq2M.ret.size ≤ st.size + 1 ∧
      (∀ (key : PQKey) (id2 : ℕ), pq2M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < st.blocks.length), j ≠ i ∧
          key = ⟨max (blockSlice st.elems st.blocks j).length
            (if j + 1 = i then sL + sR else (blockSlice st.elems st.blocks (j + 1)).length),
            st.blocks[j].2⟩ ∧
          id2 = st.blocks[j + 1].2)) ∧
      pq2M.time ≤ 56 * (Nat.log 2 (st.size + 2) + 1) := by
    by_cases hi0 : 0 < i
    · have him : i - 1 < st.blocks.length := by omega
      set idP := st.blocks[i - 1].2
      set sP := (blockSlice st.elems st.blocks (i - 1)).length
      have hpr : (btPredM kL st.blockTree).ret = some (st.blocks[i - 1].1, idP) := by
        simp only [hpred_val, hi0, ↓reduceDIte, idP, Prod.mk.eta]
      have hlu := btLookupM_spec h.idInfo_wf idP
      have hlu_eq : (btLookupM idP st.idInfo).ret = some (st.blocks[i - 1].1, sP) := by
        rw [hlu.1]
        exact (h.idInfo_spec idP st.blocks[i - 1].1 sP).mpr ⟨i - 1, him, rfl, rfl⟩
      have her := btEraseM_spec hpq1_spec.2.1 ⟨max sP sL, idP⟩
      have hins := btInsertM_spec her.2.1 ⟨max sP (sL + sR), idP⟩ idL
      have hret : pq2M.ret = (btInsertM ⟨max sP (sL + sR), idP⟩ idL
          (btEraseM ⟨max sP sL, idP⟩ pq1).ret).ret := by
        simp only [pq2M, hpr, TimeM.ret_bind, hlu_eq]
      have htim : pq2M.time = (btLookupM idP st.idInfo).time +
          ((btEraseM ⟨max sP sL, idP⟩ pq1).time +
            (btInsertM ⟨max sP (sL + sR), idP⟩ idL (btEraseM ⟨max sP sL, idP⟩ pq1).ret).time) := by
        simp only [pq2M, hpr, TimeM.time_bind, hlu_eq]
      have her_sz : (btEraseM ⟨max sP sL, idP⟩ pq1).ret.size ≤ st.size := by
        rw [her.1]
        have hle : (BTree.erase 2 ⟨max sP sL, idP⟩ pq1).size ≤ pq1.size := by
          simp only [BTree.size, BTree.toList_erase hpq1_spec.2.1, SortedAssoc.erase_def]
          exact List.length_filter_le _ _
        exact hle.trans hpq1_sz
      refine ⟨hret ▸ hins.2.1, ?_, ?_, ?_⟩
      · rw [hret, hins.1]
        have hle := btree_size_insert_le her.2.1 ⟨max sP (sL + sR), idP⟩ idL
        omega
      · intro key id2
        rw [hret, hins.1, BTree.lookup_insert her.2.1, her.1, BTree.lookup_erase hpq1_spec.2.1]
        by_cases h1 : key = ⟨max sP (sL + sR), idP⟩
        · subst h1
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · intro h2; subst h2
            refine ⟨i - 1, by omega, by omega, ?_, ?_⟩
            · simp only [show i - 1 + 1 = i by omega, ↓reduceIte]; rfl
            · simp only [show i - 1 + 1 = i by omega]; rfl
          · rintro ⟨j, hj, _, hkey, hid2⟩
            have hji : j = i - 1 := hids_inj j (i - 1) (by omega) him (congrArg PQKey.id hkey).symm
            subst hji
            simp only [show i - 1 + 1 = i by omega] at hid2
            exact hid2.symm
        · by_cases h2 : key = ⟨max sP sL, idP⟩
          · subst h2
            simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨j, hj, _, hkey, _⟩
            have hji : j = i - 1 := hids_inj j (i - 1) (by omega) him (congrArg PQKey.id hkey).symm
            subst hji
            simp only [show i - 1 + 1 = i by omega, ↓reduceIte] at hkey
            exact h1 hkey
          · simp only [h1, h2, ↓reduceIte, hpq1_lu]
            constructor
            · rintro ⟨j, hj, hji, hkey, hid2⟩
              have hne : j + 1 ≠ i := fun h0 ↦ h2 (by
                have hjeq : j = i - 1 := by omega
                subst hjeq
                simpa [show i - 1 + 1 = i by omega, sL, sP, idP] using hkey)
              exact ⟨j, hj, hji, by simp [hne, hkey], hid2⟩
            · rintro ⟨j, hj, hji, hkey, hid2⟩
              have hne : j + 1 ≠ i := fun h0 ↦ h1 (by
                have hjeq : j = i - 1 := by omega
                subst hjeq
                simpa [show i - 1 + 1 = i by omega, sP, idP] using hkey)
              exact ⟨j, hj, hji, by simpa [hne] using hkey, hid2⟩
      · rw [htim]
        have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (pq1.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl3 : Nat.log 2 ((btEraseM ⟨max sP sL, idP⟩ pq1).ret.size + 1) ≤
            Nat.log 2 (st.size + 2) := Nat.log_mono_right (by omega)
        have t1 := hlu.2; have t2 := her.2.2; have t3 := hins.2.2; omega
    · have hpr : (btPredM kL st.blockTree).ret = none := by simp only [hpred_val, hi0, ↓reduceDIte]
      have hret : pq2M.ret = pq1 := by simp [pq2M, hpr]
      have htim : pq2M.time = 0 := by simp [pq2M, hpr]
      refine ⟨hret ▸ hpq1_spec.2.1, by rw [hret]; omega, ?_, by omega⟩
      intro key id2
      rw [hret, hpq1_lu]
      have hi_eq : i = 0 := by omega
      constructor
      · rintro ⟨j, hj, hji, hkey, hid2⟩
        exact ⟨j, hj, hji, by simp [show j + 1 ≠ i by omega, hkey], hid2⟩
      · rintro ⟨j, hj, hji, hkey, hid2⟩
        exact ⟨j, hj, hji, by simpa [show j + 1 ≠ i by omega] using hkey, hid2⟩
  -- PairPQ stage 3: update right neighbor pair (i + 1, i + 2) → (i, i + 1) in bs' if i + 2 < len.
  set pq3M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btSuccM kR st.blockTree).ret with
    | none => pure pq2M.ret
    | some (_, idN) => do
      match ← btLookupM idN st.idInfo with
      | none => pure pq2M.ret
      | some (_, sN) => do
        let pq2' ← btEraseM ⟨max sR sN, idR⟩ pq2M.ret
        btInsertM ⟨max (sL + sR) sN, idL⟩ idN pq2'
  have hpq3 : pq3M.ret.IsWF 2 ∧
      (∀ (key : PQKey) (id2 : ℕ), pq3M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < bs'.length),
          key = ⟨max (blockSlice st.elems bs' j).length
            (blockSlice st.elems bs' (j + 1)).length, bs'[j].2⟩ ∧
          id2 = bs'[j + 1].2)) ∧
      pq3M.time ≤ 112 * (Nat.log 2 (st.size + 2) + 1) := by
    by_cases hi2 : i + 2 < st.blocks.length
    · set idN := st.blocks[i + 2].2
      set sN := (blockSlice st.elems st.blocks (i + 2)).length
      have hsu : (btSuccM kR st.blockTree).ret = some (st.blocks[i + 2].1, idN) := by
        simp only [hsucc_val, hi2, ↓reduceDIte, idN, Prod.mk.eta]
      have hlu := btLookupM_spec h.idInfo_wf idN
      have hlu_eq : (btLookupM idN st.idInfo).ret = some (st.blocks[i + 2].1, sN) := by
        rw [hlu.1]
        exact (h.idInfo_spec idN st.blocks[i + 2].1 sN).mpr ⟨i + 2, hi2, rfl, rfl⟩
      have her := btEraseM_spec hpq2.1 ⟨max sR sN, idR⟩
      have hins := btInsertM_spec her.2.1 ⟨max (sL + sR) sN, idL⟩ idN
      have hret : pq3M.ret = (btInsertM ⟨max (sL + sR) sN, idL⟩ idN
          (btEraseM ⟨max sR sN, idR⟩ pq2M.ret).ret).ret := by
        simp only [pq3M, hsu, TimeM.ret_bind, hlu_eq]
      have htim : pq3M.time = (btLookupM idN st.idInfo).time +
          ((btEraseM ⟨max sR sN, idR⟩ pq2M.ret).time +
            (btInsertM ⟨max (sL + sR) sN, idL⟩ idN
              (btEraseM ⟨max sR sN, idR⟩ pq2M.ret).ret).time) := by
        simp only [pq3M, hsu, TimeM.time_bind, hlu_eq]
      refine ⟨hret ▸ hins.2.1, ?_, ?_⟩
      · intro key id2
        rw [hret, hins.1, BTree.lookup_insert her.2.1, her.1, BTree.lookup_erase hpq2.1]
        by_cases h1 : key = ⟨max (sL + sR) sN, idL⟩
        · subst h1
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · intro h2; subst h2
            refine ⟨i, by omega, ?_, ?_⟩
            · have h2 := hslice_gt (i + 1) (by omega) (by omega)
              have hg1 := hbs'_get i (by omega)
              simp only [le_rfl, ↓reduceIte] at hg1
              rw [hslice_i, h2, hg1]
            · have hg2 := hbs'_get (i + 1) (by omega)
              simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg2
              rw [hg2]
          · rintro ⟨j, hj, hkey, hid2⟩
            have hg1 := hbs'_get j (by omega)
            have hid_eq : idL = bs'[j].2 := congrArg PQKey.id hkey
            rw [hg1] at hid_eq
            have hidx := hids_inj i (if j ≤ i then j else j + 1) hi
              (by split_ifs <;> omega) hid_eq
            have hji : j = i := by split_ifs at hidx <;> omega
            subst j
            have hg2 := hbs'_get (i + 1) (by omega)
            simp only [show ¬(i + 1 ≤ i) by omega, ↓reduceIte] at hg2
            rw [hid2, hg2]
        · by_cases h2 : key = ⟨max sR sN, idR⟩
          · subst h2
            simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨j, hj, hkey, _⟩
            have hg1 := hbs'_get j (by omega)
            have hid_eq : idR = bs'[j].2 := congrArg PQKey.id hkey
            rw [hg1] at hid_eq
            have hidx := hids_inj (i + 1) (if j ≤ i then j else j + 1) hi1
              (by split_ifs <;> omega) hid_eq
            split_ifs at hidx <;> omega
          · simp only [h1, h2, ↓reduceIte, hpq2.2.2.1]
            constructor
            · rintro ⟨j, hj, hji, hkey, hid2⟩
              have hj_ne1 : j ≠ i + 1 := fun h0 ↦ h2 (by
                subst j
                simpa [show i + 1 + 1 ≠ i by omega, sR, sN, idR] using hkey)
              by_cases hlt : j < i
              · refine ⟨j, by omega, ?_, ?_⟩
                · have hg1 := hbs'_get j (by omega)
                  simp only [show j ≤ i by omega, ↓reduceIte] at hg1
                  rw [hslice_lt j hlt, hg1, hkey]
                  by_cases hj1 : j + 1 = i
                  · subst hj1; simp only [↓reduceIte, hslice_i]
                  · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
                · have hg2 := hbs'_get (j + 1) (by omega)
                  simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
                  rw [hg2, hid2]
              · have hgt : i + 1 < j := by omega
                refine ⟨j - 1, by omega, ?_, ?_⟩
                · have h1 := hslice_gt (j - 1) (by omega) (by omega)
                  have h2 := hslice_gt (j - 1 + 1) (by omega) (by omega)
                  have hg1 := hbs'_get (j - 1) (by omega)
                  simp only [show ¬(j - 1 ≤ i) by omega, ↓reduceIte,
                    show j - 1 + 1 = j by omega] at hg1
                  simp only [show j - 1 + 1 = j by omega] at h1
                  simp only [show j - 1 + 1 + 1 = j + 1 by omega] at h2
                  simp only [show j + 1 ≠ i by omega, ↓reduceIte] at hkey
                  rw [h1, h2, hg1, hkey]
                · have hg2 := hbs'_get (j - 1 + 1) (by omega)
                  simp only [show ¬(j - 1 + 1 ≤ i) by omega, ↓reduceIte,
                    show j - 1 + 1 + 1 = j + 1 by omega] at hg2
                  rw [hg2, hid2]
            · rintro ⟨j, hj, hkey, hid2⟩
              by_cases hlt : j < i
              · refine ⟨j, by omega, by omega, ?_, ?_⟩
                · have hg1 := hbs'_get j (by omega)
                  simp only [show j ≤ i by omega, ↓reduceIte] at hg1
                  rw [hkey, hslice_lt j hlt, hg1]
                  by_cases hj1 : j + 1 = i
                  · subst hj1; simp only [↓reduceIte, hslice_i]
                  · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
                · have hg2 := hbs'_get (j + 1) (by omega)
                  simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
                  rw [hid2, hg2]
              · by_cases hjeq : j = i
                · subst j
                  exfalso; apply h1
                  have h2 := hslice_gt (i + 1) (by omega) (by omega)
                  have hg1 := hbs'_get i (by omega)
                  simp only [le_rfl, ↓reduceIte] at hg1
                  rw [hkey, hslice_i, h2, hg1]
                · refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
                  · have h1 := hslice_gt j (by omega) (by omega)
                    have h2 := hslice_gt (j + 1) (by omega) (by omega)
                    have hg1 := hbs'_get j (by omega)
                    simp only [show ¬(j ≤ i) by omega, ↓reduceIte] at hg1
                    simp only [show j + 1 + 1 ≠ i by omega, ↓reduceIte, hkey, h1, h2, hg1]
                  · have hg2 := hbs'_get (j + 1) (by omega)
                    simp only [show ¬(j + 1 ≤ i) by omega, ↓reduceIte] at hg2
                    rw [hid2, hg2]
      · rw [htim]
        have her_sz : (btEraseM ⟨max sR sN, idR⟩ pq2M.ret).ret.size ≤ st.size + 1 := by
          rw [her.1]
          have hle : (BTree.erase 2 ⟨max sR sN, idR⟩ pq2M.ret).size ≤ pq2M.ret.size := by
            simp only [BTree.size, BTree.toList_erase hpq2.1, SortedAssoc.erase_def]
            exact List.length_filter_le _ _
          exact hle.trans hpq2.2.1
        have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (pq2M.ret.size + 1) ≤ Nat.log 2 (st.size + 3) :=
          Nat.log_mono_right (by have := hpq2.2.1; omega)
        have hl3 : Nat.log 2 ((btEraseM ⟨max sR sN, idR⟩ pq2M.ret).ret.size + 1) ≤
            Nat.log 2 (st.size + 3) := Nat.log_mono_right (by omega)
        have t1 := hlu.2; have t2 := her.2.2; have t3 := hins.2.2; omega
    · have hsu : (btSuccM kR st.blockTree).ret = none := by simp only [hsucc_val, hi2, ↓reduceDIte]
      have hret : pq3M.ret = pq2M.ret := by simp [pq3M, hsu]
      have htim : pq3M.time = 0 := by simp [pq3M, hsu]
      refine ⟨hret ▸ hpq2.1, ?_, by omega⟩
      intro key id2
      rw [hret, hpq2.2.2.1]
      constructor
      · rintro ⟨j, hj, hji, hkey, hid2⟩
        have hlt : j < i := by omega
        refine ⟨j, by omega, ?_, ?_⟩
        · have hg1 := hbs'_get j (by omega)
          simp only [show j ≤ i by omega, ↓reduceIte] at hg1
          rw [hslice_lt j hlt, hg1, hkey]
          by_cases hj1 : j + 1 = i
          · subst hj1; simp only [↓reduceIte, hslice_i]
          · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
        · have hg2 := hbs'_get (j + 1) (by omega)
          simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
          rw [hg2, hid2]
      · rintro ⟨j, hj, hkey, hid2⟩
        have hlt : j < i := by omega
        refine ⟨j, by omega, by omega, ?_, ?_⟩
        · have hg1 := hbs'_get j (by omega)
          simp only [show j ≤ i by omega, ↓reduceIte] at hg1
          rw [hkey, hslice_lt j hlt, hg1]
          by_cases hj1 : j + 1 = i
          · subst hj1; simp only [↓reduceIte, hslice_i]
          · simp only [hj1, ↓reduceIte, hslice_lt (j + 1) (by omega)]
        · have hg2 := hbs'_get (j + 1) (by omega)
          simp only [show j + 1 ≤ i by omega, ↓reduceIte] at hg2
          rw [hid2, hg2]
  -- Assemble m.ret and StructValid!
  have hm_ret : m.ret = { st with
      blockTree := (btEraseM kR st.blockTree).ret
      idInfo := (btInsertM idL (kL, sL + sR) (btEraseM idR st.idInfo).ret).ret
      sizePQ := (btInsertM ⟨sL + sR, idL⟩ ()
        (btEraseM ⟨sR, idR⟩ (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).ret).ret
      pairPQ := pq3M.ret } := by
    simp only [m, rawMergeBlocksM, TimeM.ret_bind, TimeM.ret_pure, pq1, pq2M, pq3M]
  have hm_blocks : m.ret.blocks = bs' := by rw [hm_ret]; exact hbs'_eq
  have hm_elems : m.ret.elems = st.elems := by rw [hm_ret]; rfl
  have hvalid : m.ret.StructValid := by
    refine
      { elem_wf := by rw [hm_ret]; exact h.elem_wf
        block_wf := by rw [hm_ret]; exact hbt_er.2.1
        idInfo_wf := by rw [hm_ret]; exact hid2.2.1
        sizePQ_wf := by rw [hm_ret]; exact hsp3.2.1
        pairPQ_wf := by rw [hm_ret]; exact hpq3.1
        block_keys_sub := by
          intro p hp
          rw [hm_blocks] at hp
          rw [hm_elems]
          have hsub : bs'.Sublist st.blocks := List.eraseIdx_sublist st.blocks (i + 1)
          exact h.block_keys_sub p (hsub.subset hp)
        head_eq := by
          rw [hm_blocks, hm_elems, ← h.head_eq]
          have hpos' : 0 < bs'.length := by omega
          have hpos : 0 < st.blocks.length := by omega
          rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos',
            List.getElem?_eq_getElem hpos, hbs'_get 0 hpos']
          simp only [Nat.zero_le, ↓reduceIte]
        ids_nodup := by
          rw [hm_blocks]
          have hsub : bs'.Sublist st.blocks := List.eraseIdx_sublist st.blocks (i + 1)
          exact h.ids_nodup.sublist (hsub.map Prod.snd)
        ids_lt_next := by
          intro p hp
          rw [hm_blocks] at hp
          rw [hm_ret]
          have hsub : bs'.Sublist st.blocks := List.eraseIdx_sublist st.blocks (i + 1)
          exact h.ids_lt_next p (hsub.subset hp)
        idInfo_spec := by
          intro id' k' s'
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hid2.1, BTree.lookup_insert hid1.2.1, hid1.1, BTree.lookup_erase h.idInfo_wf]
          by_cases h1 : id' = idL
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩
              refine ⟨i, by omega, ?_, hslice_i.symm⟩
              rw [hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
            · rintro ⟨j, hj, hbj, rfl⟩
              have hg := hbs'_get j hj
              rw [hbj] at hg
              have hj_b : (if j ≤ i then j else j + 1) < st.blocks.length := by split_ifs <;> omega
              have hsnd := congrArg Prod.snd hg
              have hidx := hids_inj i (if j ≤ i then j else j + 1) hi hj_b hsnd
              have hji : j = i := by split_ifs at hidx <;> omega
              subst j
              simp only [le_rfl, ↓reduceIte] at hg
              exact ⟨(congrArg Prod.fst hg).symm, hslice_i.symm⟩
          · by_cases h2 : id' = idR
            · subst h2
              simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
              intro j hj ⟨hbj, _⟩
              have hg := hbs'_get j hj
              rw [hbj] at hg
              have hj_b : (if j ≤ i then j else j + 1) < st.blocks.length := by split_ifs <;> omega
              have hsnd := congrArg Prod.snd hg
              have hidx := hids_inj (i + 1) (if j ≤ i then j else j + 1) hi1 hj_b hsnd
              split_ifs at hidx <;> omega
            · simp only [h1, h2, ↓reduceIte, h.idInfo_spec]
              constructor
              · rintro ⟨j, hj, hbj, rfl⟩
                have hji : j ≠ i := fun h0 ↦ h1 (by subst h0; exact (congrArg Prod.snd hbj).symm)
                have hji1 : j ≠ i + 1 :=
                  fun h0 ↦ h2 (by subst h0; exact (congrArg Prod.snd hbj).symm)
                by_cases hlt : j < i
                · refine ⟨j, by omega, ?_, by rw [hslice_lt j hlt]⟩
                  rw [hbs'_get j (by omega)]; simp [show j ≤ i by omega, hbj]
                · refine ⟨j - 1, by omega, ?_, ?_⟩
                  · rw [hbs'_get (j - 1) (by omega)]
                    simp [show ¬(j - 1 ≤ i) by omega, show j - 1 + 1 = j by omega, hbj]
                  · rw [hslice_gt (j - 1) (by omega) (by omega), show j - 1 + 1 = j by omega]
              · rintro ⟨j, hj, hbj, rfl⟩
                have hg := hbs'_get j hj
                rw [hbj] at hg
                by_cases hlt : j < i
                · simp only [show j ≤ i by omega, ↓reduceIte] at hg
                  exact ⟨j, by omega, hg.symm, congrArg List.length (hslice_lt j hlt)⟩
                · by_cases hjeq : j = i
                  · subst hjeq
                    simp only [le_rfl, ↓reduceIte] at hg
                    exact (h1 (congrArg Prod.snd hg)).elim
                  · simp only [show ¬(j ≤ i) by omega, ↓reduceIte] at hg
                    exact ⟨j + 1, by omega, hg.symm,
                      congrArg List.length (hslice_gt j (by omega) hj)⟩
        sizePQ_spec := by
          intro key
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hsp3.1, BTree.lookup_insert hsp2.2.1, hsp2.1, BTree.lookup_erase hsp1.2.1,
            hsp1.1, BTree.lookup_erase h.sizePQ_wf]
          by_cases h1 : key = ⟨sL + sR, idL⟩
          · subst h1
            simp only [↓reduceIte, Option.isSome_some, true_iff]
            refine ⟨i, by omega, ?_⟩
            rw [hslice_i, hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
          · by_cases h2 : key = ⟨sR, idR⟩
            · subst h2
              simp only [h1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
                not_exists]
              intro j hj hkey
              have hg := hbs'_get j hj
              have hid_eq : idR = bs'[j].2 := congrArg PQKey.id hkey
              rw [hg] at hid_eq
              have hj_b : (if j ≤ i then j else j + 1) < st.blocks.length := by split_ifs <;> omega
              have hidx := hids_inj (i + 1) (if j ≤ i then j else j + 1) hi1 hj_b hid_eq
              split_ifs at hidx <;> omega
            · by_cases h3 : key = ⟨sL, idL⟩
              · subst h3
                simp only [h1, h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
                  not_exists]
                intro j hj hkey
                have hg := hbs'_get j hj
                have hid_eq : idL = bs'[j].2 := congrArg PQKey.id hkey
                rw [hg] at hid_eq
                have hj_b : (if j ≤ i then j else j + 1) < st.blocks.length := by
                  split_ifs <;> omega
                have hidx := hids_inj i (if j ≤ i then j else j + 1) hi hj_b hid_eq
                have hji : j = i := by split_ifs at hidx <;> omega
                subst hji
                have hval : sL = sL + sR := by
                  have := congrArg PQKey.val hkey; simpa [hslice_i] using this
                exact h1 (by ext <;> [exact hval; rfl])
              · simp only [h1, h2, h3, ↓reduceIte, h.sizePQ_spec]
                constructor
                · rintro ⟨j, hj, rfl⟩
                  have hji : j ≠ i := fun h0 ↦ h3 (by subst h0; rfl)
                  have hji1 : j ≠ i + 1 := fun h0 ↦ h2 (by subst h0; rfl)
                  by_cases hlt : j < i
                  · refine ⟨j, by omega, ?_⟩
                    rw [hslice_lt j hlt, hbs'_get j (by omega)]; simp [show j ≤ i by omega]
                  · refine ⟨j - 1, by omega, ?_⟩
                    rw [hslice_gt (j - 1) (by omega) (by omega), hbs'_get (j - 1) (by omega)]
                    simp [show ¬(j - 1 ≤ i) by omega, show j - 1 + 1 = j by omega]
                · rintro ⟨j, hj, rfl⟩
                  by_cases hlt : j < i
                  · refine ⟨j, by omega, ?_⟩
                    rw [hslice_lt j hlt, hbs'_get j (by omega)]; simp [show j ≤ i by omega]
                  · by_cases hjeq : j = i
                    · subst j
                      exfalso; apply h1
                      rw [hslice_i, hbs'_get i (by omega)]; simp only [le_rfl, ↓reduceIte]; rfl
                    · refine ⟨j + 1, by omega, ?_⟩
                      rw [hslice_gt j (by omega) hj, hbs'_get j hj]
                      simp [show ¬(j ≤ i) by omega]
        pairPQ_spec := by
          intro key id2
          simp only [hm_ret, DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq]
          exact hpq3.2.1 key id2 }
  change m.ret.StructValid ∧ m.ret.elemTree = st.elemTree ∧ m.ret.blocks = bs' ∧
    m.ret.nextId = st.nextId ∧ m.ret.blockSizes = listMergeAt st.blockSizes i ∧
    m.ret.activeIds = st.activeIds.eraseIdx (i + 1) ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i → j ≠ i + 1 →
      m.ret.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    m.time ≤ 360 * (Nat.log 2 (st.size + 2) + 1)
  refine ⟨hvalid, by rw [hm_ret], hm_blocks, by rw [hm_ret], ?_, ?_, ?_, ?_⟩
  · have hi1' : i + 1 < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi1
    apply List.ext_getElem
    · rw [listMergeAt_length st.blockSizes i hi1']
      simp only [DynPartition1D.blockSizes_eq, List.length_map, List.length_range, hm_blocks,
        hbs'_len]
    · intro j hj1 hj2
      rw [listMergeAt_getElem st.blockSizes i j hi1' hj2]
      have hj' : j < bs'.length := by simpa [DynPartition1D.blockSizes_eq, hm_blocks] using hj1
      simp only [DynPartition1D.blockSizes_eq, List.getElem_map, List.getElem_range,
        hm_blocks, hm_elems]
      by_cases hlt : j < i
      · simp only [hlt, ↓reduceIte, hslice_lt j hlt]
      · by_cases hjeq : j = i
        · subst hjeq; simp only [lt_irrefl, ↓reduceIte, hslice_i, sL, sR]
        · simp only [hlt, hjeq, ↓reduceIte, hslice_gt j (by omega) hj']
  · simp only [DynPartition1D.activeIds_eq, hm_blocks, List.eraseIdx_map]; rfl
  · intro j hj hji hji1
    by_cases hlt : j < i
    · have hj' : j < m.ret.blocks.length := by rw [hm_blocks]; omega
      have hbj : m.ret.blocks[j]'hj' = st.blocks[j] := by
        simp only [hm_blocks, hbs'_get j (by omega), show j ≤ i by omega, ↓reduceIte]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hm_blocks, hm_elems]
      exact hslice_lt j hlt
    · have hj' : j - 1 < m.ret.blocks.length := by rw [hm_blocks]; omega
      have hbj : m.ret.blocks[j - 1]'hj' = st.blocks[j] := by
        simp only [hm_blocks, hbs'_get (j - 1) (by omega), show ¬(j - 1 ≤ i) by omega,
          ↓reduceIte, show j - 1 + 1 = j by omega]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hm_blocks, hm_elems]
      rw [hslice_gt (j - 1) (by omega) (by omega), show j - 1 + 1 = j by omega]
  · simp only [m, rawMergeBlocksM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have h1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h3 : Nat.log 2 ((btEraseM idR st.idInfo).ret.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h4 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h5 : Nat.log 2 ((btEraseM ⟨sL, idL⟩ st.sizePQ).ret.size + 1) ≤
        Nat.log 2 (st.size + 2) := Nat.log_mono_right (by omega)
    have h6 : Nat.log 2 ((btEraseM ⟨sR, idR⟩ (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).ret.size + 1) ≤
        Nat.log 2 (st.size + 2) := Nat.log_mono_right (by omega)
    have h7 : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have ht_pred := hpred.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_succ := hsucc.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_bt := hbt_er.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h1 1))
    have ht_id1 := hid1.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h2 1))
    have ht_id2 := hid2.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h3 1))
    have ht_sp1 := hsp1.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h4 1))
    have ht_sp2 := hsp2.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h5 1))
    have ht_sp3 := hsp3.2.2.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h6 1))
    have ht_pq1 := hpq1_spec.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h7 1))
    have ht_pq2 := hpq2.2.2.2
    have ht_pq3 := hpq3.2.2
    change (btPredM kL st.blockTree).time + ((btSuccM kR st.blockTree).time +
      ((btEraseM kR st.blockTree).time + ((btEraseM idR st.idInfo).time +
      ((btInsertM idL (kL, sL + sR) (btEraseM idR st.idInfo).ret).time +
      ((btEraseM ⟨sL, idL⟩ st.sizePQ).time +
      ((btEraseM ⟨sR, idR⟩ (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).time +
      ((btInsertM ⟨sL + sR, idL⟩ () (btEraseM ⟨sR, idR⟩
        (btEraseM ⟨sL, idL⟩ st.sizePQ).ret).ret).time +
      ((btEraseM ⟨max sL sR, idL⟩ st.pairPQ).time + (pq2M.time + pq3M.time))))))))) ≤
      360 * (Nat.log 2 (st.size + 2) + 1)
    omega

/-- `rawMergeBlocksM` preserves `growing` and `lastChangeN`. -/
theorem rawMergeBlocksM_growing_lastChangeN (kL : α) (idL sL : ℕ) (kR : α) (idR sR : ℕ)
    (st : DynPartition1D α) :
    (rawMergeBlocksM kL idL sL kR idR sR st).ret.growing = st.growing ∧
    (rawMergeBlocksM kL idL sL kR idR sR st).ret.lastChangeN = st.lastChangeN := by
  simp [rawMergeBlocksM]

end BlockMerge

end Papers.arxiv_2007_08123
