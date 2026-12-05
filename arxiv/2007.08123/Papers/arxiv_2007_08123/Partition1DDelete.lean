module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DOps
import Mathlib.Tactic.Linarith

/-!
# Element Deletion Primitives for Dynamic 1D Partitions

This module defines and verifies `O(log n)` element deletion (`rawDeleteElemM`) and empty-block
erasure (`eraseEmptyBlockM`) on `DynPartition1D`.

## Main definitions

* `eraseEmptyBlockM`: erases a depleted size-1 block from all five B-trees.
* `rawDeleteElemM`: deletes an active element `x ∈ st.elems` from its block.

## Main results

* `eraseEmptyBlockM_spec`, `rawDeleteElemM_spec`
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section ElemDelete

variable {α : Type} [LinearOrder α]

/-- Helper: remove an empty (formerly size-1) block `(k, id)` from all auxiliary trees. -/
def eraseEmptyBlockM (elemTree' : BTree α Unit) (k : α) (id : ℕ)
    (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α) := do
  let predOpt ← btPredM k st.blockTree
  let succOpt ← btSuccM k st.blockTree
  let blockTree' ← btEraseM k st.blockTree
  let idInfo' ← btEraseM id st.idInfo
  let sizePQ' ← btEraseM ⟨1, id⟩ st.sizePQ
  let pq1 ← (
    match predOpt with
    | none => pure st.pairPQ
    | some (_, idL) => do
      match ← btLookupM idL st.idInfo with
      | none => pure st.pairPQ
      | some (_, sL) => btEraseM ⟨max sL 1, idL⟩ st.pairPQ)
  let pq2 ← (
    match succOpt with
    | none => pure pq1
    | some (_, idR) => do
      match ← btLookupM idR st.idInfo with
      | none => pure pq1
      | some (_, sR) => btEraseM ⟨max 1 sR, id⟩ pq1)
  let pairPQ' ← (
    match predOpt, succOpt with
    | some (_, idL), some (_, idR) => do
      match ← btLookupM idL st.idInfo, ← btLookupM idR st.idInfo with
      | some (_, sL), some (_, sR) => btInsertM ⟨max sL sR, idL⟩ idR pq2
      | _, _ => pure pq2
    | _, _ => pure pq2)
  pure { st with
    elemTree := elemTree'
    blockTree := blockTree'
    idInfo := idInfo'
    sizePQ := sizePQ'
    pairPQ := pairPQ' }

/-- Primitive 2: delete an existing element `x ∈ st.elems` from its contiguous block, erasing
the block if it had size `1`. Returns `(st', blockId, wasRemoved)`. -/
def rawDeleteElemM (x : α) (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α × ℕ × Bool) := do
  let elemTree' ← btEraseM x st.elemTree
  match ← btLookupM x st.blockTree with
  | some id =>
    match ← btLookupM id st.idInfo with
    | none => pure (st, id, false)
    | some (_, s) =>
      if s ≤ 1 then
        let st' ← eraseEmptyBlockM elemTree' x id st
        pure (st', id, true)
      else
        match ← btSuccM x st.elemTree with
        | none => pure (st, id, false)
        | some (xNext, _) =>
          let st' ← resizeBlockM elemTree' x xNext id s (s - 1) st
          pure (st', id, false)
  | none =>
    match ← btPredM x st.blockTree with
    | none => pure (st, 0, false)
    | some (ki, idi) =>
      match ← btLookupM idi st.idInfo with
      | none => pure (st, idi, false)
      | some (_, si) =>
        let st' ← resizeBlockM elemTree' ki ki idi si (si - 1) st
        pure (st', idi, false)


/-- Exact specification of `eraseEmptyBlockM`: erases a depleted size-1 block `(k, id)` at index
`i` from `st`, producing `st'.blocks = st.blocks.eraseIdx i`, `st'.blockSizes =
st.blockSizes.eraseIdx i`, unchanged `blockElems` for all remaining blocks, and running in
`≤ 280 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem eraseEmptyBlockM_spec {st : DynPartition1D α} (h : st.StructValid)
    {elemTree' : BTree α Unit} (helem : elemTree'.IsWF 2)
    {i : ℕ} (hi : i < st.blocks.length)
    (hs1 : (blockSlice st.elems st.blocks i).length = 1)
    (hkeys_sub : ∀ p ∈ st.blocks.eraseIdx i, p.1 ∈ elemTree'.keys)
    (hhead' : (st.blocks.eraseIdx i).head?.map Prod.fst = elemTree'.keys.head?)
    (hslice_lt : ∀ (j : ℕ), j < i →
      blockSlice elemTree'.keys (st.blocks.eraseIdx i) j = blockSlice st.elems st.blocks j)
    (hslice_ge : ∀ (j : ℕ), i ≤ j → j + 1 < st.blocks.length →
      blockSlice elemTree'.keys (st.blocks.eraseIdx i) j =
        blockSlice st.elems st.blocks (j + 1)) :
    let m := eraseEmptyBlockM elemTree' st.blocks[i].1 st.blocks[i].2 st
    m.ret.StructValid ∧
    m.ret.blocks = st.blocks.eraseIdx i ∧
    m.ret.elemTree = elemTree' ∧
    m.ret.nextId = st.nextId ∧
    m.ret.blockSizes = st.blockSizes.eraseIdx i ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
      m.ret.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    m.time ≤ 280 * (Nat.log 2 (st.size + 2) + 1) := by
  set k := st.blocks[i].1
  set id := st.blocks[i].2
  set bs' := st.blocks.eraseIdx i
  set m := eraseEmptyBlockM elemTree' k id st
  have hbt_sz : st.blockTree.size ≤ st.size := h.blockCount_le_size
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hsp_sz : st.sizePQ.size ≤ st.size := h.sizePQ_size_le
  have hpp_sz : st.pairPQ.size ≤ st.size := h.pairPQ_size_le
  have hpred := btPredM_spec h.block_wf k
  have hsucc := btSuccM_spec h.block_wf k
  have hpred_val : (btPredM k st.blockTree).ret =
      if hi0 : 0 < i then some st.blocks[i - 1] else none := by
    rw [hpred.1]; exact pred?_blockTree_at h hi
  have hsucc_val : (btSuccM k st.blockTree).ret =
      if hi1 : i + 1 < st.blocks.length then some st.blocks[i + 1] else none := by
    rw [hsucc.1, succ?_blockTree_at h hi]
    split_ifs with hi1
    · exact List.getElem?_eq_getElem hi1
    · exact List.getElem?_eq_none (not_lt.mp hi1)
  have hbt_er := btEraseM_spec h.block_wf k
  have hbs'_eq : (btEraseM k st.blockTree).ret.toList = bs' := by
    rw [hbt_er.1]; exact toList_erase_at h.block_wf hi
  have hbs'_len : bs'.length = st.blocks.length - 1 := List.length_eraseIdx_of_lt hi
  have hids_inj : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < st.blocks.length) (h2 : j₂ < st.blocks.length),
      st.blocks[j₁].2 = st.blocks[j₂].2 → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hmap : (st.blocks.map Prod.snd)[j₁]'(by simpa using h1) =
        (st.blocks.map Prod.snd)[j₂]'(by simpa using h2) := by simpa using heq
    exact (List.Nodup.getElem_inj_iff h.ids_nodup).mp hmap
  have hid_er := btEraseM_spec h.idInfo_wf id
  have hsp_er := btEraseM_spec h.sizePQ_wf ⟨1, id⟩
  have hslice_all : ∀ (j : ℕ) (hj : j < bs'.length),
      blockSlice elemTree'.keys bs' j =
        blockSlice st.elems st.blocks (if j < i then j else j + 1) := by
    intro j hj
    split_ifs with hlt
    · exact hslice_lt j hlt
    · exact hslice_ge j (not_lt.mp hlt) (by omega)
  have hbs'_get : ∀ (j : ℕ) (hj : j < bs'.length),
      bs'[j] = st.blocks[if j < i then j else j + 1]'(by split_ifs <;> omega) := by
    intro j hj
    simp only [bs']
    split_ifs with hlt
    · exact List.getElem_eraseIdx_of_lt hj hlt
    · exact List.getElem_eraseIdx_of_ge hj (not_lt.mp hlt)
  -- Analyze the three pairPQ steps cleanly using sub-monads.
  set pq1M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btPredM k st.blockTree).ret with
    | none => pure st.pairPQ
    | some (_, idL) => do
      match ← btLookupM idL st.idInfo with
      | none => pure st.pairPQ
      | some (_, sL) => btEraseM ⟨max sL 1, idL⟩ st.pairPQ
  set pq2M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btSuccM k st.blockTree).ret with
    | none => pure pq1M.ret
    | some (_, idR) => do
      match ← btLookupM idR st.idInfo with
      | none => pure pq1M.ret
      | some (_, sR) => btEraseM ⟨max 1 sR, id⟩ pq1M.ret
  set pq3M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btPredM k st.blockTree).ret, (btSuccM k st.blockTree).ret with
    | some (_, idL), some (_, idR) => do
      match ← btLookupM idL st.idInfo, ← btLookupM idR st.idInfo with
      | some (_, sL), some (_, sR) => btInsertM ⟨max sL sR, idL⟩ idR pq2M.ret
      | _, _ => pure pq2M.ret
    | _, _ => pure pq2M.ret
  have hlog_add : Nat.log 2 (st.size + 3) ≤ Nat.log 2 (st.size + 2) + 1 := by
    have hle : st.size + 3 ≤ (st.size + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  -- Spec of pq1M: erases pair (i - 1, i) if 0 < i.
  have hpq1 : pq1M.ret.IsWF 2 ∧ pq1M.ret.size ≤ st.size ∧
      (∀ (key : PQKey) (id2 : ℕ), pq1M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < st.blocks.length), (0 < i → j ≠ i - 1) ∧
          key = ⟨max (blockSlice st.elems st.blocks j).length
            (blockSlice st.elems st.blocks (j + 1)).length, st.blocks[j].2⟩ ∧
          id2 = st.blocks[j + 1].2)) ∧
      pq1M.time ≤ 40 * (Nat.log 2 (st.size + 2) + 1) := by
    by_cases hi0 : 0 < i
    · have him : i - 1 < st.blocks.length := by omega
      set idL := st.blocks[i - 1].2
      set sL := (blockSlice st.elems st.blocks (i - 1)).length
      have hpr : (btPredM k st.blockTree).ret = some (st.blocks[i - 1].1, idL) := by
        simp only [hpred_val, hi0, ↓reduceDIte, idL, Prod.mk.eta]
      have hlu := btLookupM_spec h.idInfo_wf idL
      have hlu_eq : (btLookupM idL st.idInfo).ret = some (st.blocks[i - 1].1, sL) := by
        rw [hlu.1]
        exact (h.idInfo_spec idL st.blocks[i - 1].1 sL).mpr ⟨i - 1, him, rfl, rfl⟩
      have her := btEraseM_spec h.pairPQ_wf ⟨max sL 1, idL⟩
      have hret : pq1M.ret = (btEraseM ⟨max sL 1, idL⟩ st.pairPQ).ret := by
        simp only [pq1M, hpr, TimeM.ret_bind, hlu_eq]
      have htim : pq1M.time = (btLookupM idL st.idInfo).time +
          (btEraseM ⟨max sL 1, idL⟩ st.pairPQ).time := by
        simp only [pq1M, hpr, TimeM.time_bind, hlu_eq]
      refine ⟨hret ▸ her.2.1, ?_, ?_, ?_⟩
      · rw [hret, her.1]
        have hle : (BTree.erase 2 ⟨max sL 1, idL⟩ st.pairPQ).size ≤ st.pairPQ.size := by
          simp only [BTree.size, BTree.toList_erase h.pairPQ_wf, SortedAssoc.erase_def]
          exact List.length_filter_le _ _
        exact hle.trans hpp_sz
      · intro key id2
        rw [hret, her.1, BTree.lookup_erase h.pairPQ_wf]
        by_cases hkeq : key = ⟨max sL 1, idL⟩
        · subst hkeq
          simp only [↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨j, hj, hne, hkey, _⟩
          have hid_eq : idL = st.blocks[j].2 := congrArg PQKey.id hkey
          exact hne hi0 (hids_inj j (i - 1) (by omega) him hid_eq.symm)
        · simp only [hkeq, ↓reduceIte, h.pairPQ_spec]
          constructor
          · rintro ⟨j, hj, hkey, hid2⟩
            refine ⟨j, hj, fun _ hjeq ↦ ?_, hkey, hid2⟩
            subst hjeq
            have hji1 : i - 1 + 1 = i := by omega
            simp only [hji1, hs1] at hkey
            exact hkeq hkey
          · rintro ⟨j, hj, _, hkey, hid2⟩
            exact ⟨j, hj, hkey, hid2⟩
      · rw [htim]
        have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have t1 := hlu.2; have t2 := her.2.2; omega
    · have hpr : (btPredM k st.blockTree).ret = none := by simp only [hpred_val, hi0, ↓reduceDIte]
      have hret : pq1M.ret = st.pairPQ := by simp [pq1M, hpr]
      have htim : pq1M.time = 0 := by simp [pq1M, hpr]
      refine ⟨hret ▸ h.pairPQ_wf, hret ▸ hpp_sz, ?_, by omega⟩
      intro key id2
      rw [hret, h.pairPQ_spec]
      constructor
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, hj, fun h0 ↦ (hi0 h0).elim, h1, h2⟩
      · rintro ⟨j, hj, _, h1, h2⟩; exact ⟨j, hj, h1, h2⟩
  -- Spec of pq2M: also erases pair (i, i + 1) if i + 1 < len.
  have hpq2 : pq2M.ret.IsWF 2 ∧ pq2M.ret.size ≤ st.size ∧
      (∀ (key : PQKey) (id2 : ℕ), pq2M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < st.blocks.length),
          (0 < i → j ≠ i - 1) ∧ j ≠ i ∧
          key = ⟨max (blockSlice st.elems st.blocks j).length
            (blockSlice st.elems st.blocks (j + 1)).length, st.blocks[j].2⟩ ∧
          id2 = st.blocks[j + 1].2)) ∧
      pq2M.time ≤ 40 * (Nat.log 2 (st.size + 2) + 1) := by
    by_cases hi1 : i + 1 < st.blocks.length
    · set idR := st.blocks[i + 1].2
      set sR := (blockSlice st.elems st.blocks (i + 1)).length
      have hsu : (btSuccM k st.blockTree).ret = some (st.blocks[i + 1].1, idR) := by
        simp only [hsucc_val, hi1, ↓reduceDIte, idR, Prod.mk.eta]
      have hlu := btLookupM_spec h.idInfo_wf idR
      have hlu_eq : (btLookupM idR st.idInfo).ret = some (st.blocks[i + 1].1, sR) := by
        rw [hlu.1]
        exact (h.idInfo_spec idR st.blocks[i + 1].1 sR).mpr ⟨i + 1, hi1, rfl, rfl⟩
      have her := btEraseM_spec hpq1.1 ⟨max 1 sR, id⟩
      have hret : pq2M.ret = (btEraseM ⟨max 1 sR, id⟩ pq1M.ret).ret := by
        simp only [pq2M, hsu, TimeM.ret_bind, hlu_eq]
      have htim : pq2M.time = (btLookupM idR st.idInfo).time +
          (btEraseM ⟨max 1 sR, id⟩ pq1M.ret).time := by
        simp only [pq2M, hsu, TimeM.time_bind, hlu_eq]
      refine ⟨hret ▸ her.2.1, ?_, ?_, ?_⟩
      · rw [hret, her.1]
        have hle : (BTree.erase 2 ⟨max 1 sR, id⟩ pq1M.ret).size ≤ pq1M.ret.size := by
          simp only [BTree.size, BTree.toList_erase hpq1.1, SortedAssoc.erase_def]
          exact List.length_filter_le _ _
        exact hle.trans hpq1.2.1
      · intro key id2
        rw [hret, her.1, BTree.lookup_erase hpq1.1]
        by_cases hkeq : key = ⟨max 1 sR, id⟩
        · subst hkeq
          simp only [↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨j, hj, _, hji, hkey, _⟩
          have hid_eq : id = st.blocks[j].2 := congrArg PQKey.id hkey
          exact hji (hids_inj j i (by omega) hi hid_eq.symm)
        · simp only [hkeq, ↓reduceIte, hpq1.2.2.1]
          constructor
          · rintro ⟨j, hj, hneL, hkey, hid2⟩
            refine ⟨j, hj, hneL, fun hji ↦ ?_, hkey, hid2⟩
            subst hji
            rw [hs1] at hkey
            exact hkeq hkey
          · rintro ⟨j, hj, hneL, _, hkey, hid2⟩
            exact ⟨j, hj, hneL, hkey, hid2⟩
      · rw [htim]
        have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (pq1M.ret.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by have := hpq1.2.1; omega)
        have t1 := hlu.2; have t2 := her.2.2; omega
    · have hsu : (btSuccM k st.blockTree).ret = none := by simp only [hsucc_val, hi1, ↓reduceDIte]
      have hret : pq2M.ret = pq1M.ret := by simp [pq2M, hsu]
      have htim : pq2M.time = 0 := by simp [pq2M, hsu]
      refine ⟨hret ▸ hpq1.1, hret ▸ hpq1.2.1, ?_, by omega⟩
      intro key id2
      rw [hret, hpq1.2.2.1]
      constructor
      · rintro ⟨j, hj, hneL, hkey, hid2⟩
        exact ⟨j, hj, hneL, fun hji ↦ hi1 (hji ▸ hj), hkey, hid2⟩
      · rintro ⟨j, hj, hneL, _, hkey, hid2⟩
        exact ⟨j, hj, hneL, hkey, hid2⟩
  -- Spec of pq3M: inserts new pair (i - 1, i + 1) when 0 < i ∧ i + 1 < len, matching bs'.
  have hpq3 : pq3M.ret.IsWF 2 ∧
      (∀ (key : PQKey) (id2 : ℕ), pq3M.ret.lookup key = some id2 ↔
        (∃ (j : ℕ) (hj : j + 1 < bs'.length),
          key = ⟨max (blockSlice elemTree'.keys bs' j).length
            (blockSlice elemTree'.keys bs' (j + 1)).length, bs'[j].2⟩ ∧
          id2 = bs'[j + 1].2)) ∧
      pq3M.time ≤ 44 * (Nat.log 2 (st.size + 2) + 1) := by
    by_cases hboth : 0 < i ∧ i + 1 < st.blocks.length
    · obtain ⟨hi0, hi1⟩ := hboth
      have him : i - 1 < st.blocks.length := by omega
      set idL := st.blocks[i - 1].2
      set sL := (blockSlice st.elems st.blocks (i - 1)).length
      set idR := st.blocks[i + 1].2
      set sR := (blockSlice st.elems st.blocks (i + 1)).length
      have hpr : (btPredM k st.blockTree).ret = some (st.blocks[i - 1].1, idL) := by
        simp only [hpred_val, hi0, ↓reduceDIte, idL, Prod.mk.eta]
      have hsu : (btSuccM k st.blockTree).ret = some (st.blocks[i + 1].1, idR) := by
        simp only [hsucc_val, hi1, ↓reduceDIte, idR, Prod.mk.eta]
      have hluL := btLookupM_spec h.idInfo_wf idL
      have hluR := btLookupM_spec h.idInfo_wf idR
      have hluL_eq : (btLookupM idL st.idInfo).ret = some (st.blocks[i - 1].1, sL) := by
        rw [hluL.1]
        exact (h.idInfo_spec idL st.blocks[i - 1].1 sL).mpr ⟨i - 1, him, rfl, rfl⟩
      have hluR_eq : (btLookupM idR st.idInfo).ret = some (st.blocks[i + 1].1, sR) := by
        rw [hluR.1]
        exact (h.idInfo_spec idR st.blocks[i + 1].1 sR).mpr ⟨i + 1, hi1, rfl, rfl⟩
      have hins := btInsertM_spec hpq2.1 ⟨max sL sR, idL⟩ idR
      have hret : pq3M.ret = (btInsertM ⟨max sL sR, idL⟩ idR pq2M.ret).ret := by
        simp only [pq3M, hpr, hsu, TimeM.ret_bind, hluL_eq, hluR_eq]
      have htim : pq3M.time = (btLookupM idL st.idInfo).time +
          ((btLookupM idR st.idInfo).time +
            (btInsertM ⟨max sL sR, idL⟩ idR pq2M.ret).time) := by
        simp only [pq3M, hpr, hsu, TimeM.time_bind, hluL_eq, hluR_eq]
      refine ⟨hret ▸ hins.2.1, ?_, ?_⟩
      · intro key id2
        rw [hret, hins.1, BTree.lookup_insert hpq2.1]
        by_cases hkeq : key = ⟨max sL sR, idL⟩
        · subst hkeq
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · intro h2
            subst h2
            refine ⟨i - 1, by omega, ?_, ?_⟩
            · have h1 := hslice_lt (i - 1) (by omega)
              have h2 := hslice_ge (i - 1 + 1) (by omega) (by omega)
              have hg1 := hbs'_get (i - 1) (by omega)
              simp only [show i - 1 < i by omega, ↓reduceIte] at hg1
              simp only [show i - 1 + 1 + 1 = i + 1 by omega] at h2
              rw [h1, h2, hg1]
            · have hg2 := hbs'_get (i - 1 + 1) (by omega)
              simp only [show ¬(i - 1 + 1 < i) by omega, ↓reduceIte,
                show i - 1 + 1 + 1 = i + 1 by omega] at hg2
              exact hg2.symm ▸ rfl
          · rintro ⟨j, hj, hkey, hid2⟩
            have hg1 := hbs'_get j (by omega)
            have hid_eq : idL = bs'[j].2 := congrArg PQKey.id hkey
            rw [hg1] at hid_eq
            have hidx := hids_inj (i - 1) (if j < i then j else j + 1) him
              (by split_ifs <;> omega) hid_eq
            have hji : j = i - 1 := by split_ifs at hidx <;> omega
            subst hji
            have hg2 := hbs'_get (i - 1 + 1) (by omega)
            simp only [show ¬(i - 1 + 1 < i) by omega, ↓reduceIte,
              show i - 1 + 1 + 1 = i + 1 by omega] at hg2
            rw [hid2, hg2]
        · simp only [hkeq, ↓reduceIte, hpq2.2.2.1]
          constructor
          · rintro ⟨j, hj, hneL, hneI, hkey, hid2⟩
            by_cases hlt : j < i
            · have hlt1 : j + 1 < i := by have := hneL hi0; omega
              refine ⟨j, by omega, ?_, ?_⟩
              · have h1 := hslice_lt j hlt
                have h2 := hslice_lt (j + 1) hlt1
                have hg1 := hbs'_get j (by omega)
                simp only [hlt, ↓reduceIte] at hg1
                rw [h1, h2, hg1, hkey]
              · have hg2 := hbs'_get (j + 1) (by omega)
                simp only [hlt1, ↓reduceIte] at hg2
                rw [hg2, hid2]
            · have hgt : i < j := by omega
              refine ⟨j - 1, by omega, ?_, ?_⟩
              · have h1 := hslice_ge (j - 1) (by omega) (by omega)
                have h2 := hslice_ge (j - 1 + 1) (by omega) (by omega)
                have hg1 := hbs'_get (j - 1) (by omega)
                simp only [show ¬(j - 1 < i) by omega, ↓reduceIte,
                  show j - 1 + 1 = j by omega] at hg1
                simp only [show j - 1 + 1 = j by omega] at h1
                simp only [show j - 1 + 1 + 1 = j + 1 by omega] at h2
                rw [h1, h2, hg1, hkey]
              · have hg2 := hbs'_get (j - 1 + 1) (by omega)
                simp only [show ¬(j - 1 + 1 < i) by omega, ↓reduceIte,
                  show j - 1 + 1 + 1 = j + 1 by omega] at hg2
                rw [hg2, hid2]
          · rintro ⟨j, hj, hkey, hid2⟩
            by_cases hlt1 : j + 1 < i
            · refine ⟨j, by omega, fun _ ↦ by omega, by omega, ?_, ?_⟩
              · have h1 := hslice_lt j (by omega)
                have h2 := hslice_lt (j + 1) hlt1
                have hg1 := hbs'_get j (by omega)
                simp only [show j < i by omega, ↓reduceIte] at hg1
                rw [hkey, h1, h2, hg1]
              · have hg2 := hbs'_get (j + 1) (by omega)
                simp only [hlt1, ↓reduceIte] at hg2
                rw [hid2, hg2]
            · by_cases hlt : j < i
              · have hjeq : j = i - 1 := by omega
                subst hjeq
                exfalso; apply hkeq
                have h1 := hslice_lt (i - 1) (by omega)
                have h2 := hslice_ge (i - 1 + 1) (by omega) (by omega)
                have hg1 := hbs'_get (i - 1) (by omega)
                simp only [show i - 1 < i by omega, ↓reduceIte] at hg1
                rw [hkey, h1, h2, hg1, show i - 1 + 1 + 1 = i + 1 by omega]
              · refine ⟨j + 1, by omega, fun _ ↦ by omega, by omega, ?_, ?_⟩
                · have h1 := hslice_ge j (not_lt.mp hlt) (by omega)
                  have h2 := hslice_ge (j + 1) (by omega) (by omega)
                  have hg1 := hbs'_get j (by omega)
                  simp only [hlt, ↓reduceIte] at hg1
                  rw [hkey, h1, h2, hg1]
                · have hg2 := hbs'_get (j + 1) (by omega)
                  simp only [show ¬(j + 1 < i) by omega, ↓reduceIte] at hg2
                  rw [hid2, hg2]
      · rw [htim]
        have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (pq2M.ret.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by have := hpq2.2.1; omega)
        have t1 := hluL.2; have t2 := hluR.2; have t3 := hins.2.2; omega
    · have hret : pq3M.ret = pq2M.ret := by
        by_cases hi0 : 0 < i
        · have hi1 : ¬(i + 1 < st.blocks.length) := fun h1 ↦ hboth ⟨hi0, h1⟩
          simp [pq3M, hpred_val, hsucc_val, hi0, hi1]
        · simp [pq3M, hpred_val, hi0]
      have htim : pq3M.time = 0 := by
        by_cases hi0 : 0 < i
        · have hi1 : ¬(i + 1 < st.blocks.length) := fun h1 ↦ hboth ⟨hi0, h1⟩
          simp [pq3M, hpred_val, hsucc_val, hi0, hi1]
        · simp [pq3M, hpred_val, hi0]
      refine ⟨hret ▸ hpq2.1, ?_, by omega⟩
      intro key id2
      rw [hret, hpq2.2.2.1]
      constructor
      · rintro ⟨j, hj, hneL, hneI, hkey, hid2⟩
        by_cases hlt : j < i
        · have hlt1 : j + 1 < i := by
            by_cases hi0 : 0 < i
            · have := hneL hi0; omega
            · omega
          refine ⟨j, by omega, ?_, ?_⟩
          · have h1 := hslice_lt j hlt
            have h2 := hslice_lt (j + 1) hlt1
            have hg1 := hbs'_get j (by omega)
            simp only [hlt, ↓reduceIte] at hg1
            rw [h1, h2, hg1, hkey]
          · have hg2 := hbs'_get (j + 1) (by omega)
            simp only [hlt1, ↓reduceIte] at hg2
            rw [hg2, hid2]
        · have hgt : i < j := by omega
          refine ⟨j - 1, by omega, ?_, ?_⟩
          · have h1 := hslice_ge (j - 1) (by omega) (by omega)
            have h2 := hslice_ge (j - 1 + 1) (by omega) (by omega)
            have hg1 := hbs'_get (j - 1) (by omega)
            simp only [show ¬(j - 1 < i) by omega, ↓reduceIte,
              show j - 1 + 1 = j by omega] at hg1
            simp only [show j - 1 + 1 = j by omega] at h1
            simp only [show j - 1 + 1 + 1 = j + 1 by omega] at h2
            rw [h1, h2, hg1, hkey]
          · have hg2 := hbs'_get (j - 1 + 1) (by omega)
            simp only [show ¬(j - 1 + 1 < i) by omega, ↓reduceIte,
              show j - 1 + 1 + 1 = j + 1 by omega] at hg2
            rw [hg2, hid2]
      · rintro ⟨j, hj, hkey, hid2⟩
        by_cases hi0 : 0 < i
        · have hi1 : ¬(i + 1 < st.blocks.length) := fun h1 ↦ hboth ⟨hi0, h1⟩
          have hlt1 : j + 1 < i := by omega
          refine ⟨j, by omega, fun _ ↦ by omega, by omega, ?_, ?_⟩
          · have h1 := hslice_lt j (by omega)
            have h2 := hslice_lt (j + 1) hlt1
            have hg1 := hbs'_get j (by omega)
            simp only [show j < i by omega, ↓reduceIte] at hg1
            rw [hkey, h1, h2, hg1]
          · have hg2 := hbs'_get (j + 1) (by omega)
            simp only [hlt1, ↓reduceIte] at hg2
            rw [hid2, hg2]
        · have hi_eq : i = 0 := by omega
          refine ⟨j + 1, by omega, fun h0 ↦ (hi0 h0).elim, by omega, ?_, ?_⟩
          · have h1 := hslice_ge j (by omega) (by omega)
            have h2 := hslice_ge (j + 1) (by omega) (by omega)
            have hg1 := hbs'_get j (by omega)
            simp only [show ¬(j < i) by omega, ↓reduceIte] at hg1
            rw [hkey, h1, h2, hg1]
          · have hg2 := hbs'_get (j + 1) (by omega)
            simp only [show ¬(j + 1 < i) by omega, ↓reduceIte] at hg2
            rw [hid2, hg2]
  -- Unfold m.ret once.
  have hm_ret : m.ret = { st with
      elemTree := elemTree'
      blockTree := (btEraseM k st.blockTree).ret
      idInfo := (btEraseM id st.idInfo).ret
      sizePQ := (btEraseM ⟨1, id⟩ st.sizePQ).ret
      pairPQ := pq3M.ret } := by
    simp only [m, eraseEmptyBlockM, TimeM.ret_bind, TimeM.ret_pure, pq1M, pq2M, pq3M]
  have hm_blocks : m.ret.blocks = bs' := by rw [hm_ret]; exact hbs'_eq
  have hm_elems : m.ret.elems = elemTree'.keys := by rw [hm_ret]; rfl
  have hvalid : m.ret.StructValid := by
    refine
      { elem_wf := by rw [hm_ret]; exact helem
        block_wf := by rw [hm_ret]; exact hbt_er.2.1
        idInfo_wf := by rw [hm_ret]; exact hid_er.2.1
        sizePQ_wf := by rw [hm_ret]; exact hsp_er.2.1
        pairPQ_wf := by rw [hm_ret]; exact hpq3.1
        block_keys_sub := by rw [hm_blocks, hm_elems]; exact hkeys_sub
        head_eq := by rw [hm_blocks, hm_elems]; exact hhead'
        ids_nodup := by
          rw [hm_blocks]
          have hsub : bs'.Sublist st.blocks := List.eraseIdx_sublist st.blocks i
          exact h.ids_nodup.sublist (hsub.map Prod.snd)
        ids_lt_next := by
          intro p hp
          rw [hm_blocks] at hp
          rw [hm_ret]
          have hsub : bs'.Sublist st.blocks := List.eraseIdx_sublist st.blocks i
          exact h.ids_lt_next p (hsub.subset hp)
        idInfo_spec := by
          intro id' k' s'
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hid_er.1, BTree.lookup_erase h.idInfo_wf]
          by_cases heq : id' = id
          · subst heq
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_exists]
            intro j hj ⟨hbj, _⟩
            have hg := hbs'_get j hj
            rw [hbj] at hg
            have hj_b : (if j < i then j else j + 1) < st.blocks.length := by split_ifs <;> omega
            have hsnd := congrArg Prod.snd hg
            have hidx := hids_inj i (if j < i then j else j + 1) hi hj_b hsnd
            split_ifs at hidx <;> omega
          · simp only [heq, ↓reduceIte, h.idInfo_spec]
            constructor
            · rintro ⟨j, hj, hbj, rfl⟩
              have hji : j ≠ i := fun h0 ↦ heq (by subst h0; exact (congrArg Prod.snd hbj).symm)
              by_cases hlt : j < i
              · refine ⟨j, by omega, ?_, ?_⟩
                · rw [hbs'_get j (by omega)]; simp [hlt, hbj]
                · rw [hslice_lt j hlt]
              · refine ⟨j - 1, by omega, ?_, ?_⟩
                · rw [hbs'_get (j - 1) (by omega)]
                  simp [show ¬(j - 1 < i) by omega, show j - 1 + 1 = j by omega, hbj]
                · rw [hslice_ge (j - 1) (by omega) (by omega), show j - 1 + 1 = j by omega]
            · rintro ⟨j, hj, hbj, rfl⟩
              have hg := hbs'_get j hj
              rw [hbj] at hg
              refine ⟨if j < i then j else j + 1, by split_ifs <;> omega, hg.symm, ?_⟩
              exact congrArg List.length (hslice_all j hj)
        sizePQ_spec := by
          intro key
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hsp_er.1, BTree.lookup_erase h.sizePQ_wf]
          by_cases hkeq : key = ⟨1, id⟩
          · subst hkeq
            simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
            intro j hj hkey
            have hg := hbs'_get j hj
            have hid_eq : id = bs'[j].2 := congrArg PQKey.id hkey
            rw [hg] at hid_eq
            have hidx := hids_inj i (if j < i then j else j + 1) hi
              (by split_ifs <;> omega) hid_eq
            split_ifs at hidx <;> omega
          · simp only [hkeq, ↓reduceIte, h.sizePQ_spec]
            constructor
            · rintro ⟨j, hj, rfl⟩
              have hji : j ≠ i := fun h0 ↦ hkeq (by subst h0; rw [hs1])
              by_cases hlt : j < i
              · refine ⟨j, by omega, ?_⟩
                rw [hslice_lt j hlt, hbs'_get j (by omega)]; simp [hlt]
              · refine ⟨j - 1, by omega, ?_⟩
                rw [hslice_ge (j - 1) (by omega) (by omega), hbs'_get (j - 1) (by omega)]
                simp [show ¬(j - 1 < i) by omega, show j - 1 + 1 = j by omega]
            · rintro ⟨j, hj, rfl⟩
              refine ⟨if j < i then j else j + 1, by split_ifs <;> omega, ?_⟩
              rw [hslice_all j hj, hbs'_get j hj]
        pairPQ_spec := by
          intro key id2
          simp only [hm_ret, DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq]
          exact hpq3.2.1 key id2 }
  change m.ret.StructValid ∧ m.ret.blocks = bs' ∧ m.ret.elemTree = elemTree' ∧
    m.ret.nextId = st.nextId ∧ m.ret.blockSizes = st.blockSizes.eraseIdx i ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
      m.ret.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
    m.time ≤ 280 * (Nat.log 2 (st.size + 2) + 1)
  refine ⟨hvalid, hm_blocks, by rw [hm_ret], by rw [hm_ret], ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · have hi' : i < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
      rw [List.length_eraseIdx_of_lt hi']
      simp only [DynPartition1D.blockSizes_eq, List.length_map, List.length_range, hm_blocks,
        hbs'_len]
    · intro j hj1 hj2
      have hj' : j < bs'.length := by simpa [DynPartition1D.blockSizes_eq, hm_blocks] using hj1
      by_cases hlt : j < i
      · rw [List.getElem_eraseIdx_of_lt hj2 hlt]
        simp only [DynPartition1D.blockSizes_eq, List.getElem_map, List.getElem_range,
          hm_blocks, hm_elems, hslice_lt j hlt]
      · rw [List.getElem_eraseIdx_of_ge hj2 (not_lt.mp hlt)]
        simp only [DynPartition1D.blockSizes_eq, List.getElem_map, List.getElem_range,
          hm_blocks, hm_elems, hslice_ge j (not_lt.mp hlt) (by omega)]
  · intro j hj hji
    by_cases hlt : j < i
    · have hj' : j < m.ret.blocks.length := by rw [hm_blocks]; omega
      have hbj : m.ret.blocks[j]'hj' = st.blocks[j] := by
        simp only [hm_blocks, hbs'_get j (by omega), hlt, ↓reduceIte]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hm_blocks, hm_elems]
      exact hslice_lt j hlt
    · have hj' : j - 1 < m.ret.blocks.length := by rw [hm_blocks]; omega
      have hbj : m.ret.blocks[j - 1]'hj' = st.blocks[j] := by
        simp only [hm_blocks, hbs'_get (j - 1) (by omega), show ¬(j - 1 < i) by omega,
          ↓reduceIte, show j - 1 + 1 = j by omega]
      have h1 := hvalid.blockElems_eq_slice hj'
      rw [hbj] at h1
      rw [h1, h.blockElems_eq_slice hj, hm_blocks, hm_elems]
      rw [hslice_ge (j - 1) (by omega) (by omega), show j - 1 + 1 = j by omega]
  · simp only [m, eraseEmptyBlockM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have h1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have h3 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have ht_pred := hpred.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_succ := hsucc.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h1 1))
    have ht_bt := hbt_er.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h1 1))
    have ht_id := hid_er.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h2 1))
    have ht_sp := hsp_er.2.2.trans (Nat.mul_le_mul_left 24 (Nat.add_le_add_right h3 1))
    have ht_pq1 := hpq1.2.2.2; have ht_pq2 := hpq2.2.2.2; have ht_pq3 := hpq3.2.2
    change (btPredM k st.blockTree).time + ((btSuccM k st.blockTree).time +
      ((btEraseM k st.blockTree).time + ((btEraseM id st.idInfo).time +
      ((btEraseM ⟨1, id⟩ st.sizePQ).time + (pq1M.time + (pq2M.time + pq3M.time)))))) ≤
      280 * (Nat.log 2 (st.size + 2) + 1)
    omega

/-- Helper: if `x ∈ st.elems` lies in `blockSlice st.elems st.blocks i` and that slice has length 1,
then `x` is the only element of the slice. -/
private theorem mem_blockSlice_eq_of_length_one {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length)
    (hs1 : (blockSlice st.elems st.blocks i).length = 1) {y : α}
    (hy : y ∈ blockSlice st.elems st.blocks i) : y = st.blocks[i].1 := by
  have hk_mem : st.blocks[i].1 ∈ blockSlice st.elems st.blocks i := by
    simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨h.block_keys_sub _ (List.getElem_mem hi), le_rfl, ?_⟩
    by_cases hi1 : i + 1 < st.blocks.length
    · rw [List.getElem?_eq_getElem hi1]
      exact decide_eq_true (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1)
        hi hi1 (by omega))
    · rw [List.getElem?_eq_none (not_lt.mp hi1)]
  rcases List.length_eq_one_iff.mp hs1 with ⟨a, ha⟩
  rw [ha, List.mem_singleton] at hy hk_mem
  exact hy.trans hk_mem.symm

/-- Exact specification of `rawDeleteElemM`: deletes `x ∈ st.elems`, preserves `StructValid`,
either erases a depleted singleton block (`wasRemoved = true`, `blockSizes.eraseIdx i`) or
decrements a single block's size (`wasRemoved = false`, `blockSizes.set i (s - 1)`), keeps all
other blocks' `blockElems` unchanged, and runs in `≤ 340 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem rawDeleteElemM_spec {st : DynPartition1D α} (h : st.StructValid) {x : α}
    (hx : x ∈ st.elems) :
    let (st', idMod, wasRemoved) := (rawDeleteElemM x st).ret
    st'.StructValid ∧
    st'.size + 1 = st.size ∧
    (∀ y, y ∈ st'.elems ↔ y ∈ st.elems ∧ y ≠ x) ∧
    (∃ i, ∃ hi : i < st.blocks.length,
      st.blocks[i].2 = idMod ∧
      (if wasRemoved then
        st.blockSizes[i]'(by simpa [DynPartition1D.blockSizes_eq] using hi) = 1 ∧
        st'.blockSizes = st.blockSizes.eraseIdx i ∧
        st'.activeIds = st.activeIds.eraseIdx i
      else
        1 < st.blockSizes[i]'(by simpa [DynPartition1D.blockSizes_eq] using hi) ∧
        st'.blockSizes = st.blockSizes.set i
          (st.blockSizes[i]'(by simpa [DynPartition1D.blockSizes_eq] using hi) - 1) ∧
        st'.activeIds = st.activeIds) ∧
      (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
        st'.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
      st'.nextId = st.nextId) ∧
    (rawDeleteElemM x st).time ≤ 340 * (Nat.log 2 (st.size + 2) + 1) := by
  have her := btEraseM_spec h.elem_wf x
  set et' := (btEraseM x st.elemTree).ret
  have het'_wf : et'.IsWF 2 := her.2.1
  have het'_keys : et'.keys = st.elems.filter (fun y ↦ decide (y ≠ x)) := by
    rw [her.1]; exact keys_erase_eq_filter h.elem_wf x
  have het'_mem : ∀ y, y ∈ et'.keys ↔ y ∈ st.elems ∧ y ≠ x := by
    intro y; simp [het'_keys]
  have het'_sz : et'.size + 1 = st.size := by
    have h1 := filter_keys_erase_unit h.elem_wf hx (fun _ ↦ true)
    have hlen1 : et'.keys.length = et'.size := by simp [BTree.keys, BTree.length_toList]
    have hlen2 : st.elems.length = st.size := by
      simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, BTree.keys, BTree.length_toList]
    have h1' : et'.keys.length + 1 = st.elems.length := by
      simpa [her.1, List.filter_true, DynPartition1D.elems_eq] using h1.1
    omega
  have hbt_sz : st.blockTree.size ≤ st.size := h.blockCount_le_size
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hlu_bt := btLookupM_spec h.block_wf x
  -- Case split on whether x is a block start key in st.blockTree.
  cases hlu_eq : (btLookupM x st.blockTree).ret with
  | some id =>
    have hmem_bt : (x, id) ∈ st.blocks := by
      have h1 : st.blockTree.lookup x = some id := hlu_bt.1 ▸ hlu_eq
      rw [BTree.lookup_eq h.block_wf] at h1
      exact List.mem_of_lookup_eq_some h1
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hmem_bt
    have hbi_fst : st.blocks[i].1 = x := by rw [hbi]
    have hbi_snd : st.blocks[i].2 = id := by rw [hbi]
    set s := (blockSlice st.elems st.blocks i).length
    have hlu_id := btLookupM_spec h.idInfo_wf id
    have hlu_id_eq : (btLookupM id st.idInfo).ret = some (x, s) := by
      rw [hlu_id.1]
      exact (h.idInfo_spec id x s).mpr ⟨i, hi, hbi, rfl⟩
    have hs_pos : 0 < s := by
      have hx_slice : x ∈ blockSlice st.elems st.blocks i := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi_fst, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hx, le_rfl, ?_⟩
        by_cases hi1 : i + 1 < st.blocks.length
        · rw [List.getElem?_eq_getElem hi1]
          exact decide_eq_true (hbi_fst ▸ List.pairwise_iff_getElem.mp
            h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega))
        · rw [List.getElem?_eq_none (not_lt.mp hi1)]
      exact List.length_pos_of_mem hx_slice
    by_cases hs1_le : s ≤ 1
    · -- Subcase 1a: singleton block, erased by eraseEmptyBlockM.
      have hs1 : s = 1 := by omega
      have hkeys_sub : ∀ p ∈ st.blocks.eraseIdx i, p.1 ∈ et'.keys := by
        intro p hp
        obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
        have hj' : (if j < i then j else j + 1) < st.blocks.length := by
          rw [List.length_eraseIdx_of_lt hi] at hj; split_ifs <;> omega
        have hp_eq : p = st.blocks[if j < i then j else j + 1]'hj' := by
          rw [← hpj]
          split_ifs with hlt
          · exact List.getElem_eraseIdx_of_lt hj hlt
          · exact List.getElem_eraseIdx_of_ge hj (not_lt.mp hlt)
        have hne_idx : (if j < i then j else j + 1) ≠ i := by split_ifs <;> omega
        have hne_key : p.1 ≠ x := by
          rw [hp_eq, ← hbi_fst]
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise _ i hj' hi hlt)
          · exact ne_of_gt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i _ hi hj' hgt)
        have hsub_er : (st.blocks.eraseIdx i).Sublist st.blocks := List.eraseIdx_sublist st.blocks i
        exact (het'_mem p.1).mpr ⟨h.block_keys_sub p (hsub_er.subset hp), hne_key⟩
      have hhead' : (st.blocks.eraseIdx i).head?.map Prod.fst = et'.keys.head? := by
        cases hbs_er : st.blocks.eraseIdx i with
        | nil =>
          have hlen1 : st.blocks.length = 1 := by
            have := congrArg List.length hbs_er
            rw [List.length_eraseIdx_of_lt hi, List.length_nil] at this; omega
          have hi0 : i = 0 := by omega
          have hsum : st.elems.length = 1 := by
            have hsz_eq : st.elems.length = st.size := by
              simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, BTree.keys,
                BTree.length_toList]
            rw [hsz_eq, ← h.blockSizes_sum]
            have hblen : st.blockSizes.length = 1 := by
              simp [DynPartition1D.blockSizes_eq, hlen1]
            rcases List.length_eq_one_iff.mp hblen with ⟨a, ha⟩
            have ha0 : a = s := by
              have := congrArg (·[0]?) ha
              simp [DynPartition1D.blockSizes_eq, hlen1, ← hi0] at this
              exact this.symm
            rw [ha, ha0, hs1]; simp
          have het_nil : et'.keys = [] := by
            apply List.eq_nil_of_length_eq_zero
            have h1 := filter_keys_erase_unit h.elem_wf hx (fun _ ↦ true)
            have : et'.keys.length + 1 = st.elems.length := by
              simpa [her.1, List.filter_true, DynPartition1D.elems_eq] using h1.1
            omega
          simp [het_nil]
        | cons b bs =>
          simp only [List.head?_cons, Option.map_some]
          have hb_mem : b.1 ∈ et'.keys :=
            hkeys_sub b (by rw [hbs_er]; exact List.mem_cons_self)
          cases hke : et'.keys with
          | nil => rw [hke] at hb_mem; simp at hb_mem
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq]
            have hpw : (a :: as).Pairwise (· < ·) :=
              hke ▸ List.isSortedAssoc_iff_pairwise.mp het'_wf.sorted
            have hab : a ≤ b.1 := head_le_of_pairwise hpw rfl b.1 (hke ▸ hb_mem)
            have hba : b.1 ≤ a := by
              have ha_old := (het'_mem a).mp (hke ▸ List.mem_cons_self)
              by_cases hi0 : i = 0
              · subst hi0
                have hlen_gt : 1 < st.blocks.length := by
                  have := congrArg List.length hbs_er
                  rw [List.length_eraseIdx_of_lt hi, List.length_cons] at this; omega
                have hb_eq : b = st.blocks[1] := by
                  have h0 := congrArg (·[0]?) hbs_er
                  rw [List.getElem?_eq_getElem (by rw [List.length_eraseIdx_of_lt hi]; omega),
                    List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hi]; omega)
                      (Nat.zero_le _)] at h0
                  simpa using h0.symm
                rw [hb_eq]
                by_contra hlt
                push Not at hlt
                have hxa : x ≤ a := by
                  have hhd : st.elems.head? = some x := by
                    rw [← h.head_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
                    simp only [Option.map_some, hbi_fst]
                  exact head_le_of_pairwise h.elems_pairwise hhd a ha_old.1
                have ha_slice : a ∈ blockSlice st.elems st.blocks 0 := by
                  simp only [blockSlice_eq, List.getElem?_eq_getElem hi,
                    List.getElem?_eq_getElem hlen_gt, hbi_fst, List.mem_filter, Bool.and_eq_true,
                    decide_eq_true_eq]
                  exact ⟨ha_old.1, hxa, hlt⟩
                exact ha_old.2 (hbi_fst ▸ mem_blockSlice_eq_of_length_one h hi hs1 ha_slice)
              · have hb_eq : b = st.blocks[0] := by
                  have h0 := congrArg (·[0]?) hbs_er
                  rw [List.getElem?_eq_getElem (by rw [List.length_eraseIdx_of_lt hi]; omega),
                    List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hi]; omega)
                      (by omega)] at h0
                  simpa using h0.symm
                rw [hb_eq]
                have hhd : st.elems.head? = some st.blocks[0].1 := by
                  rw [← h.head_eq, List.head?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega)]; rfl
                exact head_le_of_pairwise h.elems_pairwise hhd a ha_old.1
            exact le_antisymm hba hab
      have hslice_lt : ∀ (j : ℕ), j < i →
          blockSlice et'.keys (st.blocks.eraseIdx i) j = blockSlice st.elems st.blocks j := by
        intro j hji
        have hj_er : j < (st.blocks.eraseIdx i).length := by
          rw [List.length_eraseIdx_of_lt hi]; omega
        have hj_st : j < st.blocks.length := by omega
        have hget_er : (st.blocks.eraseIdx i)[j]? = some st.blocks[j] := by
          rw [List.getElem?_eq_getElem hj_er, List.getElem_eraseIdx_of_lt hj_er hji]
        have hget_st : st.blocks[j]? = some st.blocks[j] := List.getElem?_eq_getElem hj_st
        simp only [blockSlice_eq, hget_er, hget_st, het'_keys, List.filter_filter]
        by_cases hnext : j + 1 = i
        · subst hnext
          have hget_next_st : st.blocks[j + 1]? = some st.blocks[j + 1] :=
            List.getElem?_eq_getElem hi
          rw [hget_next_st]
          refine List.filter_congr fun y hy ↦ ?_
          by_cases hj2 : j + 2 < st.blocks.length
          · have hget_next_er : (st.blocks.eraseIdx (j + 1))[j + 1]? = some st.blocks[j + 2] := by
              rw [List.getElem?_eq_getElem (by rw [List.length_eraseIdx_of_lt hi]; omega),
                List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hi]; omega) le_rfl]
            rw [hget_next_er]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨h1, h2⟩, hne⟩
              refine ⟨h1, ?_⟩
              by_contra hge
              push Not at hge
              have hy_sl : y ∈ blockSlice st.elems st.blocks (j + 1) := by
                simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj2,
                  List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hy, hge, h2⟩
              exact hne (hbi_fst ▸ mem_blockSlice_eq_of_length_one h hi hs1 hy_sl)
            · rintro ⟨h1, h2⟩
              have hlt2 : st.blocks[j + 1].1 < st.blocks[j + 2].1 :=
                List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) (j + 2) hi hj2
                  (by omega)
              exact ⟨⟨h1, h2.trans hlt2⟩, ne_of_lt (hbi_fst ▸ h2)⟩
          · have hget_next_er : (st.blocks.eraseIdx (j + 1))[j + 1]? = none := by
              rw [List.getElem?_eq_none (by rw [List.length_eraseIdx_of_lt hi]; omega)]
            rw [hget_next_er]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨h1, hne⟩
              refine ⟨h1, ?_⟩
              by_contra hge
              push Not at hge
              have hy_sl : y ∈ blockSlice st.elems st.blocks (j + 1) := by
                simp only [blockSlice_eq, List.getElem?_eq_getElem hi,
                  List.getElem?_eq_none (not_lt.mp hj2), Bool.and_true, List.mem_filter,
                  decide_eq_true_eq]
                exact ⟨hy, hge⟩
              exact hne (hbi_fst ▸ mem_blockSlice_eq_of_length_one h hi hs1 hy_sl)
            · rintro ⟨h1, h2⟩
              exact ⟨h1, ne_of_lt (hbi_fst ▸ h2)⟩
        · have hj1_lt : j + 1 < i := by omega
          have hget_next_er : (st.blocks.eraseIdx i)[j + 1]? = some st.blocks[j + 1] := by
            rw [List.getElem?_eq_getElem (by rw [List.length_eraseIdx_of_lt hi]; omega),
              List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hi]; omega) hj1_lt]
          have hget_next_st : st.blocks[j + 1]? = some st.blocks[j + 1] :=
            List.getElem?_eq_getElem (by omega)
          rw [hget_next_er, hget_next_st]
          refine List.filter_congr fun y _ ↦ ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hlt_x : st.blocks[j + 1].1 < x := by
            rw [← hbi_fst]
            exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) i
              (by dsimp only [DynPartition1D.blocks_eq] at hi; omega) hi hj1_lt
          exact ⟨fun ⟨h12, _⟩ ↦ h12, fun h12 ↦ ⟨h12, ne_of_lt (h12.2.trans hlt_x)⟩⟩
      have hslice_ge : ∀ (j : ℕ), i ≤ j → j + 1 < st.blocks.length →
          blockSlice et'.keys (st.blocks.eraseIdx i) j =
            blockSlice st.elems st.blocks (j + 1) := by
        intro j hij hj1
        have hj_er : j < (st.blocks.eraseIdx i).length := by
          rw [List.length_eraseIdx_of_lt hi]; omega
        have hget_er : (st.blocks.eraseIdx i)[j]? = some st.blocks[j + 1] := by
          rw [List.getElem?_eq_getElem hj_er, List.getElem_eraseIdx_of_ge hj_er hij]
        have hget_st : st.blocks[j + 1]? = some st.blocks[j + 1] := List.getElem?_eq_getElem hj1
        have hget_next : (st.blocks.eraseIdx i)[j + 1]? = st.blocks[j + 2]? := by
          by_cases hj2 : j + 2 < st.blocks.length
          · rw [List.getElem?_eq_getElem (by rw [List.length_eraseIdx_of_lt hi]; omega),
              List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hi]; omega) (by omega),
              List.getElem?_eq_getElem hj2]
          · rw [List.getElem?_eq_none (by rw [List.length_eraseIdx_of_lt hi]; omega),
              List.getElem?_eq_none (not_lt.mp hj2)]
        simp only [blockSlice_eq, hget_er, hget_st, hget_next, het'_keys, List.filter_filter]
        have hx_lt : x < st.blocks[j + 1].1 := by
          rw [← hbi_fst]
          exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (j + 1) hi hj1 (by omega)
        refine List.filter_congr fun y _ ↦ ?_
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨h12, _⟩ ↦ h12, fun h12 ↦ ⟨h12, ne_of_gt (hx_lt.trans_le h12.1)⟩⟩
      have hspec := eraseEmptyBlockM_spec h het'_wf hi hs1 hkeys_sub hhead' hslice_lt hslice_ge
      have hspec_eq : eraseEmptyBlockM et' x id st =
          eraseEmptyBlockM et' st.blocks[i].1 st.blocks[i].2 st := by simp [hbi_fst, hbi_snd]
      have hm_ret : (rawDeleteElemM x st).ret =
          ((eraseEmptyBlockM et' st.blocks[i].1 st.blocks[i].2 st).ret, id, true) := by
        simp only [rawDeleteElemM, et', TimeM.ret_bind, TimeM.ret_pure, hlu_eq, hlu_id_eq,
          hs1_le, ↓reduceIte]
        rw [hspec_eq]
      rw [hm_ret]
      dsimp only
      have hspec_et := hspec.2.2.1
      refine ⟨hspec.1, by simp only [DynPartition1D.size_eq, hspec_et]; exact het'_sz,
        fun y ↦ by rw [DynPartition1D.elems_eq, hspec_et]; exact het'_mem y, ?_, ?_⟩
      · refine ⟨i, hi, hbi_snd, ?_, hspec.2.2.2.2.2.1, hspec.2.2.2.1⟩
        simp only [↓reduceIte]
        refine ⟨by simpa [DynPartition1D.blockSizes_eq, s] using hs1, hspec.2.2.2.2.1, ?_⟩
        simp only [DynPartition1D.activeIds_eq, hspec.2.1, List.eraseIdx_map]
      · simp only [rawDeleteElemM, TimeM.time_bind, TimeM.time_pure, hlu_eq, hlu_id_eq,
          hs1_le, ↓reduceIte, add_zero]
        change (btEraseM x st.elemTree).time + ((btLookupM x st.blockTree).time +
          ((btLookupM id st.idInfo).time + (eraseEmptyBlockM et' x id st).time)) ≤
          340 * (Nat.log 2 (st.size + 2) + 1)
        rw [hspec_eq]
        have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by simp [DynPartition1D.size_eq])
        have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have t0 := her.2.2; have t1 := hlu_bt.2; have t2 := hlu_id.2
        have t3 := hspec.2.2.2.2.2.2; omega
    · -- Subcase 1b: block i has size ≥ 2, so its new start key is the successor xNext of x.
      have hs_ge2 : 2 ≤ s := by omega
      have hsucc_el := btSuccM_spec h.elem_wf x
      -- Find another element z ∈ blockSlice st.elems st.blocks i with z ≠ x so succ lies in slice.
      have hex_z : ∃ z ∈ blockSlice st.elems st.blocks i, x < z := by
        by_contra hall
        push Not at hall
        have hsub : ∀ z ∈ blockSlice st.elems st.blocks i, z = x := by
          intro z hz
          have hge : x ≤ z := by
            simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi_fst, List.mem_filter,
              Bool.and_eq_true, decide_eq_true_eq] at hz
            exact hz.2.1
          exact le_antisymm (hall z hz) hge
        have hnd : (blockSlice st.elems st.blocks i).Nodup := by
          simp only [blockSlice_eq, List.getElem?_eq_getElem hi]
          exact h.elem_wf.sorted.nodup_keys.filter _
        cases hbl : blockSlice st.elems st.blocks i with
        | nil => simp only [s, hbl, List.length_nil] at hs_ge2; omega
        | cons a rest =>
          cases rest with
          | nil => simp only [s, hbl, List.length_singleton] at hs_ge2; omega
          | cons b tl =>
            have ha : a = x := hsub a (by rw [hbl]; exact List.mem_cons_self)
            have hb : b = x := hsub b (by rw [hbl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hbl, ha, hb, List.nodup_cons] at hnd
            exact hnd.1 List.mem_cons_self
      obtain ⟨z, hz_sl, hx_lt_z⟩ := hex_z
      have hz_mem : z ∈ st.elems := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hz_sl
        exact hz_sl.1
      have hsucc_some : (btSuccM x st.elemTree).ret.isSome := by
        rw [hsucc_el.1]
        cases hsu : BTree.succ? x st.elemTree with
        | none =>
          exfalso
          rcases List.mem_map.mp hz_mem with ⟨p, hp, rfl⟩
          have hle := (BTree.succ?_eq_none_iff h.elem_wf x).mp hsu p hp
          exact not_lt.mpr hle hx_lt_z
        | some _ => rfl
      obtain ⟨⟨xNext, u⟩, hsucc_eq⟩ := Option.isSome_iff_exists.mp hsucc_some
      have hxNext_succ : BTree.succ? x st.elemTree = some (xNext, u) := hsucc_el.1 ▸ hsucc_eq
      have hsucc_iff := (BTree.succ?_eq_some_iff h.elem_wf x).mp hxNext_succ
      have hxNext_mem : xNext ∈ st.elems :=
        List.mem_map.mpr ⟨(xNext, u), hsucc_iff.1, rfl⟩
      have hx_lt_xNext : x < xNext := hsucc_iff.2.1
      have hxNext_le_of_gt : ∀ y ∈ st.elems, x < y → xNext ≤ y := by
        intro y hy hxy
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        exact hsucc_iff.2.2 p hp hxy
      have hxNext_le_z : xNext ≤ z := hxNext_le_of_gt z hz_mem hx_lt_z
      have hgtL : ∀ h0 : 0 < i, st.blocks[i - 1].1 < xNext := by
        intro h0
        have hlt_x : st.blocks[i - 1].1 < x := by
          rw [← hbi_fst]
          exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i - 1) i
            (by dsimp only [DynPartition1D.blocks_eq] at hi; omega) hi (by omega)
        exact hlt_x.trans hx_lt_xNext
      have hltR : ∀ h1 : i + 1 < st.blocks.length, xNext < st.blocks[i + 1].1 := by
        intro h1
        have hz_lt : z < st.blocks[i + 1].1 := by
          simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1,
            List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hz_sl
          exact hz_sl.2.2
        exact hxNext_le_z.trans_lt hz_lt
      have hkeys_sub' : ∀ p ∈ st.blocks.set i (xNext, id), p.1 ∈ et'.keys := by
        intro p hp
        obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_set] at hj
        by_cases hji : j = i
        · subst hji
          rw [List.getElem_set_self] at hpj
          rw [← hpj]
          exact (het'_mem xNext).mpr ⟨hxNext_mem, ne_of_gt hx_lt_xNext⟩
        · rw [List.getElem_set_ne (Ne.symm hji)] at hpj
          rw [← hpj]
          have hne_x : st.blocks[j].1 ≠ x := by
            rw [← hbi_fst]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · exact ne_of_lt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j i hj hi hlt)
            · exact ne_of_gt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i j hi hj hgt)
          exact (het'_mem _).mpr ⟨h.block_keys_sub _ (List.getElem_mem hj), hne_x⟩
      have hhead' : et'.keys.head? = (st.blocks.set i (xNext, id)).head?.map Prod.fst := by
        have hpos : 0 < st.blocks.length := by omega
        have hhd_set : (st.blocks.set i (xNext, id)).head? =
            some ((st.blocks.set i (xNext, id))[0]'(by simpa using hpos)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
        cases hke : et'.keys with
        | nil =>
          have : xNext ∈ et'.keys := (het'_mem xNext).mpr ⟨hxNext_mem, ne_of_gt hx_lt_xNext⟩
          rw [hke] at this; simp at this
        | cons a as =>
          rw [hhd_set]
          simp only [List.head?_cons, Option.map_some, Option.some.injEq]
          have hpw : (a :: as).Pairwise (· < ·) :=
            hke ▸ List.isSortedAssoc_iff_pairwise.mp het'_wf.sorted
          have ha_old := (het'_mem a).mp (hke ▸ List.mem_cons_self)
          by_cases hi0 : i = 0
          · subst hi0
            simp only [List.getElem_set_self]
            have haxN : a ≤ xNext := head_le_of_pairwise hpw rfl xNext
              (hke ▸ (het'_mem xNext).mpr ⟨hxNext_mem, ne_of_gt hx_lt_xNext⟩)
            have hxNa : xNext ≤ a := by
              have hhd : st.elems.head? = some x := by
                rw [← h.head_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
                simp only [Option.map_some, hbi_fst]
              have hxa : x ≤ a := head_le_of_pairwise h.elems_pairwise hhd a ha_old.1
              exact hxNext_le_of_gt a ha_old.1 (lt_of_le_of_ne hxa (Ne.symm ha_old.2))
            exact le_antisymm haxN hxNa
          · simp only [List.getElem_set_ne hi0]
            have hk0_lt_x : st.blocks[0].1 < x := by
              rw [← hbi_fst]
              exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise 0 i hpos hi (by omega)
            have hk0_mem : st.blocks[0].1 ∈ a :: as :=
              hke ▸ (het'_mem _).mpr ⟨h.block_keys_sub _ (List.getElem_mem hpos), ne_of_lt hk0_lt_x⟩
            have hak0 : a ≤ st.blocks[0].1 := head_le_of_pairwise hpw rfl _ hk0_mem
            have hk0a : st.blocks[0].1 ≤ a := by
              have hhd : st.elems.head? = some st.blocks[0].1 := by
                rw [← h.head_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
              exact head_le_of_pairwise h.elems_pairwise hhd a ha_old.1
            exact le_antisymm hak0 hk0a
      have hslice_i : (blockSlice et'.keys (st.blocks.set i (xNext, id)) i).length = s - 1 := by
        have hget_set : (st.blocks.set i (xNext, id))[i]? = some (xNext, id) := by
          rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_set_self]
        have hget_next : (st.blocks.set i (xNext, id))[i + 1]? = st.blocks[i + 1]? := by
          by_cases hi1 : i + 1 < st.blocks.length
          · rw [List.getElem?_eq_getElem (by simpa using hi1), List.getElem_set_ne (by omega),
              List.getElem?_eq_getElem hi1]
          · rw [List.getElem?_eq_none (by simpa using not_lt.mp hi1),
              List.getElem?_eq_none (not_lt.mp hi1)]
        have hget_st : st.blocks[i]? = some st.blocks[i] := List.getElem?_eq_getElem hi
        set P : α → Bool := fun y ↦
          decide (x ≤ y) &&
            match st.blocks[i + 1]? with | none => true | some (k', _) => decide (y < k')
        have hPx : P x = true := by
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, le_rfl, true_and]
          by_cases hi1 : i + 1 < st.blocks.length
          · rw [List.getElem?_eq_getElem hi1]
            exact decide_eq_true (hbi_fst ▸ List.pairwise_iff_getElem.mp
              h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega))
          · rw [List.getElem?_eq_none (not_lt.mp hi1)]
        have heq_list :
            blockSlice et'.keys (st.blocks.set i (xNext, id)) i = et'.keys.filter P := by
          simp only [blockSlice_eq, hget_set, hget_next, P]
          refine List.filter_congr fun y hy ↦ ?_
          have hy_old := (het'_mem y).mp hy
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact ⟨fun h1 ↦ hx_lt_xNext.le.trans h1,
            fun h1 ↦ hxNext_le_of_gt y hy_old.1 (lt_of_le_of_ne h1 (Ne.symm hy_old.2))⟩
        rw [heq_list]
        have hfilt := (filter_keys_erase_unit h.elem_wf hx P).1
        simp only [hPx, ↓reduceIte] at hfilt
        have hP_old : st.elems.filter P = blockSlice st.elems st.blocks i := by
          simp only [blockSlice_eq, hget_st, hbi_fst, P]; rfl
        rw [show et' = BTree.erase 2 x st.elemTree from her.1]
        have hfilt' : ((BTree.erase 2 x st.elemTree).keys.filter P).length + 1 = s := by
          change ((BTree.erase 2 x st.elemTree).keys.filter P).length + 1 =
            (blockSlice st.elems st.blocks i).length
          rw [← hP_old]
          exact hfilt
        omega
      have hslice_ne : ∀ (j : ℕ), j < st.blocks.length → j ≠ i →
          blockSlice et'.keys (st.blocks.set i (xNext, id)) j =
            blockSlice st.elems st.blocks j := by
        intro j hj hji
        have hget_set : (st.blocks.set i (xNext, id))[j]? = some st.blocks[j] := by
          rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_set_ne (Ne.symm hji)]
        have hget_st : st.blocks[j]? = some st.blocks[j] := List.getElem?_eq_getElem hj
        simp only [blockSlice_eq, hget_set, hget_st, het'_keys, List.filter_filter]
        by_cases hj_next : j + 1 = i
        · subst hj_next
          have hget_i_set : (st.blocks.set (j + 1) (xNext, id))[j + 1]? = some (xNext, id) := by
            rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_set_self]
          have hget_i_st : st.blocks[j + 1]? = some st.blocks[j + 1] := List.getElem?_eq_getElem hi
          rw [hget_i_set, hget_i_st]
          dsimp only
          rw [hbi_fst]
          refine List.filter_congr fun y hy ↦ ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne⟩
            refine ⟨h1, ?_⟩
            by_contra hge
            push Not at hge
            exact not_le.mpr h2 (hxNext_le_of_gt y hy (lt_of_le_of_ne hge (Ne.symm hne)))
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, h2.trans hx_lt_xNext⟩, ne_of_lt h2⟩
        · have hget_next : (st.blocks.set i (xNext, id))[j + 1]? = st.blocks[j + 1]? := by
            by_cases hj1 : j + 1 < st.blocks.length
            · rw [List.getElem?_eq_getElem (by simpa using hj1),
                List.getElem_set_ne (Ne.symm hj_next), List.getElem?_eq_getElem hj1]
            · rw [List.getElem?_eq_none (by simpa using not_lt.mp hj1),
                List.getElem?_eq_none (not_lt.mp hj1)]
          rw [hget_next]
          refine List.filter_congr fun y _ ↦ ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h12, _⟩; exact h12
          · intro h12
            refine ⟨h12, ?_⟩
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · have hj1_lt : j + 1 < i := by omega
              rw [List.getElem?_eq_getElem (by omega)] at h12
              have hlt_x : st.blocks[j + 1].1 < x := by
                rw [← hbi_fst]
                exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) i
                  (by dsimp only [DynPartition1D.blocks_eq] at hi; omega) hi hj1_lt
              exact ne_of_lt ((of_decide_eq_true h12.2).trans hlt_x)
            · have hx_lt_j : x < st.blocks[j].1 := by
                rw [← hbi_fst]
                exact List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i j hi hj hgt
              exact ne_of_gt (hx_lt_j.trans_le h12.1)
      have hres := resizeBlockM_spec h het'_wf hi hgtL hltR
        (by simpa [hbi_snd] using hkeys_sub') (by simpa [hbi_snd] using hhead'.symm)
        (by simpa [hbi_snd] using hslice_i) (by simpa [hbi_snd] using hslice_ne)
      have hres_eq : resizeBlockM et' x xNext id s (s - 1) st =
          resizeBlockM et' st.blocks[i].1 xNext st.blocks[i].2
            (blockSlice st.elems st.blocks i).length (s - 1) st := by
        simp [hbi_fst, hbi_snd, s]
      have hm_ret : (rawDeleteElemM x st).ret =
          ((resizeBlockM et' st.blocks[i].1 xNext st.blocks[i].2
            (blockSlice st.elems st.blocks i).length (s - 1) st).ret, id, false) := by
        simp only [rawDeleteElemM, et', TimeM.ret_bind, TimeM.ret_pure, hlu_eq, hlu_id_eq,
          hs1_le, ↓reduceIte, hsucc_eq]
        rw [hres_eq]
      rw [hm_ret]
      dsimp only
      have hres_et := hres.2.2.1
      refine ⟨hres.1, by simp only [DynPartition1D.size_eq, hres_et]; exact het'_sz,
        fun y ↦ by rw [DynPartition1D.elems_eq, hres_et]; exact het'_mem y, ?_, ?_⟩
      · refine ⟨i, hi, hbi_snd, ?_, hres.2.2.2.2.2.1, hres.2.2.2.1⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simpa [DynPartition1D.blockSizes_eq, s] using (by omega : 1 < s),
          by simpa [DynPartition1D.blockSizes_eq, s] using hres.2.2.2.2.1, ?_⟩
        simp only [DynPartition1D.activeIds_eq, hres.2.1, List.map_set]
        have hge : (st.blocks.map Prod.snd)[i]'(by simpa using hi) = st.blocks[i].2 := by simp
        rw [← hge, List.set_getElem_self]
      · simp only [rawDeleteElemM, TimeM.time_bind, TimeM.time_pure, hlu_eq, hlu_id_eq,
          hs1_le, ↓reduceIte, hsucc_eq, add_zero]
        change (btEraseM x st.elemTree).time + ((btLookupM x st.blockTree).time +
          ((btLookupM id st.idInfo).time + ((btSuccM x st.elemTree).time +
            (resizeBlockM et' x xNext id s (s - 1) st).time))) ≤
          340 * (Nat.log 2 (st.size + 2) + 1)
        rw [hres_eq]
        have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by simp [DynPartition1D.size_eq])
        have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have t0 := her.2.2; have t1 := hlu_bt.2; have t2 := hlu_id.2
        have t3 := hsucc_el.2; have t4 := hres.2.2.2.2.2.2; omega
  | none =>
    -- Case 2: x is strictly inside some block i (so k_i < x and block size ≥ 2).
    have hx_not_bt : ∀ p ∈ st.blocks, p.1 ≠ x := by
      intro p hp heq
      have hlu_none : st.blockTree.lookup x = none := hlu_bt.1 ▸ hlu_eq
      rw [BTree.lookup_eq h.block_wf] at hlu_none
      have h1 : st.blockTree.toList.lookup x = some p.2 :=
        (h.block_wf.sorted.lookup_eq_some_iff).mpr (heq ▸ hp)
      rw [hlu_none] at h1; cases h1
    have hbt_pos : 0 < st.blocks.length := by
      by_contra h0
      have hnil : st.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hhd := h.head_eq
      rw [hnil] at hhd
      cases hke : st.elems with
      | nil => rw [hke] at hx; simp at hx
      | cons a as => rw [hke] at hhd; simp at hhd
    have hk0_head : st.elems.head? = some st.blocks[0].1 := by
      rw [← h.head_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hbt_pos]; rfl
    have hk0_lt_x : st.blocks[0].1 < x := lt_of_le_of_ne
      (head_le_of_pairwise h.elems_pairwise hk0_head x hx)
      (hx_not_bt _ (List.getElem_mem hbt_pos))
    have hpred := btPredM_spec h.block_wf x
    have hpred_some : (btPredM x st.blockTree).ret.isSome := by
      rw [hpred.1]
      cases hp : BTree.pred? x st.blockTree with
      | none =>
        exfalso
        have hge := (BTree.pred?_eq_none_iff h.block_wf x).mp hp st.blocks[0]
          (List.getElem_mem hbt_pos)
        exact not_lt.mpr hge hk0_lt_x
      | some _ => rfl
    obtain ⟨⟨ki, idi⟩, hpred_eq⟩ := Option.isSome_iff_exists.mp hpred_some
    have hpred_val : BTree.pred? x st.blockTree = some (ki, idi) := hpred.1 ▸ hpred_eq
    have hpred_iff := (BTree.pred?_eq_some_iff h.block_wf x).mp hpred_val
    have hki_lt_x : ki < x := hpred_iff.2.1
    obtain ⟨i, hi_raw, hbi_raw⟩ := List.mem_iff_getElem.mp hpred_iff.1
    have hi : i < st.blocks.length := hi_raw
    have hbi : st.blocks[i] = (ki, idi) := hbi_raw
    have hbi_fst : st.blocks[i].1 = ki := by rw [hbi]
    have hbi_snd : st.blocks[i].2 = idi := by rw [hbi]
    have hx_lt_next : ∀ h1 : i + 1 < st.blocks.length, x < st.blocks[i + 1].1 := by
      intro h1
      by_contra hle
      push Not at hle
      have hlt_x : st.blocks[i + 1].1 < x :=
        lt_of_le_of_ne hle (hx_not_bt _ (List.getElem_mem h1))
      have hle_ki : st.blocks[i + 1].1 ≤ ki := hpred_iff.2.2 st.blocks[i + 1]
        (List.getElem_mem h1) hlt_x
      have hki_lt : ki < st.blocks[i + 1].1 := hbi_fst ▸ List.pairwise_iff_getElem.mp
        h.block_wf.sorted.pairwise i (i + 1) hi h1 (by omega)
      exact not_lt.mpr hle_ki hki_lt
    set si := (blockSlice st.elems st.blocks i).length
    have hlu_id := btLookupM_spec h.idInfo_wf idi
    have hlu_id_eq : (btLookupM idi st.idInfo).ret = some (ki, si) := by
      rw [hlu_id.1]
      exact (h.idInfo_spec idi ki si).mpr ⟨i, hi, hbi, rfl⟩
    have hsi_ge2 : 2 ≤ si := by
      have hki_sl : ki ∈ blockSlice st.elems st.blocks i := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi_fst, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hbi_fst ▸ h.block_keys_sub _ (List.getElem_mem hi), le_rfl, ?_⟩
        by_cases hi1 : i + 1 < st.blocks.length
        · rw [List.getElem?_eq_getElem hi1]
          exact decide_eq_true (hbi_fst ▸ List.pairwise_iff_getElem.mp
            h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega))
        · rw [List.getElem?_eq_none (not_lt.mp hi1)]
      have hx_sl : x ∈ blockSlice st.elems st.blocks i := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi_fst, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hx, hki_lt_x.le, ?_⟩
        by_cases hi1 : i + 1 < st.blocks.length
        · rw [List.getElem?_eq_getElem hi1]; exact decide_eq_true (hx_lt_next hi1)
        · rw [List.getElem?_eq_none (not_lt.mp hi1)]
      by_contra hlt2
      cases hbl : blockSlice st.elems st.blocks i with
      | nil => rw [hbl] at hx_sl; simp at hx_sl
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hbl, List.mem_singleton] at hki_sl hx_sl
          exact ne_of_lt hki_lt_x (hki_sl.trans hx_sl.symm)
        | cons _ _ => simp only [si, hbl, List.length_cons] at hlt2; omega
    have hset_self : st.blocks.set i (ki, st.blocks[i].2) = st.blocks := by
      have : (ki, st.blocks[i].2) = st.blocks[i] := by ext <;> [exact hbi_fst.symm; rfl]
      rw [this, List.set_getElem_self]
    have hgtL : ∀ h0 : 0 < i, st.blocks[i - 1].1 < ki := fun h0 ↦
      hbi_fst ▸ List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i - 1) i
        (by dsimp only [DynPartition1D.blocks_eq] at hi; omega) hi (by omega)
    have hltR : ∀ h1 : i + 1 < st.blocks.length, ki < st.blocks[i + 1].1 := fun h1 ↦
      hbi_fst ▸ List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi h1 (by omega)
    have hkeys_sub' : ∀ p ∈ st.blocks.set i (ki, st.blocks[i].2), p.1 ∈ et'.keys := by
      rw [hset_self]
      intro p hp
      exact (het'_mem p.1).mpr ⟨h.block_keys_sub p hp, hx_not_bt p hp⟩
    have hhead' : et'.keys.head? = (st.blocks.set i (ki, st.blocks[i].2)).head?.map Prod.fst := by
      rw [hset_self]
      have hhd_st : st.blocks.head? = some st.blocks[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbt_pos]
      cases hke : et'.keys with
      | nil =>
        have : st.blocks[0].1 ∈ et'.keys :=
          (het'_mem _).mpr ⟨h.block_keys_sub _ (List.getElem_mem hbt_pos), ne_of_lt hk0_lt_x⟩
        rw [hke] at this; simp at this
      | cons a as =>
        rw [hhd_st]
        simp only [List.head?_cons, Option.map_some, Option.some.injEq]
        have hpw : (a :: as).Pairwise (· < ·) :=
          hke ▸ List.isSortedAssoc_iff_pairwise.mp het'_wf.sorted
        have hk0_mem : st.blocks[0].1 ∈ a :: as :=
          hke ▸ (het'_mem _).mpr ⟨h.block_keys_sub _ (List.getElem_mem hbt_pos), ne_of_lt hk0_lt_x⟩
        have hak0 : a ≤ st.blocks[0].1 := head_le_of_pairwise hpw rfl _ hk0_mem
        have hk0a : st.blocks[0].1 ≤ a :=
          head_le_of_pairwise h.elems_pairwise hk0_head a
            ((het'_mem a).mp (hke ▸ List.mem_cons_self)).1
        exact le_antisymm hak0 hk0a
    have hslice_i : (blockSlice et'.keys (st.blocks.set i (ki, st.blocks[i].2)) i).length =
        si - 1 := by
      rw [hset_self]
      set P : α → Bool := fun y ↦
        decide (st.blocks[i].1 ≤ y) &&
          match st.blocks[i + 1]? with | none => true | some (k', _) => decide (y < k')
      have hPx : P x = true := by
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, hbi_fst]
        refine ⟨hki_lt_x.le, ?_⟩
        by_cases hi1 : i + 1 < st.blocks.length
        · rw [List.getElem?_eq_getElem hi1]; exact decide_eq_true (hx_lt_next hi1)
        · rw [List.getElem?_eq_none (not_lt.mp hi1)]
      have hfilt := (filter_keys_erase_unit h.elem_wf hx P).1
      simp only [hPx, ↓reduceIte] at hfilt
      have hget_i : st.blocks[i]? = some st.blocks[i] := List.getElem?_eq_getElem hi
      have hP_old : st.elems.filter P = blockSlice st.elems st.blocks i := by
        simp only [blockSlice_eq, hget_i, P]; rfl
      simp only [blockSlice_eq, hget_i]
      change (et'.keys.filter P).length = si - 1
      rw [show et' = BTree.erase 2 x st.elemTree from her.1]
      have hfilt' : ((BTree.erase 2 x st.elemTree).keys.filter P).length + 1 = si := by
        change ((BTree.erase 2 x st.elemTree).keys.filter P).length + 1 =
          (blockSlice st.elems st.blocks i).length
        rw [← hP_old]
        exact hfilt
      omega
    have hslice_ne : ∀ (j : ℕ), j < st.blocks.length → j ≠ i →
        blockSlice et'.keys (st.blocks.set i (ki, st.blocks[i].2)) j =
          blockSlice st.elems st.blocks j := by
      intro j hj hji
      rw [hset_self]
      have hget_j : st.blocks[j]? = some st.blocks[j] := List.getElem?_eq_getElem hj
      simp only [blockSlice_eq, hget_j]
      set P : α → Bool := fun y ↦
        decide (st.blocks[j].1 ≤ y) &&
          match st.blocks[j + 1]? with | none => true | some (k', _) => decide (y < k')
      have hPx : P x = false := by
        simp only [P, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · right
          have hj1 : j + 1 < st.blocks.length := by omega
          rw [List.getElem?_eq_getElem hj1]
          simp only [decide_eq_false_iff_not]
          have hle_ki : st.blocks[j + 1].1 ≤ ki := by
            by_cases heq : j + 1 = i
            · subst heq; rw [hbi_fst]
            · have := List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) i hj1 hi
                (by omega)
              dsimp only [DynPartition1D.blocks_eq] at hbi_fst ⊢
              rw [hbi_fst] at this; exact this.le
          exact not_lt.mpr (hle_ki.trans hki_lt_x.le)
        · left
          have hi1 : i + 1 < st.blocks.length := by
            dsimp only [DynPartition1D.blocks_eq] at hi hj ⊢; omega
          have hle_j : st.blocks[i + 1].1 ≤ st.blocks[j].1 := by
            by_cases heq : i + 1 = j
            · subst heq; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i + 1) j hi1 hj
                (by omega)).le
          exact not_le.mpr ((hx_lt_next hi1).trans_le hle_j)
      rw [show et' = BTree.erase 2 x st.elemTree from her.1]
      exact (filter_keys_erase_unit h.elem_wf hx P).2 hPx
    have hres := resizeBlockM_spec h het'_wf hi hgtL hltR hkeys_sub' hhead'.symm hslice_i hslice_ne
    have hres_eq : resizeBlockM et' ki ki idi si (si - 1) st =
        resizeBlockM et' st.blocks[i].1 ki st.blocks[i].2
          (blockSlice st.elems st.blocks i).length (si - 1) st := by
      simp [hbi_fst, hbi_snd, si]
    have hm_ret : (rawDeleteElemM x st).ret =
        ((resizeBlockM et' st.blocks[i].1 ki st.blocks[i].2
          (blockSlice st.elems st.blocks i).length (si - 1) st).ret, idi, false) := by
      simp only [rawDeleteElemM, et', TimeM.ret_bind, TimeM.ret_pure, hlu_eq, hpred_eq, hlu_id_eq]
      rw [hres_eq]
    rw [hm_ret]
    dsimp only
    have hres_et := hres.2.2.1
    refine ⟨hres.1, by simp only [DynPartition1D.size_eq, hres_et]; exact het'_sz,
      fun y ↦ by rw [DynPartition1D.elems_eq, hres_et]; exact het'_mem y, ?_, ?_⟩
    · refine ⟨i, hi, hbi_snd, ?_, hres.2.2.2.2.2.1, hres.2.2.2.1⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simpa [DynPartition1D.blockSizes_eq, si] using (by omega : 1 < si),
        by simpa [DynPartition1D.blockSizes_eq, si] using hres.2.2.2.2.1, ?_⟩
      simp only [DynPartition1D.activeIds_eq, hres.2.1, hset_self]
    · simp only [rawDeleteElemM, TimeM.time_bind, TimeM.time_pure, hlu_eq, hpred_eq, hlu_id_eq,
        add_zero]
      change (btEraseM x st.elemTree).time + ((btLookupM x st.blockTree).time +
        ((btPredM x st.blockTree).time + ((btLookupM idi st.idInfo).time +
          (resizeBlockM et' ki ki idi si (si - 1) st).time))) ≤
        340 * (Nat.log 2 (st.size + 2) + 1)
      rw [hres_eq]
      have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by simp [DynPartition1D.size_eq])
      have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have t0 := her.2.2; have t1 := hlu_bt.2; have t2 := hpred.2
      have t3 := hlu_id.2; have t4 := hres.2.2.2.2.2.2; omega

end ElemDelete

end Papers.arxiv_2007_08123
