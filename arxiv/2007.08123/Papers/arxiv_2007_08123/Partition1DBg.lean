module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DSplit
import Mathlib.Tactic.Linarith

/-!
# Background Rebalancing Steps for Dynamic 1D Partitions

This module combines the `O(log n)` B-tree partition primitives (`rawInsertElemM`,
`rawDeleteElemM`, `rawMergeBlocksM`, `rawSplitBlockM`) with the concave-function potential analysis
(`BlockSizeInv` in `ConcaveBlock.lean`) to prove **Lemma 8 (`lem:1d`, `main.tex:201-205`)** of
David Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`).

## Main definitions

* `DynPartition1D.Valid`: combined structural (`StructValid`) and block-size (`BlockSizeInv`)
  invariant for a positive concave target function `f`.
* `bgMergeOnceM`, `bgSplitOnceM`, `bgMergeManyM`, `bgSplitManyM`: `O(log n)` background
  rebalancing steps driven by `pairPQ` and `sizePQ`.
* `DynPartition1D.insertM`, `DynPartition1D.deleteM`: `O(log n)` worst-case dynamic updates
  modifying at most `15` (`O(1)`) blocks per update.

## Main results

* `DynPartition1D.valid_empty`, `DynPartition1D.insertM_spec`, `DynPartition1D.deleteM_spec`
* `lem_1d`: **Lemma 8 (`lem:1d`, `main.tex:201-205`)**.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section Dyn1D

variable {α : Type} [LinearOrder α]

/-- Full invariant for Lemma 8 (`lem:1d`): five-BTree structural validity plus the growing/shrinking
block-size invariant for `f`. -/
@[expose] def DynPartition1D.Valid (f : ℝ → ℝ) (st : DynPartition1D α) : Prop :=
  st.StructValid ∧ BlockSizeInv f st.blockSizes st.growing st.lastChangeN

/-- An inactive block ID has empty `blockElems`. -/
theorem blockElems_eq_nil_of_notMem {st : DynPartition1D α} {id : ℕ}
    (h : id ∉ st.activeIds) : st.blockElems id = [] := by
  simp only [DynPartition1D.blockElems_eq]
  cases hf : st.blocks.findIdx? (fun p ↦ p.2 == id) with
  | none => rfl
  | some idx =>
    have hlt := List.findIdx?_eq_some_iff_getElem.mp hf
    exfalso; apply h
    exact List.mem_map.mpr ⟨st.blocks[idx]'(hlt.1), List.getElem_mem _, beq_iff_eq.mp hlt.2.1⟩

/-- The empty `DynPartition1D` satisfies `Valid f` for any `f`. -/
theorem DynPartition1D.valid_empty (f : ℝ → ℝ) :
    (DynPartition1D.empty α).Valid f :=
  ⟨structValid_empty α, by
    simpa [DynPartition1D.empty_eq, DynPartition1D.blockSizes_eq, DynPartition1D.blocks_eq] using
      blockSizeInv_nil f⟩

/-- One background merge step: if the minimum pair in `pairPQ` has both blocks `< thr`, merge it
via `rawMergeBlocksM` and return the list of `≤ 2` touched block IDs. -/
def bgMergeOnceM (thr : ℕ) (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α × List ℕ) := do
  match ← btMinM st.pairPQ with
  | none => pure (st, [])
  | some (⟨v, idL⟩, idR) =>
    if v < thr then
      match ← btLookupM idL st.idInfo, ← btLookupM idR st.idInfo with
      | some (kL, sL), some (kR, sR) =>
        let st' ← rawMergeBlocksM kL idL sL kR idR sR st
        pure (st', [idL, idR])
      | _, _ => pure (st, [])
    else
      pure (st, [])

/-- Exact specification of `bgMergeOnceM`. -/
theorem bgMergeOnceM_spec {st : DynPartition1D α} (h : st.StructValid) (thr : ℕ) :
    let (st', touched) := (bgMergeOnceM thr st).ret
    st'.StructValid ∧
    st'.elemTree = st.elemTree ∧
    st'.growing = st.growing ∧
    st'.lastChangeN = st.lastChangeN ∧
    touched.length ≤ 2 ∧
    (∀ id, id ∉ touched →
      (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
    (badPairCount thr st.blockSizes = 0 → st' = st ∧ touched = []) ∧
    (0 < badPairCount thr st.blockSizes →
      ∃ i, ∃ hi : i + 1 < st.blocks.length,
        st.blockSizes[i]'(by simp [DynPartition1D.blockSizes_eq]; omega) < thr ∧
        st.blockSizes[i + 1]'(by simp [DynPartition1D.blockSizes_eq]; omega) < thr ∧
        st'.blockSizes = listMergeAt st.blockSizes i) ∧
    (bgMergeOnceM thr st).time ≤ 400 * (Nat.log 2 (st.size + 2) + 1) := by
  have hpp_sz : st.pairPQ.size ≤ st.size := h.pairPQ_size_le
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hmin := btMinM_spec h.pairPQ_wf
  have hmpq := h.min_pairPQ_spec thr
  cases hmin_eq : st.pairPQ.min? with
  | none =>
    have hb0 : badPairCount thr st.blockSizes = 0 := hmpq.2.1 hmin_eq
    have hm_ret : (bgMergeOnceM thr st).ret = (st, []) := by
      simp [bgMergeOnceM, hmin.1, hmin_eq]
    rw [hm_ret]; dsimp only
    refine ⟨h, rfl, rfl, rfl, by simp, fun _ _ ↦ ⟨Iff.rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩,
      fun hpos ↦ by omega, ?_⟩
    simp only [bgMergeOnceM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, add_zero]
    have hl : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have t1 := hmin.2; omega
  | some p =>
    rcases p with ⟨⟨v, idL⟩, idR⟩
    by_cases hlt : v < thr
    · obtain ⟨i, hi, hidL, hidR, hsi, hsi1⟩ := hmpq.2.2 ⟨⟨v, idL⟩, idR⟩ hmin_eq hlt
      have hi0 : i < st.blocks.length := by omega
      set kL := st.blocks[i].1
      set sL := (blockSlice st.elems st.blocks i).length
      set kR := st.blocks[i + 1].1
      set sR := (blockSlice st.elems st.blocks (i + 1)).length
      have hluL := btLookupM_spec h.idInfo_wf idL
      have hluR := btLookupM_spec h.idInfo_wf idR
      have hluL_eq : (btLookupM idL st.idInfo).ret = some (kL, sL) := by
        rw [hluL.1]
        exact (h.idInfo_spec idL kL sL).mpr ⟨i, hi0, by ext <;> [rfl; exact hidL], rfl⟩
      have hluR_eq : (btLookupM idR st.idInfo).ret = some (kR, sR) := by
        rw [hluR.1]
        exact (h.idInfo_spec idR kR sR).mpr ⟨i + 1, hi, by ext <;> [rfl; exact hidR], rfl⟩
      have hm := rawMergeBlocksM_spec h hi
      have hm_eq : rawMergeBlocksM kL idL sL kR idR sR st =
          rawMergeBlocksM st.blocks[i].1 st.blocks[i].2 (blockSlice st.elems st.blocks i).length
            st.blocks[i + 1].1 st.blocks[i + 1].2 (blockSlice st.elems st.blocks (i + 1)).length
            st := by simp [kL, kR, sL, sR, hidL, hidR]
      have hret : (bgMergeOnceM thr st).ret =
          ((rawMergeBlocksM st.blocks[i].1 st.blocks[i].2 (blockSlice st.elems st.blocks i).length
            st.blocks[i + 1].1 st.blocks[i + 1].2 (blockSlice st.elems st.blocks (i + 1)).length
            st).ret, [idL, idR]) := by
        simp only [bgMergeOnceM, TimeM.ret_bind, TimeM.ret_pure, hmin.1, hmin_eq, hlt, ↓reduceIte,
          hluL_eq, hluR_eq]
        rw [hm_eq]
      have hpos : 0 < badPairCount thr st.blockSizes := by
        by_contra h0
        have hb0 : badPairCount thr st.blockSizes = 0 := by omega
        exact (badPairCount_eq_zero_iff thr st.blockSizes).mp hb0 i
          (by simpa [DynPartition1D.blockSizes_eq] using hi) ⟨hsi, hsi1⟩
      have hmeta := rawMergeBlocksM_growing_lastChangeN st.blocks[i].1 st.blocks[i].2
        (blockSlice st.elems st.blocks i).length st.blocks[i + 1].1 st.blocks[i + 1].2
        (blockSlice st.elems st.blocks (i + 1)).length st
      rw [hret]; dsimp only
      refine ⟨hm.1, hm.2.1, hmeta.1, hmeta.2, by simp, ?_, fun hb0 ↦ by omega,
        fun _ ↦ ⟨i, hi, hsi, hsi1, hm.2.2.2.2.1⟩, ?_⟩
      · intro id hid_not
        have hneL : id ≠ idL := fun h0 ↦ hid_not (by simp [h0])
        have hneR : id ≠ idR := fun h0 ↦ hid_not (by simp [h0])
        have hact : id ∈ (rawMergeBlocksM st.blocks[i].1 st.blocks[i].2
            (blockSlice st.elems st.blocks i).length st.blocks[i + 1].1 st.blocks[i + 1].2
            (blockSlice st.elems st.blocks (i + 1)).length st).ret.activeIds ↔
            id ∈ st.activeIds := by
          rw [hm.2.2.2.2.2.1]
          constructor
          · intro hmem
            exact (List.eraseIdx_sublist st.activeIds (i + 1)).subset hmem
          · intro hmem
            obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
            have hlen_act : st.activeIds.length = st.blocks.length := by
              simp [DynPartition1D.activeIds_eq]
            have hji1 : j ≠ i + 1 := fun h0 ↦ hneR (by
              subst h0; simp only [DynPartition1D.activeIds_eq, List.getElem_map] at hjd
              rw [← hjd, hidR])
            have hlen_er : (st.activeIds.eraseIdx (i + 1)).length = st.activeIds.length - 1 :=
              List.length_eraseIdx_of_lt (by omega)
            by_cases hltj : j < i + 1
            · rw [List.mem_iff_getElem]
              refine ⟨j, by omega, ?_⟩
              rw [List.getElem_eraseIdx_of_lt (by omega) hltj, hjd]
            · rw [List.mem_iff_getElem]
              refine ⟨j - 1, by omega, ?_⟩
              rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
              simp only [show j - 1 + 1 = j by omega, hjd]
        refine ⟨hact, ?_⟩
        by_cases hmem : id ∈ st.activeIds
        · obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < st.blocks.length := by simpa [DynPartition1D.activeIds_eq] using hj
          have hbj : st.blocks[j].2 = id := by simpa [DynPartition1D.activeIds_eq] using hjd
          have hji : j ≠ i := fun h0 ↦ hneL (by subst h0; rw [← hbj, hidL])
          have hji1 : j ≠ i + 1 := fun h0 ↦ hneR (by subst h0; rw [← hbj, hidR])
          rw [← hbj]
          exact hm.2.2.2.2.2.2.1 j hj' hji hji1
        · have hnot1 : id ∉ (rawMergeBlocksM st.blocks[i].1 st.blocks[i].2
              (blockSlice st.elems st.blocks i).length st.blocks[i + 1].1 st.blocks[i + 1].2
              (blockSlice st.elems st.blocks (i + 1)).length st).ret.activeIds :=
            fun h1 ↦ hmem (hact.mp h1)
          rw [blockElems_eq_nil_of_notMem hnot1, blockElems_eq_nil_of_notMem hmem]
      · simp only [bgMergeOnceM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, hlt, ↓reduceIte,
          hluL_eq, hluR_eq, add_zero]
        rw [hm_eq]
        have hl1 : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have t1 := hmin.2; have t2 := hluL.2; have t3 := hluR.2; have t4 := hm.2.2.2.2.2.2.2
        omega
    · have hb0 : badPairCount thr st.blockSizes = 0 := hmpq.1 _ hmin_eq (not_lt.mp hlt)
      have hm_ret : (bgMergeOnceM thr st).ret = (st, []) := by
        simp [bgMergeOnceM, hmin.1, hmin_eq, hlt]
      rw [hm_ret]; dsimp only
      refine ⟨h, rfl, rfl, rfl, by simp, fun _ _ ↦ ⟨Iff.rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩,
        fun hpos ↦ by omega, ?_⟩
      simp only [bgMergeOnceM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, hlt, ↓reduceIte,
        add_zero]
      have hl : Nat.log 2 (st.pairPQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have t1 := hmin.2; omega

/-- One background split step: if the maximum block in `sizePQ` has size `> 2 * halfLim` (with
`1 ≤ halfLim`, so `s ≥ 3`), split via `rawSplitBlockM` and return the `≤ 2` touched IDs. -/
def bgSplitOnceM (halfLim : ℕ) (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α × List ℕ) := do
  match ← btMaxM st.sizePQ with
  | none => pure (st, [])
  | some (⟨s, id⟩, ()) =>
    if 2 * halfLim < s then
      match ← btLookupM id st.idInfo with
      | none => pure (st, [])
      | some (k, _) =>
        let (st', idNew) ← rawSplitBlockM k id s st
        pure (st', [id, idNew])
    else
      pure (st, [])

/-- Exact specification of `bgSplitOnceM`. -/
theorem bgSplitOnceM_spec {st : DynPartition1D α} (h : st.StructValid) {halfLim : ℕ}
    (hlim : 1 ≤ halfLim) :
    let (st', touched) := (bgSplitOnceM halfLim st).ret
    st'.StructValid ∧
    st'.elemTree = st.elemTree ∧
    st'.growing = st.growing ∧
    st'.lastChangeN = st.lastChangeN ∧
    touched.length ≤ 2 ∧
    (∀ id, id ∉ touched →
      (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
    (largeBlockCount halfLim st.blockSizes = 0 → st' = st ∧ touched = []) ∧
    (0 < largeBlockCount halfLim st.blockSizes →
      ∃ i, ∃ hi : i < st.blocks.length,
        2 * halfLim < st.blockSizes[i]'(by simpa [DynPartition1D.blockSizes_eq] using hi) ∧
        st'.blockSizes = listSplitAt st.blockSizes i) ∧
    (bgSplitOnceM halfLim st).time ≤ 480 * (Nat.log 2 (st.size + 2) + 1) := by
  have hsp_sz : st.sizePQ.size ≤ st.size := h.sizePQ_size_le
  have hid_sz : st.idInfo.size ≤ st.size := h.idInfo_size_le
  have hmax := btMaxM_spec h.sizePQ_wf
  have hmsq := h.max_sizePQ_spec halfLim
  cases hmax_eq : st.sizePQ.max? with
  | none =>
    have hl0 : largeBlockCount halfLim st.blockSizes = 0 := hmsq.2.1 hmax_eq
    have hm_ret : (bgSplitOnceM halfLim st).ret = (st, []) := by
      simp [bgSplitOnceM, hmax.1, hmax_eq]
    rw [hm_ret]; dsimp only
    refine ⟨h, rfl, rfl, rfl, by simp, fun _ _ ↦ ⟨Iff.rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩,
      fun hpos ↦ by omega, ?_⟩
    simp only [bgSplitOnceM, TimeM.time_bind, TimeM.time_pure, hmax.1, hmax_eq, add_zero]
    have hl : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by omega)
    have t1 := hmax.2; omega
  | some p =>
    rcases p with ⟨⟨s, id⟩, ⟨⟩⟩
    by_cases hgt : 2 * halfLim < s
    · obtain ⟨i, hi, hid, hsl, hbig⟩ := hmsq.2.2 ⟨⟨s, id⟩, ()⟩ hmax_eq hgt
      have hs2 : 2 ≤ (blockSlice st.elems st.blocks i).length := by
        have hbig' : 2 * halfLim < (blockSlice st.elems st.blocks i).length := by
          simpa [DynPartition1D.blockSizes_eq] using hbig
        omega
      set k := st.blocks[i].1
      have hlu := btLookupM_spec h.idInfo_wf id
      have hlu_eq : (btLookupM id st.idInfo).ret = some (k, s) := by
        rw [hlu.1]
        exact (h.idInfo_spec id k s).mpr ⟨i, hi, by ext <;> [rfl; exact hid], hsl.symm⟩
      have hsp := rawSplitBlockM_spec h hi hs2
      have hsp_eq : rawSplitBlockM k id s st =
          rawSplitBlockM st.blocks[i].1 st.blocks[i].2
            (blockSlice st.elems st.blocks i).length st := by simp [k, hid, hsl]
      set rpair := (rawSplitBlockM st.blocks[i].1 st.blocks[i].2
        (blockSlice st.elems st.blocks i).length st).ret
      have hret : (bgSplitOnceM halfLim st).ret = (rpair.1, [id, rpair.2]) := by
        simp only [bgSplitOnceM, TimeM.ret_bind, TimeM.ret_pure, hmax.1, hmax_eq, hgt, ↓reduceIte,
          hlu_eq]
        rw [hsp_eq]
      have hpos : 0 < largeBlockCount halfLim st.blockSizes := by
        by_contra h0
        have hl0 : largeBlockCount halfLim st.blockSizes = 0 := by omega
        have hle := (largeBlockCount_eq_zero_iff halfLim st.blockSizes).mp hl0 _
          (List.getElem_mem (by simpa [DynPartition1D.blockSizes_eq] using hi))
        omega
      have hmeta := rawSplitBlockM_growing_lastChangeN st.blocks[i].1 st.blocks[i].2
        (blockSlice st.elems st.blocks i).length st
      rw [hret]; dsimp only
      refine ⟨hsp.1, hsp.2.1, hmeta.1, hmeta.2, by simp, ?_, fun hl0 ↦ by omega,
        fun _ ↦ ⟨i, hi, hbig, hsp.2.2.2.2.1⟩, ?_⟩
      · intro id' hid_not
        have hne1 : id' ≠ id := fun h0 ↦ hid_not (by simp [h0])
        have hne2 : id' ≠ st.nextId := by
          have hr2 : rpair.2 = st.nextId := hsp.2.2.1
          intro h0; exact hid_not (by simp [h0, hr2])
        have hact : id' ∈ rpair.1.activeIds ↔ id' ∈ st.activeIds := by
          rw [hsp.2.2.2.2.2.1]
          have hle_len : i + 1 ≤ st.activeIds.length := by
            simp only [DynPartition1D.activeIds_eq, List.length_map]; omega
          rw [List.mem_insertIdx hle_len]
          simp [hne2]
        refine ⟨hact, ?_⟩
        by_cases hmem : id' ∈ st.activeIds
        · obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < st.blocks.length := by simpa [DynPartition1D.activeIds_eq] using hj
          have hbj : st.blocks[j].2 = id' := by simpa [DynPartition1D.activeIds_eq] using hjd
          have hji : j ≠ i := fun h0 ↦ hne1 (by subst h0; rw [← hbj, hid])
          rw [← hbj]
          exact hsp.2.2.2.2.2.2.1 j hj' hji
        · have hnot1 : id' ∉ rpair.1.activeIds := fun h1 ↦ hmem (hact.mp h1)
          rw [blockElems_eq_nil_of_notMem hnot1, blockElems_eq_nil_of_notMem hmem]
      · simp only [bgSplitOnceM, TimeM.time_bind, TimeM.time_pure, hmax.1, hmax_eq, hgt, ↓reduceIte,
          hlu_eq, add_zero]
        rw [hsp_eq]
        have hl1 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by omega)
        have t1 := hmax.2; have t2 := hlu.2; have t3 := hsp.2.2.2.2.2.2.2; omega
    · have hl0 : largeBlockCount halfLim st.blockSizes = 0 := hmsq.1 _ hmax_eq (not_lt.mp hgt)
      have hm_ret : (bgSplitOnceM halfLim st).ret = (st, []) := by
        simp [bgSplitOnceM, hmax.1, hmax_eq, hgt]
      rw [hm_ret]; dsimp only
      refine ⟨h, rfl, rfl, rfl, by simp, fun _ _ ↦ ⟨Iff.rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩,
        fun hpos ↦ by omega, ?_⟩
      simp only [bgSplitOnceM, TimeM.time_bind, TimeM.time_pure, hmax.1, hmax_eq, hgt, ↓reduceIte,
        add_zero]
      have hl : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by omega)
      have t1 := hmax.2; omega

/-- Execute `k` background merge steps with threshold `g`, collecting all `≤ 2 * k` touched IDs. -/
def bgMergeManyM : ℕ → ℕ → DynPartition1D α → TimeM ℕ (DynPartition1D α × List ℕ)
  | 0, _, st => pure (st, [])
  | k + 1, g, st => do
    let (st1, t1) ← bgMergeOnceM g st
    let (st2, t2) ← bgMergeManyM k g st1
    pure (st2, t1 ++ t2)

/-- Exact specification of `bgMergeManyM k g st`. -/
theorem bgMergeManyM_spec {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) {st : DynPartition1D α} (_h : st.StructValid),
      (∀ x ∈ st.blockSizes, 1 ≤ x) →
      badPairCount (g - 1) st.blockSizes = 0 →
      (∀ x ∈ st.blockSizes, x ≤ 2 * g) →
      let (st', touched) := (bgMergeManyM k g st).ret
      st'.StructValid ∧
      st'.elemTree = st.elemTree ∧
      st'.growing = st.growing ∧
      st'.lastChangeN = st.lastChangeN ∧
      touched.length ≤ 2 * k ∧
      (∀ id, id ∉ touched →
        (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
      (∀ x ∈ st'.blockSizes, 1 ≤ x) ∧
      badPairCount (g - 1) st'.blockSizes = 0 ∧
      (∀ x ∈ st'.blockSizes, x ≤ 2 * g) ∧
      (badPairCount g st'.blockSizes = 0 ∨
        badPairCount g st'.blockSizes + k ≤ badPairCount g st.blockSizes) ∧
      (bgMergeManyM k g st).time ≤ k * 400 * (Nat.log 2 (st.size + 2) + 1)
  | 0, st, h, hpos, hcore, hup => by
    simp only [bgMergeManyM, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨h, trivial, trivial, trivial, by simp, fun _ _ ↦ ⟨trivial, trivial⟩, hpos, hcore, hup,
      Or.inr (by simp), by simp⟩
  | k + 1, st, h, hpos, hcore, hup => by
    have h1 := bgMergeOnceM_spec h g
    set r1 := (bgMergeOnceM g st).ret
    dsimp only at h1
    have hsz1 : r1.1.size = st.size := by simp [DynPartition1D.size_eq, h1.2.1]
    have hstep_inv : (∀ x ∈ r1.1.blockSizes, 1 ≤ x) ∧
        badPairCount (g - 1) r1.1.blockSizes = 0 ∧
        (∀ x ∈ r1.1.blockSizes, x ≤ 2 * g) ∧
        (badPairCount g r1.1.blockSizes = 0 ∨
          badPairCount g r1.1.blockSizes + 1 ≤ badPairCount g st.blockSizes) := by
      by_cases hb0 : badPairCount g st.blockSizes = 0
      · have heq := (h1.2.2.2.2.2.2.1 hb0).1
        rw [heq]; exact ⟨hpos, hcore, hup, Or.inl hb0⟩
      · obtain ⟨i, hi, hsi, hsi1, hbl_eq⟩ := h1.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hb0)
        have hi' : i + 1 < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
        have hcore_i : ¬(st.blockSizes[i]'(by omega) < g - 1 ∧ st.blockSizes[i + 1]'hi' < g - 1) :=
          (badPairCount_eq_zero_iff (g - 1) st.blockSizes).mp hcore i hi'
        have h1_i : 1 ≤ st.blockSizes[i]'(by omega) := hpos _ (List.getElem_mem (by omega))
        have h1_i1 : 1 ≤ st.blockSizes[i + 1]'hi' := hpos _ (List.getElem_mem hi')
        have hm := listMergeAt_spec hi' ⟨hsi, hsi1⟩ (by omega) hpos
        rw [hbl_eq]
        refine ⟨hm.1, ?_, hm.2.1 (2 * g) hup le_rfl, Or.inr hm.2.2.2.1⟩
        have := hm.2.2.1 (g - 1) (by omega); omega
    have h2 := bgMergeManyM_spec hg k h1.1 hstep_inv.1 hstep_inv.2.1 hstep_inv.2.2.1
    set r2 := (bgMergeManyM k g r1.1).ret
    dsimp only at h2
    have hret : (bgMergeManyM (k + 1) g st).ret = (r2.1, r1.2 ++ r2.2) := by
      simp [bgMergeManyM, r1, r2]
    rw [hret]; dsimp only
    refine ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
      by rw [List.length_append]; have := h1.2.2.2.2.1; have := h2.2.2.2.2.1; omega, ?_,
      h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro id hnot
      have hnot1 : id ∉ r1.2 := fun hm ↦ hnot (List.mem_append_left _ hm)
      have hnot2 : id ∉ r2.2 := fun hm ↦ hnot (List.mem_append_right _ hm)
      have p1 := h1.2.2.2.2.2.1 id hnot1
      have p2 := h2.2.2.2.2.2.1 id hnot2
      exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
    · rcases h2.2.2.2.2.2.2.2.2.2.1 with h0 | hle2
      · exact Or.inl h0
      · rcases hstep_inv.2.2.2 with h0' | hle1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · simp only [bgMergeManyM, TimeM.time_bind, TimeM.time_pure, add_zero]
      change (bgMergeOnceM g st).time + (bgMergeManyM k g r1.1).time ≤
        (k + 1) * 400 * (Nat.log 2 (st.size + 2) + 1)
      have t1 := h1.2.2.2.2.2.2.2.2
      have t2 := hsz1 ▸ h2.2.2.2.2.2.2.2.2.2.2
      have : (k + 1) * 400 * (Nat.log 2 (st.size + 2) + 1) =
          k * 400 * (Nat.log 2 (st.size + 2) + 1) + 400 * (Nat.log 2 (st.size + 2) + 1) := by ring
      omega

/-- Execute `k` background split steps with threshold `2 * g`, collecting all `≤ 2 * k` touched
IDs. -/
def bgSplitManyM : ℕ → ℕ → DynPartition1D α → TimeM ℕ (DynPartition1D α × List ℕ)
  | 0, _, st => pure (st, [])
  | k + 1, g, st => do
    let (st1, t1) ← bgSplitOnceM g st
    let (st2, t2) ← bgSplitManyM k g st1
    pure (st2, t1 ++ t2)

/-- Exact specification of `bgSplitManyM k g st`. -/
theorem bgSplitManyM_spec {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) {st : DynPartition1D α} (_h : st.StructValid),
      (∀ x ∈ st.blockSizes, 1 ≤ x) →
      badPairCount g st.blockSizes = 0 →
      (∀ x ∈ st.blockSizes, x ≤ 2 * g + 2) →
      let (st', touched) := (bgSplitManyM k g st).ret
      st'.StructValid ∧
      st'.elemTree = st.elemTree ∧
      st'.growing = st.growing ∧
      st'.lastChangeN = st.lastChangeN ∧
      touched.length ≤ 2 * k ∧
      (∀ id, id ∉ touched →
        (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
      (∀ x ∈ st'.blockSizes, 1 ≤ x) ∧
      badPairCount g st'.blockSizes = 0 ∧
      (∀ x ∈ st'.blockSizes, x ≤ 2 * g + 2) ∧
      (largeBlockCount g st'.blockSizes = 0 ∨
        largeBlockCount g st'.blockSizes + k ≤ largeBlockCount g st.blockSizes) ∧
      (bgSplitManyM k g st).time ≤ k * 480 * (Nat.log 2 (st.size + 2) + 1)
  | 0, st, h, hpos, hcore, hup => by
    simp only [bgSplitManyM, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨h, trivial, trivial, trivial, by simp, fun _ _ ↦ ⟨trivial, trivial⟩, hpos, hcore, hup,
      Or.inr (by simp), by simp⟩
  | k + 1, st, h, hpos, hcore, hup => by
    have h1 := bgSplitOnceM_spec h (by omega : 1 ≤ g)
    set r1 := (bgSplitOnceM g st).ret
    dsimp only at h1
    have hsz1 : r1.1.size = st.size := by simp [DynPartition1D.size_eq, h1.2.1]
    have hstep_inv : (∀ x ∈ r1.1.blockSizes, 1 ≤ x) ∧
        badPairCount g r1.1.blockSizes = 0 ∧
        (∀ x ∈ r1.1.blockSizes, x ≤ 2 * g + 2) ∧
        (largeBlockCount g r1.1.blockSizes = 0 ∨
          largeBlockCount g r1.1.blockSizes + 1 ≤ largeBlockCount g st.blockSizes) := by
      by_cases hl0 : largeBlockCount g st.blockSizes = 0
      · have heq := (h1.2.2.2.2.2.2.1 hl0).1
        rw [heq]; exact ⟨hpos, hcore, hup, Or.inl hl0⟩
      · obtain ⟨i, hi, hbig, hbl_eq⟩ := h1.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hl0)
        have hi' : i < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
        have hmax_i : st.blockSizes[i]'hi' ≤ 2 * g + 2 := hup _ (List.getElem_mem hi')
        have hsp := listSplitAt_spec hg hi' hbig hmax_i hpos
        rw [hbl_eq]
        refine ⟨hsp.1, ?_, ?_, Or.inr (by have := hsp.2.2.2; omega)⟩
        · have := hsp.2.2.1 g le_rfl; omega
        · intro x hx
          have hfold_le : ∀ (ys : List ℕ), (∀ y ∈ ys, y ≤ 2 * g + 2) →
              ys.foldr max 0 ≤ 2 * g + 2 := by
            intro ys
            induction ys with
            | nil => intro _; simp
            | cons z zs ihz =>
              intro hy
              simp only [List.foldr_cons]
              exact max_le (hy z List.mem_cons_self)
                (ihz fun y h' ↦ hy y (List.mem_cons_of_mem z h'))
          have ha := hsp.2.1 x hx
          have hb := hfold_le st.blockSizes hup
          omega
    have h2 := bgSplitManyM_spec hg k h1.1 hstep_inv.1 hstep_inv.2.1 hstep_inv.2.2.1
    set r2 := (bgSplitManyM k g r1.1).ret
    dsimp only at h2
    have hret : (bgSplitManyM (k + 1) g st).ret = (r2.1, r1.2 ++ r2.2) := by
      simp [bgSplitManyM, r1, r2]
    rw [hret]; dsimp only
    refine ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
      by rw [List.length_append]; have := h1.2.2.2.2.1; have := h2.2.2.2.2.1; omega, ?_,
      h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro id hnot
      have hnot1 : id ∉ r1.2 := fun hm ↦ hnot (List.mem_append_left _ hm)
      have hnot2 : id ∉ r2.2 := fun hm ↦ hnot (List.mem_append_right _ hm)
      have p1 := h1.2.2.2.2.2.1 id hnot1
      have p2 := h2.2.2.2.2.2.1 id hnot2
      exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
    · rcases h2.2.2.2.2.2.2.2.2.2.1 with h0 | hle2
      · exact Or.inl h0
      · rcases hstep_inv.2.2.2 with h0' | hle1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · simp only [bgSplitManyM, TimeM.time_bind, TimeM.time_pure, add_zero]
      change (bgSplitOnceM g st).time + (bgSplitManyM k g r1.1).time ≤
        (k + 1) * 480 * (Nat.log 2 (st.size + 2) + 1)
      have t1 := h1.2.2.2.2.2.2.2.2
      have t2 := hsz1 ▸ h2.2.2.2.2.2.2.2.2.2.2
      have : (k + 1) * 480 * (Nat.log 2 (st.size + 2) + 1) =
          k * 480 * (Nat.log 2 (st.size + 2) + 1) + 480 * (Nat.log 2 (st.size + 2) + 1) := by ring
      omega

end Dyn1D

end Papers.arxiv_2007_08123
