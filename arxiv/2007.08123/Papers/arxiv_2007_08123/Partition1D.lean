module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DBg
import Mathlib.Tactic.Linarith

/-!
# Dynamic One-Dimensional Partition (Lemma 8 / `lem:1d`)

This module implements `DynPartition1D.insertM` and `DynPartition1D.deleteM` using the `O(log n)`
primitives and background rebalancing steps from `Partition1DBg.lean`, and proves
**Lemma 8 (`lem:1d`, `main.tex:201-205`)** of David Eppstein's *Dynamic Products of Ranks*
(`arXiv:2007.08123`).

## Main definitions

* `DynPartition1D.insertM`, `DynPartition1D.deleteM`: `O(log n)` worst-case dynamic updates
  modifying at most `15` (`O(1)`) blocks per update.

## Main results

* `DynPartition1D.insertM_spec`, `DynPartition1D.deleteM_spec`
* `lem_1d`: **Lemma 8 (`lem:1d`, `main.tex:201-205`)**.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section Dyn1DMain

variable {α : Type} [LinearOrder α]

/-- Dynamic insertion into the 1D partition for target function `f`:
1. Insert `x` into its contiguous block via `rawInsertElemM`.
2. Update `(growing, lastChangeN)` if `blockTarget f` strictly increased.
3. Immediately split the modified block if it exceeded the current upper limit.
4. Perform `6` background merges (if growing) or `6` background splits (if shrinking).
Returns `(st', touchedIds)` with `touchedIds.length ≤ 15`. -/
noncomputable def DynPartition1D.insertM (f : ℝ → ℝ) (x : α) (st : DynPartition1D α) :
    TimeM ℕ (DynPartition1D α × List ℕ) := do
  let n0 := st.size
  let g0 := blockTarget f n0
  let g1 := blockTarget f (n0 + 1)
  let (st1, idMod) ← rawInsertElemM x st
  let growing' := if g0 < g1 then true else st.growing
  let lastChangeN' := if g0 < g1 then n0 + 1 else st.lastChangeN
  let st2 := { st1 with growing := growing', lastChangeN := lastChangeN' }
  let halfLim := if growing' then g1 else g1 + 1
  let (st3, tSplit) ← bgSplitOnceM halfLim st2
  let (st4, tBg) ← (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3)
  pure (st4, idMod :: (tSplit ++ tBg))

/-- Dynamic deletion from the 1D partition for target function `f`:
1. Delete `x` from its contiguous block via `rawDeleteElemM`.
2. Update `(growing, lastChangeN)` if `blockTarget f` strictly decreased.
3. Immediately merge a `< thr` consecutive pair if one was created.
4. Perform `6` background merges (if growing) or `6` background splits (if shrinking).
Returns `(st', touchedIds)` with `touchedIds.length ≤ 15`. -/
noncomputable def DynPartition1D.deleteM (f : ℝ → ℝ) (x : α) (st : DynPartition1D α) :
    TimeM ℕ (DynPartition1D α × List ℕ) := do
  let n0 := st.size
  let g0 := blockTarget f n0
  let g1 := blockTarget f (n0 - 1)
  let (st1, idMod, _) ← rawDeleteElemM x st
  let growing' := if g1 < g0 then false else st.growing
  let lastChangeN' := if g1 < g0 then n0 - 1 else st.lastChangeN
  let st2 := { st1 with growing := growing', lastChangeN := lastChangeN' }
  let thr := if growing' then g1 - 1 else g1
  let (st3, tMerge) ← bgMergeOnceM thr st2
  let (st4, tBg) ← (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3)
  pure (st4, idMod :: (tMerge ++ tBg))

/-- Helper: updating only `growing` and `lastChangeN` preserves `StructValid` and all tree data. -/
private theorem structValid_with_mode {st : DynPartition1D α} (h : st.StructValid)
    (gr : Bool) (lcn : ℕ) :
    ({ st with growing := gr, lastChangeN := lcn } : DynPartition1D α).StructValid :=
  { elem_wf := h.elem_wf
    block_wf := h.block_wf
    idInfo_wf := h.idInfo_wf
    sizePQ_wf := h.sizePQ_wf
    pairPQ_wf := h.pairPQ_wf
    block_keys_sub := h.block_keys_sub
    head_eq := h.head_eq
    ids_nodup := h.ids_nodup
    ids_lt_next := h.ids_lt_next
    idInfo_spec := h.idInfo_spec
    sizePQ_spec := h.sizePQ_spec
    pairPQ_spec := h.pairPQ_spec }

/-- Exact specification of `DynPartition1D.insertM`: preserves `Valid f`, inserts `x`, touches
`≤ 15` blocks (every other ID preserves `activeIds` membership and `blockElems`), and runs in
`≤ 7400 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem DynPartition1D.insertM_spec {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x)
    {st : DynPartition1D α} (h : st.Valid f) {x : α} (hx : x ∉ st.elems) :
    let (st', touched) := (st.insertM f x).ret
    st'.Valid f ∧
    st'.size = st.size + 1 ∧
    (∀ y, y ∈ st'.elems ↔ y = x ∨ y ∈ st.elems) ∧
    touched.length ≤ 15 ∧
    (∀ id, id ∉ touched →
      (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
    (st.insertM f x).time ≤ 7400 * (Nat.log 2 (st.size + 2) + 1) := by
  obtain ⟨hsv, hinv⟩ := h
  set n0 := st.size
  set g0 := blockTarget f n0
  set g1 := blockTarget f (n0 + 1)
  have hsum0 : st.blockSizes.sum = n0 := hsv.blockSizes_sum
  have hg0_ge2 : 2 ≤ g0 := le_max_left 2 _
  have hg1_ge2 : 2 ≤ g1 := le_max_left 2 _
  have hstep := blockTarget_step_le_one hconc hf0 hfpos n0
  have hraw := rawInsertElemM_spec hsv hx
  dsimp only at hraw
  set st1 := (rawInsertElemM x st).ret.1
  set idMod := (rawInsertElemM x st).ret.2
  have hsv1 : st1.StructValid := hraw.1
  have hsz1 : st1.size = n0 + 1 := hraw.2.1
  have hsum1 : st1.blockSizes.sum = n0 + 1 := by rw [hsv1.blockSizes_sum, hsz1]
  set growing' := if g0 < g1 then true else st.growing
  set lastChangeN' := if g0 < g1 then n0 + 1 else st.lastChangeN
  set st2 : DynPartition1D α := { st1 with growing := growing', lastChangeN := lastChangeN' }
  have hsv2 : st2.StructValid := structValid_with_mode hsv1 growing' lastChangeN'
  set halfLim := if growing' then g1 else g1 + 1
  have hhl_ge2 : 2 ≤ halfLim := by simp only [halfLim]; split_ifs <;> omega
  have hsp := bgSplitOnceM_spec hsv2 (by omega : 1 ≤ halfLim)
  dsimp only at hsp
  set st3 := (bgSplitOnceM halfLim st2).ret.1
  set tSplit := (bgSplitOnceM halfLim st2).ret.2
  have hsz3 : st3.size = n0 + 1 := by rw [DynPartition1D.size_eq, hsp.2.1]; exact hsz1
  have hsum3 : st3.blockSizes.sum = n0 + 1 := by rw [hsp.1.blockSizes_sum, hsz3]
  -- Helper: untouched IDs after rawInsertElemM.
  have huntouch1 : ∀ id, id ≠ idMod →
      (id ∈ st1.activeIds ↔ id ∈ st.activeIds) ∧ st1.blockElems id = st.blockElems id := by
    intro id hne
    by_cases h0 : st.size = 0
    · have hcase := hraw.2.2.2.1
      simp only [h0, ↓reduceIte] at hcase
      have hbl0 : st.blocks = [] := by
        apply List.eq_nil_of_length_eq_zero
        have : st.blockTree.size ≤ st.size := hsv.blockCount_le_size
        simp only [DynPartition1D.blocks_eq, BTree.length_toList]; omega
      have hid1_eq : st1.activeIds = [idMod] := by
        simpa [st1, hcase.2.1] using rawInsertElemM_activeIds_of_zero hsv h0 x
      have hact0 : st.activeIds = [] := by simp [DynPartition1D.activeIds_eq, hbl0]
      have hact : id ∈ st1.activeIds ↔ id ∈ st.activeIds := by simp [hid1_eq, hact0, hne]
      have hnot1 : id ∉ st1.activeIds := by simp [hid1_eq, hne]
      have hnot0 : id ∉ st.activeIds := by simp [hact0]
      exact ⟨hact, by rw [blockElems_eq_nil_of_notMem hnot1, blockElems_eq_nil_of_notMem hnot0]⟩
    · have hcase := hraw.2.2.2.1
      simp only [h0, ↓reduceIte] at hcase
      obtain ⟨i, hi, hid_i, _, hunt, _, hact_eq⟩ := hcase
      refine ⟨by rw [hact_eq], ?_⟩
      by_cases hmem : id ∈ st.activeIds
      · obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
        have hj' : j < st.blocks.length := by simpa [DynPartition1D.activeIds_eq] using hj
        have hbj : st.blocks[j].2 = id := by simpa [DynPartition1D.activeIds_eq] using hjd
        have hji : j ≠ i := fun h1 ↦ hne (by subst h1; rw [← hbj, hid_i])
        rw [← hbj]
        exact hunt j hj' hji
      · have hnot1 : id ∉ st1.activeIds := by rw [hact_eq]; exact hmem
        rw [blockElems_eq_nil_of_notMem hnot1, blockElems_eq_nil_of_notMem hmem]
  -- Block-size properties of st1 (= st2).
  have hst1_pos : ∀ s ∈ st1.blockSizes, 1 ≤ s := by
    by_cases h0 : st.size = 0
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      rw [hcase.1]; simp
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      obtain ⟨i, hi, _, hset, _⟩ := hcase
      rw [hset]; intro s hs
      obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_set] at hk
      by_cases hki : k = i
      · subst hki; rw [← hks, List.getElem_set_self]; omega
      · rw [← hks, List.getElem_set_ne (Ne.symm hki)]; exact hinv.all_pos _ (List.getElem_mem hk)
  have hst1_bad_le : ∀ m, badPairCount m st1.blockSizes ≤ badPairCount m st.blockSizes := by
    intro m
    by_cases h0 : st.size = 0
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      rw [hcase.1, (badPairCount_eq_zero_iff m [1]).mpr (fun i hi ↦ by simp at hi)]
      exact Nat.zero_le _
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      obtain ⟨i, hi, _, hset, _⟩ := hcase
      rw [hset]
      exact badPairCount_set_ge m st.blockSizes i _
        (by simpa [DynPartition1D.blockSizes_eq] using hi) (by omega)
  have hst1_large_le : ∀ g, 1 ≤ g →
      largeBlockCount g st1.blockSizes ≤ largeBlockCount g st.blockSizes + 1 := by
    intro g hg
    by_cases h0 : st.size = 0
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      rw [hcase.1, (largeBlockCount_eq_zero_iff g [1]).mpr (fun x hx ↦ by simp at hx; omega)]
      exact Nat.zero_le _
    · have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      obtain ⟨i, hi, _, hset, _⟩ := hcase
      rw [hset]; exact largeBlockCount_set_le_succ g st.blockSizes i _
  -- Check upper limit M = 2 * halfLim holds BEFORE st1 (i.e. on st.blockSizes)!
  have hst_le_lim : ∀ s ∈ st.blockSizes, s ≤ 2 * halfLim := by
    intro s hs
    have hmode := hinv.mode_inv
    dsimp only at hmode
    rw [hsum0] at hmode
    by_cases hinc : g0 < g1
    · have hgr' : growing' = true := by simp [growing', hinc]
      have hhl : halfLim = g1 := by simp [halfLim, hgr']
      rw [hhl]
      have hup := hinv.core_upper s hs
      rw [hsum0] at hup
      omega
    · have hge_eq : g1 = g0 := by omega
      have hgr' : growing' = st.growing := by simp [growing', hinc]
      cases hg_cur : st.growing with
      | true =>
        simp only [hg_cur, ↓reduceIte] at hmode hgr'
        have hhl : halfLim = g1 := by simp [halfLim, hgr']
        have hle := (largeBlockCount_eq_zero_iff g0 st.blockSizes).mp hmode.1 s hs
        omega
      | false =>
        simp only [hg_cur] at hgr'
        have hhl : halfLim = g1 + 1 := by simp [halfLim, hgr']
        have hup := hinv.core_upper s hs
        rw [hsum0] at hup
        omega
  -- Consequently, after Step 3 (bgSplitOnceM halfLim st2), ALL blocks in st3 are ≤ 2 * halfLim,
  -- ≥ 1, and badPairCount m (for m ≤ halfLim) did not increase!
  have hst3_props : (∀ s ∈ st3.blockSizes, 1 ≤ s) ∧ (∀ s ∈ st3.blockSizes, s ≤ 2 * halfLim) ∧
      (∀ m, m ≤ halfLim → badPairCount m st3.blockSizes ≤ badPairCount m st.blockSizes) ∧
      largeBlockCount g1 st3.blockSizes ≤ largeBlockCount g1 st.blockSizes + 1 := by
    by_cases hl0 : largeBlockCount halfLim st2.blockSizes = 0
    · have heq := (hsp.2.2.2.2.2.2.1 hl0).1
      rw [heq]
      refine ⟨hst1_pos, (largeBlockCount_eq_zero_iff halfLim st2.blockSizes).mp hl0,
        fun m _ ↦ hst1_bad_le m, hst1_large_le g1 (by omega)⟩
    · obtain ⟨j, hj, hbig, hbl_eq⟩ := hsp.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hl0)
      have hj' : j < st2.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hj
      have h0 : st.size ≠ 0 := by
        intro hsz0
        have hcase := hraw.2.2.2.1; simp only [hsz0, ↓reduceIte] at hcase
        have hbl2 : st2.blockSizes = [1] := hcase.1
        rw [hbl2, (largeBlockCount_eq_zero_iff halfLim [1]).mpr (fun x hx ↦ by
          simp at hx; omega)] at hl0
        exact hl0 rfl
      have hcase := hraw.2.2.2.1; simp only [h0, ↓reduceIte] at hcase
      obtain ⟨i, hi, _, hset, _⟩ := hcase
      have hi' : i < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
      have hbl2_eq : st2.blockSizes = st.blockSizes.set i (st.blockSizes[i]'hi' + 1) := hset
      have hall_le : ∀ x ∈ st3.blockSizes, x ≤ 2 * halfLim := by
        rw [hbl_eq, hbl2_eq]
        exact all_le_after_inc_split (by omega : 2 ≤ 2 * halfLim) hst_le_lim hi'
          (by rw [← hbl2_eq]; exact hj') (by simpa [hbl2_eq] using hbig)
      have hmax_j : st2.blockSizes[j]'hj' ≤ 2 * halfLim + 2 := by
        have h1 : ∀ x ∈ st2.blockSizes, x ≤ 2 * halfLim + 1 := by
          rw [hbl2_eq]; intro x hx
          obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
          rw [List.length_set] at hk
          by_cases hki : k = i
          · subst hki; rw [← hkx, List.getElem_set_self]
            have := hst_le_lim _ (List.getElem_mem hi'); omega
          · rw [← hkx, List.getElem_set_ne (Ne.symm hki)]
            have := hst_le_lim _ (List.getElem_mem hk); omega
        have := h1 _ (List.getElem_mem hj'); omega
      have hsp_list := listSplitAt_spec (g := halfLim) (by omega : 2 ≤ halfLim) hj' hbig hmax_j
        hst1_pos
      refine ⟨hbl_eq ▸ hsp_list.1, hall_le, fun m hm ↦ ?_, ?_⟩
      · rw [hbl_eq]
        exact (hsp_list.2.2.1 m hm).trans (hst1_bad_le m)
      · -- Splitting a block > 2 * halfLim (≥ 2 * g1) into halves ≤ 2 * halfLim:
        -- st2[j] ≤ 2 * halfLim + 1, so both halves are ≤ halfLim + 1 ≤ 2 * g1.
        have hsz_j : st2.blockSizes[j]'hj' ≤ 2 * halfLim + 1 := by
          have h1 : ∀ x ∈ st2.blockSizes, x ≤ 2 * halfLim + 1 := by
            rw [hbl2_eq]; intro x hx
            obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
            rw [List.length_set] at hk
            by_cases hki : k = i
            · subst hki; rw [← hkx, List.getElem_set_self]
              have := hst_le_lim _ (List.getElem_mem hi'); omega
            · rw [← hkx, List.getElem_set_ne (Ne.symm hki)]
              have := hst_le_lim _ (List.getElem_mem hk); omega
          exact h1 _ (List.getElem_mem hj')
        have hhl_le : halfLim ≤ g1 + 1 := by simp only [halfLim]; split_ifs <;> omega
        have hhl_ge : g1 ≤ halfLim := by simp only [halfLim]; split_ifs <;> omega
        have hdrop_g1 := largeBlockCount_listSplitAt_le g1 st2.blockSizes j hj' (by omega)
          (by omega)
        rw [hbl_eq]
        exact hdrop_g1.trans (hst1_large_le g1 (by omega))
  -- Now execute Step 4 (6 background merges if growing', else 6 background splits)!
  have hlog_step : Nat.log 2 (n0 + 1 + 2) ≤ Nat.log 2 (n0 + 2) + 1 := by
    have hle : n0 + 1 + 2 ≤ (n0 + 2) * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    exact h1
  by_cases hgr : growing' = true
  · -- Growing branch: bgMergeManyM 6 g1 st3.
    have hhl : halfLim = g1 := by simp [halfLim, hgr]
    have hst3_up : ∀ s ∈ st3.blockSizes, s ≤ 2 * g1 := by simpa [hhl] using hst3_props.2.1
    have hst3_core : badPairCount (g1 - 1) st3.blockSizes = 0 := by
      have hbad_before : badPairCount (g1 - 1) st.blockSizes = 0 := by
        by_cases hinc : g0 < g1
        · have hg1_eq : g1 = g0 + 1 := by omega
          have h0 := badPairCount_zero_before_increase hconc hf0 hfpos hinv
            (by simpa [hsum0] using hinc)
          simpa [hsum0, hg1_eq] using h0
        · have hg1_eq : g1 = g0 := by omega
          simpa [hsum0, hg1_eq] using hinv.core_lower
      have hle := hst3_props.2.2.1 (g1 - 1) (by omega)
      omega
    have hbg := bgMergeManyM_spec hg1_ge2 6 hsp.1 hst3_props.1 hst3_core hst3_up
    dsimp only at hbg
    set st4 := (bgMergeManyM 6 g1 st3).ret.1
    set tBg := (bgMergeManyM 6 g1 st3).ret.2
    have hsz4 : st4.size = n0 + 1 := by rw [DynPartition1D.size_eq, hbg.2.1]; exact hsz3
    have hsum4 : st4.blockSizes.sum = n0 + 1 := by rw [hbg.1.blockSizes_sum, hsz4]
    have hret : (st.insertM f x).ret = (st4, idMod :: (tSplit ++ tBg)) := by
      simp only [DynPartition1D.insertM, TimeM.ret_bind, TimeM.ret_pure, n0, g0, g1, st1, idMod,
        growing', lastChangeN', st2, halfLim, st3, tSplit, hgr, ↓reduceIte, st4, tBg]
    rw [hret]; dsimp only
    have hinv4 : BlockSizeInv f st4.blockSizes st4.growing st4.lastChangeN := by
      have hgr4 : st4.growing = true := by rw [hbg.2.2.1, hsp.2.2.1]; exact hgr
      have hlcn4 : st4.lastChangeN = lastChangeN' := by rw [hbg.2.2.2.1, hsp.2.2.2.1]
      have hg1_def : blockTarget f (n0 + 1) = g1 := rfl
      have hg0_def : blockTarget f n0 = g0 := rfl
      refine
        { all_pos := hbg.2.2.2.2.2.2.1
          core_upper := fun s hs ↦ by
            rw [hsum4, hg1_def]; have := hbg.2.2.2.2.2.2.2.2.1 s hs; omega
          core_lower := by rw [hsum4, hg1_def]; exact hbg.2.2.2.2.2.2.2.1
          mode_inv := ?_ }
      dsimp only
      rw [hsum4, hg1_def, hgr4, hlcn4]
      simp only [↓reduceIte]
      refine ⟨(largeBlockCount_eq_zero_iff g1 st4.blockSizes).mpr hbg.2.2.2.2.2.2.2.2.1, ?_⟩
      rcases hbg.2.2.2.2.2.2.2.2.2.1 with h0 | hdrop
      · exact Or.inl h0
      · by_cases hinc : g0 < g1
        · right
          have hlcn_eq : lastChangeN' = n0 + 1 := by simp [lastChangeN', hinc]
          rw [hlcn_eq]
          have hbound :=
            badPairCount_le_two_mul_div g1 hg1_ge2 st3.blockSizes hst3_props.1 hst3_core
          rw [hsum3] at hbound
          refine ⟨by simpa [g0, g1] using hinc, rfl, by omega⟩
        · have hg1_eq : g1 = g0 := by omega
          have hgr0 : st.growing = true := by simpa [growing', hinc] using hgr
          have hlcn_eq : lastChangeN' = st.lastChangeN := by simp [lastChangeN', hinc]
          rw [hlcn_eq]
          have hmode0 := hinv.mode_inv
          dsimp only at hmode0
          rw [hsum0, hg0_def, hgr0] at hmode0
          simp only [↓reduceIte] at hmode0
          have hle3 : badPairCount g1 st3.blockSizes ≤ badPairCount g1 st.blockSizes :=
            hst3_props.2.2.1 g1 (by omega)
          rcases hmode0.2 with hb0 | ⟨h1, h2, hpot⟩
          · left; rw [hg1_eq] at hle3 hdrop ⊢; omega
          · right
            refine ⟨by rw [hg1_eq]; exact h1, by rw [hg1_eq]; exact h2, ?_⟩
            rw [hg1_eq] at hle3 hdrop ⊢
            omega
    refine ⟨⟨hbg.1, hinv4⟩, hsz4, ?_, ?_, ?_, ?_⟩
    · intro y
      have he4 : st4.elems = st1.elems := by
        simp only [DynPartition1D.elems_eq, hbg.2.1, hsp.2.1, st2]
      rw [he4]; exact hraw.2.2.1 y
    · simp only [List.length_cons, List.length_append]
      have := hsp.2.2.2.2.1; have := hbg.2.2.2.2.1; omega
    · intro id hnot
      have hne : id ≠ idMod := fun h0 ↦ hnot (by simp [h0])
      have hnotS : id ∉ tSplit := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hnotB : id ∉ tBg := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have p1 := huntouch1 id hne
      have p2 := hsp.2.2.2.2.2.1 id hnotS
      have p3 := hbg.2.2.2.2.2.1 id hnotB
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.trans p1.2)⟩
    · have htime_eq : (st.insertM f x).time = (rawInsertElemM x st).time +
          ((bgSplitOnceM halfLim st2).time + (bgMergeManyM 6 g1 st3).time) := by
        simp only [DynPartition1D.insertM, TimeM.time_bind, TimeM.time_pure, add_zero]
        change (rawInsertElemM x st).time + ((bgSplitOnceM halfLim st2).time +
          (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3).time) = _
        simp only [hgr, ↓reduceIte]
      rw [htime_eq]
      have t1 : (rawInsertElemM x st).time ≤ 340 * (Nat.log 2 (n0 + 2) + 1) := hraw.2.2.2.2
      have hsz2 : st2.size = n0 + 1 := hsz1
      have t2 : (bgSplitOnceM halfLim st2).time ≤ 480 * (Nat.log 2 (n0 + 1 + 2) + 1) := by
        have := hsp.2.2.2.2.2.2.2.2; rw [hsz2] at this; exact this
      have t3 : (bgMergeManyM 6 g1 st3).time ≤ 6 * 400 * (Nat.log 2 (n0 + 1 + 2) + 1) := by
        have := hbg.2.2.2.2.2.2.2.2.2.2; rw [hsz3] at this; exact this
      omega
  · -- Shrinking branch: g1 = g0, st.growing = false, bgSplitManyM 6 g1 st3.
    have hgr_false : growing' = false := Bool.eq_false_iff.mpr hgr
    have hnot_inc : ¬(g0 < g1) := fun hinc ↦ by simp [growing', hinc] at hgr_false
    have hg1_eq : g1 = g0 := by omega
    have hgr0 : st.growing = false := by simpa [growing', hnot_inc] using hgr_false
    have hlcn_eq : lastChangeN' = st.lastChangeN := by simp [lastChangeN', hnot_inc]
    have hhl : halfLim = g1 + 1 := by simp [halfLim, hgr_false]
    have hst3_up : ∀ s ∈ st3.blockSizes, s ≤ 2 * g1 + 2 := by
      intro s hs; have := hst3_props.2.1 s hs; omega
    have hg0_def : blockTarget f n0 = g0 := rfl
    have hg1_def : blockTarget f (n0 + 1) = g1 := rfl
    have hmode0 := hinv.mode_inv
    dsimp only at hmode0
    rw [hsum0, hg0_def, hgr0] at hmode0
    simp only [Bool.false_eq_true, ↓reduceIte] at hmode0
    have hst3_bad : badPairCount g1 st3.blockSizes = 0 := by
      have hle := hst3_props.2.2.1 g1 (by omega)
      rw [hg1_eq] at hle ⊢; omega
    have hbg := bgSplitManyM_spec hg1_ge2 6 hsp.1 hst3_props.1 hst3_bad hst3_up
    dsimp only at hbg
    set st4 := (bgSplitManyM 6 g1 st3).ret.1
    set tBg := (bgSplitManyM 6 g1 st3).ret.2
    have hsz4 : st4.size = n0 + 1 := by rw [DynPartition1D.size_eq, hbg.2.1]; exact hsz3
    have hsum4 : st4.blockSizes.sum = n0 + 1 := by rw [hbg.1.blockSizes_sum, hsz4]
    have hret : (st.insertM f x).ret = (st4, idMod :: (tSplit ++ tBg)) := by
      simp only [DynPartition1D.insertM, TimeM.ret_bind, TimeM.ret_pure, n0, g0, g1, st1, idMod,
        growing', lastChangeN', st2, halfLim, st3, tSplit, hgr_false, Bool.false_eq_true,
        ↓reduceIte, st4, tBg]
    rw [hret]; dsimp only
    have hinv4 : BlockSizeInv f st4.blockSizes st4.growing st4.lastChangeN := by
      have hgr4 : st4.growing = false := by rw [hbg.2.2.1, hsp.2.2.1]; exact hgr_false
      have hlcn4 : st4.lastChangeN = st.lastChangeN := by
        rw [hbg.2.2.2.1, hsp.2.2.2.1]; exact hlcn_eq
      refine
        { all_pos := hbg.2.2.2.2.2.2.1
          core_upper := fun s hs ↦ by rw [hsum4, hg1_def]; exact hbg.2.2.2.2.2.2.2.2.1 s hs
          core_lower := by
            rw [hsum4, hg1_def]
            have hle := badPairCount_mono (by omega : g1 - 1 ≤ g1) st4.blockSizes
            have h0 := hbg.2.2.2.2.2.2.2.1; omega
          mode_inv := ?_ }
      dsimp only
      rw [hsum4, hg1_def, hgr4, hlcn4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hbg.2.2.2.2.2.2.2.1, ?_⟩
      rcases hbg.2.2.2.2.2.2.2.2.2.1 with h0 | hdrop
      · exact Or.inl h0
      · have hlg3 := hst3_props.2.2.2
        rcases hmode0.2 with hl0 | ⟨h1, h2, hpot⟩
        · left; rw [hg1_eq] at hlg3 hdrop ⊢; omega
        · right
          refine ⟨by rw [hg1_eq]; exact h1, by rw [hg1_eq]; exact h2, ?_⟩
          rw [hg1_eq] at hlg3 hdrop ⊢
          omega
    refine ⟨⟨hbg.1, hinv4⟩, hsz4, ?_, ?_, ?_, ?_⟩
    · intro y
      have he4 : st4.elems = st1.elems := by
        simp only [DynPartition1D.elems_eq, hbg.2.1, hsp.2.1, st2]
      rw [he4]; exact hraw.2.2.1 y
    · simp only [List.length_cons, List.length_append]
      have := hsp.2.2.2.2.1; have := hbg.2.2.2.2.1; omega
    · intro id hnot
      have hne : id ≠ idMod := fun h0 ↦ hnot (by simp [h0])
      have hnotS : id ∉ tSplit := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hnotB : id ∉ tBg := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have p1 := huntouch1 id hne
      have p2 := hsp.2.2.2.2.2.1 id hnotS
      have p3 := hbg.2.2.2.2.2.1 id hnotB
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.trans p1.2)⟩
    · have htime_eq : (st.insertM f x).time = (rawInsertElemM x st).time +
          ((bgSplitOnceM halfLim st2).time + (bgSplitManyM 6 g1 st3).time) := by
        simp only [DynPartition1D.insertM, TimeM.time_bind, TimeM.time_pure, add_zero]
        change (rawInsertElemM x st).time + ((bgSplitOnceM halfLim st2).time +
          (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3).time) = _
        simp only [hgr_false, Bool.false_eq_true, ↓reduceIte]
      rw [htime_eq]
      have t1 : (rawInsertElemM x st).time ≤ 340 * (Nat.log 2 (n0 + 2) + 1) := hraw.2.2.2.2
      have hsz2 : st2.size = n0 + 1 := hsz1
      have t2 : (bgSplitOnceM halfLim st2).time ≤ 480 * (Nat.log 2 (n0 + 1 + 2) + 1) := by
        have := hsp.2.2.2.2.2.2.2.2; rw [hsz2] at this; exact this
      have t3 : (bgSplitManyM 6 g1 st3).time ≤ 6 * 480 * (Nat.log 2 (n0 + 1 + 2) + 1) := by
        have := hbg.2.2.2.2.2.2.2.2.2.2; rw [hsz3] at this; exact this
      omega

/-- Exact specification of `DynPartition1D.deleteM`: preserves `Valid f`, deletes `x`, touches
`≤ 15` blocks (every other ID preserves `activeIds` membership and `blockElems`), and runs in
`≤ 7400 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem DynPartition1D.deleteM_spec {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x)
    {st : DynPartition1D α} (h : st.Valid f) {x : α} (hx : x ∈ st.elems) :
    let (st', touched) := (st.deleteM f x).ret
    st'.Valid f ∧
    st'.size + 1 = st.size ∧
    (∀ y, y ∈ st'.elems ↔ y ∈ st.elems ∧ y ≠ x) ∧
    touched.length ≤ 15 ∧
    (∀ id, id ∉ touched →
      (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
    (st.deleteM f x).time ≤ 7400 * (Nat.log 2 (st.size + 2) + 1) := by
  obtain ⟨hsv, hinv⟩ := h
  set n0 := st.size
  set g0 := blockTarget f n0
  set g1 := blockTarget f (n0 - 1)
  have hsum0 : st.blockSizes.sum = n0 := hsv.blockSizes_sum
  have hn0_pos : 1 ≤ n0 := by
    have hlen : st.elems.length = n0 := by
      simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, n0, BTree.keys, BTree.length_toList]
    have := List.length_pos_of_mem hx; omega
  have hg0_ge2 : 2 ≤ g0 := le_max_left 2 _
  have hg1_ge2 : 2 ≤ g1 := le_max_left 2 _
  have hstep : g1 ≤ g0 ∧ g0 ≤ g1 + 1 := by
    have hs := blockTarget_step_le_one hconc hf0 hfpos (n0 - 1)
    have : n0 - 1 + 1 = n0 := by omega
    simpa [g0, g1, this] using hs
  have hraw := rawDeleteElemM_spec hsv hx
  dsimp only at hraw
  set st1 := (rawDeleteElemM x st).ret.1
  set idMod := (rawDeleteElemM x st).ret.2.1
  set wasRem := (rawDeleteElemM x st).ret.2.2
  have hsv1 : st1.StructValid := hraw.1
  have hsz1 : st1.size = n0 - 1 := by have := hraw.2.1; omega
  have hsum1 : st1.blockSizes.sum = n0 - 1 := by rw [hsv1.blockSizes_sum, hsz1]
  obtain ⟨i, hi, hid_i, hcase, hunt1, _⟩ := hraw.2.2.2.1
  set growing' := if g1 < g0 then false else st.growing
  set lastChangeN' := if g1 < g0 then n0 - 1 else st.lastChangeN
  set st2 : DynPartition1D α := { st1 with growing := growing', lastChangeN := lastChangeN' }
  have hsv2 : st2.StructValid := structValid_with_mode hsv1 growing' lastChangeN'
  set thr := if growing' then g1 - 1 else g1
  have hmg := bgMergeOnceM_spec hsv2 thr
  dsimp only at hmg
  set st3 := (bgMergeOnceM thr st2).ret.1
  set tMerge := (bgMergeOnceM thr st2).ret.2
  have hsz3 : st3.size = n0 - 1 := by rw [DynPartition1D.size_eq, hmg.2.1]; exact hsz1
  have hsum3 : st3.blockSizes.sum = n0 - 1 := by rw [hmg.1.blockSizes_sum, hsz3]
  -- Untouched IDs after rawDeleteElemM.
  have huntouch1 : ∀ id, id ≠ idMod →
      (id ∈ st1.activeIds ↔ id ∈ st.activeIds) ∧ st1.blockElems id = st.blockElems id := by
    intro id hne
    have hact : id ∈ st1.activeIds ↔ id ∈ st.activeIds := by
      by_cases hrem : wasRem = true
      · simp only [hrem, ↓reduceIte] at hcase
        rw [hcase.2.2]
        constructor
        · intro hm; exact (List.eraseIdx_sublist st.activeIds i).subset hm
        · intro hm
          obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hm
          have hj' : j < st.blocks.length := by simpa [DynPartition1D.activeIds_eq] using hj
          have hji : j ≠ i := fun h0 ↦ hne (by
            subst h0; simp only [DynPartition1D.activeIds_eq, List.getElem_map] at hjd
            rw [← hjd, hid_i])
          have hal : st.activeIds.length = st.blocks.length := by simp [DynPartition1D.activeIds_eq]
          have hlen_er : (st.activeIds.eraseIdx i).length = st.activeIds.length - 1 :=
            List.length_eraseIdx_of_lt (by omega)
          by_cases hltj : j < i
          · rw [List.mem_iff_getElem]
            refine ⟨j, by omega, ?_⟩
            rw [List.getElem_eraseIdx_of_lt (by omega) hltj, hjd]
          · rw [List.mem_iff_getElem]
            refine ⟨j - 1, by omega, ?_⟩
            rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
            simp only [show j - 1 + 1 = j by omega, hjd]
      · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte] at hcase
        rw [hcase.2.2]
    refine ⟨hact, ?_⟩
    by_cases hmem : id ∈ st.activeIds
    · obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < st.blocks.length := by simpa [DynPartition1D.activeIds_eq] using hj
      have hbj : st.blocks[j].2 = id := by simpa [DynPartition1D.activeIds_eq] using hjd
      have hji : j ≠ i := fun h0 ↦ hne (by subst h0; rw [← hbj, hid_i])
      rw [← hbj]; exact hunt1 j hj' hji
    · have hnot1 : id ∉ st1.activeIds := fun h1 ↦ hmem (hact.mp h1)
      rw [blockElems_eq_nil_of_notMem hnot1, blockElems_eq_nil_of_notMem hmem]
  -- Block-size properties of st1 (= st2).
  have hst1_pos : ∀ s ∈ st1.blockSizes, 1 ≤ s := by
    by_cases hrem : wasRem = true
    · simp only [hrem, ↓reduceIte] at hcase
      rw [hcase.2.1]; intro s hs
      exact hinv.all_pos s ((List.eraseIdx_sublist st.blockSizes i).subset hs)
    · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte] at hcase
      rw [hcase.2.1]; intro s hs
      obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_set] at hk
      by_cases hki : k = i
      · subst hki; rw [← hks, List.getElem_set_self]; omega
      · rw [← hks, List.getElem_set_ne (Ne.symm hki)]; exact hinv.all_pos _ (List.getElem_mem hk)
  have hst1_le_max : ∀ M, (∀ s ∈ st.blockSizes, s ≤ M) → ∀ s ∈ st1.blockSizes, s ≤ M := by
    intro M hM
    by_cases hrem : wasRem = true
    · simp only [hrem, ↓reduceIte] at hcase
      rw [hcase.2.1]; intro s hs
      exact hM s ((List.eraseIdx_sublist st.blockSizes i).subset hs)
    · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte] at hcase
      rw [hcase.2.1]; intro s hs
      obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hs
      have hk' : k < st.blockSizes.length := by simpa [List.length_set] using hk
      by_cases hki : k = i
      · subst hki; rw [← hks, List.getElem_set_self]
        have := hM _ (List.getElem_mem (l := st.blockSizes) hk'); omega
      · rw [← hks, List.getElem_set_ne (Ne.symm hki)]
        exact hM _ (List.getElem_mem (l := st.blockSizes) hk')
  have hst1_large_le : ∀ g, largeBlockCount g st1.blockSizes ≤ largeBlockCount g st.blockSizes := by
    intro g
    by_cases hrem : wasRem = true
    · simp only [hrem, ↓reduceIte] at hcase
      rw [hcase.2.1]; exact largeBlockCount_eraseIdx_le g st.blockSizes i
    · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte] at hcase
      rw [hcase.2.1]
      exact largeBlockCount_set_le_of_le g st.blockSizes i _
        (by simpa [DynPartition1D.blockSizes_eq] using hi) (by omega)
  have hst1_bad_le : ∀ m, 2 ≤ m →
      badPairCount m st1.blockSizes ≤ badPairCount m st.blockSizes + 2 := by
    intro m hm
    by_cases hrem : wasRem = true
    · simp only [hrem, ↓reduceIte] at hcase
      rw [hcase.2.1]
      have := badPairCount_eraseIdx_of_one m hm st.blockSizes i
        (by simpa [DynPartition1D.blockSizes_eq] using hi) hcase.1
      omega
    · simp only [Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte] at hcase
      rw [hcase.2.1]; exact badPairCount_set_le_add_two m st.blockSizes i _
  -- Check badPairCount thr st.blockSizes = 0 held BEFORE deletion!
  have hst_bad_thr : badPairCount thr st.blockSizes = 0 := by
    by_cases hdec : g1 < g0
    · have hg0_eq : g0 = g1 + 1 := by omega
      have hgr' : growing' = false := by simp [growing', hdec]
      have hthr : thr = g1 := by simp [thr, hgr']
      rw [hthr]
      have hg0_def : blockTarget f n0 = g0 := rfl
      have hcl := hinv.core_lower
      rw [hsum0, hg0_def, hg0_eq] at hcl
      simpa using hcl
    · have hg1_eq : g1 = g0 := by omega
      have hgr' : growing' = st.growing := by simp [growing', hdec]
      cases hg_cur : st.growing with
      | true =>
        simp only [hg_cur] at hgr'
        have hthr : thr = g0 - 1 := by simp [thr, hgr', hg1_eq]
        rw [hthr]; simpa [hsum0] using hinv.core_lower
      | false =>
        simp only [hg_cur] at hgr'
        have hthr : thr = g0 := by simp [thr, hgr', hg1_eq]
        have hmode0 := hinv.mode_inv; dsimp only at hmode0
        rw [hsum0, hg_cur] at hmode0; simp only [Bool.false_eq_true, ↓reduceIte] at hmode0
        rw [hthr]; exact hmode0.1
  -- Check upper limit M = if growing' then 2 * g1 else 2 * g1 + 2 held BEFORE deletion!
  set M_up := if growing' then 2 * g1 else 2 * g1 + 2
  have hst_le_M : ∀ s ∈ st.blockSizes, s ≤ M_up := by
    intro s hs
    by_cases hdec : g1 < g0
    · have hg0_eq : g0 = g1 + 1 := by omega
      have hgr' : growing' = false := by simp [growing', hdec]
      have hM : M_up = 2 * g1 + 2 := by simp [M_up, hgr']
      rw [hM]
      have hl0 := largeBlockCount_zero_before_decrease hconc hf0 hfpos hinv
        (by rw [hsum0]; exact hn0_pos) (by simpa [hsum0] using hdec)
      have hle := (largeBlockCount_eq_zero_iff g0 st.blockSizes).mp
        (by simpa [hsum0] using hl0) s hs
      omega
    · have hg1_eq : g1 = g0 := by omega
      have hgr' : growing' = st.growing := by simp [growing', hdec]
      cases hg_cur : st.growing with
      | true =>
        simp only [hg_cur] at hgr'
        have hM : M_up = 2 * g1 := by simp [M_up, hgr']
        have hmode0 := hinv.mode_inv; dsimp only at hmode0
        rw [hsum0, hg_cur] at hmode0; simp only [↓reduceIte] at hmode0
        have hle := (largeBlockCount_eq_zero_iff g0 st.blockSizes).mp hmode0.1 s hs
        omega
      | false =>
        simp only [hg_cur] at hgr'
        have hM : M_up = 2 * g1 + 2 := by simp [M_up, hgr']
        have hup := hinv.core_upper s hs; rw [hsum0] at hup; omega
  -- After Step 3 (bgMergeOnceM thr st2): badPairCount thr st3.blockSizes = 0, all_pos, ≤ M_up,
  -- and largeBlockCount g1 / badPairCount g1 do not worsen!
  have hst3_props : (∀ s ∈ st3.blockSizes, 1 ≤ s) ∧
      badPairCount thr st3.blockSizes = 0 ∧
      (∀ s ∈ st3.blockSizes, s ≤ M_up) ∧
      badPairCount g1 st3.blockSizes ≤ badPairCount g1 st.blockSizes + 2 ∧
      largeBlockCount g1 st3.blockSizes ≤ largeBlockCount g1 st.blockSizes := by
    by_cases hb0 : badPairCount thr st2.blockSizes = 0
    · have heq := (hmg.2.2.2.2.2.2.1 hb0).1
      rw [heq]
      exact ⟨hst1_pos, hb0, hst1_le_max M_up hst_le_M, hst1_bad_le g1 hg1_ge2, hst1_large_le g1⟩
    · obtain ⟨j, hj, hsj, hsj1, hbl_eq⟩ := hmg.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hb0)
      have hj' : j + 1 < st2.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hj
      have hthr2 : 2 ≤ thr := by
        by_contra hlt2
        have hle1 : thr ≤ 1 := by omega
        have hb1 : badPairCount thr st2.blockSizes = 0 := by
          rw [badPairCount_eq_zero_iff]
          intro k hk ⟨h1, _⟩
          have := hst1_pos _ (List.getElem_mem (l := st2.blockSizes) (by omega)); omega
        exact hb0 hb1
      have hnot_rem : wasRem = false := by
        by_contra htr
        have hrem_t : wasRem = true := Bool.eq_true_of_not_eq_false htr
        simp only [hrem_t, ↓reduceIte] at hcase
        have hle := badPairCount_eraseIdx_of_one thr hthr2 st.blockSizes i
          (by simpa [DynPartition1D.blockSizes_eq] using hi) hcase.1
        have : badPairCount thr st2.blockSizes = 0 := by
          change badPairCount thr st1.blockSizes = 0; rw [hcase.2.1]; omega
        exact hb0 this
      simp only [hnot_rem, Bool.false_eq_true, ↓reduceIte] at hcase
      have hi' : i < st.blockSizes.length := by simpa [DynPartition1D.blockSizes_eq] using hi
      have hbl2_eq : st2.blockSizes = st.blockSizes.set i (st.blockSizes[i]'hi' - 1) := hcase.2.1
      have hbad_zero : badPairCount thr st3.blockSizes = 0 := by
        rw [hbl_eq, hbl2_eq]
        exact badPairCount_zero_after_dec_merge hinv.all_pos hst_bad_thr hi'
          (by omega) (by rw [← hbl2_eq]; exact hj')
          ⟨by simpa [hbl2_eq] using hsj, by simpa [hbl2_eq] using hsj1⟩
      -- Note: merging two blocks < thr produces size ≤ 2 * thr - 2 ≤ 2 * g1 ≤ M_up!
      have hsum_j_le : st2.blockSizes[j]'(by omega) + st2.blockSizes[j + 1]'hj' ≤ 2 * g1 := by
        have : thr ≤ g1 := by simp [thr]; split_ifs <;> omega
        omega
      have hall_pos3 : ∀ s ∈ st3.blockSizes, 1 ≤ s := by
        rw [hbl_eq]; intro s hs
        obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hs
        rw [← hks, listMergeAt_getElem st2.blockSizes j k hj' hk]
        split_ifs
        · exact hst1_pos _ (List.getElem_mem _)
        · have := hst1_pos _ (List.getElem_mem (by omega : j < st2.blockSizes.length)); omega
        · exact hst1_pos _ (List.getElem_mem _)
      have hall_le3 : ∀ s ∈ st3.blockSizes, s ≤ M_up := by
        rw [hbl_eq]; intro s hs
        obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.mp hs
        rw [← hks, listMergeAt_getElem st2.blockSizes j k hj' hk]
        have hM_ge : 2 * g1 ≤ M_up := by simp [M_up]; split_ifs <;> omega
        split_ifs
        · exact hst1_le_max M_up hst_le_M _ (List.getElem_mem _)
        · omega
        · exact hst1_le_max M_up hst_le_M _ (List.getElem_mem _)
      -- Merging two blocks < thr (≤ g1) cannot increase largeBlockCount g1 or badPairCount g1.
      have hlg3 : largeBlockCount g1 st3.blockSizes ≤ largeBlockCount g1 st.blockSizes := by
        rw [hbl_eq]
        exact (largeBlockCount_listMergeAt_le g1 st2.blockSizes j hj' hsum_j_le).trans
          (hst1_large_le g1)
      have hbad3 : badPairCount g1 st3.blockSizes ≤ badPairCount g1 st.blockSizes + 2 := by
        have hthr_le : thr ≤ g1 := by simp [thr]; split_ifs <;> omega
        rw [hbl_eq]
        exact (badPairCount_listMergeAt_le g1 st2.blockSizes j hj' (by omega) (by omega)).trans
          (hst1_bad_le g1 hg1_ge2)
      exact ⟨hall_pos3, hbad_zero, hall_le3, hbad3, hlg3⟩
  -- Execute Step 4 (6 background merges if growing', else 6 background splits).
  have hlog_dec : Nat.log 2 (n0 - 1 + 2) ≤ Nat.log 2 (n0 + 2) :=
    Nat.log_mono_right (by omega)
  by_cases hgr : growing' = true
  · -- Growing branch: g1 = g0, st.growing = true, bgMergeManyM 6 g1 st3.
    have hnot_dec : ¬(g1 < g0) := fun hdec ↦ by simp [growing', hdec] at hgr
    have hg1_eq : g1 = g0 := by omega
    have hgr0 : st.growing = true := by simpa [growing', hnot_dec] using hgr
    have hlcn_eq : lastChangeN' = st.lastChangeN := by simp [lastChangeN', hnot_dec]
    have hthr_eq : thr = g1 - 1 := by simp [thr, hgr]
    have hM_eq : M_up = 2 * g1 := by simp [M_up, hgr]
    have hbg := bgMergeManyM_spec hg1_ge2 6 hmg.1 hst3_props.1
      (by rw [← hthr_eq]; exact hst3_props.2.1) (by rw [← hM_eq]; exact hst3_props.2.2.1)
    dsimp only at hbg
    set st4 := (bgMergeManyM 6 g1 st3).ret.1
    set tBg := (bgMergeManyM 6 g1 st3).ret.2
    have hsz4 : st4.size = n0 - 1 := by rw [DynPartition1D.size_eq, hbg.2.1]; exact hsz3
    have hsum4 : st4.blockSizes.sum = n0 - 1 := by rw [hbg.1.blockSizes_sum, hsz4]
    have hret : (st.deleteM f x).ret = (st4, idMod :: (tMerge ++ tBg)) := by
      simp only [DynPartition1D.deleteM, TimeM.ret_bind, TimeM.ret_pure, n0, g0, g1, st1, idMod,
        growing', lastChangeN', st2, thr, st3, tMerge, hgr, ↓reduceIte, st4, tBg]
    rw [hret]; dsimp only
    have hinv4 : BlockSizeInv f st4.blockSizes st4.growing st4.lastChangeN := by
      have hgr4 : st4.growing = true := by rw [hbg.2.2.1, hmg.2.2.1]; exact hgr
      have hlcn4 : st4.lastChangeN = st.lastChangeN := by
        rw [hbg.2.2.2.1, hmg.2.2.2.1]; exact hlcn_eq
      have hg0_def : blockTarget f n0 = g0 := rfl
      have hg1_def : blockTarget f (n0 - 1) = g1 := rfl
      refine
        { all_pos := hbg.2.2.2.2.2.2.1
          core_upper := fun s hs ↦ by
            rw [hsum4, hg1_def]; have := hbg.2.2.2.2.2.2.2.2.1 s hs; omega
          core_lower := by rw [hsum4, hg1_def]; exact hbg.2.2.2.2.2.2.2.1
          mode_inv := ?_ }
      dsimp only
      rw [hsum4, hg1_def, hgr4, hlcn4]
      simp only [↓reduceIte]
      refine ⟨(largeBlockCount_eq_zero_iff g1 st4.blockSizes).mpr hbg.2.2.2.2.2.2.2.2.1, ?_⟩
      rcases hbg.2.2.2.2.2.2.2.2.2.1 with h0 | hdrop
      · exact Or.inl h0
      · have hmode0 := hinv.mode_inv; dsimp only at hmode0
        rw [hsum0, hg0_def, hgr0] at hmode0; simp only [↓reduceIte] at hmode0
        have hb3 := hst3_props.2.2.2.1
        rcases hmode0.2 with hb0 | ⟨h1, h2, hpot⟩
        · left; rw [hg1_eq] at hb3 hdrop ⊢; omega
        · right
          refine ⟨by rw [hg1_eq]; exact h1, by rw [hg1_eq]; exact h2, ?_⟩
          rw [hg1_eq] at hb3 hdrop ⊢
          omega
    refine ⟨⟨hbg.1, hinv4⟩, by omega, ?_, ?_, ?_, ?_⟩
    · intro y
      have he4 : st4.elems = st1.elems := by
        simp only [DynPartition1D.elems_eq, hbg.2.1, hmg.2.1, st2]
      rw [he4]; exact hraw.2.2.1 y
    · simp only [List.length_cons, List.length_append]
      have := hmg.2.2.2.2.1; have := hbg.2.2.2.2.1; omega
    · intro id hnot
      have hne : id ≠ idMod := fun h0 ↦ hnot (by simp [h0])
      have hnotM : id ∉ tMerge := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hnotB : id ∉ tBg := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have p1 := huntouch1 id hne
      have p2 := hmg.2.2.2.2.2.1 id hnotM
      have p3 := hbg.2.2.2.2.2.1 id hnotB
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.trans p1.2)⟩
    · have htime_eq : (st.deleteM f x).time = (rawDeleteElemM x st).time +
          ((bgMergeOnceM thr st2).time + (bgMergeManyM 6 g1 st3).time) := by
        simp only [DynPartition1D.deleteM, TimeM.time_bind, TimeM.time_pure, add_zero]
        change (rawDeleteElemM x st).time + ((bgMergeOnceM thr st2).time +
          (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3).time) = _
        simp only [hgr, ↓reduceIte]
      rw [htime_eq]
      have t1 : (rawDeleteElemM x st).time ≤ 340 * (Nat.log 2 (n0 + 2) + 1) := hraw.2.2.2.2
      have hsz2 : st2.size = n0 - 1 := hsz1
      have t2 : (bgMergeOnceM thr st2).time ≤ 400 * (Nat.log 2 (n0 - 1 + 2) + 1) := by
        have := hmg.2.2.2.2.2.2.2.2; rw [hsz2] at this; exact this
      have t3 : (bgMergeManyM 6 g1 st3).time ≤ 6 * 400 * (Nat.log 2 (n0 - 1 + 2) + 1) := by
        have := hbg.2.2.2.2.2.2.2.2.2.2; rw [hsz3] at this; exact this
      omega
  · -- Shrinking branch: bgSplitManyM 6 g1 st3.
    have hgr_false : growing' = false := Bool.eq_false_iff.mpr hgr
    have hthr_eq : thr = g1 := by simp [thr, hgr_false]
    have hM_eq : M_up = 2 * g1 + 2 := by simp [M_up, hgr_false]
    have hbg := bgSplitManyM_spec hg1_ge2 6 hmg.1 hst3_props.1
      (by rw [← hthr_eq]; exact hst3_props.2.1) (by rw [← hM_eq]; exact hst3_props.2.2.1)
    dsimp only at hbg
    set st4 := (bgSplitManyM 6 g1 st3).ret.1
    set tBg := (bgSplitManyM 6 g1 st3).ret.2
    have hsz4 : st4.size = n0 - 1 := by rw [DynPartition1D.size_eq, hbg.2.1]; exact hsz3
    have hsum4 : st4.blockSizes.sum = n0 - 1 := by rw [hbg.1.blockSizes_sum, hsz4]
    have hret : (st.deleteM f x).ret = (st4, idMod :: (tMerge ++ tBg)) := by
      simp only [DynPartition1D.deleteM, TimeM.ret_bind, TimeM.ret_pure, n0, g0, g1, st1, idMod,
        growing', lastChangeN', st2, thr, st3, tMerge, hgr_false, Bool.false_eq_true, ↓reduceIte,
        st4, tBg]
    rw [hret]; dsimp only
    have hinv4 : BlockSizeInv f st4.blockSizes st4.growing st4.lastChangeN := by
      have hgr4 : st4.growing = false := by rw [hbg.2.2.1, hmg.2.2.1]; exact hgr_false
      have hlcn4 : st4.lastChangeN = lastChangeN' := by rw [hbg.2.2.2.1, hmg.2.2.2.1]
      have hg0_def : blockTarget f n0 = g0 := rfl
      have hg1_def : blockTarget f (n0 - 1) = g1 := rfl
      refine
        { all_pos := hbg.2.2.2.2.2.2.1
          core_upper := fun s hs ↦ by rw [hsum4, hg1_def]; exact hbg.2.2.2.2.2.2.2.2.1 s hs
          core_lower := by
            rw [hsum4, hg1_def]
            have hle := badPairCount_mono (by omega : g1 - 1 ≤ g1) st4.blockSizes
            have h0 := hbg.2.2.2.2.2.2.2.1; omega
          mode_inv := ?_ }
      dsimp only
      rw [hsum4, hg1_def, hgr4, hlcn4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hbg.2.2.2.2.2.2.2.1, ?_⟩
      rcases hbg.2.2.2.2.2.2.2.2.2.1 with h0 | hdrop
      · exact Or.inl h0
      · by_cases hdec : g1 < g0
        · right
          have hlcn_eq : lastChangeN' = n0 - 1 := by simp [lastChangeN', hdec]
          rw [hlcn_eq]
          have hbound := largeBlockCount_le_div g1 (by omega : 1 ≤ g1) st3.blockSizes
          rw [hsum3] at hbound
          have hn_add : n0 - 1 + 1 = n0 := by omega
          refine ⟨by simpa [g0, g1, hn_add] using hdec, rfl, by omega⟩
        · have hg1_eq : g1 = g0 := by omega
          have hgr0 : st.growing = false := by simpa [growing', hdec] using hgr_false
          have hlcn_eq : lastChangeN' = st.lastChangeN := by simp [lastChangeN', hdec]
          rw [hlcn_eq]
          have hmode0 := hinv.mode_inv; dsimp only at hmode0
          rw [hsum0, hg0_def, hgr0] at hmode0; simp only [Bool.false_eq_true, ↓reduceIte] at hmode0
          have hlg3 := hst3_props.2.2.2.2
          rcases hmode0.2 with hl0 | ⟨h1, h2, hpot⟩
          · left; rw [hg1_eq] at hlg3 hdrop ⊢; omega
          · right
            refine ⟨by rw [hg1_eq]; exact h1, by rw [hg1_eq]; exact h2, ?_⟩
            rw [hg1_eq] at hlg3 hdrop ⊢
            omega
    refine ⟨⟨hbg.1, hinv4⟩, by omega, ?_, ?_, ?_, ?_⟩
    · intro y
      have he4 : st4.elems = st1.elems := by
        simp only [DynPartition1D.elems_eq, hbg.2.1, hmg.2.1, st2]
      rw [he4]; exact hraw.2.2.1 y
    · simp only [List.length_cons, List.length_append]
      have := hmg.2.2.2.2.1; have := hbg.2.2.2.2.1; omega
    · intro id hnot
      have hne : id ≠ idMod := fun h0 ↦ hnot (by simp [h0])
      have hnotM : id ∉ tMerge := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hnotB : id ∉ tBg := fun hm ↦ hnot (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have p1 := huntouch1 id hne
      have p2 := hmg.2.2.2.2.2.1 id hnotM
      have p3 := hbg.2.2.2.2.2.1 id hnotB
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.trans p1.2)⟩
    · have htime_eq : (st.deleteM f x).time = (rawDeleteElemM x st).time +
          ((bgMergeOnceM thr st2).time + (bgSplitManyM 6 g1 st3).time) := by
        simp only [DynPartition1D.deleteM, TimeM.time_bind, TimeM.time_pure, add_zero]
        change (rawDeleteElemM x st).time + ((bgMergeOnceM thr st2).time +
          (if growing' then bgMergeManyM 6 g1 st3 else bgSplitManyM 6 g1 st3).time) = _
        simp only [hgr_false, Bool.false_eq_true, ↓reduceIte]
      rw [htime_eq]
      have t1 : (rawDeleteElemM x st).time ≤ 340 * (Nat.log 2 (n0 + 2) + 1) := hraw.2.2.2.2
      have hsz2 : st2.size = n0 - 1 := hsz1
      have t2 : (bgMergeOnceM thr st2).time ≤ 400 * (Nat.log 2 (n0 - 1 + 2) + 1) := by
        have := hmg.2.2.2.2.2.2.2.2; rw [hsz2] at this; exact this
      have t3 : (bgSplitManyM 6 g1 st3).time ≤ 6 * 480 * (Nat.log 2 (n0 - 1 + 2) + 1) := by
        have := hbg.2.2.2.2.2.2.2.2.2.2; rw [hsz3] at this; exact this
      omega

/-- **Lemma 8 (`lem:1d`, `main.tex:201-205`)**:
For any positive concave function `f` on `[0, ∞)`, `DynPartition1D α` maintains an ordered
partition of a dynamic set `S` of `n` ordered values into `O(n / f(n))` contiguous blocks of size
`O(f(n))` each, changing at most `15` (`O(1)`) blocks per insertion or deletion, in `O(log n)`
worst-case time per update. -/
theorem lem_1d {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) :
    ∃ C_cnt C_sz : ℝ, 0 < C_cnt ∧ 0 < C_sz ∧
    (DynPartition1D.empty α).Valid f ∧
    (∀ st : DynPartition1D α, st.Valid f →
      -- (1) Ordered contiguous partition of `st.elems`:
      ((List.range st.blocks.length).map (fun i ↦
        match st.blocks[i]? with | none => [] | some p => st.blockElems p.2)).flatten = st.elems ∧
      -- (2) Block count `O(n / f(n))` and block size `O(f(n))` for `n ≥ 1`:
      (1 ≤ st.size →
        (st.blocks.length : ℝ) ≤ C_cnt * (st.size : ℝ) / f (st.size : ℝ) + 1 ∧
        ∀ id ∈ st.activeIds, ((st.blockElems id).length : ℝ) ≤ C_sz * f (st.size : ℝ)) ∧
      -- (3) Insertion: preserves `Valid f`, touches `≤ 15` blocks, `O(log n)` worst-case time:
      (∀ x, x ∉ st.elems →
        let (st', touched) := (st.insertM f x).ret
        st'.Valid f ∧ st'.size = st.size + 1 ∧
        (∀ y, y ∈ st'.elems ↔ y = x ∨ y ∈ st.elems) ∧
        touched.length ≤ 15 ∧
        (∀ id, id ∉ touched →
          (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
        (st.insertM f x).time ≤ 7400 * (Nat.log 2 (st.size + 2) + 1)) ∧
      -- (4) Deletion: preserves `Valid f`, touches `≤ 15` blocks, `O(log n)` worst-case time:
      (∀ x, x ∈ st.elems →
        let (st', touched) := (st.deleteM f x).ret
        st'.Valid f ∧ st'.size + 1 = st.size ∧
        (∀ y, y ∈ st'.elems ↔ y ∈ st.elems ∧ y ≠ x) ∧
        touched.length ≤ 15 ∧
        (∀ id, id ∉ touched →
          (id ∈ st'.activeIds ↔ id ∈ st.activeIds) ∧ st'.blockElems id = st.blockElems id) ∧
        (st.deleteM f x).time ≤ 7400 * (Nat.log 2 (st.size + 2) + 1))) := by
  have hf1_pos : 0 < f 1 := hfpos 1 zero_lt_one
  refine ⟨4 * max (f 1) 1, 2 * (1 + 2 / f 1) + 2 / f 1,
    by have : (1 : ℝ) ≤ max (f 1) 1 := le_max_right _ _; linarith,
    by have : 0 < 2 / f 1 := div_pos (by norm_num) hf1_pos; linarith,
    DynPartition1D.valid_empty f, ?_⟩
  intro st h
  obtain ⟨hsv, hinv⟩ := h
  refine ⟨?_, ?_, fun x hx ↦ DynPartition1D.insertM_spec hconc hf0 hfpos ⟨hsv, hinv⟩ hx,
    fun x hx ↦ DynPartition1D.deleteM_spec hconc hf0 hfpos ⟨hsv, hinv⟩ hx⟩
  · rw [← hsv.flatten_eq]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' : i < st.blocks.length := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi']
    exact hsv.blockElems_eq_slice hi'
  · intro hn1
    have hsum : st.blockSizes.sum = st.size := hsv.blockSizes_sum
    have hbnds := blockSizeInv_bounds hinv
    rw [hsum] at hbnds
    have htheta := blockTarget_theta hconc hf0 hfpos hn1
    set g := blockTarget f st.size
    have hg2 : 2 ≤ g := le_max_left 2 _
    have hfn_pos : 0 < f (st.size : ℝ) := hfpos _ (by exact_mod_cast hn1)
    have hfn_ge : f 1 ≤ f (st.size : ℝ) :=
      concave_pos_monotoneOn hconc hf0 hfpos (by norm_num) (Nat.cast_nonneg _)
        (by exact_mod_cast hn1)
    constructor
    · have hlen_nat : st.blocks.length ≤ 2 * (st.size / (g - 1)) + 1 := by
        simpa [DynPartition1D.blockSizes_eq] using hbnds.1
      have hdiv_real : ((st.size / (g - 1) : ℕ) : ℝ) ≤ (st.size : ℝ) / ((g - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < g - 1))]
        exact_mod_cast Nat.div_mul_le_self st.size (g - 1)
      have hg_half : (g : ℝ) ≤ 2 * ((g - 1 : ℕ) : ℝ) := by
        have : g ≤ 2 * (g - 1) := by omega
        exact_mod_cast this
      have hdiv_g : (st.size : ℝ) / ((g - 1 : ℕ) : ℝ) ≤ 2 * ((st.size : ℝ) / (g : ℝ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < g - 1))
          (by exact_mod_cast (by omega : 0 < g))]
        have hsn : (0 : ℝ) ≤ (st.size : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hg_f : (st.size : ℝ) / (g : ℝ) ≤ max (f 1) 1 * (st.size : ℝ) / f (st.size : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < g)) hfn_pos]
        have hsn : (0 : ℝ) ≤ (st.size : ℝ) := Nat.cast_nonneg _
        nlinarith [htheta.1]
      have hlen_real : (st.blocks.length : ℝ) ≤ 2 * ((st.size / (g - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hlen_nat
      have hmul_eq : 4 * max (f 1) 1 * (st.size : ℝ) / f (st.size : ℝ) =
          4 * (max (f 1) 1 * (st.size : ℝ) / f (st.size : ℝ)) := by ring
      rw [hmul_eq]
      linarith
    · intro id hid
      rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
      obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
      have helems : st.blockElems p.2 = blockSlice st.elems st.blocks i := by
        rw [← hpi]; exact hsv.blockElems_eq_slice hi
      rw [helems]
      have hmem_sz : (blockSlice st.elems st.blocks i).length ∈ st.blockSizes := by
        simp only [DynPartition1D.blockSizes_eq, List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      have hle_nat : (blockSlice st.elems st.blocks i).length ≤ 2 * g + 2 := hbnds.2 _ hmem_sz
      have hle_real : ((blockSlice st.elems st.blocks i).length : ℝ) ≤ 2 * (g : ℝ) + 2 := by
        exact_mod_cast hle_nat
      have h2_le : (2 : ℝ) ≤ (2 / f 1) * f (st.size : ℝ) := by
        have hdiv : 2 / f 1 * f 1 = 2 := by field_simp [hf1_pos.ne']
        have hnonneg : (0 : ℝ) ≤ 2 / f 1 := div_nonneg (by norm_num) hf1_pos.le
        nlinarith
      nlinarith [htheta.2]

end Dyn1DMain

end Papers.arxiv_2007_08123
