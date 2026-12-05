module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Partition1DCore
import Mathlib.Tactic.Linarith

/-!
# Element Insertion Primitives for Dynamic 1D Partitions

This module defines and verifies the `O(log n)` element insertion primitive (`rawInsertElemM`) on
the 5-BTree state `DynPartition1D` from `Partition1DCore.lean`, together with sorted-key filter
and erasure lemmas shared by element deletion and block merging.

## Main definitions

* `rawInsertElemM`: inserts a fresh element `x ∉ st.elems` into the appropriate contiguous block.

## Main results

* `rawInsertElemM_spec`: exact structural, `blockSizes`, untouched-block, and `O(log n)` bounds.
* `filter_keys_insert_unit`, `filter_keys_erase_unit`, `toList_erase_at`
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

section ElemOps

variable {α : Type} [LinearOrder α]

/-- Primitive 1: insert a fresh element `x ∉ st.elems` into the appropriate contiguous block
(creating a singleton block if `st` was empty). Returns `(st', blockId)`. -/
def rawInsertElemM (x : α) (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α × ℕ) := do
  let elemTree' ← btInsertM x () st.elemTree
  match ← btMinM st.blockTree with
  | none =>
    let id := st.nextId
    let blockTree' ← btInsertM x id st.blockTree
    let idInfo' ← btInsertM id (x, 1) st.idInfo
    let sizePQ' ← btInsertM ⟨1, id⟩ () st.sizePQ
    pure ({ st with
      elemTree := elemTree'
      blockTree := blockTree'
      idInfo := idInfo'
      sizePQ := sizePQ'
      nextId := id + 1 }, id)
  | some (k0, id0) =>
    if x < k0 then
      match ← btLookupM id0 st.idInfo with
      | none => pure (st, id0)
      | some (_, s0) =>
        let st' ← resizeBlockM elemTree' k0 x id0 s0 (s0 + 1) st
        pure (st', id0)
    else
      match ← btPredM x st.blockTree with
      | none => pure (st, id0)
      | some (ki, idi) =>
        match ← btLookupM idi st.idInfo with
        | none => pure (st, idi)
        | some (_, si) =>
          let st' ← resizeBlockM elemTree' ki ki idi si (si + 1) st
          pure (st', idi)

/-- Helper: keys of `BTree.insert 2 x () tr` equal inserting `x` into sorted `tr.keys`, so filtering
by any predicate `P` either inserts `x` (length `+1`) or leaves the list unchanged. -/
theorem filter_keys_insert_unit {tr : BTree α Unit} (h : tr.IsWF 2) {x : α}
    (hx : x ∉ tr.keys) (P : α → Bool) :
    ((BTree.insert 2 x () tr).keys.filter P).length =
      (tr.keys.filter P).length + (if P x then 1 else 0) ∧
    (P x = false → (BTree.insert 2 x () tr).keys.filter P = tr.keys.filter P) := by
  have hkeys : (BTree.insert 2 x () tr).keys =
      (SortedAssoc.insert x () tr.toList).map Prod.fst := by
    simp [BTree.keys, BTree.toList_insert h]
  have hnd : ∀ p ∈ tr.toList, p.1 ≠ x := by
    intro p hp heq
    exact hx (by simpa [BTree.keys] using List.mem_map.mpr ⟨p, hp, heq⟩)
  have go : ∀ (l : List (α × Unit)), (∀ p ∈ l, p.1 ≠ x) →
      (((SortedAssoc.insert x () l).map Prod.fst).filter P).length =
        ((l.map Prod.fst).filter P).length + (if P x then 1 else 0) ∧
      (P x = false → ((SortedAssoc.insert x () l).map Prod.fst).filter P =
        (l.map Prod.fst).filter P) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [SortedAssoc.insert_nil, List.map_cons, List.map_nil, List.filter_cons,
        List.filter_nil]
      cases hPx : P x <;> simp
    | cons p rest ih =>
      intro hne
      have hpne : p.1 ≠ x := hne p List.mem_cons_self
      have hrest := ih (fun q hq ↦ hne q (List.mem_cons_of_mem p hq))
      rw [SortedAssoc.insert_cons]
      by_cases hlt : x < p.1
      · simp only [hlt, ↓reduceIte, List.map_cons, List.filter_cons]
        cases hPx : P x <;> cases hPp : P p.1 <;> simp
      · by_cases heq : x = p.1
        · exact (hpne heq.symm).elim
        · simp only [hlt, heq, ↓reduceIte, List.map_cons, List.filter_cons]
          cases hPp : P p.1
          · simpa using hrest
          · simp only [↓reduceIte, List.length_cons]
            exact ⟨by omega, fun hPx ↦ congrArg (p.1 :: ·) (hrest.2 hPx)⟩
  rw [hkeys, BTree.keys]
  exact go tr.toList hnd

/-- Helper: keys of `BTree.erase 2 x tr` equal `tr.keys.filter (· ≠ x)`. -/
theorem keys_erase_eq_filter {tr : BTree α Unit} (h : tr.IsWF 2) (x : α) :
    (BTree.erase 2 x tr).keys = tr.keys.filter (fun y ↦ decide (y ≠ x)) := by
  simp only [BTree.keys, BTree.toList_erase h, SortedAssoc.erase_def, List.filter_map]
  rfl

/-- Helper: filtering keys after erasing `x ∈ tr.keys` either drops `x` (length `-1`) or leaves the
filtered list unchanged. -/
theorem filter_keys_erase_unit {tr : BTree α Unit} (h : tr.IsWF 2) {x : α}
    (hx : x ∈ tr.keys) (P : α → Bool) :
    ((BTree.erase 2 x tr).keys.filter P).length + (if P x then 1 else 0) =
      (tr.keys.filter P).length ∧
    (P x = false → (BTree.erase 2 x tr).keys.filter P = tr.keys.filter P) := by
  rw [keys_erase_eq_filter h x, List.filter_filter]
  have hnd : tr.keys.Nodup := h.sorted.nodup_keys
  have go : ∀ (l : List α), l.Nodup → x ∈ l →
      (l.filter (fun y ↦ P y && decide (y ≠ x))).length + (if P x then 1 else 0) =
        (l.filter P).length ∧
      (P x = false → l.filter (fun y ↦ P y && decide (y ≠ x)) = l.filter P) := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons a rest ih =>
      intro hnod hmem
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnod
      rcases List.mem_cons.mp hmem with hax | hmem'
      · subst a
        have hrest_eq : rest.filter (fun y ↦ P y && decide (y ≠ x)) = rest.filter P := by
          refine List.filter_congr fun y hy ↦ ?_
          have hne : y ≠ x := fun h ↦ ha_not (h ▸ hy)
          simp [hne]
        have hself : decide (x ≠ x) = false := decide_eq_false (not_not.mpr rfl)
        simp only [List.filter_cons, hself, Bool.and_false, hrest_eq]
        cases hPx : P x <;> simp
      · have hne : a ≠ x := fun h ↦ ha_not (h ▸ hmem')
        have hrec := ih hrest_nd hmem'
        have hdec : decide (a ≠ x) = true := decide_eq_true hne
        simp only [List.filter_cons, hdec, Bool.and_true]
        cases hPa : P a
        · simpa using hrec
        · simp only [↓reduceIte, List.length_cons]
          exact ⟨by omega, fun hPx ↦ congrArg (a :: ·) (hrec.2 hPx)⟩
  exact go tr.keys hnd hx

/-- Exact specification of `rawInsertElemM`: inserts `x ∉ st.elems`, preserves `StructValid`,
updates `blockSizes` at a single block `i` (`+1`) or creates `[1]`, keeps all other blocks'
`blockElems` unchanged, and runs in `≤ 340 * (Nat.log 2 (st.size + 2) + 1)` ticks. -/
theorem rawInsertElemM_spec {st : DynPartition1D α} (h : st.StructValid) {x : α}
    (hx : x ∉ st.elems) :
    let (st', idMod) := (rawInsertElemM x st).ret
    st'.StructValid ∧
    st'.size = st.size + 1 ∧
    (∀ y, y ∈ st'.elems ↔ y = x ∨ y ∈ st.elems) ∧
    (if st.size = 0 then
      st'.blockSizes = [1] ∧ idMod = st.nextId ∧ st'.nextId = st.nextId + 1
    else
      ∃ i, ∃ hi : i < st.blocks.length,
        st.blocks[i].2 = idMod ∧
        st'.blockSizes = st.blockSizes.set i (st.blockSizes[i]'(by
          simpa [DynPartition1D.blockSizes_eq] using hi) + 1) ∧
        (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i →
          st'.blockElems st.blocks[j].2 = st.blockElems st.blocks[j].2) ∧
        st'.nextId = st.nextId ∧
        st'.activeIds = st.activeIds) ∧
    (rawInsertElemM x st).time ≤ 340 * (Nat.log 2 (st.size + 2) + 1) := by
  have hins := btInsertM_spec h.elem_wf x ()
  set et' := (btInsertM x () st.elemTree).ret
  have het'_wf : et'.IsWF 2 := hins.2.1
  have het'_mem : ∀ y, y ∈ et'.keys ↔ y = x ∨ y ∈ st.elems := by
    intro y
    simp only [et', hins.1, BTree.keys, DynPartition1D.elems_eq, BTree.toList_insert h.elem_wf,
      List.mem_map, SortedAssoc.mem_insert_iff h.elem_wf.sorted]
    constructor
    · rintro ⟨⟨a, u⟩, hmem, rfl⟩
      rcases hmem with h1 | ⟨h2, _⟩
      · cases h1; exact Or.inl rfl
      · exact Or.inr ⟨(a, u), h2, rfl⟩
    · rintro (hyx | ⟨⟨a, u⟩, h2, rfl⟩)
      · subst y; exact ⟨(x, ()), Or.inl rfl, rfl⟩
      · have hne : a ≠ x := fun heq ↦ hx (by
          simp only [DynPartition1D.elems_eq, BTree.keys, List.mem_map]
          exact ⟨(a, u), h2, heq⟩)
        exact ⟨(a, u), Or.inr ⟨h2, hne⟩, rfl⟩
  have het'_sz : et'.size = st.size + 1 := by
    have hlu : st.elemTree.lookup x = none := by
      cases hq : st.elemTree.lookup x with
      | none => rfl
      | some u =>
        exfalso; apply hx
        rw [BTree.lookup_eq h.elem_wf] at hq
        have hmem := (h.elem_wf.sorted.lookup_eq_some_iff).mp hq
        exact List.mem_map.mpr ⟨(x, u), hmem, rfl⟩
    simp only [et', hins.1, DynPartition1D.size_eq, BTree.size_insert h.elem_wf, hlu,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have hmin := btMinM_spec h.block_wf
  have hbt_sz := h.blockCount_le_size
  have hid_sz := h.idInfo_size_le
  cases hmin_eq : st.blockTree.min? with
  | none =>
    have hbt0 : st.blockTree.size = 0 := (BTree.min?_eq_none_iff).mp hmin_eq
    have hbs_nil : st.blocks = [] := List.eq_nil_of_length_eq_zero (by
      simpa [DynPartition1D.blocks_eq, BTree.length_toList] using hbt0)
    have he_nil : st.elems = [] := by
      have hhead := h.head_eq
      rw [hbs_nil] at hhead
      cases heq : st.elems with
      | nil => rfl
      | cons a as => rw [heq] at hhead; simp at hhead
    have hsz0 : st.size = 0 := by
      have : st.elems.length = st.size := by
        simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, BTree.keys, BTree.length_toList]
      rw [he_nil] at this; exact this.symm
    have hbt_leaf : st.blockTree.toList = [] := hbs_nil
    have hid_nil : st.idInfo.toList = [] := by
      have := h.idInfo_size_le
      have : st.idInfo.toList.length = 0 := by
        rw [BTree.length_toList]; simp only [DynPartition1D.size_eq] at hsz0; omega
      exact List.eq_nil_of_length_eq_zero this
    have hsp_nil : st.sizePQ.toList = [] := by
      have := h.sizePQ_size_le
      have : st.sizePQ.toList.length = 0 := by
        rw [BTree.length_toList]; simp only [DynPartition1D.size_eq] at hsz0; omega
      exact List.eq_nil_of_length_eq_zero this
    have hpp_nil : st.pairPQ.toList = [] := by
      have := h.pairPQ_size_le
      have : st.pairPQ.toList.length = 0 := by
        rw [BTree.length_toList]; simp only [DynPartition1D.size_eq] at hsz0; omega
      exact List.eq_nil_of_length_eq_zero this
    have het'_keys : et'.keys = [x] := by
      have hnil : st.elemTree.toList = [] := List.eq_nil_of_length_eq_zero (by
        rw [BTree.length_toList]; exact hsz0)
      simp [et', hins.1, BTree.keys, BTree.toList_insert h.elem_wf, hnil, SortedAssoc.insert_nil]
    have hbt_ins := btInsertM_spec h.block_wf x st.nextId
    have hid_ins := btInsertM_spec h.idInfo_wf st.nextId (x, 1)
    have hsp_ins := btInsertM_spec h.sizePQ_wf ⟨1, st.nextId⟩ ()
    have hbs'_eq : (btInsertM x st.nextId st.blockTree).ret.toList = [(x, st.nextId)] := by
      rw [hbt_ins.1, BTree.toList_insert h.block_wf, hbt_leaf, SortedAssoc.insert_nil]
    have hm_ret : (rawInsertElemM x st).ret = ({ st with
        elemTree := et'
        blockTree := (btInsertM x st.nextId st.blockTree).ret
        idInfo := (btInsertM st.nextId (x, 1) st.idInfo).ret
        sizePQ := (btInsertM ⟨1, st.nextId⟩ () st.sizePQ).ret
        nextId := st.nextId + 1 }, st.nextId) := by
      simp only [rawInsertElemM, et', TimeM.ret_bind, TimeM.ret_pure, hmin.1, hmin_eq]
    have hvalid' : (rawInsertElemM x st).ret.1.StructValid := by
      rw [hm_ret]
      refine
        { elem_wf := het'_wf
          block_wf := hbt_ins.2.1
          idInfo_wf := hid_ins.2.1
          sizePQ_wf := hsp_ins.2.1
          pairPQ_wf := h.pairPQ_wf
          block_keys_sub := by
            simp [DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq, het'_keys]
          head_eq := by
            simp [DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq, het'_keys]
          ids_nodup := by simp [DynPartition1D.blocks_eq, hbs'_eq]
          ids_lt_next := by simp [DynPartition1D.blocks_eq, hbs'_eq]
          idInfo_spec := by
            intro id k s
            simp only [DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq, het'_keys,
              hid_ins.1, BTree.lookup_insert h.idInfo_wf, BTree.lookup_eq h.idInfo_wf, hid_nil,
              List.lookup_nil]
            by_cases heq : id = st.nextId
            · subst heq
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩; exact ⟨0, by simp, rfl, by simp [blockSlice_eq]⟩
              · rintro ⟨i, hi, hbi, rfl⟩
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0
                simp only [List.getElem_cons_zero, Prod.mk.injEq, and_true, blockSlice_eq,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
                  Bool.and_true, List.filter_cons, le_refl, decide_true, ↓reduceIte,
                  List.filter_nil, List.length_singleton] at hbi ⊢
                exact hbi
            · simp only [heq, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
              intro i hi ⟨hbi, _⟩
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.getElem_cons_zero, Prod.mk.injEq] at hbi
              exact heq hbi.2.symm
          sizePQ_spec := by
            intro key
            simp only [DynPartition1D.blocks_eq, DynPartition1D.elems_eq, hbs'_eq, het'_keys,
              hsp_ins.1, BTree.lookup_insert h.sizePQ_wf, BTree.lookup_eq h.sizePQ_wf, hsp_nil,
              List.lookup_nil]
            by_cases heq : key = ⟨1, st.nextId⟩
            · subst heq
              simp only [↓reduceIte, Option.isSome_some, true_iff]
              exact ⟨0, by simp, by simp [blockSlice_eq]⟩
            · simp only [heq, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
                not_exists]
              intro i hi hkey
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [blockSlice_eq, List.getElem?_cons_zero, List.getElem?_cons_succ,
                List.getElem?_nil, Bool.and_true, List.filter_cons, le_refl, decide_true,
                ↓reduceIte, List.filter_nil, List.length_singleton, List.getElem_cons_zero] at hkey
              exact heq hkey
          pairPQ_spec := by
            intro key id2
            simp [DynPartition1D.blocks_eq, hbs'_eq, BTree.lookup_eq h.pairPQ_wf, hpp_nil] }
    rw [hm_ret] at hvalid' ⊢
    dsimp only at hvalid' ⊢
    refine ⟨hvalid', het'_sz, het'_mem, ?_, ?_⟩
    · simp only [hsz0, ↓reduceIte, DynPartition1D.blockSizes_eq, DynPartition1D.blocks_eq,
        DynPartition1D.elems_eq, hbs'_eq, het'_keys, blockSlice_eq]
      simp
    · simp only [rawInsertElemM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, add_zero]
      have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by simp [DynPartition1D.size_eq])
      have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
      have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
      have hl3 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
        Nat.log_mono_right (by
          have := h.sizePQ_size_le
          dsimp only [DynPartition1D.size_eq]; omega)
      have t0 := hins.2.2; have t1 := hmin.2; have t2 := hbt_ins.2.2
      have t3 := hid_ins.2.2; have t4 := hsp_ins.2.2
      omega
  | some p0 =>
    obtain ⟨k0, id0⟩ := p0
    have hbt_pos : 0 < st.blocks.length := by
      by_contra h0
      have hnil : st.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hnone : st.blockTree.min? = none := (BTree.min?_eq_none_iff).mpr (by
        have hlen := congrArg List.length hnil
        simpa [DynPartition1D.blocks_eq, BTree.length_toList] using hlen)
      rw [hnone] at hmin_eq; cases hmin_eq
    have hsz_pos : st.size ≠ 0 := by
      have := h.blockCount_le_size
      have hlen : st.blockTree.size = st.blocks.length := BTree.length_toList.symm
      simp only [DynPartition1D.size_eq]
      omega
    have hp0_eq : st.blocks[0] = (k0, id0) := by
      have hhd := BTree.min?_eq (tr := st.blockTree)
      rw [hmin_eq] at hhd
      have : st.blocks[0]? = some (k0, id0) := by
        simpa [DynPartition1D.blocks_eq, List.head?_eq_getElem?] using hhd.symm
      rw [List.getElem?_eq_getElem hbt_pos] at this
      exact Option.some.inj this
    by_cases hxlt : x < k0
    · -- Case 2: `x < k0`, prepend `x` to block `0` and replace its first key `k0` with `x`.
      set s0 := (blockSlice st.elems st.blocks 0).length
      have hlu_spec := btLookupM_spec h.idInfo_wf id0
      have hlu_eq : (btLookupM id0 st.idInfo).ret = some (k0, s0) := by
        rw [hlu_spec.1]
        exact (h.idInfo_spec id0 k0 s0).mpr ⟨0, hbt_pos, hp0_eq, rfl⟩
      have hgtL : ∀ h0 : 0 < 0, st.blocks[0 - 1].1 < x := fun h0 ↦ by omega
      have hltR : ∀ h1 : 0 + 1 < st.blocks.length, x < st.blocks[0 + 1].1 := fun h1 ↦ by
        have hk01 : st.blocks[0].1 < st.blocks[1].1 :=
          List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise 0 1 hbt_pos h1 (by omega)
        rw [hp0_eq] at hk01; exact hxlt.trans hk01
      have hkeys_sub' : ∀ p ∈ st.blocks.set 0 (x, st.blocks[0].2), p.1 ∈ et'.keys := by
        intro p hp
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        simp only [List.length_set] at hj
        by_cases hj0 : j = 0
        · subst hj0; simp only [List.getElem_set_self]; exact (het'_mem x).mpr (Or.inl rfl)
        · simp only [List.getElem_set_ne (Ne.symm hj0)]
          exact (het'_mem _).mpr (Or.inr (h.block_keys_sub _ (List.getElem_mem hj)))
      have hhead' : (st.blocks.set 0 (x, st.blocks[0].2)).head?.map Prod.fst = et'.keys.head? := by
        have h1 : (st.blocks.set 0 (x, st.blocks[0].2)).head?.map Prod.fst = some x := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [hbt_pos])]
          simp
        rw [h1]
        have hx_min : ∀ y ∈ et'.keys, x ≤ y := by
          intro y hy
          rcases (het'_mem y).mp hy with rfl | hyold
          · exact le_rfl
          · have hk0_head : st.elems.head? = some k0 := by
              have := h.head_eq
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbt_pos, hp0_eq] at this
              exact this.symm
            exact hxlt.le.trans (head_le_of_pairwise h.elems_pairwise hk0_head y hyold)
        have hhd_iff : et'.keys.head? = some x := by
          cases hke : et'.keys with
          | nil =>
            have : x ∈ et'.keys := (het'_mem x).mpr (Or.inl rfl)
            rw [hke] at this; simp at this
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq]
            have ha : x ≤ a := hx_min a (hke ▸ List.mem_cons_self)
            have hxmem : x ∈ a :: as := hke ▸ (het'_mem x).mpr (Or.inl rfl)
            have hpw : (a :: as).Pairwise (· < ·) :=
              hke ▸ List.isSortedAssoc_iff_pairwise.mp het'_wf.sorted
            have hax : a ≤ x := head_le_of_pairwise hpw rfl x hxmem
            exact le_antisymm hax ha
        exact hhd_iff.symm
      have hslice_0 : (blockSlice et'.keys (st.blocks.set 0 (x, st.blocks[0].2)) 0).length =
          s0 + 1 := by
        set P : α → Bool := fun y ↦
          decide (x ≤ y) &&
            match st.blocks[1]? with | none => true | some (k', _) => decide (y < k')
        have hPx : P x = true := by
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, le_rfl, true_and]
          by_cases h1 : 1 < st.blocks.length
          · rw [List.getElem?_eq_getElem h1]; simp [hltR h1]
          · rw [List.getElem?_eq_none (not_lt.mp h1)]
        have hP_old : st.elems.filter P = blockSlice st.elems st.blocks 0 := by
          simp only [blockSlice_eq, List.getElem?_eq_getElem hbt_pos, hp0_eq, P]
          refine List.filter_congr fun y hy ↦ ?_
          have hk0_head : st.elems.head? = some k0 := by
            have := h.head_eq
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbt_pos, hp0_eq] at this
            exact this.symm
          have hk0y : k0 ≤ y := head_le_of_pairwise h.elems_pairwise hk0_head y hy
          have hxy : x ≤ y := hxlt.le.trans hk0y
          simp only [hxy, hk0y, decide_true, Bool.true_and]
          rfl
        have hfilt := filter_keys_insert_unit h.elem_wf hx P
        have hget0 : (st.blocks.set 0 (x, st.blocks[0].2))[0]? = some (x, st.blocks[0].2) := by
          rw [List.getElem?_eq_getElem (by simp [hbt_pos])]; simp
        have hget1 : (st.blocks.set 0 (x, st.blocks[0].2))[1]? = st.blocks[1]? := by
          rw [List.getElem?_set_ne (by omega)]
        simp only [blockSlice_eq, hget0, hget1]
        change (et'.keys.filter P).length = s0 + 1
        rw [show et' = BTree.insert 2 x () st.elemTree from hins.1, hfilt.1, hPx]
        simp only [↓reduceIte]
        exact congrArg (· + 1) (congrArg List.length hP_old)
      have hslice_ne : ∀ (j : ℕ), j < st.blocks.length → j ≠ 0 →
          blockSlice et'.keys (st.blocks.set 0 (x, st.blocks[0].2)) j =
            blockSlice st.elems st.blocks j := by
        intro j hj hj0
        have hgj : (st.blocks.set 0 (x, st.blocks[0].2))[j]? = st.blocks[j]? :=
          List.getElem?_set_ne (Ne.symm hj0)
        have hgj1 : (st.blocks.set 0 (x, st.blocks[0].2))[j + 1]? = st.blocks[j + 1]? :=
          List.getElem?_set_ne (by omega)
        simp only [blockSlice_eq, hgj, hgj1, List.getElem?_eq_getElem hj]
        set P : α → Bool := fun y ↦
          decide (st.blocks[j].1 ≤ y) &&
            match st.blocks[j + 1]? with | none => true | some (k', _) => decide (y < k')
        have hPx : P x = false := by
          simp only [P, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          intro hle
          have hk0j : k0 < st.blocks[j].1 := by
            have := List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise 0 j hbt_pos hj
              (by omega)
            dsimp only [DynPartition1D.blocks_eq] at hp0_eq ⊢
            simpa [hp0_eq] using this
          exact (lt_irrefl x (hxlt.trans (hk0j.trans_le hle))).elim
        rw [show et' = BTree.insert 2 x () st.elemTree from hins.1]
        exact (filter_keys_insert_unit h.elem_wf hx P).2 hPx
      have hres := resizeBlockM_spec h het'_wf hbt_pos hgtL hltR hkeys_sub' hhead' hslice_0
        hslice_ne
      have hres_eq : resizeBlockM et' k0 x id0 s0 (s0 + 1) st =
          resizeBlockM et' st.blocks[0].1 x st.blocks[0].2
            (blockSlice st.elems st.blocks 0).length (s0 + 1) st := by
        simp [hp0_eq, s0]
      have hm_ret : (rawInsertElemM x st).ret =
          ((resizeBlockM et' st.blocks[0].1 x st.blocks[0].2
            (blockSlice st.elems st.blocks 0).length (s0 + 1) st).ret, id0) := by
        simp only [rawInsertElemM, et', TimeM.ret_bind, TimeM.ret_pure, hmin.1, hmin_eq, hxlt,
          ↓reduceIte, hlu_eq]
        rw [hres_eq]
      rw [hm_ret]
      dsimp only
      have hres_et := hres.2.2.1
      refine ⟨hres.1, by simp only [DynPartition1D.size_eq, hres_et]; exact het'_sz,
        fun y ↦ by rw [DynPartition1D.elems_eq, hres_et]; exact het'_mem y, ?_, ?_⟩
      · simp only [hsz_pos, ↓reduceIte]
        refine ⟨0, hbt_pos, by rw [hp0_eq], ?_, hres.2.2.2.2.2.1, hres.2.2.2.1, ?_⟩
        · simpa [DynPartition1D.blockSizes_eq, s0] using hres.2.2.2.2.1
        · dsimp only [DynPartition1D.activeIds_eq]
          rw [hres.2.1]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.length_map, List.length_set] at hj1
          simp only [List.getElem_map]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp [List.getElem_set_ne (Ne.symm hj0)]
      · simp only [rawInsertElemM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, hxlt,
          ↓reduceIte, hlu_eq, add_zero]
        change (btInsertM x () st.elemTree).time + ((btMinM st.blockTree).time +
          ((btLookupM id0 st.idInfo).time +
            (resizeBlockM et' k0 x id0 s0 (s0 + 1) st).time)) ≤
          340 * (Nat.log 2 (st.size + 2) + 1)
        rw [hres_eq]
        have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by simp [DynPartition1D.size_eq])
        have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
        have t0 := hins.2.2; have t1 := hmin.2; have t2 := hlu_spec.2; have t3 := hres.2.2.2.2.2.2
        omega
    · -- Case 3: `k0 ≤ x`, hence `k0 < x` (since `x ∉ st.elems` and `k0 ∈ st.elems`).
      have hk0_lt_x : k0 < x := by
        refine lt_of_le_of_ne (not_lt.mp hxlt) ?_
        intro heq
        exact hx (heq ▸ h.block_keys_sub (k0, id0) (hp0_eq ▸ List.getElem_mem hbt_pos))
      have hpred := btPredM_spec h.block_wf x
      have hpred_some : ∃ p, st.blockTree.pred? x = some p := by
        cases hp : st.blockTree.pred? x with
        | some p => exact ⟨p, rfl⟩
        | none =>
          exfalso
          have hge := (BTree.pred?_eq_none_iff h.block_wf x).mp hp (k0, id0)
            (hp0_eq ▸ List.getElem_mem hbt_pos)
          exact not_le.mpr hk0_lt_x hge
      obtain ⟨⟨ki, idi⟩, hpred_eq⟩ := hpred_some
      have hpred_iff := (BTree.pred?_eq_some_iff h.block_wf x).mp hpred_eq
      rcases List.getElem_of_mem hpred_iff.1 with ⟨i, hi_raw, hbi_eq⟩
      have hi : i < st.blocks.length := hi_raw
      have hbi_blocks : st.blocks[i] = (ki, idi) := hbi_eq
      have hki_lt_x : ki < x := hpred_iff.2.1
      have hx_lt_next : ∀ hi1 : i + 1 < st.blocks.length, x < st.blocks[i + 1].1 := by
        intro hi1
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · exact hx (heq ▸ h.block_keys_sub _ (List.getElem_mem hi1))
        · have hle_ki := hpred_iff.2.2 st.blocks[i + 1] (List.getElem_mem hi1) hlt
          have hki_lt : st.blocks[i].1 < st.blocks[i + 1].1 :=
            List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega)
          rw [hbi_blocks] at hki_lt
          exact not_le.mpr hki_lt hle_ki
      set si := (blockSlice st.elems st.blocks i).length
      have hlu_spec := btLookupM_spec h.idInfo_wf idi
      have hlu_eq : (btLookupM idi st.idInfo).ret = some (ki, si) := by
        rw [hlu_spec.1]
        exact (h.idInfo_spec idi ki si).mpr ⟨i, hi, hbi_eq, rfl⟩
      have hgtL : ∀ h0 : 0 < i, st.blocks[i - 1].1 < ki := fun h0 ↦ by
        have hlt : st.blocks[i - 1].1 < st.blocks[i].1 :=
          List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i - 1) i (by omega) hi
            (by omega)
        rw [hbi_blocks] at hlt
        exact hlt
      have hltR : ∀ hi1 : i + 1 < st.blocks.length, ki < st.blocks[i + 1].1 := fun hi1 ↦ by
        have hlt : st.blocks[i].1 < st.blocks[i + 1].1 :=
          List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega)
        rw [hbi_blocks] at hlt
        exact hlt
      have hset_self : st.blocks.set i (ki, st.blocks[i].2) = st.blocks := by
        have : (ki, st.blocks[i].2) = st.blocks[i] := by rw [hbi_blocks]
        rw [this, List.set_getElem_self]
      have hkeys_sub' : ∀ p ∈ st.blocks.set i (ki, st.blocks[i].2), p.1 ∈ et'.keys := by
        rw [hset_self]
        exact fun p hp ↦ (het'_mem p.1).mpr (Or.inr (h.block_keys_sub p hp))
      have hhead' : (st.blocks.set i (ki, st.blocks[i].2)).head?.map Prod.fst = et'.keys.head? := by
        rw [hset_self, h.head_eq]
        have hk0_head : st.elems.head? = some k0 := by
          have := h.head_eq
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbt_pos, hp0_eq] at this
          exact this.symm
        rw [hk0_head]
        cases hke : et'.keys with
        | nil =>
          have : x ∈ et'.keys := (het'_mem x).mpr (Or.inl rfl)
          rw [hke] at this; simp at this
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq]
          have hpw : (a :: as).Pairwise (· < ·) :=
            hke ▸ List.isSortedAssoc_iff_pairwise.mp het'_wf.sorted
          have hk0_mem : k0 ∈ a :: as :=
            hke ▸ (het'_mem k0).mpr
              (Or.inr (h.block_keys_sub _ (hp0_eq ▸ List.getElem_mem hbt_pos)))
          have hak0 : a ≤ k0 := head_le_of_pairwise hpw rfl k0 hk0_mem
          have hk0a : k0 ≤ a := by
            rcases (het'_mem a).mp (hke ▸ List.mem_cons_self) with rfl | haold
            · exact hk0_lt_x.le
            · exact head_le_of_pairwise h.elems_pairwise hk0_head a haold
          exact le_antisymm hk0a hak0
      have hslice_i : (blockSlice et'.keys (st.blocks.set i (ki, st.blocks[i].2)) i).length =
          si + 1 := by
        rw [hset_self]
        set P : α → Bool := fun y ↦
          decide (st.blocks[i].1 ≤ y) &&
            match st.blocks[i + 1]? with | none => true | some (k', _) => decide (y < k')
        have hPx : P x = true := by
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, hbi_blocks]
          refine ⟨hki_lt_x.le, ?_⟩
          by_cases hi1 : i + 1 < st.blocks.length
          · rw [List.getElem?_eq_getElem hi1]; simp [hx_lt_next hi1]
          · rw [List.getElem?_eq_none (not_lt.mp hi1)]
        have hfilt := filter_keys_insert_unit h.elem_wf hx P
        have hget_i : st.blocks[i]? = some st.blocks[i] := List.getElem?_eq_getElem hi
        simp only [blockSlice_eq, hget_i]
        change (et'.keys.filter P).length = si + 1
        rw [show et' = BTree.insert 2 x () st.elemTree from hins.1, hfilt.1, hPx]
        simp only [↓reduceIte, si, blockSlice_eq, hget_i, DynPartition1D.elems_eq]
        rfl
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
              · subst heq; rw [hbi_blocks]
              · have := List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) i hj1 hi
                  (by omega)
                dsimp only [DynPartition1D.blocks_eq] at hbi_blocks ⊢
                rw [hbi_blocks] at this; exact this.le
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
        rw [show et' = BTree.insert 2 x () st.elemTree from hins.1]
        exact (filter_keys_insert_unit h.elem_wf hx P).2 hPx
      have hres := resizeBlockM_spec h het'_wf hi hgtL hltR hkeys_sub' hhead' hslice_i hslice_ne
      have hres_eq : resizeBlockM et' ki ki idi si (si + 1) st =
          resizeBlockM et' st.blocks[i].1 ki st.blocks[i].2
            (blockSlice st.elems st.blocks i).length (si + 1) st := by
        simp [hbi_blocks, si]
      have hm_ret : (rawInsertElemM x st).ret =
          ((resizeBlockM et' st.blocks[i].1 ki st.blocks[i].2
            (blockSlice st.elems st.blocks i).length (si + 1) st).ret, idi) := by
        simp only [rawInsertElemM, et', TimeM.ret_bind, TimeM.ret_pure, hmin.1, hmin_eq, hxlt,
          ↓reduceIte, hpred.1, hpred_eq, hlu_eq]
        rw [hres_eq]
      rw [hm_ret]
      dsimp only
      have hres_et := hres.2.2.1
      refine ⟨hres.1, by simp only [DynPartition1D.size_eq, hres_et]; exact het'_sz,
        fun y ↦ by rw [DynPartition1D.elems_eq, hres_et]; exact het'_mem y, ?_, ?_⟩
      · simp only [hsz_pos, ↓reduceIte]
        refine ⟨i, hi, by rw [hbi_blocks], ?_, hres.2.2.2.2.2.1, hres.2.2.2.1, ?_⟩
        · simpa [DynPartition1D.blockSizes_eq, si] using hres.2.2.2.2.1
        · dsimp only [DynPartition1D.activeIds_eq]
          rw [hres.2.1, hset_self]
      · simp only [rawInsertElemM, TimeM.time_bind, TimeM.time_pure, hmin.1, hmin_eq, hxlt,
          ↓reduceIte, hpred.1, hpred_eq, hlu_eq, add_zero]
        change (btInsertM x () st.elemTree).time + ((btMinM st.blockTree).time +
          ((btPredM x st.blockTree).time + ((btLookupM idi st.idInfo).time +
            (resizeBlockM et' ki ki idi si (si + 1) st).time))) ≤
          340 * (Nat.log 2 (st.size + 2) + 1)
        rw [hres_eq]
        have hl0 : Nat.log 2 (st.elemTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by simp [DynPartition1D.size_eq])
        have hl1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
        have hl2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size_eq]; omega)
        have t0 := hins.2.2; have t1 := hmin.2; have t2 := hpred.2
        have t3 := hlu_spec.2; have t4 := hres.2.2.2.2.2.2
        omega

/-- Helper: filtering a strictly key-sorted association list by `p.1 ≠ l[i].1` gives
`l.eraseIdx i`. -/
theorem filter_ne_getElem_eq_eraseIdx {β : Type} :
    ∀ (l : List (α × β)) (i : ℕ) (hi : i < l.length),
      l.Pairwise (fun a b ↦ a.1 < b.1) →
      l.filter (fun p ↦ decide (p.1 ≠ l[i].1)) = l.eraseIdx i
  | [], _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | a :: rest, 0, _, hpw => by
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hpw
    have hself : decide (a.1 ≠ a.1) = false := decide_eq_false (not_not.mpr rfl)
    simp only [List.getElem_cons_zero, List.filter_cons, hself, List.eraseIdx_zero, List.tail_cons]
    refine List.filter_eq_self.mpr fun p hp ↦ ?_
    exact decide_eq_true (ne_of_gt (ha p hp))
  | a :: rest, i + 1, hi, hpw => by
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
    have hi' : i < rest.length := by simpa using hi
    have hane : decide (a.1 ≠ rest[i].1) = true :=
      decide_eq_true (ne_of_lt (ha rest[i] (List.getElem_mem hi')))
    simp only [List.getElem_cons_succ, List.filter_cons, hane, List.eraseIdx_cons_succ]
    exact congrArg (a :: ·) (filter_ne_getElem_eq_eraseIdx rest i hi' hrest)

/-- Helper: erasing a key `l[i].1` from a well-formed B-tree gives `toList = l.eraseIdx i`. -/
theorem toList_erase_at {β : Type} {tr : BTree α β} (h : tr.IsWF 2) {i : ℕ}
    (hi : i < tr.toList.length) :
    (BTree.erase 2 tr.toList[i].1 tr).toList = tr.toList.eraseIdx i := by
  rw [BTree.toList_erase h, SortedAssoc.erase_def]
  exact filter_ne_getElem_eq_eraseIdx tr.toList i hi h.sorted.pairwise


/-- When `st.size = 0`, `rawInsertElemM x st` creates a single block with ID `st.nextId`. -/
theorem rawInsertElemM_activeIds_of_zero {st : DynPartition1D α} (h : st.StructValid)
    (h0 : st.size = 0) (x : α) :
    (rawInsertElemM x st).ret.1.activeIds = [st.nextId] := by
  have hbt0 : st.blockTree.size = 0 := by
    have := h.blockCount_le_size; simp only [DynPartition1D.size_eq] at h0 this; omega
  have hbs_nil : st.blocks = [] := List.eq_nil_of_length_eq_zero (by
    simpa [DynPartition1D.blocks_eq, BTree.length_toList] using hbt0)
  have hmin_eq : st.blockTree.min? = none := (BTree.min?_eq_none_iff).mpr hbt0
  have hmin := btMinM_spec h.block_wf
  have hbt_ins := btInsertM_spec h.block_wf x st.nextId
  have hret0 : (rawInsertElemM x st).ret.1.blockTree =
      (btInsertM x st.nextId st.blockTree).ret := by
    simp [rawInsertElemM, hmin.1, hmin_eq]
  have hbs1 : (rawInsertElemM x st).ret.1.blocks = [(x, st.nextId)] := by
    change (rawInsertElemM x st).ret.1.blockTree.toList = _
    rw [hret0, hbt_ins.1, BTree.toList_insert h.block_wf]
    change SortedAssoc.insert x st.nextId st.blocks = _
    rw [hbs_nil]; simp [SortedAssoc.insert_nil]
  simp [DynPartition1D.activeIds_eq, hbs1]

end ElemOps

end Papers.arxiv_2007_08123
