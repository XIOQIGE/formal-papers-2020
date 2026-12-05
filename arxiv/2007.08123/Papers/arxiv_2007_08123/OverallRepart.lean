module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full `O(√(n log n))` Repartitioning Preparation Phase for Theorem 1

This module combines the three-region rebuilt-cell enumeration (`OverallRegions.lean`) with
old-cell erasure (`OverallCell.lean`) into `repartitionPrepareM` and proves its exact
correctness and `O((|allX| + |allY| + 1) log n + ∑_{c ∈ replacedOld} |cell c|)` tick bound.

## Main definitions

* `repartitionPrepareM`: complete deterministic repartitioning preparation phase.

## Main results

* `repartitionPrepareM_spec`: exact time bound, cleaned untouched `cells`/`colNonempty`, and
  complete nodup enumeration of all nonempty active cells in `replacedNew`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-- Full deterministic `O(√(n log n))` repartitioning preparation phase:
given `(part2D, cells, colNonempty)`, an update `op`, and the updated `(part2D', tx, ty)`,
computes `(cellsClean, colClean, rebuilt)` where:
- `cellsClean` & `colClean` retain all untouched cells and erase all touched old cells,
- `rebuilt` lists every nonempty active cell `(idX', idY', yLo', pairs)` in `replacedNew`,
  with no duplicate `(idX', idY')` keys and exact strictly `x`-sorted `(q, rankPair P' q)` pairs. -/
noncomputable def repartitionPrepareM {DS : Type} (op : UpdateOp)
    (part2D part2D' : DynPartition2D) (tx ty : List ℕ)
    (cells : BTree PQKey (CellEntry DS))
    (colNonempty : BTree ℕ (BTree ℝ ℕ)) :
    TimeM ℕ (BTree PQKey (CellEntry DS) × BTree ℕ (BTree ℝ ℕ) ×
      List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) := do
  let txU ← dedupNatM tx
  let tyU ← dedupNatM ty
  let txNewBounds ← blockBoundsM part2D'.partX txU
  let tyNewBounds ← blockBoundsM part2D'.partY tyU
  let tyOldBounds ← blockBoundsM part2D.partY tyU
  let allXOld ← btToListM part2D.partX.blockTree
  let allYOld ← btToListM part2D.partY.blockTree
  let r1 ← region1LoopM op part2D cells txU tyU txNewBounds allYOld
  let r2 ← region2LoopM op part2D cells txU tyU tyNewBounds allXOld
  let r3 ← region3CornerM op part2D part2D' cells txU tyU txNewBounds tyNewBounds
  let c1 ← eraseCellsByRowsM txU allYOld cells
  let c2 ← eraseCellsByColsM tyU allXOld c1
  let col1 ← eraseColsKeyM txU colNonempty
  let col2 ← eraseYKeysAllColsM txU tyOldBounds allXOld col1
  pure (c2, col2, r1 ++ (r2 ++ r3))


/-! ### Section 7: Complete Specification of `repartitionPrepareM` -/

private theorem idInfo_size_le_blocks {st : DynPartition1D ℝ} (h : st.StructValid) :
    st.idInfo.size ≤ st.blocks.length := by
  classical
  have hsub : st.idInfo.keys.toFinset ⊆ st.activeIds.toFinset := by
    intro id hid
    rcases List.mem_map.mp (List.mem_toFinset.mp hid) with ⟨kv, hkv, rfl⟩
    have hl : st.idInfo.lookup kv.1 = some kv.2 := by
      rw [BTree.lookup_eq h.idInfo_wf]; exact h.idInfo_wf.sorted.lookup_eq_some_iff.mpr hkv
    obtain ⟨i, hi, hbi, _⟩ := (h.idInfo_spec kv.1 kv.2.1 kv.2.2).mp hl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(kv.2.1, kv.1), hbi ▸ List.getElem_mem hi, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [BTree.keys, List.toFinset_card_of_nodup h.idInfo_wf.sorted.nodup_keys] at hcard
  have hle2 := List.toFinset_card_le st.activeIds
  have hlen1 : (st.idInfo.toList.map Prod.fst).length = st.idInfo.size := by
    rw [List.length_map, BTree.length_toList]
  have hlen2 : st.activeIds.length = st.blocks.length := by simp [DynPartition1D.activeIds_eq]
  omega

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hnc := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnc.1]), ih hnc.2]

/-- **Main specification of `repartitionPrepareM`**:
Given a valid 2D partition `part2D`, valid `(cells, colNonempty)`, a valid update `op`, and the
updated `(part2D', tx, ty)` from `part2D.insertM` / `part2D.deleteM`:
1. `repartitionPrepareM` returns `(cellsClean, colClean, rebuilt)` in exact deterministic time
   bounded by `O((|allXOld| + |allYOld| + 1) * log (n + 2) + ∑_{c ∈ replacedOld} |cell c|)`,
2. `cellsClean` holds ONLY the untouched nonempty active cells (each satisfying `CellEntryValid` on
   `part2D'`),
3. `colClean` holds ONLY the untouched nonempty `(idX, yKey ↦ idY)` entries (with exact `partY'`
   `firstKey`s), and
4. `rebuilt` is a nodup list (on `(idX', idY')`) of ALL nonempty active cells in `replacedNew`,
   each satisfying `RebuiltItemValid part2D'`. -/
theorem repartitionPrepareM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts) :
    let (part2D', tx, ty) := match op with
      | .insert p => (part2D.insertM p).ret
      | .delete p => (part2D.deleteM p).ret
    let replacedOld : Finset (ℕ × ℕ) :=
      (tx.toFinset ×ˢ part2D.partY.activeIds.toFinset) ∪
      (part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)
    let res := repartitionPrepareM op part2D part2D' tx ty cells colNonempty
    let (cellsClean, colClean, rebuilt) := res.ret
    res.time ≤
      (part2D.partX.blocks.length + part2D.partY.blocks.length + 1) *
        (1200 * (Nat.log 2 (part2D.pts.card + 2) + 1) + 50) +
      7600 * (Nat.log 2 (part2D.pts.card + 2) + 1) + 1000 +
      340 * (∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card) ∧
    cellsClean.IsWF 2 ∧ cellsClean.size ≤ part2D.pts.card ∧
    (∀ idX idY e, cellsClean.lookup ⟨idX, idY⟩ = some e →
      idX ∉ tx ∧ idY ∉ ty ∧ (idX, idY) ∈ part2D'.activeCells ∧
      CellEntryValid dsSpec part2D' idX idY e) ∧
    (∀ idX idY, idX ∉ tx → idY ∉ ty →
      (idX, idY) ∈ part2D'.activeCells → (part2D'.cell idX idY).Nonempty →
      ∃ e, cellsClean.lookup ⟨idX, idY⟩ = some e) ∧
    colClean.IsWF 2 ∧ colClean.size ≤ part2D.partX.blocks.length + part2D.partX.blocks.length ∧
    (∀ idX, idX ∈ tx ∨ idX ∉ part2D'.partX.activeIds → colClean.lookup idX = none) ∧
    (∀ idX rowTr, colClean.lookup idX = some rowTr →
      idX ∉ tx ∧ idX ∈ part2D'.partX.activeIds ∧
      rowTr.IsWF 2 ∧ rowTr.size ≤ part2D.partY.blocks.length ∧
      (∀ yKey idY, rowTr.lookup yKey = some idY ↔
        idY ∉ ty ∧ (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
        (part2D'.cell idX idY).Nonempty)) ∧
    (∀ idX idY, idX ∉ tx → idY ∉ ty →
      (idX, idY) ∈ part2D'.activeCells → (part2D'.cell idX idY).Nonempty →
      ∃ rowTr, colClean.lookup idX = some rowTr) ∧
    (rebuilt.map (fun it ↦ (it.1, it.2.1))).Nodup ∧
    (∀ it ∈ rebuilt, (it.1 ∈ tx ∨ it.2.1 ∈ ty) ∧ RebuiltItemValid part2D' it) ∧
    (∀ idX' idY', (idX' ∈ tx ∨ idY' ∈ ty) →
      (idX', idY') ∈ part2D'.activeCells → (part2D'.cell idX' idY').Nonempty →
      ∃ yLo' sub, (idX', idY', yLo', sub) ∈ rebuilt) := by
  classical
  -- Unify insert/delete hypotheses cleanly
  set upd := match op with
    | .insert p => (part2D.insertM p).ret
    | .delete p => (part2D.deleteM p).ret
  set part2D' := upd.1
  set tx := upd.2.1
  set ty := upd.2.2
  have hupd : part2D'.Valid ∧
      part2D'.pts = applyUpdate part2D.pts op ∧
      tx.length ≤ 15 ∧ ty.length ≤ 15 ∧
      (∀ idX, idX ∉ tx →
        (idX ∈ part2D'.partX.activeIds ↔ idX ∈ part2D.partX.activeIds) ∧
        part2D'.partX.blockElems idX = part2D.partX.blockElems idX) ∧
      (∀ idY, idY ∉ ty →
        (idY ∈ part2D'.partY.activeIds ↔ idY ∈ part2D.partY.activeIds) ∧
        part2D'.partY.blockElems idY = part2D.partY.blockElems idY) ∧
      (∀ idX idY, idX ∉ tx → idY ∉ ty →
        ((idX, idY) ∈ part2D'.activeCells ↔ (idX, idY) ∈ part2D.activeCells) ∧
        part2D'.cell idX idY = part2D.cell idX idY) ∧
      (∀ idX idY e, (idX, idY) ∈ part2D.activeCells → idX ∉ tx → idY ∉ ty →
        CellEntryValid dsSpec part2D idX idY e → CellEntryValid dsSpec part2D' idX idY e) ∧
      (match op with
        | .insert p =>
          (∀ idX, p.1 ∈ part2D'.partX.blockElems idX → idX ∈ tx) ∧
          (∀ idY, p.2 ∈ part2D'.partY.blockElems idY → idY ∈ ty)
        | .delete _ => True) := by
    cases op with
    | insert p =>
      have hi := DynPartition2D.insertM_spec h hvalidOp.1 hvalidOp.2
      have h1d := insertM_untouched_1d h hvalidOp.1 hvalidOp.2
      have hpb := insert_point_blocks_mem_touched h hvalidOp.1 hvalidOp.2
      refine ⟨hi.1, ?_, hi.2.2.1, hi.2.2.2.1, h1d.1, h1d.2, hi.2.2.2.2.1,
        fun idX idY e hact hx hy he ↦
          cellEntryValid_of_untouched_insert h hvalidOp.1 hvalidOp.2 hact hx hy he, hpb⟩
      rw [hi.2.1]; ext z
      exact Finset.mem_insert.trans (mem_applyUpdate_insert part2D.pts p z).symm
    | delete p =>
      have hd := DynPartition2D.deleteM_spec h hvalidOp
      have h1d := deleteM_untouched_1d h hvalidOp
      refine ⟨hd.1, ?_, hd.2.2.1, hd.2.2.2.1, h1d.1, h1d.2, hd.2.2.2.2.1,
        fun idX idY e hact hx hy he ↦
          cellEntryValid_of_untouched_delete h hvalidOp hact hx hy he, trivial⟩
      rw [hd.2.1]; ext z
      exact Finset.mem_erase.trans (mem_applyUpdate_delete part2D.pts p z).symm
  obtain ⟨h', hpts', htx_le, hty_le, huntX, huntY, hunt2D, huntE, hp_touched⟩ := hupd
  -- Step-by-step specs
  have hdx := dedupNatM_spec tx
  have hdy := dedupNatM_spec ty
  set txU := (dedupNatM tx).ret
  set tyU := (dedupNatM ty).ret
  have hbx := blockBoundsM_spec h'.2.1.1 txU hdx.1
  have hby := blockBoundsM_spec h'.2.2.1.1 tyU hdy.1
  have hbyO := blockBoundsM_spec h.2.2.1.1 tyU hdy.1
  set txNewBounds := (blockBoundsM part2D'.partX txU).ret
  set tyNewBounds := (blockBoundsM part2D'.partY tyU).ret
  set tyOldBounds := (blockBoundsM part2D.partY tyU).ret
  have halX := btToListM_spec h.2.1.1.block_wf
  have halY := btToListM_spec h.2.2.1.1.block_wf
  set allXOld := (btToListM part2D.partX.blockTree).ret
  set allYOld := (btToListM part2D.partY.blockTree).ret
  have hcard' : part2D'.pts.card ≤ part2D.pts.card + 1 := by
    rw [hpts']
    cases op with
    | insert p =>
      have : applyUpdate part2D.pts (.insert p) = insert p part2D.pts := by
        ext z; exact (mem_applyUpdate_insert part2D.pts p z).trans Finset.mem_insert.symm
      rw [this]; exact Finset.card_insert_le _ _
    | delete p =>
      have : applyUpdate part2D.pts (.delete p) = part2D.pts.erase p := by
        ext z
        exact (mem_applyUpdate_delete part2D.pts p z).trans Finset.mem_erase.symm
      rw [this]; exact le_trans Finset.card_erase_le (Nat.le_succ _)
  have hsz := DynPartition2D.sizes_eq_card h
  have hsz' := DynPartition2D.sizes_eq_card h'
  have hbx_bl_le : part2D'.partX.blockTree.size ≤ part2D.pts.card + 1 := by
    have h2 : part2D'.partX.blockTree.size ≤ part2D'.pts.card :=
      h'.2.1.1.blockCount_le_size.trans (le_of_eq hsz'.1)
    omega
  have hbx_id_le : part2D'.partX.idInfo.size ≤ part2D.pts.card + 1 := by
    have h1 := idInfo_size_le_blocks h'.2.1.1
    have h2 : part2D'.partX.blocks.length = part2D'.partX.blockTree.size := by
      simp [DynPartition1D.blocks_eq, BTree.length_toList]
    omega
  have hby_bl_le : part2D'.partY.blockTree.size ≤ part2D.pts.card + 1 := by
    have h2 : part2D'.partY.blockTree.size ≤ part2D'.pts.card :=
      h'.2.2.1.1.blockCount_le_size.trans (le_of_eq hsz'.2)
    omega
  have hby_id_le : part2D'.partY.idInfo.size ≤ part2D.pts.card + 1 := by
    have h1 := idInfo_size_le_blocks h'.2.2.1.1
    have h2 : part2D'.partY.blocks.length = part2D'.partY.blockTree.size := by
      simp [DynPartition1D.blocks_eq, BTree.length_toList]
    omega
  have hbyO_bl_le : part2D.partY.blockTree.size ≤ part2D.pts.card :=
    h.2.2.1.1.blockCount_le_size.trans (le_of_eq hsz.2)
  have hbyO_id_le : part2D.partY.idInfo.size ≤ part2D.pts.card := by
    have h1 := idInfo_size_le_blocks h.2.2.1.1
    have h2 : part2D.partY.blocks.length = part2D.partY.blockTree.size := by
      simp [DynPartition1D.blocks_eq, BTree.length_toList]
    omega
  have hbxO_bl_le : part2D.partX.blockTree.size ≤ part2D.pts.card :=
    h.2.1.1.blockCount_le_size.trans (le_of_eq hsz.1)
  have halX_eq : allXOld = part2D.partX.blocks := halX.1
  have halY_eq : allYOld = part2D.partY.blocks := halY.1
  have halX_len : allXOld.length = part2D.partX.blocks.length := congrArg List.length halX_eq
  have halY_len : allYOld.length = part2D.partY.blocks.length := congrArg List.length halY_eq
  have halX_nd : (allXOld.map Prod.snd).Nodup := by rw [halX_eq]; exact h.2.1.1.ids_nodup
  have halY_nd : (allYOld.map Prod.snd).Nodup := by rw [halY_eq]; exact h.2.2.1.1.ids_nodup
  have halX_act : ∀ kv ∈ allXOld, kv.2 ∈ part2D.partX.activeIds := fun kv hkv ↦
    List.mem_map.mpr ⟨kv, halX_eq ▸ hkv, rfl⟩
  have halY_act : ∀ kv ∈ allYOld, kv.2 ∈ part2D.partY.activeIds ∧
      ∃ s, part2D.partY.idInfo.lookup kv.2 = some (kv.1, s) := by
    intro kv hkv
    have hmem : kv ∈ part2D.partY.blocks := halY_eq ▸ hkv
    refine ⟨List.mem_map.mpr ⟨kv, hmem, rfl⟩, ?_⟩
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨(blockSlice part2D.partY.elems part2D.partY.blocks i).length,
      (h.2.2.1.1.idInfo_spec kv.2 kv.1 _).mpr ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩⟩
  have huntX_u : ∀ idX, idX ∉ txU →
      (idX ∈ part2D'.partX.activeIds ↔ idX ∈ part2D.partX.activeIds) ∧
      part2D'.partX.blockElems idX = part2D.partX.blockElems idX :=
    fun idX hnot ↦ huntX idX (fun hm ↦ hnot ((hdx.2.1 idX).mpr hm))
  have huntY_u : ∀ idY, idY ∉ tyU →
      (idY ∈ part2D'.partY.activeIds ↔ idY ∈ part2D.partY.activeIds) ∧
      part2D'.partY.blockElems idY = part2D.partY.blockElems idY :=
    fun idY hnot ↦ huntY idY (fun hm ↦ hnot ((hdy.2.1 idY).mpr hm))
  have hr1 := region1LoopM_spec h h' ht op hvalidOp hpts' txU tyU hdx.1
    (hdx.2.2.1.trans htx_le) (hdy.2.2.1.trans hty_le) huntX_u huntY_u
    (by cases op with
      | insert p => intro idY hpY; exact (hdy.2.1 idY).mpr (hp_touched.2 idY hpY)
      | delete _ => trivial)
    txNewBounds (hbx.2.1.trans (hdx.2.2.1.trans htx_le)) hbx.2.2.1
    (fun b hb ↦ let hb' := hbx.2.2.2.1 b hb; ⟨hb'.1, hb'.2.1, hb'.2.2.2⟩) hbx.2.2.2.2
    allYOld halY_nd halY_act
  have hr2 := region2LoopM_spec h h' ht op hvalidOp hpts' txU tyU hdy.1
    (hdx.2.2.1.trans htx_le) (hdy.2.2.1.trans hty_le) huntX_u huntY_u
    (by cases op with
      | insert p => intro idX hpX; exact (hdx.2.1 idX).mpr (hp_touched.1 idX hpX)
      | delete _ => trivial)
    tyNewBounds (hby.2.1.trans (hdy.2.2.1.trans hty_le)) hby.2.2.1 hby.2.2.2.1 hby.2.2.2.2
    allXOld halX_nd halX_act
  have hr3 := region3CornerM_spec h h' ht op hvalidOp hpts' txU tyU hdx.1 hdy.1
    (hdx.2.2.1.trans htx_le) (hdy.2.2.1.trans hty_le) huntX_u huntY_u
    txNewBounds tyNewBounds
    (hbx.2.1.trans (hdx.2.2.1.trans htx_le)) (hby.2.1.trans (hdy.2.2.1.trans hty_le))
    hbx.2.2.1 hby.2.2.1
    (fun b hb ↦ let hb' := hbx.2.2.2.1 b hb; ⟨hb'.1, hb'.2.1, hb'.2.2.2⟩) hbx.2.2.2.2
    hby.2.2.2.1 hby.2.2.2.2
  have he1 := eraseCellsByRowsM_spec txU part2D.pts.card allYOld cells ht.1 ht.2.1
  set c1 := (eraseCellsByRowsM txU allYOld cells).ret
  have he2 := eraseCellsByColsM_spec tyU part2D.pts.card allXOld c1 he1.1 he1.2.1
  set c2 := (eraseCellsByColsM tyU allXOld c1).ret
  have hcol1 := eraseColsKeyM_spec part2D.partX.blocks.length txU colNonempty
    ht.2.2.2.2.1 ht.2.2.2.2.2.1
  set col1 := (eraseColsKeyM txU colNonempty).ret
  have hcol1_rows : ∀ idX rTr, col1.lookup idX = some rTr →
      rTr.IsWF 2 ∧ rTr.size ≤ part2D.partY.blocks.length := by
    intro idX rTr hl
    rw [hcol1.2.2.2 idX] at hl
    by_cases htx : idX ∈ txU
    · simp [htx] at hl
    · simp only [htx, ↓reduceIte] at hl
      have h0 := ht.2.2.2.2.2.2.2.1 idX rTr hl
      exact ⟨h0.2.1, h0.2.2.1⟩
  have hcol2 := eraseYKeysAllColsM_spec txU tyOldBounds
    part2D.partX.blocks.length part2D.partY.blocks.length
    (hdx.2.2.1.trans htx_le) (hbyO.2.1.trans (hdy.2.2.1.trans hty_le))
    allXOld col1 halX_nd hcol1.1 hcol1.2.1 hcol1_rows
  set col2 := (eraseYKeysAllColsM txU tyOldBounds allXOld col1).ret
  -- Sum bounds against `∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card`
  set replacedOld : Finset (ℕ × ℕ) :=
    (tx.toFinset ×ˢ part2D.partY.activeIds.toFinset) ∪
    (part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)
  have hsum_r1 :
      (allYOld.map (fun kv ↦ (txU.map (fun idX ↦ (part2D.cell idX kv.2).card)).sum)).sum ≤
      ∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card := by
    have htx_f : txU.toFinset = tx.toFinset := by ext z; simp [hdx.2.1]
    have hY_f : (allYOld.map Prod.snd).toFinset = part2D.partY.activeIds.toFinset := by
      rw [halY_eq]; rfl
    have hsub : txU.toFinset ×ˢ (allYOld.map Prod.snd).toFinset ⊆ replacedOld := by
      rw [htx_f, hY_f]; exact Finset.subset_union_left
    have heq1 : (allYOld.map (fun kv ↦ (txU.map (fun idX ↦ (part2D.cell idX kv.2).card)).sum)).sum =
        ∑ idY ∈ (allYOld.map Prod.snd).toFinset, ∑ idX ∈ txU.toFinset,
          (fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card) (idX, idY) := by
      have h1 : (allYOld.map (fun kv ↦ (txU.map (fun idX ↦ (part2D.cell idX kv.2).card)).sum)).sum =
          ((allYOld.map Prod.snd).map (fun idY ↦
            ∑ idX ∈ txU.toFinset, (part2D.cell idX idY).card)).sum := by
        rw [List.map_map]; congr 1
        exact List.map_congr_left fun kv _ ↦
          list_sum_map_eq_finset_sum txU hdx.1 (fun idX ↦ (part2D.cell idX kv.2).card)
      rw [h1]; exact list_sum_map_eq_finset_sum _ halY_nd _
    rw [heq1, ← Finset.sum_product_right (s := txU.toFinset)
      (t := (allYOld.map Prod.snd).toFinset) (f := fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card)]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_r2 :
      (allXOld.map (fun kv ↦ (tyU.map (fun idY ↦ (part2D.cell kv.2 idY).card)).sum)).sum ≤
      ∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card := by
    have hty_f : tyU.toFinset = ty.toFinset := by ext z; simp [hdy.2.1]
    have hX_f : (allXOld.map Prod.snd).toFinset = part2D.partX.activeIds.toFinset := by
      rw [halX_eq]; rfl
    have hsub : (allXOld.map Prod.snd).toFinset ×ˢ tyU.toFinset ⊆ replacedOld := by
      rw [hty_f, hX_f]; exact Finset.subset_union_right
    have heq2 : (allXOld.map (fun kv ↦ (tyU.map (fun idY ↦ (part2D.cell kv.2 idY).card)).sum)).sum =
        ∑ idX ∈ (allXOld.map Prod.snd).toFinset, ∑ idY ∈ tyU.toFinset,
          (fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card) (idX, idY) := by
      have h1 : (allXOld.map (fun kv ↦ (tyU.map (fun idY ↦ (part2D.cell kv.2 idY).card)).sum)).sum =
          ((allXOld.map Prod.snd).map (fun idX ↦
            ∑ idY ∈ tyU.toFinset, (part2D.cell idX idY).card)).sum := by
        rw [List.map_map]; congr 1
        exact List.map_congr_left fun kv _ ↦
          list_sum_map_eq_finset_sum tyU hdy.1 (fun idY ↦ (part2D.cell kv.2 idY).card)
      rw [h1]; exact list_sum_map_eq_finset_sum _ halX_nd _
    rw [heq2, ← Finset.sum_product (s := (allXOld.map Prod.snd).toFinset)
      (t := tyU.toFinset) (f := fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card)]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_r3 : (txU.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum ≤
      ∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card := by
    have heq3 : (txU.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum =
        ∑ idX ∈ txU.toFinset, ∑ idY ∈ tyU.toFinset,
          (fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card) (idX, idY) := by
      have h1 : (txU.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum =
          (txU.map (fun idX ↦ ∑ idY ∈ tyU.toFinset, (part2D.cell idX idY).card)).sum := by
        congr 1
        exact List.map_congr_left fun idX _ ↦
          list_sum_map_eq_finset_sum tyU hdy.1 (fun idY ↦ (part2D.cell idX idY).card)
      rw [h1]; exact list_sum_map_eq_finset_sum _ hdx.1 _
    rw [heq3, ← Finset.sum_product (s := txU.toFinset)
      (t := tyU.toFinset) (f := fun c : ℕ × ℕ ↦ (part2D.cell c.1 c.2).card)]
    calc ∑ c ∈ txU.toFinset ×ˢ tyU.toFinset, (part2D.cell c.1 c.2).card
        = ∑ c ∈ (txU.toFinset ×ˢ tyU.toFinset).filter (fun c ↦ c.2 ∈ part2D.partY.activeIds),
            (part2D.cell c.1 c.2).card := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro c hc hc_not
          simp only [Finset.mem_filter, hc, true_and] at hc_not
          have hna : c ∉ part2D.activeCells := fun ha ↦
            hc_not (DynPartition2D.mem_activeCells.mp ha).2
          rw [cell_eq_empty_of_not_active hna]; simp
      _ ≤ ∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card := by
          apply Finset.sum_le_sum_of_subset
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hc
          exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨List.mem_toFinset.mpr ((hdx.2.1 c.1).mp hc.1.1), List.mem_toFinset.mpr hc.2⟩)
  -- Unfold `repartitionPrepareM`
  dsimp only
  simp only [repartitionPrepareM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
    add_zero]
  set r1 := (region1LoopM op part2D cells txU tyU txNewBounds allYOld).ret
  set r2 := (region2LoopM op part2D cells txU tyU tyNewBounds allXOld).ret
  set r3 := (region3CornerM op part2D part2D' cells txU tyU txNewBounds tyNewBounds).ret
  -- Prove each conjunct
  have hcol2_sz : col2.size ≤ part2D.partX.blocks.length + part2D.partX.blocks.length := by
    have := hcol2.2.1; rwa [halX_len] at this
  refine ⟨?_, he2.1, he2.2.1, ?_, ?_, hcol2.1, hcol2_sz,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Time bound
    set L := Nat.log 2 (part2D.pts.card + 2) + 1
    set nX := part2D.partX.blocks.length
    set nY := part2D.partY.blocks.length
    have hlog1 : Nat.log 2 (part2D.pts.card + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b := 2) (show part2D.pts.card + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_bx1 : Nat.log 2 (part2D'.partX.idInfo.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D'.partX.idInfo.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_bx2 : Nat.log 2 (part2D'.partX.blockTree.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D'.partX.blockTree.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_by1 : Nat.log 2 (part2D'.partY.idInfo.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D'.partY.idInfo.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_by2 : Nat.log 2 (part2D'.partY.blockTree.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D'.partY.blockTree.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_byO1 : Nat.log 2 (part2D.partY.idInfo.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D.partY.idInfo.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_byO2 : Nat.log 2 (part2D.partY.blockTree.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D.partY.blockTree.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_bxO2 : Nat.log 2 (part2D.partX.blockTree.size + 1) + 1 ≤ L := by
      have := Nat.log_mono_right (b :=
        2) (show part2D.partX.blockTree.size + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_nX : Nat.log 2 (nX + 1) + 1 ≤ L := by
      have h1 : nX ≤ part2D.pts.card := by
        simpa [nX, DynPartition1D.blocks_eq, BTree.length_toList] using
          (h.2.1.1.blockCount_le_size.trans (le_of_eq hsz.1))
      have := Nat.log_mono_right (b := 2) (show nX + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have hlog_nY : Nat.log 2 (nY + 1) + 1 ≤ L := by
      have h1 : nY ≤ part2D.pts.card := by
        simpa [nY, DynPartition1D.blocks_eq, BTree.length_toList] using
          (h.2.2.1.1.blockCount_le_size.trans (le_of_eq hsz.2))
      have := Nat.log_mono_right (b := 2) (show nY + 1 ≤ part2D.pts.card + 2 by omega)
      omega
    have t_dx : (dedupNatM tx).time ≤ 225 := le_trans hdx.2.2.2 (Nat.mul_le_mul htx_le htx_le)
    have t_dy : (dedupNatM ty).time ≤ 225 := le_trans hdy.2.2.2 (Nat.mul_le_mul hty_le hty_le)
    have t_bx : (blockBoundsM part2D'.partX txU).time ≤ 300 * L := by
      have h1 := Nat.mul_le_mul (hdx.2.2.1.trans htx_le)
        (show 12 * (Nat.log 2 (part2D'.partX.idInfo.size + 1) + 1) +
          8 * (Nat.log 2 (part2D'.partX.blockTree.size + 1) + 1) ≤ 20 * L by omega)
      exact le_trans hbx.1 (by omega)
    have t_by : (blockBoundsM part2D'.partY tyU).time ≤ 300 * L := by
      have h1 := Nat.mul_le_mul (hdy.2.2.1.trans hty_le)
        (show 12 * (Nat.log 2 (part2D'.partY.idInfo.size + 1) + 1) +
          8 * (Nat.log 2 (part2D'.partY.blockTree.size + 1) + 1) ≤ 20 * L by omega)
      exact le_trans hby.1 (by omega)
    have t_byO : (blockBoundsM part2D.partY tyU).time ≤ 300 * L := by
      have h1 := Nat.mul_le_mul (hdy.2.2.1.trans hty_le)
        (show 12 * (Nat.log 2 (part2D.partY.idInfo.size + 1) + 1) +
          8 * (Nat.log 2 (part2D.partY.blockTree.size + 1) + 1) ≤ 20 * L by omega)
      exact le_trans hbyO.1 (by omega)
    have t_alX : (btToListM part2D.partX.blockTree).time ≤ nX * (4 * L + 1) := by
      have hszX : part2D.partX.blockTree.size = nX := by
        simp [nX, DynPartition1D.blocks_eq, BTree.length_toList]
      rw [hszX] at halX
      exact le_trans halX.2 (Nat.mul_le_mul_left nX (by omega))
    have t_alY : (btToListM part2D.partY.blockTree).time ≤ nY * (4 * L + 1) := by
      have hszY : part2D.partY.blockTree.size = nY := by
        simp [nY, DynPartition1D.blocks_eq, BTree.length_toList]
      rw [hszY] at halY
      exact le_trans halY.2 (Nat.mul_le_mul_left nY (by omega))
    have t_r1 : (region1LoopM op part2D cells txU tyU txNewBounds allYOld).time ≤
        nY * (420 * L + 30) + 31 * (∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card) := by
      have h1 := hr1.1
      rw [halY_len] at h1
      have h2 := Nat.mul_le_mul_left nY (show 420 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 30 ≤
        420 * L + 30 by omega)
      have h3 := Nat.mul_le_mul_left 31 hsum_r1
      linarith only [h1, h2, h3]
    have t_r2 : (region2LoopM op part2D cells txU tyU tyNewBounds allXOld).time ≤
        nX * (420 * L + 30) + 31 * (∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card) := by
      have h1 := hr2.1
      rw [halX_len] at h1
      have h2 := Nat.mul_le_mul_left nX (show 420 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 30 ≤
        420 * L + 30 by omega)
      have h3 := Nat.mul_le_mul_left 31 hsum_r2
      linarith only [h1, h2, h3]
    have t_r3 : (region3CornerM op part2D part2D' cells txU tyU txNewBounds tyNewBounds).time ≤
        6320 * L + 500 + 275 * (∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card) := by
      have h1 := hr3.1
      have h3 := Nat.mul_le_mul_left 275 hsum_r3
      linarith only [h1, h3]
    have t_e1 : (eraseCellsByRowsM txU allYOld cells).time ≤ nY * (360 * L) := by
      have h1 := he1.2.2.1; rw [halY_len] at h1
      have h2 : txU.length * (24 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤ 360 * L := by
        have hm := Nat.mul_le_mul (hdx.2.2.1.trans htx_le)
          (show 24 * (Nat.log 2 (part2D.pts.card + 1) + 1) ≤ 24 * L by omega)
        linarith only [hm]
      exact le_trans h1 (Nat.mul_le_mul_left nY h2)
    have t_e2 : (eraseCellsByColsM tyU allXOld c1).time ≤ nX * (360 * L) := by
      have h1 := he2.2.2.1; rw [halX_len] at h1
      have h2 : tyU.length * (24 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤ 360 * L := by
        have hm := Nat.mul_le_mul (hdy.2.2.1.trans hty_le)
          (show 24 * (Nat.log 2 (part2D.pts.card + 1) + 1) ≤ 24 * L by omega)
        linarith only [hm]
      exact le_trans h1 (Nat.mul_le_mul_left nX h2)
    have t_c1 : (eraseColsKeyM txU colNonempty).time ≤ 360 * L := by
      have h1 := hcol1.2.2.1
      have h2 := Nat.mul_le_mul (hdx.2.2.1.trans htx_le)
        (show 24 * (Nat.log 2 (nX + 1) + 1) ≤ 24 * L by omega)
      linarith only [h1, h2]
    have t_c2 : (eraseYKeysAllColsM txU tyOldBounds allXOld col1).time ≤ nX * (388 * L + 15) := by
      have h1 := hcol2.2.2.1; rw [halX_len] at h1
      have h2 : 15 + 28 * (Nat.log 2 (nX + 1) + 1) + 360 * (Nat.log 2 (nY + 1) + 1) ≤
          388 * L + 15 := by omega
      exact le_trans h1 (Nat.mul_le_mul_left nX h2)
    have hX_sum : nX * (4 * L + 1) + nX * (420 * L + 30) + nX * (360 * L) +
        nX * (388 * L + 15) ≤ nX * (1200 * L + 50) := by
      calc _ = nX * (1172 * L + 46) := by ring
        _ ≤ nX * (1200 * L + 50) := Nat.mul_le_mul_left nX (by omega)
    have hY_sum : nY * (4 * L + 1) + nY * (420 * L + 30) + nY * (360 * L) ≤
        nY * (1200 * L + 50) := by
      calc _ = nY * (784 * L + 31) := by ring
        _ ≤ nY * (1200 * L + 50) := Nat.mul_le_mul_left nY (by omega)
    have hXY_eq : nX * (1200 * L + 50) + nY * (1200 * L + 50) ≤
        (nX + nY + 1) * (1200 * L + 50) := by
      calc _ = (nX + nY) * (1200 * L + 50) := by ring
        _ ≤ (nX + nY + 1) * (1200 * L + 50) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [txNewBounds, tyNewBounds, tyOldBounds, c1, col1] at t_r1 t_r2 t_r3 t_e2 t_c2
    dsimp only [txU, tyU, allXOld, allYOld] at t_bx t_by t_byO t_r1 t_r2 t_r3 t_e1 t_e2 t_c1 t_c2
    linarith only [t_dx, t_dy, t_bx, t_by, t_byO, t_alX, t_alY, t_r1, t_r2, t_r3,
      t_e1, t_e2, t_c1, t_c2, hX_sum, hY_sum, hXY_eq]
  · -- cellsClean lookup = some e → untouched & valid on part2D'
    intro idX idY e hl
    rw [he2.2.2.2 ⟨idX, idY⟩, he1.2.2.2 ⟨idX, idY⟩] at hl
    by_cases h1 : idX ∈ allXOld.map Prod.snd ∧ idY ∈ tyU
    · simp [h1] at hl
    · simp only [h1, ↓reduceIte] at hl
      by_cases h2 : idX ∈ txU ∧ idY ∈ allYOld.map Prod.snd
      · simp [h2] at hl
      · simp only [h2, ↓reduceIte] at hl
        obtain ⟨hact, hev⟩ := ht.2.2.1 idX idY e hl
        have hact' := DynPartition2D.mem_activeCells.mp hact
        have hx_not : idX ∉ tx := by
          intro hin
          have hmemY : idY ∈ allYOld.map Prod.snd := by rw [halY_eq]; exact hact'.2
          exact h2 ⟨(hdx.2.1 idX).mpr hin, hmemY⟩
        have hy_not : idY ∉ ty := by
          intro hin
          have hmemX : idX ∈ allXOld.map Prod.snd := by rw [halX_eq]; exact hact'.1
          exact h1 ⟨hmemX, (hdy.2.1 idY).mpr hin⟩
        exact ⟨hx_not, hy_not, (hunt2D idX idY hx_not hy_not).1.mpr hact,
          huntE idX idY e hact hx_not hy_not hev⟩
  · -- cellsClean completeness on untouched nonempty active cells
    intro idX idY hx hy hact' hne'
    have hu := hunt2D idX idY hx hy
    have hact : (idX, idY) ∈ part2D.activeCells := hu.1.mp hact'
    have hne : (part2D.cell idX idY).Nonempty := hu.2 ▸ hne'
    obtain ⟨e, he⟩ := ht.2.2.2.1 idX idY hact hne
    refine ⟨e, ?_⟩
    rw [he2.2.2.2 ⟨idX, idY⟩, he1.2.2.2 ⟨idX, idY⟩]
    have h1 : ¬(idX ∈ allXOld.map Prod.snd ∧ idY ∈ tyU) :=
      fun h0 ↦ hy ((hdy.2.1 idY).mp h0.2)
    have h2 : ¬(idX ∈ txU ∧ idY ∈ allYOld.map Prod.snd) :=
      fun h0 ↦ hx ((hdx.2.1 idX).mp h0.1)
    simp only [h1, h2, ↓reduceIte, he]
  · -- colClean none on tx or inactive
    intro idX hbad
    by_cases htx : idX ∈ tx
    · rw [hcol2.2.2.2.1 idX (Or.inr ((hdx.2.1 idX).mpr htx)), hcol1.2.2.2 idX]
      simp [(hdx.2.1 idX).mpr htx]
    · have hna' : idX ∉ part2D'.partX.activeIds := hbad.resolve_left htx
      have hna : idX ∉ part2D.partX.activeIds := fun hm ↦ hna' ((huntX idX htx).1.mpr hm)
      have hnot_alX : idX ∉ allXOld.map Prod.snd := by rw [halX.1]; exact hna
      rw [hcol2.2.2.2.1 idX (Or.inl hnot_alX), hcol1.2.2.2 idX,
        ht.2.2.2.2.2.2.1 idX hna]
      simp
  · -- colClean lookup = some rowTr spec
    intro idX rowTr hl
    have htx_not : idX ∉ tx := by
      intro hin
      rw [hcol2.2.2.2.1 idX (Or.inr ((hdx.2.1 idX).mpr hin)), hcol1.2.2.2 idX] at hl
      simp [(hdx.2.1 idX).mpr hin] at hl
    have htxU_not : idX ∉ txU := fun hm ↦ htx_not ((hdx.2.1 idX).mp hm)
    by_cases hal : idX ∈ allXOld.map Prod.snd
    · have hspec := hcol2.2.2.2.2 idX hal htxU_not
      rw [hcol1.2.2.2 idX] at hspec
      simp only [htxU_not, ↓reduceIte] at hspec
      cases hlook : colNonempty.lookup idX with
      | none => rw [hlook] at hspec; rw [hspec] at hl; simp at hl
      | some rOld =>
        rw [hlook] at hspec
        obtain ⟨rTr', hrTr'_eq, hwf', hsz', hlu'⟩ := hspec
        rw [hrTr'_eq] at hl; cases hl
        have hold := ht.2.2.2.2.2.2.2.1 idX rOld hlook
        have hidX_act' : idX ∈ part2D'.partX.activeIds := (huntX idX htx_not).1.mpr hold.1
        refine ⟨htx_not, hidX_act', hwf', hsz', fun yKey idY ↦ ?_⟩
        rw [hlu' yKey]
        constructor
        · intro h1
          by_cases hex : ∃ b ∈ tyOldBounds, b.2.1 = yKey
          · simp [hex] at h1
          · simp only [hex, ↓reduceIte] at h1
            obtain ⟨⟨sO, hsO⟩, hneO⟩ := (hold.2.2.2 yKey idY).mp h1
            have hidY_act : idY ∈ part2D.partY.activeIds := by
              obtain ⟨i, hi, hbi, _⟩ := (h.2.2.1.1.idInfo_spec idY yKey sO).mp hsO
              exact List.mem_map.mpr ⟨(yKey, idY), hbi ▸ List.getElem_mem hi, rfl⟩
            have hy_not : idY ∉ ty := by
              intro hin
              obtain ⟨lo, hi?, hb⟩ := hbyO.2.2.2.2 idY ((hdy.2.1 idY).mpr hin) hidY_act
              obtain ⟨s1, hs1⟩ := (hbyO.2.2.2.1 (idY, lo, hi?) hb).2.2.1
              rw [hsO] at hs1; cases hs1
              exact hex ⟨(idY, lo, hi?), hb, rfl⟩
            have huy := huntY idY hy_not
            have hidY_act' : idY ∈ part2D'.partY.activeIds := huy.1.mpr hidY_act
            have hu2 := hunt2D idX idY htx_not hy_not
            obtain ⟨sN, hsN⟩ : ∃ sN, part2D'.partY.idInfo.lookup idY = some (yKey, sN) := by
              rcases List.mem_map.mp hidY_act' with ⟨b, hb, rfl⟩
              obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
              have hl' := (h'.2.2.1.1.idInfo_spec b.2 b.1
                (blockSlice part2D'.partY.elems part2D'.partY.blocks i).length).mpr
                ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩
              have hkeq := untouched_block_firstKey_eq h.2.2.1.1 h'.2.2.1.1 huy.2 hsO hl'
              exact ⟨_, hkeq ▸ hl'⟩
            exact ⟨hy_not, ⟨sN, hsN⟩, hu2.2.symm ▸ hneO⟩
        · rintro ⟨hy_not, ⟨sN, hsN⟩, hne'⟩
          have huy := huntY idY hy_not
          have hu2 := hunt2D idX idY htx_not hy_not
          have hidY_act' : idY ∈ part2D'.partY.activeIds := by
            obtain ⟨i, hi, hbi, _⟩ := (h'.2.2.1.1.idInfo_spec idY yKey sN).mp hsN
            exact List.mem_map.mpr ⟨(yKey, idY), hbi ▸ List.getElem_mem hi, rfl⟩
          have hidY_act : idY ∈ part2D.partY.activeIds := huy.1.mp hidY_act'
          obtain ⟨sO, hsO⟩ : ∃ sO, part2D.partY.idInfo.lookup idY = some (yKey, sO) := by
            rcases List.mem_map.mp hidY_act with ⟨b, hb, rfl⟩
            obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
            have hl0 := (h.2.2.1.1.idInfo_spec b.2 b.1
              (blockSlice part2D.partY.elems part2D.partY.blocks i).length).mpr
              ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩
            have hkeq := untouched_block_firstKey_eq h.2.2.1.1 h'.2.2.1.1 huy.2 hl0 hsN
            exact ⟨_, hkeq ▸ hl0⟩
          have hnot_ex : ¬∃ b ∈ tyOldBounds, b.2.1 = yKey := by
            rintro ⟨b, hb, hbe⟩
            have hbi := hbyO.2.2.2.1 b hb
            obtain ⟨sb, hsb⟩ := hbi.2.2.1
            rw [hbe] at hsb
            obtain ⟨i1, hi1, hbi1, _⟩ := (h.2.2.1.1.idInfo_spec b.1 yKey sb).mp hsb
            obtain ⟨i2, hi2, hbi2, _⟩ := (h.2.2.1.1.idInfo_spec idY yKey sO).mp hsO
            have hpeq : part2D.partY.blocks[i1] = part2D.partY.blocks[i2] :=
              h.2.2.1.1.block_wf.sorted.eq_of_fst_eq (List.getElem_mem hi1) (List.getElem_mem hi2)
                (by rw [hbi1, hbi2])
            rw [hbi1, hbi2] at hpeq
            have hid_eq : b.1 = idY := (Prod.mk.inj hpeq).2
            exact hy_not ((hdy.2.1 idY).mp (hid_eq ▸ hbi.1))
          simp only [hnot_ex, ↓reduceIte]
          exact (hold.2.2.2 yKey idY).mpr ⟨⟨sO, hsO⟩, hu2.2 ▸ hne'⟩
    · have hna : idX ∉ part2D.partX.activeIds := by
        change idX ∉ part2D.partX.blocks.map Prod.snd
        rwa [← halX_eq]
      rw [hcol2.2.2.2.1 idX (Or.inl hal), hcol1.2.2.2 idX,
        ht.2.2.2.2.2.2.1 idX hna] at hl
      simp at hl
  · -- colClean completeness on untouched nonempty active cells
    intro idX idY hx hy hact' hne'
    have hu := hunt2D idX idY hx hy
    have hact : (idX, idY) ∈ part2D.activeCells := hu.1.mp hact'
    have hne : (part2D.cell idX idY).Nonempty := hu.2 ▸ hne'
    obtain ⟨rOld, hrOld⟩ := ht.2.2.2.2.2.2.2.2 idX idY hact hne
    have hal : idX ∈ allXOld.map Prod.snd := by
      rw [halX_eq]; exact (DynPartition2D.mem_activeCells.mp hact).1
    have htxU_not : idX ∉ txU := fun hm ↦ hx ((hdx.2.1 idX).mp hm)
    have hspec := hcol2.2.2.2.2 idX hal htxU_not
    rw [hcol1.2.2.2 idX] at hspec
    simp only [htxU_not, ↓reduceIte, hrOld] at hspec
    obtain ⟨rTr', hrTr'_eq, _, _, _⟩ := hspec
    exact ⟨rTr', hrTr'_eq⟩
  · -- rebuilt nodup on (idX', idY')
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨hr1.2.1, ⟨hr2.2.1, hr3.2.1, fun p1 hp2 p2 hp3 heq_p ↦ ?_⟩,
      fun p1 hp1 p2 hp23 heq_p ↦ ?_⟩
    · rcases List.mem_map.mp hp2 with ⟨it2, hit2, rfl⟩
      rcases List.mem_map.mp hp3 with ⟨it3, hit3, rfl⟩
      have h2 := hr2.2.2.1 it2 hit2
      have h3 := hr3.2.2.1 it3 hit3
      exact h2.1 ((Prod.mk.inj heq_p).1 ▸ h3.1)
    · rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
      rcases List.mem_append.mp hp23 with hp2 | hp3
      · rcases List.mem_map.mp hp2 with ⟨it2, hit2, rfl⟩
        have h1 := hr1.2.2.1 it1 hit1
        have h2 := hr2.2.2.1 it2 hit2
        exact h1.2.1 ((Prod.mk.inj heq_p).2 ▸ h2.2.1)
      · rcases List.mem_map.mp hp3 with ⟨it3, hit3, rfl⟩
        have h1 := hr1.2.2.1 it1 hit1
        have h3 := hr3.2.2.1 it3 hit3
        exact h1.2.1 ((Prod.mk.inj heq_p).2 ▸ h3.2.1)
  · -- Every item in rebuilt is in replacedNew and valid
    intro it hit
    rcases List.mem_append.mp hit with h1 | h23
    · have hi := hr1.2.2.1 it h1
      exact ⟨Or.inl ((hdx.2.1 it.1).mp hi.1), hi.2.2.2⟩
    · rcases List.mem_append.mp h23 with h2 | h3
      · have hi := hr2.2.2.1 it h2
        exact ⟨Or.inr ((hdy.2.1 it.2.1).mp hi.2.1), hi.2.2.2⟩
      · have hi := hr3.2.2.1 it h3
        exact ⟨Or.inl ((hdx.2.1 it.1).mp hi.1), hi.2.2⟩
  · -- Completeness of rebuilt over all nonempty replacedNew active cells
    intro idX' idY' hrep hact' hne'
    have hact_p := DynPartition2D.mem_activeCells.mp hact'
    by_cases hx : idX' ∈ txU
    · by_cases hy : idY' ∈ tyU
      · obtain ⟨yLo', sub, hm⟩ := hr3.2.2.2 idX' idY' hx hy hact' hne'
        exact ⟨yLo', sub, List.mem_append_right _ (List.mem_append_right _ hm)⟩
      · have hidY_old : idY' ∈ part2D.partY.activeIds := (huntY_u idY' hy).1.mp hact_p.2
        rcases List.mem_map.mp hidY_old with ⟨b, hb, rfl⟩
        obtain ⟨yLo', sub, hm⟩ := hr1.2.2.2 idX' b.2 hx hy ⟨b.1, halY_eq.symm ▸ hb⟩ hact' hne'
        exact ⟨yLo', sub, List.mem_append_left _ hm⟩
    · have hy : idY' ∈ tyU :=
        (hdy.2.1 idY').mpr (hrep.resolve_left fun hm ↦ hx ((hdx.2.1 idX').mpr hm))
      have hidX_old : idX' ∈ part2D.partX.activeIds := (huntX_u idX' hx).1.mp hact_p.1
      rcases List.mem_map.mp hidX_old with ⟨b, hb, rfl⟩
      obtain ⟨yLo', sub, hm⟩ := hr2.2.2.2 b.2 idY' hx hy ⟨b.1, halX_eq.symm ▸ hb⟩ hact' hne'
      exact ⟨yLo', sub, List.mem_append_right _ (List.mem_append_left _ hm)⟩

end Papers.arxiv_2007_08123
