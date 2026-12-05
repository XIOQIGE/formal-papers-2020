module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Cell Invariants, Extraction, and Old-Cell Erasure for Theorem 1

This module defines `CellEntry`, `CellEntryValid`, `CellTableValid`, `RebuiltItemValid`,
sorted-list merging and rank-shifting extraction (`mergePairListsM`, `extractShiftedCellM`,
`collectRowListsM`, `collectColListsM`), untouched-cell rigidity preservation, and old-cell
erasure primitives (`eraseCellsByRowsM`, `eraseCellsByColsM`, `eraseColsKeyM`,
`eraseYKeysAllColsM`) used by `OverallRegions.lean` and `OverallRepart.lean`.

## Main definitions

* `CellEntry`, `CellEntryValid`, `CellTableValid`, `RebuiltItemValid`
* `mergePairListsM`, `extractShiftedCellM`, `collectRowListsM`, `collectColListsM`
* `eraseRowCellsM`, `eraseCellsByRowsM`, `eraseColCellsM`, `eraseCellsByColsM`,
  `eraseColsKeyM`, `eraseYKeysFromRowM`, `eraseYKeysAllColsM`

## Main results

* `cellTableValid_empty`, `cellEntryValid_of_untouched_insert`, `cellEntryValid_of_untouched_delete`
* `mergePairListsM_spec`, `extractShiftedCellM_spec`, `collectRowListsM_spec`,
  `collectColListsM_spec`
* `eraseCellsByRowsM_spec`, `eraseCellsByColsM_spec`, `eraseColsKeyM_spec`,
  `eraseYKeysAllColsM_spec`
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 1: Cell Entry & Table Invariants -/

/-- Per-cell data stored for each nonempty active grid cell `(idX, idY)`:
its strictly `x`-sorted `(origPt, buildRank)` list, a representative `(rep, repRank)` in that list
(for `O(log n)` recovery of the current rigid shift `(a, b)`), and its rigid-subset query structure
`ds` (`MinRigidStruct` or `MaxRigidStruct`). -/
structure CellEntry (DS : Type) where
  /-- Strictly `x`-sorted list of `(origPt, buildRank)` pairs for this cell. -/
  pairs : List (Point2D × Point2D)
  /-- Representative point belonging to `pairs`. -/
  rep : Point2D
  /-- Build-time rank pair stored for `rep`. -/
  repRank : Point2D
  /-- Rigid-subset query structure (`MinRigidStruct` or `MaxRigidStruct`). -/
  ds : DS

/-- Validity of a single nonempty cell entry `e` for cell `(idX, idY)` at state `part2D`,
parameterized by the query-structure specification `dsSpec` on `e.pairs`. -/
@[expose] def CellEntryValid {DS : Type} (dsSpec : List (Point2D × Point2D) → DS → Prop)
    (part2D : DynPartition2D) (idX idY : ℕ) (e : CellEntry DS) : Prop :=
  e.pairs ≠ [] ∧
  e.pairs.Pairwise (fun u v ↦ u.1.1 < v.1.1) ∧
  (∀ q, (∃ r, (q, r) ∈ e.pairs) ↔ q ∈ part2D.cell idX idY) ∧
  (e.rep, e.repRank) ∈ e.pairs ∧
  (∃ a b : ℝ, ∀ pr ∈ e.pairs,
    pr.2.1 = (rankX part2D.pts pr.1 : ℝ) + a ∧ pr.2.2 = (rankY part2D.pts pr.1 : ℝ) + b) ∧
  dsSpec e.pairs e.ds

/-- Full validity of the per-cell data table `cells` and per-column nonempty-row index `colNonempty`
against a valid 2D partition `part2D`. -/
@[expose] def CellTableValid {DS : Type} (dsSpec : List (Point2D × Point2D) → DS → Prop)
    (part2D : DynPartition2D)
    (cells : BTree PQKey (CellEntry DS))
    (colNonempty : BTree ℕ (BTree ℝ ℕ)) : Prop :=
  cells.IsWF 2 ∧
  cells.size ≤ part2D.pts.card ∧
  (∀ idX idY e, cells.lookup ⟨idX, idY⟩ = some e →
    (idX, idY) ∈ part2D.activeCells ∧ CellEntryValid dsSpec part2D idX idY e) ∧
  (∀ idX idY, (idX, idY) ∈ part2D.activeCells → (part2D.cell idX idY).Nonempty →
    ∃ e, cells.lookup ⟨idX, idY⟩ = some e) ∧
  colNonempty.IsWF 2 ∧
  colNonempty.size ≤ part2D.partX.blocks.length ∧
  (∀ idX, idX ∉ part2D.partX.activeIds → colNonempty.lookup idX = none) ∧
  (∀ idX rowTr, colNonempty.lookup idX = some rowTr →
    idX ∈ part2D.partX.activeIds ∧
    rowTr.IsWF 2 ∧
    rowTr.size ≤ part2D.partY.blocks.length ∧
    (∀ yKey idY, rowTr.lookup yKey = some idY ↔
      (∃ s, part2D.partY.idInfo.lookup idY = some (yKey, s)) ∧
      (part2D.cell idX idY).Nonempty)) ∧
  (∀ idX idY, (idX, idY) ∈ part2D.activeCells → (part2D.cell idX idY).Nonempty →
    ∃ rowTr, colNonempty.lookup idX = some rowTr)

/-- The empty cell table and column index are valid for `DynPartition2D.empty`. -/
theorem cellTableValid_empty {DS : Type} (dsSpec : List (Point2D × Point2D) → DS → Prop) :
    CellTableValid dsSpec DynPartition2D.empty .leaf .leaf := by
  have he := DynPartition2D.empty_spec
  have hleaf : ∀ {α β : Type} [LinearOrder α], (BTree.leaf : BTree α β).IsWF 2 :=
    fun {_ _ _} ↦ ⟨by omega, by simp [BTree.rootKeys], fun h ↦ absurd rfl h,
      fun _ h ↦ by simp [BTree.children] at h, .leaf,
      by simp [BTree.toList_leaf, List.isSortedAssoc_nil]⟩
  refine ⟨hleaf, by simp [BTree.size_leaf],
    fun _ _ _ h ↦ by simp [BTree.lookup_leaf] at h,
    fun idX idY hact _ ↦ by rw [he.2.1] at hact; simp at hact,
    hleaf, by simp [BTree.size_leaf],
    fun _ _ ↦ BTree.lookup_leaf _,
    fun _ _ h ↦ by simp [BTree.lookup_leaf] at h,
    fun idX idY hact _ ↦ by rw [he.2.1] at hact; simp at hact⟩

/-- Helper: if `(idX, idY)` is not an active cell, then `part2D.cell idX idY = ∅`. -/
theorem cell_eq_empty_of_not_active {part2D : DynPartition2D} {idX idY : ℕ}
    (hnot : (idX, idY) ∉ part2D.activeCells) : part2D.cell idX idY = ∅ := by
  ext q
  simp only [DynPartition2D.mem_cell, Finset.notMem_empty, iff_false]
  rintro ⟨_, hx, hy⟩
  by_cases h1 : idX ∈ part2D.partX.activeIds
  · by_cases h2 : idY ∈ part2D.partY.activeIds
    · exact hnot (DynPartition2D.mem_activeCells.mpr ⟨h1, h2⟩)
    · rw [blockElems_eq_nil_of_notMem h2] at hy; exact nomatch hy
  · rw [blockElems_eq_nil_of_notMem h1] at hx; exact nomatch hx

/-- Helper: for any valid cell entry `e`, `e.pairs.length = (part2D.cell idX idY).card`. -/
theorem cellEntryValid_length {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {idX idY : ℕ} {e : CellEntry DS}
    (he : CellEntryValid dsSpec part2D idX idY e) :
    e.pairs.length = (part2D.cell idX idY).card := by
  classical
  have hpw_fst : (e.pairs.map Prod.fst).Pairwise (fun a b ↦ a.1 < b.1) :=
    List.pairwise_map.mpr he.2.1
  have hnd : (e.pairs.map Prod.fst).Nodup :=
    hpw_fst.imp fun {a b} (h : a.1 < b.1) (hab : a = b) ↦ lt_irrefl a.1 (hab ▸ h)
  have hset : (e.pairs.map Prod.fst).toFinset = part2D.cell idX idY := by
    ext q
    rw [List.mem_toFinset, ← he.2.2.1 q]
    constructor
    · intro hq; rcases List.mem_map.mp hq with ⟨⟨a, r⟩, hm, rfl⟩; exact ⟨r, hm⟩
    · rintro ⟨r, hm⟩; exact List.mem_map.mpr ⟨(q, r), hm, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Helper: for any `BTree` storing only valid nonempty active cells,
`cells.size ≤ part2D.pts.card`. -/
theorem cells_size_le_card {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} (h : part2D.Valid)
    {cells : BTree PQKey (CellEntry DS)} (hwf : cells.IsWF 2)
    (hval : ∀ idX idY e, cells.lookup ⟨idX, idY⟩ = some e →
      (idX, idY) ∈ part2D.activeCells ∧ CellEntryValid dsSpec part2D idX idY e) :
    cells.size ≤ part2D.pts.card := by
  classical
  let reps : List Point2D := cells.toList.map (fun kv ↦ kv.2.rep)
  have hnd : reps.Nodup := by
    rw [List.nodup_map_iff_inj_on hwf.sorted.nodup]
    intro kv1 hkv1 kv2 hkv2 hrep
    have hl1 : cells.lookup kv1.1 = some kv1.2 := by
      rw [BTree.lookup_eq hwf]; exact hwf.sorted.lookup_eq_some_iff.mpr hkv1
    have hl2 : cells.lookup kv2.1 = some kv2.2 := by
      rw [BTree.lookup_eq hwf]; exact hwf.sorted.lookup_eq_some_iff.mpr hkv2
    have hv1 := hval kv1.1.val kv1.1.id kv1.2 hl1
    have hv2 := hval kv2.1.val kv2.1.id kv2.2 hl2
    have hq1 : kv1.2.rep ∈ part2D.cell kv1.1.val kv1.1.id :=
      (hv1.2.2.2.1 kv1.2.rep).mp ⟨kv1.2.repRank, hv1.2.2.2.2.1⟩
    have hq2 : kv1.2.rep ∈ part2D.cell kv2.1.val kv2.1.id :=
      hrep ▸ (hv2.2.2.2.1 kv2.2.rep).mp ⟨kv2.2.repRank, hv2.2.2.2.2.1⟩
    have hact1 := DynPartition2D.mem_activeCells.mp hv1.1
    have hact2 := DynPartition2D.mem_activeCells.mp hv2.1
    have hx_eq : kv1.1.val = kv2.1.val := by
      by_contra hne
      rcases blockElems_strict_sep h.2.1.1 hact1.1 hact2.1 hne
          (DynPartition2D.mem_cell.mp hq1).2.1 with hlt | hgt
      · exact lt_irrefl _ (hlt _ (DynPartition2D.mem_cell.mp hq2).2.1)
      · exact lt_irrefl _ (hgt _ (DynPartition2D.mem_cell.mp hq2).2.1)
    have hy_eq : kv1.1.id = kv2.1.id := by
      by_contra hne
      rcases blockElems_strict_sep h.2.2.1.1 hact1.2 hact2.2 hne
          (DynPartition2D.mem_cell.mp hq1).2.2 with hlt | hgt
      · exact lt_irrefl _ (hlt _ (DynPartition2D.mem_cell.mp hq2).2.2)
      · exact lt_irrefl _ (hgt _ (DynPartition2D.mem_cell.mp hq2).2.2)
    have hk_eq : kv1.1 = kv2.1 := PQKey.ext hx_eq hy_eq
    exact hwf.sorted.eq_of_fst_eq hkv1 hkv2 hk_eq
  have hsub : reps.toFinset ⊆ part2D.pts := by
    intro q hq
    rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨kv, hkv, rfl⟩
    have hl : cells.lookup kv.1 = some kv.2 := by
      rw [BTree.lookup_eq hwf]; exact hwf.sorted.lookup_eq_some_iff.mpr hkv
    have hv := hval kv.1.val kv.1.id kv.2 hl
    exact (DynPartition2D.mem_cell.mp ((hv.2.2.2.1 kv.2.rep).mp ⟨kv.2.repRank, hv.2.2.2.2.1⟩)).1
  have hcard : reps.toFinset.card ≤ part2D.pts.card := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hcard
  simpa [reps, BTree.length_toList] using hcard

/-- Helper: any `BTree ℕ β` whose keys are active `x`-block IDs has `size ≤ partX.blocks.length`. -/
theorem colNonempty_size_le {β : Type} {part2D : DynPartition2D}
    {tr : BTree ℕ β} (hwf : tr.IsWF 2)
    (hact : ∀ idX v, tr.lookup idX = some v → idX ∈ part2D.partX.activeIds) :
    tr.size ≤ part2D.partX.blocks.length := by
  classical
  have hsub : tr.keys.toFinset ⊆ part2D.partX.activeIds.toFinset := by
    intro idX hid
    rcases List.mem_map.mp (List.mem_toFinset.mp hid) with ⟨kv, hkv, rfl⟩
    have hl : tr.lookup kv.1 = some kv.2 := by
      rw [BTree.lookup_eq hwf]; exact hwf.sorted.lookup_eq_some_iff.mpr hkv
    exact List.mem_toFinset.mpr (hact kv.1 kv.2 hl)
  have hcard := Finset.card_le_card hsub
  rw [BTree.keys, List.toFinset_card_of_nodup hwf.sorted.nodup_keys] at hcard
  have hle2 := List.toFinset_card_le part2D.partX.activeIds
  have hlen1 : (tr.toList.map Prod.fst).length = tr.size := by
    rw [List.length_map, BTree.length_toList]
  have hlen2 : part2D.partX.activeIds.length = part2D.partX.blocks.length := by
    simp [DynPartition1D.activeIds_eq]
  omega

/-- Helper: any `BTree ℝ ℕ` whose entries correspond to `partY.idInfo` entries has
`size ≤ partY.blocks.length`. -/
theorem rowTr_size_le {part2D : DynPartition2D} (h : part2D.Valid)
    {rowTr : BTree ℝ ℕ} (hwf : rowTr.IsWF 2)
    (hspec : ∀ yKey idY, rowTr.lookup yKey = some idY →
      ∃ s, part2D.partY.idInfo.lookup idY = some (yKey, s)) :
    rowTr.size ≤ part2D.partY.blocks.length := by
  classical
  have hsub : rowTr.keys.toFinset ⊆ (part2D.partY.blocks.map Prod.fst).toFinset := by
    intro yKey hy
    rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨kv, hkv, rfl⟩
    have hl : rowTr.lookup kv.1 = some kv.2 := by
      rw [BTree.lookup_eq hwf]; exact hwf.sorted.lookup_eq_some_iff.mpr hkv
    obtain ⟨s, hs⟩ := hspec kv.1 kv.2 hl
    obtain ⟨i, hi, hbi, _⟩ := (h.2.2.1.1.idInfo_spec kv.2 kv.1 s).mp hs
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(kv.1, kv.2), hbi ▸ List.getElem_mem hi, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [BTree.keys, List.toFinset_card_of_nodup hwf.sorted.nodup_keys] at hcard
  have hle2 := List.toFinset_card_le (part2D.partY.blocks.map Prod.fst)
  have hlen1 : (rowTr.toList.map Prod.fst).length = rowTr.size := by
    rw [List.length_map, BTree.length_toList]
  have hlen2 : (part2D.partY.blocks.map Prod.fst).length = part2D.partY.blocks.length :=
    List.length_map _
  omega

/-- Exact offset recovery: for any valid cell entry `e`, `(aOld, bOld)` computed from `e.rep`
gives exact `rankX`/`rankY` shifts for EVERY pair in `e.pairs`. -/
theorem cellEntryValid_rep_offset {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} (h : part2D.Valid) {idX idY : ℕ} {e : CellEntry DS}
    (he : CellEntryValid dsSpec part2D idX idY e) :
    let aOld : ℝ := e.repRank.1 - ((BTree.rank e.rep.1 part2D.partX.elemTree + 1 : ℕ) : ℝ)
    let bOld : ℝ := e.repRank.2 - ((BTree.rank e.rep.2 part2D.partY.elemTree + 1 : ℕ) : ℝ)
    ∀ pr ∈ e.pairs, pr.1 ∈ part2D.pts ∧
      pr.2.1 = (rankX part2D.pts pr.1 : ℝ) + aOld ∧
      pr.2.2 = (rankY part2D.pts pr.1 : ℝ) + bOld := by
  dsimp only
  obtain ⟨_, _, hmem, hrep_mem, ⟨a, b, hab⟩, _⟩ := he
  have hrep_pts : e.rep ∈ part2D.pts :=
    (DynPartition2D.mem_cell.mp ((hmem e.rep).mp ⟨e.repRank, hrep_mem⟩)).1
  have hrX := btree_rank_eq_rankX h hrep_pts
  have hrY := btree_rank_eq_rankY h hrep_pts
  have hrep_ab := hab (e.rep, e.repRank) hrep_mem
  have ha : e.repRank.1 - ((BTree.rank e.rep.1 part2D.partX.elemTree + 1 : ℕ) : ℝ) = a := by
    rw [hrX]; linarith [hrep_ab.1]
  have hb : e.repRank.2 - ((BTree.rank e.rep.2 part2D.partY.elemTree + 1 : ℕ) : ℝ) = b := by
    rw [hrY]; linarith [hrep_ab.2]
  intro pr hpr
  refine ⟨(DynPartition2D.mem_cell.mp ((hmem pr.1).mp ⟨pr.2, hpr⟩)).1, ?_, ?_⟩
  · rw [ha]; exact (hab pr hpr).1
  · rw [hb]; exact (hab pr hpr).2

/-- Preservation of `CellEntryValid` on an untouched cell across `insertM p`. -/
theorem cellEntryValid_of_untouched_insert {DS : Type}
    {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {st : DynPartition2D} (h : st.Valid)
    {p : Point2D} (hxp : ∀ q ∈ st.pts, q.1 ≠ p.1) (hyp : ∀ q ∈ st.pts, q.2 ≠ p.2)
    {idX idY : ℕ} (hact : (idX, idY) ∈ st.activeCells)
    (hx_not : idX ∉ (st.insertM p).ret.2.1) (hy_not : idY ∉ (st.insertM p).ret.2.2)
    {e : CellEntry DS} (he : CellEntryValid dsSpec st idX idY e) :
    CellEntryValid dsSpec (st.insertM p).ret.1 idX idY e := by
  have hins := DynPartition2D.insertM_spec h hxp hyp
  dsimp only at hins
  set st' := (st.insertM p).ret.1
  have hcell_eq : st'.cell idX idY = st.cell idX idY := (hins.2.2.2.2.1 idX idY hx_not hy_not).2
  have hrig := untouched_cell_isRigidStep_insert h hxp hyp hact hx_not hy_not
  obtain ⟨hne, hpw, hmem, hrep, ⟨a, b, hab⟩, hds⟩ := he
  refine ⟨hne, hpw, fun q ↦ by rw [hcell_eq]; exact hmem q, hrep, ?_, hds⟩
  have hx_shift : ∃ δx : ℝ, ∀ q ∈ st.cell idX idY,
      (rankX st'.pts q : ℝ) = (rankX st.pts q : ℝ) + δx := by
    rcases hrig.2.1 with hlt | hgt
    · refine ⟨1, fun q hq ↦ ?_⟩
      have hlt' : p.1 < q.1 := hlt q hq
      rw [hins.2.1, rankX_insert_eq h.1 hxp hyp (DynPartition2D.mem_cell.mp hq).1]
      simp [hlt']
    · refine ⟨0, fun q hq ↦ ?_⟩
      have hgt' : q.1 < p.1 := hgt q hq
      rw [hins.2.1, rankX_insert_eq h.1 hxp hyp (DynPartition2D.mem_cell.mp hq).1]
      simp [not_lt_of_gt hgt']
  have hy_shift : ∃ δy : ℝ, ∀ q ∈ st.cell idX idY,
      (rankY st'.pts q : ℝ) = (rankY st.pts q : ℝ) + δy := by
    rcases hrig.2.2 with hlt | hgt
    · refine ⟨1, fun q hq ↦ ?_⟩
      have hlt' : p.2 < q.2 := hlt q hq
      rw [hins.2.1, rankY_insert_eq h.1 hxp hyp (DynPartition2D.mem_cell.mp hq).1]
      simp [hlt']
    · refine ⟨0, fun q hq ↦ ?_⟩
      have hgt' : q.2 < p.2 := hgt q hq
      rw [hins.2.1, rankY_insert_eq h.1 hxp hyp (DynPartition2D.mem_cell.mp hq).1]
      simp [not_lt_of_gt hgt']
  obtain ⟨δx, hdx⟩ := hx_shift
  obtain ⟨δy, hdy⟩ := hy_shift
  refine ⟨a - δx, b - δy, fun pr hpr ↦ ?_⟩
  have hqc : pr.1 ∈ st.cell idX idY := (hmem pr.1).mp ⟨pr.2, hpr⟩
  have h1 := hab pr hpr
  have h2 := hdx pr.1 hqc
  have h3 := hdy pr.1 hqc
  exact ⟨by linarith, by linarith⟩

/-- Preservation of `CellEntryValid` on an untouched cell across `deleteM p`. -/
theorem cellEntryValid_of_untouched_delete {DS : Type}
    {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {st : DynPartition2D} (h : st.Valid) {p : Point2D} (hp : p ∈ st.pts)
    {idX idY : ℕ} (hact : (idX, idY) ∈ st.activeCells)
    (hx_not : idX ∉ (st.deleteM p).ret.2.1) (hy_not : idY ∉ (st.deleteM p).ret.2.2)
    {e : CellEntry DS} (he : CellEntryValid dsSpec st idX idY e) :
    CellEntryValid dsSpec (st.deleteM p).ret.1 idX idY e := by
  have hdel := DynPartition2D.deleteM_spec h hp
  dsimp only at hdel
  set st' := (st.deleteM p).ret.1
  have hcell_eq : st'.cell idX idY = st.cell idX idY := (hdel.2.2.2.2.1 idX idY hx_not hy_not).2
  have hrig := untouched_cell_isRigidStep_delete h hp hact hx_not hy_not
  obtain ⟨hne, hpw, hmem, hrep, ⟨a, b, hab⟩, hds⟩ := he
  refine ⟨hne, hpw, fun q ↦ by rw [hcell_eq]; exact hmem q, hrep, ?_, hds⟩
  have hx_shift : ∃ δx : ℝ, ∀ q ∈ st.cell idX idY,
      (rankX st'.pts q : ℝ) = (rankX st.pts q : ℝ) - δx := by
    rcases hrig.2.1 with hlt | hgt
    · refine ⟨1, fun q hq ↦ ?_⟩
      have hqp : q ≠ p := fun heq ↦ hrig.1 (heq ▸ hq)
      have hlt' : p.1 < q.1 := hlt q hq
      rw [hdel.2.1, rankX_erase_eq h.1 hp (DynPartition2D.mem_cell.mp hq).1 hqp]
      simp [hlt']
    · refine ⟨0, fun q hq ↦ ?_⟩
      have hqp : q ≠ p := fun heq ↦ hrig.1 (heq ▸ hq)
      have hgt' : q.1 < p.1 := hgt q hq
      rw [hdel.2.1, rankX_erase_eq h.1 hp (DynPartition2D.mem_cell.mp hq).1 hqp]
      simp [not_lt_of_gt hgt']
  have hy_shift : ∃ δy : ℝ, ∀ q ∈ st.cell idX idY,
      (rankY st'.pts q : ℝ) = (rankY st.pts q : ℝ) - δy := by
    rcases hrig.2.2 with hlt | hgt
    · refine ⟨1, fun q hq ↦ ?_⟩
      have hqp : q ≠ p := fun heq ↦ hrig.1 (heq ▸ hq)
      have hlt' : p.2 < q.2 := hlt q hq
      rw [hdel.2.1, rankY_erase_eq h.1 hp (DynPartition2D.mem_cell.mp hq).1 hqp]
      simp [hlt']
    · refine ⟨0, fun q hq ↦ ?_⟩
      have hqp : q ≠ p := fun heq ↦ hrig.1 (heq ▸ hq)
      have hgt' : q.2 < p.2 := hgt q hq
      rw [hdel.2.1, rankY_erase_eq h.1 hp (DynPartition2D.mem_cell.mp hq).1 hqp]
      simp [not_lt_of_gt hgt']
  obtain ⟨δx, hdx⟩ := hx_shift
  obtain ⟨δy, hdy⟩ := hy_shift
  refine ⟨a + δx, b + δy, fun pr hpr ↦ ?_⟩
  have hqc : pr.1 ∈ st.cell idX idY := (hmem pr.1).mp ⟨pr.2, hpr⟩
  have h1 := hab pr hpr
  have h2 := hdx pr.1 hqc
  have h3 := hdy pr.1 hqc
  exact ⟨by linarith, by linarith⟩

/-! ### Section 2: Merging `O(1)` Sorted Lists and Extracting Shifted Cells -/

/-- Merge a list of strictly `x`-sorted pair lists in `≤ ls.length * totalLen` ticks. -/
noncomputable def mergePairListsM :
    List (List (Point2D × Point2D)) → TimeM ℕ (List (Point2D × Point2D))
  | [] => pure []
  | xs :: rest => do
    let tl ← mergePairListsM rest
    mergeSortedPairsM xs tl

theorem mergePairListsM_spec :
    ∀ ls : List (List (Point2D × Point2D)),
      (∀ xs ∈ ls, xs.Pairwise (fun u v ↦ u.1.1 < v.1.1)) →
      ls.Pairwise (fun xs ys ↦ ∀ u ∈ xs, ∀ v ∈ ys, u.1.1 ≠ v.1.1) →
      let r := (mergePairListsM ls).ret
      (mergePairListsM ls).time ≤ ls.length * (ls.map List.length).sum ∧
      r.Perm ls.flatten ∧
      r.Pairwise (fun u v ↦ u.1.1 < v.1.1) := by
  intro ls; induction ls with
  | nil => intro _ _; simp [mergePairListsM]
  | cons xs rest ih =>
    intro hall hpw
    have hpc := List.pairwise_cons.mp hpw
    have hrec := ih (fun ys hys ↦ hall ys (List.mem_cons_of_mem _ hys)) hpc.2
    have hdisj : ∀ u ∈ xs, ∀ v ∈ (mergePairListsM rest).ret, u.1.1 ≠ v.1.1 := by
      intro u hu v hv
      obtain ⟨ys, hys, hvys⟩ := List.mem_flatten.mp (hrec.2.1.subset hv)
      exact hpc.1 ys hys u hu v hvys
    have hm := mergeSortedPairsM_spec xs (mergePairListsM rest).ret
      (hall xs List.mem_cons_self) hrec.2.2 hdisj
    have hlen_tl : (mergePairListsM rest).ret.length = (rest.map List.length).sum := by
      rw [hrec.2.1.length_eq, List.length_flatten]
    simp only [mergePairListsM, TimeM.time_bind, TimeM.ret_bind, List.length_cons,
      List.map_cons, List.sum_cons, List.flatten_cons]
    refine ⟨?_, hm.2.1.trans (hrec.2.1.append_left xs), hm.2.2⟩
    have h1 := hrec.1; have h2 := hm.1
    rw [hlen_tl] at h2
    have hmul : rest.length * (rest.map List.length).sum +
        (xs.length + (rest.map List.length).sum) ≤
        (rest.length + 1) * (xs.length + (rest.map List.length).sum) := by
      have : 0 ≤ rest.length * xs.length := Nat.zero_le _
      linarith [show (rest.length + 1) * (xs.length + (rest.map List.length).sum) =
        rest.length * xs.length + rest.length * (rest.map List.length).sum +
        xs.length + (rest.map List.length).sum by ring]
    omega

/-- Extract a single old cell `(idX, idY)` and shift all its stored pairs to exact `P'` ranks
in `≤ 28 * (Nat.log 2 (n + 1) + 1) + (part2D.cell idX idY).card` ticks. -/
noncomputable def extractShiftedCellM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (idX idY : ℕ) : TimeM ℕ (List (Point2D × Point2D)) := do
  match (← btLookupM ⟨idX, idY⟩ cells) with
  | none => pure []
  | some e =>
    let rx ← btRankM e.rep.1 part2D.partX.elemTree
    let ry ← btRankM e.rep.2 part2D.partY.elemTree
    let aOld : ℝ := e.repRank.1 - ((rx + 1 : ℕ) : ℝ)
    let bOld : ℝ := e.repRank.2 - ((ry + 1 : ℕ) : ℝ)
    shiftPairsM op aOld bOld e.pairs

theorem extractShiftedCellM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
      {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (idX idY : ℕ) :
    let res := (extractShiftedCellM op part2D cells idX idY).ret
    (extractShiftedCellM op part2D cells idX idY).time ≤
      28 * (Nat.log 2 (part2D.pts.card + 1) + 1) + (part2D.cell idX idY).card ∧
    res.length ≤ (part2D.cell idX idY).card ∧
    res.Pairwise (fun u v ↦ u.1.1 < v.1.1) ∧
    (∀ pr, pr ∈ res ↔
      pr.1 ∈ part2D.cell idX idY ∧ pr.2 = rankPair (applyUpdate part2D.pts op) pr.1 ∧
      match op with | .insert _ => True | .delete p => pr.1 ≠ p) := by
  have hlu := btLookupM_spec ht.1 ⟨idX, idY⟩
  have hlog_c : Nat.log 2 (cells.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
    Nat.log_mono_right (by have := ht.2.1; omega)
  simp only [extractShiftedCellM, TimeM.time_bind, TimeM.ret_bind, hlu.1]
  cases hlook : cells.lookup ⟨idX, idY⟩ with
  | none =>
    simp only [TimeM.time_pure, TimeM.ret_pure, add_zero, List.length_nil, Nat.zero_le,
      List.Pairwise.nil, List.not_mem_nil, false_iff, not_and]
    refine ⟨by have := hlu.2; omega, trivial, trivial, fun pr hqc _ ↦ ?_⟩
    exfalso
    by_cases hact : (idX, idY) ∈ part2D.activeCells
    · obtain ⟨e, he⟩ := ht.2.2.2.1 idX idY hact ⟨pr.1, hqc⟩
      rw [hlook] at he; simp at he
    · rw [cell_eq_empty_of_not_active hact] at hqc; exact Finset.notMem_empty _ hqc
  | some e =>
    obtain ⟨_, hev⟩ := ht.2.2.1 idX idY e hlook
    have hsz := DynPartition2D.sizes_eq_card h
    have hrX := btRankM_spec h.2.1.1.elem_wf e.rep.1
    have hrY := btRankM_spec h.2.2.1.1.elem_wf e.rep.2
    have hlen_e : e.pairs.length = (part2D.cell idX idY).card := cellEntryValid_length hev
    have hoff := cellEntryValid_rep_offset h hev
    dsimp only at hoff
    have hsh := shiftPairsM_spec h.1 op
      (e.repRank.1 - ((BTree.rank e.rep.1 part2D.partX.elemTree + 1 : ℕ) : ℝ))
      (e.repRank.2 - ((BTree.rank e.rep.2 part2D.partY.elemTree + 1 : ℕ) : ℝ))
      hvalidOp e.pairs hev.2.1 hoff
    simp only [TimeM.time_bind, TimeM.ret_bind, hrX.1, hrY.1]
    refine ⟨?_, by have := hsh.2.1; omega, hsh.2.2.1, fun pr ↦ ?_⟩
    · have t1 := hlu.2; have t2 := hrX.2; have t3 := hrY.2; have t4 := hsh.1
      rw [show part2D.partX.elemTree.size = part2D.pts.card from hsz.1] at t2
      rw [show part2D.partY.elemTree.size = part2D.pts.card from hsz.2] at t3
      omega
    · rw [hsh.2.2.2, hev.2.2.1 pr.1]
      cases op <;> rfl

/-- Extract and collect shifted pair lists for all `idX ∈ xs` at fixed row `idY`. -/
noncomputable def collectRowListsM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (idY : ℕ) : List ℕ → TimeM ℕ (List (List (Point2D × Point2D)))
  | [] => pure []
  | idX :: rest => do
    let l ← extractShiftedCellM op part2D cells idX idY
    let tl ← collectRowListsM op part2D cells idY rest
    pure (l :: tl)

theorem collectRowListsM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
      {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (idY : ℕ) :
    ∀ xs : List ℕ, xs.Nodup →
      let ls := (collectRowListsM op part2D cells idY xs).ret
      (collectRowListsM op part2D cells idY xs).time ≤
        xs.length * (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) +
          (xs.map (fun idX ↦ (part2D.cell idX idY).card)).sum ∧
      ls.length = xs.length ∧
      (ls.map List.length).sum ≤ (xs.map (fun idX ↦ (part2D.cell idX idY).card)).sum ∧
      (∀ l ∈ ls, l.Pairwise (fun u v ↦ u.1.1 < v.1.1)) ∧
      ls.Pairwise (fun a b ↦ ∀ u ∈ a, ∀ v ∈ b, u.1.1 ≠ v.1.1) ∧
      (∀ pr, pr ∈ ls.flatten ↔
        (∃ idX ∈ xs, pr.1 ∈ part2D.cell idX idY) ∧
        pr.2 = rankPair (applyUpdate part2D.pts op) pr.1 ∧
        match op with | .insert _ => True | .delete p => pr.1 ≠ p) := by
  intro xs; induction xs with
  | nil => intro _; simp [collectRowListsM]
  | cons idX rest ih =>
    intro hnd
    have hnc := List.nodup_cons.mp hnd
    have he := extractShiftedCellM_spec h ht op hvalidOp idX idY
    have hrec := ih hnc.2
    simp only [collectRowListsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero, List.length_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.mem_cons,
      List.mem_append]
    refine ⟨?_, by omega, by have := he.2.1; have := hrec.2.2.1; omega, ?_, ?_, fun pr ↦ ?_⟩
    · have t1 := he.1; have t2 := hrec.1; rw [Nat.succ_mul]; omega
    · rintro l (rfl | hl)
      · exact he.2.2.1
      · exact hrec.2.2.2.1 l hl
    · refine List.pairwise_cons.mpr ⟨fun b hb u hu v hv ↦ ?_, hrec.2.2.2.2.1⟩
      have hu' := (he.2.2.2 u).mp hu
      have hv_flat : v ∈ (collectRowListsM op part2D cells idY rest).ret.flatten :=
        List.mem_flatten.mpr ⟨b, hb, hv⟩
      have hv' := (hrec.2.2.2.2.2 v).mp hv_flat
      obtain ⟨idX2, hidX2, hv_cell⟩ := hv'.1
      intro hx_eq
      have huv : u.1 = v.1 := h.1.1 (DynPartition2D.mem_cell.mp hu'.1).1
        (DynPartition2D.mem_cell.mp hv_cell).1 hx_eq
      have hact1 : idX ∈ part2D.partX.activeIds := by
        by_contra hna
        have hmx := (DynPartition2D.mem_cell.mp hu'.1).2.1
        simp [blockElems_eq_nil_of_notMem hna] at hmx
      have hact2 : idX2 ∈ part2D.partX.activeIds := by
        by_contra hna
        have hmx := (DynPartition2D.mem_cell.mp hv_cell).2.1
        simp [blockElems_eq_nil_of_notMem hna] at hmx
      have hne_id : idX ≠ idX2 := fun h0 ↦ hnc.1 (h0 ▸ hidX2)
      rcases blockElems_strict_sep h.2.1.1 hact1 hact2 hne_id
          (DynPartition2D.mem_cell.mp hu'.1).2.1 with hlt | hgt
      · exact lt_irrefl _ (huv ▸ hlt v.1.1 (DynPartition2D.mem_cell.mp hv_cell).2.1)
      · exact lt_irrefl _ (huv ▸ hgt v.1.1 (DynPartition2D.mem_cell.mp hv_cell).2.1)
    · rw [he.2.2.2 pr, hrec.2.2.2.2.2 pr]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨⟨idX2, hr, h1⟩, h2, h3⟩)
        · exact ⟨⟨idX, Or.inl rfl, h1⟩, h2, h3⟩
        · exact ⟨⟨idX2, Or.inr hr, h1⟩, h2, h3⟩
      · rintro ⟨⟨idX2, rfl | hr, h1⟩, h2, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨⟨idX2, hr, h1⟩, h2, h3⟩

/-- Extract and collect shifted pair lists for all `idY ∈ ys` at fixed column `idX`. -/
noncomputable def collectColListsM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (idX : ℕ) : List ℕ → TimeM ℕ (List (List (Point2D × Point2D)))
  | [] => pure []
  | idY :: rest => do
    let l ← extractShiftedCellM op part2D cells idX idY
    let tl ← collectColListsM op part2D cells idX rest
    pure (l :: tl)

theorem collectColListsM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
      {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (idX : ℕ) :
    ∀ ys : List ℕ, ys.Nodup →
      let ls := (collectColListsM op part2D cells idX ys).ret
      (collectColListsM op part2D cells idX ys).time ≤
        ys.length * (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) +
          (ys.map (fun idY ↦ (part2D.cell idX idY).card)).sum ∧
      ls.length = ys.length ∧
      (ls.map List.length).sum ≤ (ys.map (fun idY ↦ (part2D.cell idX idY).card)).sum ∧
      (∀ l ∈ ls, l.Pairwise (fun u v ↦ u.1.1 < v.1.1)) ∧
      ls.Pairwise (fun a b ↦ ∀ u ∈ a, ∀ v ∈ b, u.1.1 ≠ v.1.1) ∧
      (∀ pr, pr ∈ ls.flatten ↔
        (∃ idY ∈ ys, pr.1 ∈ part2D.cell idX idY) ∧
        pr.2 = rankPair (applyUpdate part2D.pts op) pr.1 ∧
        match op with | .insert _ => True | .delete p => pr.1 ≠ p) := by
  intro ys; induction ys with
  | nil => intro _; simp [collectColListsM]
  | cons idY rest ih =>
    intro hnd
    have hnc := List.nodup_cons.mp hnd
    have he := extractShiftedCellM_spec h ht op hvalidOp idX idY
    have hrec := ih hnc.2
    simp only [collectColListsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero, List.length_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.mem_cons,
      List.mem_append]
    refine ⟨?_, by omega, by have := he.2.1; have := hrec.2.2.1; omega, ?_, ?_, fun pr ↦ ?_⟩
    · have t1 := he.1; have t2 := hrec.1; rw [Nat.succ_mul]; omega
    · rintro l (rfl | hl)
      · exact he.2.2.1
      · exact hrec.2.2.2.1 l hl
    · refine List.pairwise_cons.mpr ⟨fun b hb u hu v hv ↦ ?_, hrec.2.2.2.2.1⟩
      have hu' := (he.2.2.2 u).mp hu
      have hv_flat : v ∈ (collectColListsM op part2D cells idX rest).ret.flatten :=
        List.mem_flatten.mpr ⟨b, hb, hv⟩
      have hv' := (hrec.2.2.2.2.2 v).mp hv_flat
      obtain ⟨idY2, hidY2, hv_cell⟩ := hv'.1
      intro hx_eq
      have huv : u.1 = v.1 := h.1.1 (DynPartition2D.mem_cell.mp hu'.1).1
        (DynPartition2D.mem_cell.mp hv_cell).1 hx_eq
      have hact1 : idY ∈ part2D.partY.activeIds := by
        by_contra hna
        have hmy := (DynPartition2D.mem_cell.mp hu'.1).2.2
        simp [blockElems_eq_nil_of_notMem hna] at hmy
      have hact2 : idY2 ∈ part2D.partY.activeIds := by
        by_contra hna
        have hmy := (DynPartition2D.mem_cell.mp hv_cell).2.2
        simp [blockElems_eq_nil_of_notMem hna] at hmy
      have hne_id : idY ≠ idY2 := fun h0 ↦ hnc.1 (h0 ▸ hidY2)
      rcases blockElems_strict_sep h.2.2.1.1 hact1 hact2 hne_id
          (DynPartition2D.mem_cell.mp hu'.1).2.2 with hlt | hgt
      · exact lt_irrefl _ (huv ▸ hlt v.1.2 (DynPartition2D.mem_cell.mp hv_cell).2.2)
      · exact lt_irrefl _ (huv ▸ hgt v.1.2 (DynPartition2D.mem_cell.mp hv_cell).2.2)
    · rw [he.2.2.2 pr, hrec.2.2.2.2.2 pr]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨⟨idY2, hr, h1⟩, h2, h3⟩)
        · exact ⟨⟨idY, Or.inl rfl, h1⟩, h2, h3⟩
        · exact ⟨⟨idY2, Or.inr hr, h1⟩, h2, h3⟩
      · rintro ⟨⟨idY2, rfl | hr, h1⟩, h2, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨⟨idY2, hr, h1⟩, h2, h3⟩


/-- Helper: on `.insert p`, the new active blocks of `p.1` and `p.2` both lie in `tx` and `ty`. -/
theorem insert_point_blocks_mem_touched {st : DynPartition2D} (h : st.Valid)
    {p : Point2D} (hxp : ∀ q ∈ st.pts, q.1 ≠ p.1) (hyp : ∀ q ∈ st.pts, q.2 ≠ p.2) :
    let (st', tx, ty) := (st.insertM p).ret
    (∀ idX, p.1 ∈ st'.partX.blockElems idX → idX ∈ tx) ∧
    (∀ idY, p.2 ∈ st'.partY.blockElems idY → idY ∈ ty) := by
  have h1d := insertM_untouched_1d h hxp hyp
  dsimp only at h1d ⊢
  constructor
  · intro idX hpX
    by_contra hnot
    have hmem_old : p.1 ∈ st.partX.blockElems idX := (h1d.1 idX hnot).2 ▸ hpX
    by_cases hact : idX ∈ st.partX.activeIds
    · rcases List.mem_map.mp hact with ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
      have hslice : p.1 ∈ blockSlice st.partX.elems st.partX.blocks i := by
        rwa [← h.2.1.1.blockElems_eq_slice hi, hbi]
      have hpx : p.1 ∈ st.partX.elems := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hslice
        exact hslice.1
      obtain ⟨q, hq, hqx⟩ := (h.2.2.2.1 p.1).mp hpx
      exact hxp q hq hqx
    · rw [blockElems_eq_nil_of_notMem hact] at hmem_old; exact nomatch hmem_old
  · intro idY hpY
    by_contra hnot
    have hmem_old : p.2 ∈ st.partY.blockElems idY := (h1d.2 idY hnot).2 ▸ hpY
    by_cases hact : idY ∈ st.partY.activeIds
    · rcases List.mem_map.mp hact with ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
      have hslice : p.2 ∈ blockSlice st.partY.elems st.partY.blocks i := by
        rwa [← h.2.2.1.1.blockElems_eq_slice hi, hbi]
      have hpy : p.2 ∈ st.partY.elems := by
        simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hslice
        exact hslice.1
      obtain ⟨q, hq, hqy⟩ := (h.2.2.2.2 p.2).mp hpy
      exact hyp q hq hqy
    · rw [blockElems_eq_nil_of_notMem hact] at hmem_old; exact nomatch hmem_old

/-- Helper: if `q ∈ st.pts` moves into a touched new `x`-block `idX' ∈ tx`, its old `x`-block
must also be in `tx`. -/
theorem old_xblock_mem_touched {st st' : DynPartition2D} {tx : List ℕ}
    (h : st.Valid) (h' : st'.Valid)
    (huntX : ∀ idX, idX ∉ tx →
      (idX ∈ st'.partX.activeIds ↔ idX ∈ st.partX.activeIds) ∧
      st'.partX.blockElems idX = st.partX.blockElems idX)
    {q : Point2D} (hq : q ∈ st.pts) {idX' : ℕ} (hact' : idX' ∈ st'.partX.activeIds)
    (hqx' : q.1 ∈ st'.partX.blockElems idX') (hin : idX' ∈ tx) :
    ∃ idX ∈ tx, idX ∈ st.partX.activeIds ∧ q.1 ∈ st.partX.blockElems idX := by
  obtain ⟨idX, hidX, hqx⟩ := exists_activeId_of_mem_elems h.2.1.1 ((h.2.2.2.1 q.1).mpr ⟨q, hq, rfl⟩)
  refine ⟨idX, ?_, hidX, hqx⟩
  by_contra hnot
  have hux := huntX idX hnot
  have hqx_new : q.1 ∈ st'.partX.blockElems idX := hux.2.symm ▸ hqx
  have heq : idX = idX' := by
    by_contra hne
    rcases blockElems_strict_sep h'.2.1.1 (hux.1.mpr hidX) hact' hne hqx_new with hlt | hgt
    · exact lt_irrefl _ (hlt q.1 hqx')
    · exact lt_irrefl _ (hgt q.1 hqx')
  exact hnot (heq ▸ hin)

/-- Helper: symmetric old `y`-block membership in `ty`. -/
theorem old_yblock_mem_touched {st st' : DynPartition2D} {ty : List ℕ}
    (h : st.Valid) (h' : st'.Valid)
    (huntY : ∀ idY, idY ∉ ty →
      (idY ∈ st'.partY.activeIds ↔ idY ∈ st.partY.activeIds) ∧
      st'.partY.blockElems idY = st.partY.blockElems idY)
    {q : Point2D} (hq : q ∈ st.pts) {idY' : ℕ} (hact' : idY' ∈ st'.partY.activeIds)
    (hqy' : q.2 ∈ st'.partY.blockElems idY') (hin : idY' ∈ ty) :
    ∃ idY ∈ ty, idY ∈ st.partY.activeIds ∧ q.2 ∈ st.partY.blockElems idY := by
  obtain ⟨idY, hidY, hqy⟩ :=
    exists_activeId_of_mem_elems h.2.2.1.1 ((h.2.2.2.2 q.2).mpr ⟨q, hq, rfl⟩)
  refine ⟨idY, ?_, hidY, hqy⟩
  by_contra hnot
  have huy := huntY idY hnot
  have hqy_new : q.2 ∈ st'.partY.blockElems idY := huy.2.symm ▸ hqy
  have heq : idY = idY' := by
    by_contra hne
    rcases blockElems_strict_sep h'.2.2.1.1 (huy.1.mpr hidY) hact' hne hqy_new with hlt | hgt
    · exact lt_irrefl _ (hlt q.2 hqy')
    · exact lt_irrefl _ (hgt q.2 hqy')
  exact hnot (heq ▸ hin)

/-- Common specification predicate for each emitted rebuilt cell `(idX', idY', yLo', sub)`. -/
@[expose] def RebuiltItemValid (part2D' : DynPartition2D)
    (item : ℕ × ℕ × ℝ × List (Point2D × Point2D)) : Prop :=
  let (idX', idY', yLo', sub) := item
  (idX', idY') ∈ part2D'.activeCells ∧
  (∃ s, part2D'.partY.idInfo.lookup idY' = some (yLo', s)) ∧
  sub ≠ [] ∧
  sub.Pairwise (fun u v ↦ u.1.1 < v.1.1) ∧
  (∀ pr, pr ∈ sub ↔ pr.1 ∈ part2D'.cell idX' idY' ∧ pr.2 = rankPair part2D'.pts pr.1)

/-- Helper: filtering a strictly `x`-sorted pair list preserves strict `x`-sorting. -/
theorem pairwise_filter_x {xs : List (Point2D × Point2D)}
    (hpw : xs.Pairwise (fun u v ↦ u.1.1 < v.1.1)) (pred : Point2D × Point2D → Bool) :
    (xs.filter pred).Pairwise (fun u v ↦ u.1.1 < v.1.1) :=
  hpw.sublist (List.filter_sublist)


/-! ### Section 4: Erasing Old Touched Cells from `cells` and `colNonempty` -/

/-- Erase `⟨idX, idY⟩` for all `idX ∈ xs` at fixed `idY` from `cells`. -/
def eraseRowCellsM {DS : Type} (idY : ℕ) :
    List ℕ → BTree PQKey (CellEntry DS) → TimeM ℕ (BTree PQKey (CellEntry DS))
  | [], cells => pure cells
  | idX :: rest, cells => do
    let c1 ← btEraseM ⟨idX, idY⟩ cells
    eraseRowCellsM idY rest c1

/-- Erase `⟨idX, idY⟩` for all `(idX, idY) ∈ xs × allYOld`. -/
def eraseCellsByRowsM {DS : Type} (xs : List ℕ) :
    List (ℝ × ℕ) → BTree PQKey (CellEntry DS) → TimeM ℕ (BTree PQKey (CellEntry DS))
  | [], cells => pure cells
  | (_, idY) :: rest, cells => do
    let c1 ← eraseRowCellsM idY xs cells
    eraseCellsByRowsM xs rest c1

/-- Erase `⟨idX, idY⟩` for all `idY ∈ ys` at fixed `idX` from `cells`. -/
def eraseColCellsM {DS : Type} (idX : ℕ) :
    List ℕ → BTree PQKey (CellEntry DS) → TimeM ℕ (BTree PQKey (CellEntry DS))
  | [], cells => pure cells
  | idY :: rest, cells => do
    let c1 ← btEraseM ⟨idX, idY⟩ cells
    eraseColCellsM idX rest c1

/-- Erase `⟨idX, idY⟩` for all `(idX, idY) ∈ allXOld × ys`. -/
def eraseCellsByColsM {DS : Type} (ys : List ℕ) :
    List (ℝ × ℕ) → BTree PQKey (CellEntry DS) → TimeM ℕ (BTree PQKey (CellEntry DS))
  | [], cells => pure cells
  | (_, idX) :: rest, cells => do
    let c1 ← eraseColCellsM idX ys cells
    eraseCellsByColsM ys rest c1

/-- Erase all keys `idX ∈ xs` from `colNonempty`. -/
def eraseColsKeyM :
    List ℕ → BTree ℕ (BTree ℝ ℕ) → TimeM ℕ (BTree ℕ (BTree ℝ ℕ))
  | [], col => pure col
  | idX :: rest, col => do
    let c1 ← btEraseM idX col
    eraseColsKeyM rest c1

/-- Erase all `yKey`s in `tyOldBounds` from a single column tree `rowTr`. -/
noncomputable def eraseYKeysFromRowM :
    List (ℕ × ℝ × Option ℝ) → BTree ℝ ℕ → TimeM ℕ (BTree ℝ ℕ)
  | [], tr => pure tr
  | (_, yKey, _) :: rest, tr => do
    let t1 ← btEraseM yKey tr
    eraseYKeysFromRowM rest t1

/-- For every untouched column `idX ∈ allXOld` (`idX ∉ txU`), erase all `tyOldBounds` keys from
`colNonempty[idX]`. -/
noncomputable def eraseYKeysAllColsM (txU : List ℕ) (tyOldBounds : List (ℕ × ℝ × Option ℝ)) :
    List (ℝ × ℕ) → BTree ℕ (BTree ℝ ℕ) → TimeM ℕ (BTree ℕ (BTree ℝ ℕ))
  | [], col => pure col
  | (_, idX) :: rest, col => do
    if ← memNatListM idX txU then
      eraseYKeysAllColsM txU tyOldBounds rest col
    else
      match (← btLookupM idX col) with
      | none => eraseYKeysAllColsM txU tyOldBounds rest col
      | some rowTr =>
        let rowTr' ← eraseYKeysFromRowM tyOldBounds rowTr
        let col' ← btInsertM idX rowTr' col
        eraseYKeysAllColsM txU tyOldBounds rest col'


/-! ### Section 6: Verification of Old-Cell Erasure Loops -/

private theorem eraseRowCellsM_spec {DS : Type} (idY : ℕ) (B : ℕ) :
    ∀ (xs : List ℕ) (cells : BTree PQKey (CellEntry DS)),
      cells.IsWF 2 → cells.size ≤ B →
      let c' := (eraseRowCellsM idY xs cells).ret
      c'.IsWF 2 ∧ c'.size ≤ B ∧
      (eraseRowCellsM idY xs cells).time ≤ xs.length * (24 * (Nat.log 2 (B + 1) + 1)) ∧
      ∀ k : PQKey, c'.lookup k =
        if k.val ∈ xs ∧ k.id = idY then none else cells.lookup k := by
  intro xs; induction xs with
  | nil => intro c hwf hle; simp [eraseRowCellsM, hwf, hle]
  | cons idX rest ih =>
    intro c hwf hle
    have he := btEraseM_spec hwf ⟨idX, idY⟩
    have hsz1 : (btEraseM ⟨idX, idY⟩ c).ret.size ≤ B := by
      rw [he.1, BTree.size_erase hwf]; split_ifs <;> omega
    have hrec := ih (btEraseM ⟨idX, idY⟩ c).ret he.2.1 hsz1
    have hlog : Nat.log 2 (c.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
    simp only [eraseRowCellsM, TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun k ↦ ?_⟩
    · have t1 := he.2.2; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 k, he.1, BTree.lookup_erase hwf]
      by_cases h1 : k.val ∈ rest ∧ k.id = idY
      · simp [h1.1, h1.2]
      · by_cases h2 : k = ⟨idX, idY⟩
        · subst h2; simp
        · have hnot : ¬((k.val = idX ∨ k.val ∈ rest) ∧ k.id = idY) := by
            rintro ⟨rfl | hr, rfl⟩
            · exact h2 rfl
            · exact h1 ⟨hr, rfl⟩
          simp [h1, h2, hnot]

theorem eraseCellsByRowsM_spec {DS : Type} (xs : List ℕ) (B : ℕ) :
    ∀ (ys : List (ℝ × ℕ)) (cells : BTree PQKey (CellEntry DS)),
      cells.IsWF 2 → cells.size ≤ B →
      let c' := (eraseCellsByRowsM xs ys cells).ret
      c'.IsWF 2 ∧ c'.size ≤ B ∧
      (eraseCellsByRowsM xs ys cells).time ≤
        ys.length * (xs.length * (24 * (Nat.log 2 (B + 1) + 1))) ∧
      ∀ k : PQKey, c'.lookup k =
        if k.val ∈ xs ∧ k.id ∈ ys.map Prod.snd then none else cells.lookup k := by
  intro ys; induction ys with
  | nil => intro c hwf hle; simp [eraseCellsByRowsM, hwf, hle]
  | cons kv rest ih =>
    obtain ⟨yLo, idY⟩ := kv
    intro c hwf hle
    have he := eraseRowCellsM_spec idY B xs c hwf hle
    have hrec := ih (eraseRowCellsM idY xs c).ret he.1 he.2.1
    simp only [eraseCellsByRowsM, TimeM.time_bind, TimeM.ret_bind, List.length_cons,
      List.map_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun k ↦ ?_⟩
    · have t1 := he.2.2.1; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 k, he.2.2.2 k]
      by_cases h1 : k.val ∈ xs ∧ k.id ∈ rest.map Prod.snd
      · simp [h1.1, h1.2]
      · by_cases h2 : k.val ∈ xs ∧ k.id = idY
        · simp [h2.1, h2.2]
        · have hnot : ¬(k.val ∈ xs ∧ (k.id = idY ∨ k.id ∈ rest.map Prod.snd)) := by
            rintro ⟨hx, rfl | hr⟩
            · exact h2 ⟨hx, rfl⟩
            · exact h1 ⟨hx, hr⟩
          simp only [h1, h2, hnot, ↓reduceIte]

private theorem eraseColCellsM_spec {DS : Type} (idX : ℕ) (B : ℕ) :
    ∀ (ys : List ℕ) (cells : BTree PQKey (CellEntry DS)),
      cells.IsWF 2 → cells.size ≤ B →
      let c' := (eraseColCellsM idX ys cells).ret
      c'.IsWF 2 ∧ c'.size ≤ B ∧
      (eraseColCellsM idX ys cells).time ≤ ys.length * (24 * (Nat.log 2 (B + 1) + 1)) ∧
      ∀ k : PQKey, c'.lookup k =
        if k.val = idX ∧ k.id ∈ ys then none else cells.lookup k := by
  intro ys; induction ys with
  | nil => intro c hwf hle; simp [eraseColCellsM, hwf, hle]
  | cons idY rest ih =>
    intro c hwf hle
    have he := btEraseM_spec hwf ⟨idX, idY⟩
    have hsz1 : (btEraseM ⟨idX, idY⟩ c).ret.size ≤ B := by
      rw [he.1, BTree.size_erase hwf]; split_ifs <;> omega
    have hrec := ih (btEraseM ⟨idX, idY⟩ c).ret he.2.1 hsz1
    have hlog : Nat.log 2 (c.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
    simp only [eraseColCellsM, TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun k ↦ ?_⟩
    · have t1 := he.2.2; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 k, he.1, BTree.lookup_erase hwf]
      by_cases h1 : k.val = idX ∧ k.id ∈ rest
      · simp [h1.1, h1.2]
      · by_cases h2 : k = ⟨idX, idY⟩
        · subst h2; simp
        · have hnot : ¬(k.val = idX ∧ (k.id = idY ∨ k.id ∈ rest)) := by
            rintro ⟨rfl, rfl | hr⟩
            · exact h2 rfl
            · exact h1 ⟨rfl, hr⟩
          simp [h1, h2, hnot]

theorem eraseCellsByColsM_spec {DS : Type} (ys : List ℕ) (B : ℕ) :
    ∀ (xs : List (ℝ × ℕ)) (cells : BTree PQKey (CellEntry DS)),
      cells.IsWF 2 → cells.size ≤ B →
      let c' := (eraseCellsByColsM ys xs cells).ret
      c'.IsWF 2 ∧ c'.size ≤ B ∧
      (eraseCellsByColsM ys xs cells).time ≤
        xs.length * (ys.length * (24 * (Nat.log 2 (B + 1) + 1))) ∧
      ∀ k : PQKey, c'.lookup k =
        if k.val ∈ xs.map Prod.snd ∧ k.id ∈ ys then none else cells.lookup k := by
  intro xs; induction xs with
  | nil => intro c hwf hle; simp [eraseCellsByColsM, hwf, hle]
  | cons kv rest ih =>
    obtain ⟨xLo, idX⟩ := kv
    intro c hwf hle
    have he := eraseColCellsM_spec idX B ys c hwf hle
    have hrec := ih (eraseColCellsM idX ys c).ret he.1 he.2.1
    simp only [eraseCellsByColsM, TimeM.time_bind, TimeM.ret_bind, List.length_cons,
      List.map_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun k ↦ ?_⟩
    · have t1 := he.2.2.1; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 k, he.2.2.2 k]
      by_cases h1 : k.val ∈ rest.map Prod.snd ∧ k.id ∈ ys
      · simp [h1.1, h1.2]
      · by_cases h2 : k.val = idX ∧ k.id ∈ ys
        · simp [h2.1, h2.2]
        · have hnot : ¬((k.val = idX ∨ k.val ∈ rest.map Prod.snd) ∧ k.id ∈ ys) := by
            rintro ⟨rfl | hr, hy⟩
            · exact h2 ⟨rfl, hy⟩
            · exact h1 ⟨hr, hy⟩
          simp only [h1, h2, hnot, ↓reduceIte]

theorem eraseColsKeyM_spec (B : ℕ) :
    ∀ (xs : List ℕ) (col : BTree ℕ (BTree ℝ ℕ)),
      col.IsWF 2 → col.size ≤ B →
      let c' := (eraseColsKeyM xs col).ret
      c'.IsWF 2 ∧ c'.size ≤ B ∧
      (eraseColsKeyM xs col).time ≤ xs.length * (24 * (Nat.log 2 (B + 1) + 1)) ∧
      ∀ idX, c'.lookup idX = if idX ∈ xs then none else col.lookup idX := by
  intro xs; induction xs with
  | nil => intro c hwf hle; simp [eraseColsKeyM, hwf, hle]
  | cons idX0 rest ih =>
    intro c hwf hle
    have he := btEraseM_spec hwf idX0
    have hsz1 : (btEraseM idX0 c).ret.size ≤ B := by
      rw [he.1, BTree.size_erase hwf]; split_ifs <;> omega
    have hrec := ih (btEraseM idX0 c).ret he.2.1 hsz1
    have hlog : Nat.log 2 (c.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
    simp only [eraseColsKeyM, TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun k ↦ ?_⟩
    · have t1 := he.2.2; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 k, he.1, BTree.lookup_erase hwf]
      by_cases h1 : k ∈ rest
      · simp [h1]
      · by_cases h2 : k = idX0 <;> simp [h1, h2]

private theorem eraseYKeysFromRowM_spec (B : ℕ) :
    ∀ (bs : List (ℕ × ℝ × Option ℝ)) (tr : BTree ℝ ℕ),
      tr.IsWF 2 → tr.size ≤ B →
      let t' := (eraseYKeysFromRowM bs tr).ret
      t'.IsWF 2 ∧ t'.size ≤ B ∧
      (eraseYKeysFromRowM bs tr).time ≤ bs.length * (24 * (Nat.log 2 (B + 1) + 1)) ∧
      ∀ yKey, t'.lookup yKey =
        if ∃ b ∈ bs, b.2.1 = yKey then none else tr.lookup yKey := by
  intro bs; induction bs with
  | nil => intro tr hwf hle; simp [eraseYKeysFromRowM, hwf, hle]
  | cons b rest ih =>
    obtain ⟨idY, yKey0, hi?⟩ := b
    intro tr hwf hle
    have he := btEraseM_spec hwf yKey0
    have hsz1 : (btEraseM yKey0 tr).ret.size ≤ B := by
      rw [he.1, BTree.size_erase hwf]; split_ifs <;> omega
    have hrec := ih (btEraseM yKey0 tr).ret he.2.1 hsz1
    have hlog : Nat.log 2 (tr.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
    simp only [eraseYKeysFromRowM, TimeM.time_bind, TimeM.ret_bind, List.length_cons, List.mem_cons]
    refine ⟨hrec.1, hrec.2.1, ?_, fun yKey ↦ ?_⟩
    · have t1 := he.2.2; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
    · rw [hrec.2.2.2 yKey, he.1, BTree.lookup_erase hwf]
      by_cases h1 : ∃ b ∈ rest, b.2.1 = yKey
      · have h1' : ∃ b, (b = (idY, yKey0, hi?) ∨ b ∈ rest) ∧ b.2.1 = yKey :=
          let ⟨b, hb, hbe⟩ := h1; ⟨b, Or.inr hb, hbe⟩
        simp [h1, h1']
      · by_cases h2 : yKey = yKey0
        · subst h2
          simp only [↓reduceIte, ite_self]
          split_ifs with hcond
          · rfl
          · exact (hcond ⟨(idY, yKey, hi?), List.mem_cons_self, rfl⟩).elim
        · have hnot : ¬∃ b, (b = (idY, yKey0, hi?) ∨ b ∈ rest) ∧ b.2.1 = yKey := by
            rintro ⟨b, rfl | hb, hbe⟩
            · exact h2 hbe.symm
            · exact h1 ⟨b, hb, hbe⟩
          simp [h1, h2, hnot]

theorem eraseYKeysAllColsM_spec (txU : List ℕ) (tyOldBounds : List (ℕ × ℝ × Option ℝ))
    (BX BY : ℕ) (htx_le : txU.length ≤ 15) (hby_le : tyOldBounds.length ≤ 15) :
    ∀ (xs : List (ℝ × ℕ)) (col : BTree ℕ (BTree ℝ ℕ)),
      (xs.map Prod.snd).Nodup →
      col.IsWF 2 → col.size ≤ BX →
      (∀ idX rTr, col.lookup idX = some rTr → rTr.IsWF 2 ∧ rTr.size ≤ BY) →
      let c' := (eraseYKeysAllColsM txU tyOldBounds xs col).ret
      c'.IsWF 2 ∧ c'.size ≤ BX + xs.length ∧
      (eraseYKeysAllColsM txU tyOldBounds xs col).time ≤
        xs.length * (15 + 28 * (Nat.log 2 (BX + 1) + 1) + 360 * (Nat.log 2 (BY + 1) + 1)) ∧
      (∀ idX, idX ∉ xs.map Prod.snd ∨ idX ∈ txU → c'.lookup idX = col.lookup idX) ∧
      (∀ idX, idX ∈ xs.map Prod.snd → idX ∉ txU →
        match col.lookup idX with
        | none => c'.lookup idX = none
        | some rTr => ∃ rTr', c'.lookup idX = some rTr' ∧ rTr'.IsWF 2 ∧ rTr'.size ≤ BY ∧
            ∀ yKey, rTr'.lookup yKey =
              if ∃ b ∈ tyOldBounds, b.2.1 = yKey then none else rTr.lookup yKey) := by
  intro xs; induction xs with
  | nil =>
    intro col _ hwf hle _
    simp [eraseYKeysAllColsM, hwf, hle]
  | cons kv rest ih =>
    obtain ⟨xLo, idX0⟩ := kv
    intro col hnd hwf hle hrows
    have hnc := List.nodup_cons.mp hnd
    have hmem_tx := memNatListM_spec idX0 txU
    simp only [eraseYKeysAllColsM, TimeM.time_bind, TimeM.ret_bind, hmem_tx.1, List.length_cons,
      List.map_cons, List.mem_cons]
    by_cases htx : idX0 ∈ txU
    · simp only [htx, decide_true, ↓reduceIte]
      have hrec := ih col hnc.2 hwf hle hrows
      refine ⟨hrec.1, by have := hrec.2.1; omega, ?_, fun idX hidX ↦ ?_, fun idX hidX hnot ↦ ?_⟩
      · have t1 := hmem_tx.2; have t2 := hrec.2.2.1; rw [Nat.succ_mul]; omega
      · apply hrec.2.2.2.1 idX
        rcases hidX with hnm | hin
        · exact Or.inl (fun hm ↦ hnm (Or.inr hm))
        · exact Or.inr hin
      · rcases hidX with rfl | hrest
        · exact (hnot htx).elim
        · exact hrec.2.2.2.2 idX hrest hnot
    · simp only [htx, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlu := btLookupM_spec hwf idX0
      have hlogX : Nat.log 2 (col.size + 1) ≤ Nat.log 2 (BX + 1) := Nat.log_mono_right (by omega)
      simp only [TimeM.time_bind, TimeM.ret_bind, hlu.1]
      cases hlook : col.lookup idX0 with
      | none =>
        dsimp only
        have hrec := ih col hnc.2 hwf hle hrows
        refine ⟨hrec.1, by have := hrec.2.1; omega, ?_, fun idX hidX ↦ ?_, fun idX hidX hnot ↦ ?_⟩
        · have t1 := hmem_tx.2; have t2 := hlu.2; have t3 := hrec.2.2.1; rw [Nat.succ_mul]; omega
        · apply hrec.2.2.2.1 idX
          rcases hidX with hnm | hin
          · exact Or.inl (fun hm ↦ hnm (Or.inr hm))
          · exact Or.inr hin
        · rcases hidX with rfl | hrest
          · rw [hlook, hrec.2.2.2.1 idX (Or.inl hnc.1), hlook]
          · exact hrec.2.2.2.2 idX hrest hnot
      | some rTr =>
        dsimp only
        simp only [TimeM.time_bind, TimeM.ret_bind]
        have hr0 := hrows idX0 rTr hlook
        have her := eraseYKeysFromRowM_spec BY tyOldBounds rTr hr0.1 hr0.2
        set rTr' := (eraseYKeysFromRowM tyOldBounds rTr).ret
        have hins := btInsertM_spec hwf idX0 rTr'
        set col' := (btInsertM idX0 rTr' col).ret
        have hcol'_sz : col'.size ≤ BX := by
          rw [hins.1, BTree.size_insert hwf, hlook]; simp [hle]
        have hrows' : ∀ idX t, col'.lookup idX = some t → t.IsWF 2 ∧ t.size ≤ BY := by
          intro idX t ht'
          rw [hins.1, BTree.lookup_insert hwf] at ht'
          split_ifs at ht' with heq
          · cases ht'; exact ⟨her.1, her.2.1⟩
          · exact hrows idX t ht'
        have hrec := ih col' hnc.2 hins.2.1 hcol'_sz hrows'
        refine ⟨hrec.1, by have := hrec.2.1; omega, ?_, fun idX hidX ↦ ?_, fun idX hidX hnot ↦ ?_⟩
        · have t1 := hmem_tx.2; have t2 := hlu.2; have t3 := her.2.2.1
          have t4 := hins.2.2; have t5 := hrec.2.2.1
          have hmul_by : tyOldBounds.length * (24 * (Nat.log 2 (BY + 1) + 1)) ≤
              360 * (Nat.log 2 (BY + 1) + 1) := by
            have := Nat.mul_le_mul_right (24 * (Nat.log 2 (BY + 1) + 1)) hby_le; omega
          rw [Nat.succ_mul]; omega
        · have hne0 : idX ≠ idX0 := by
            rintro rfl
            rcases hidX with hnm | hin
            · exact hnm (Or.inl rfl)
            · exact htx hin
          rw [hrec.2.2.2.1 idX (hidX.imp (fun hnm hm ↦ hnm (Or.inr hm)) id),
            hins.1, BTree.lookup_insert hwf]
          simp [hne0]
        · rcases hidX with rfl | hrest
          · rw [hlook]
            refine ⟨rTr', ?_, her.1, her.2.1, her.2.2.2⟩
            rw [hrec.2.2.2.1 idX (Or.inl hnc.1), hins.1, BTree.lookup_insert hwf]; simp
          · have hne0 : idX ≠ idX0 := fun h0 ↦ hnc.1 (h0 ▸ hrest)
            have hspec_id := hrec.2.2.2.2 idX hrest hnot
            have hlk : col'.lookup idX = col.lookup idX := by
              rw [hins.1, BTree.lookup_insert hwf]; simp [hne0]
            rwa [hlk] at hspec_id


end Papers.arxiv_2007_08123
