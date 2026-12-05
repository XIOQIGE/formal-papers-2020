module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Region Rebuilt-Cell Enumeration for Theorem 1

This module implements and verifies the three disjoint rebuilt-cell loops (`region1LoopM`,
`region2LoopM`, `region3CornerM`) partitioning `replacedNew` during each update of Theorem 1
(`main.tex:280-296`) in David Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`).

## Main definitions

* `emitRegion1M`, `region1LoopM`: Region 1 (`idX' ∈ tx`, `idY' ∉ ty`).
* `emitRegion2M`, `region2LoopM`: Region 2 (`idX' ∉ tx`, `idY' ∈ ty`).
* `collectCornerColsM`, `emitCornerSlicesM`, `region3CornerM`: Region 3 (`idX' ∈ tx`, `idY' ∈ ty`).

## Main results

* `region1LoopM_spec`, `region2LoopM_spec`, `region3CornerM_spec`
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 3: The Three Disjoint Rebuilt Regions -/

/-- Helper: filter nonempty `(idX', idY', yLo', sub)` entries emitted from a `partitionByBoundsM`
result for Region 1 (`idY'` fixed, `x`-bounds varying), charging `1` tick per entry. -/
def emitRegion1M (idY : ℕ) (yLo : ℝ) :
    List (ℕ × ℝ × List (Point2D × Point2D)) →
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (idX', _, sub) :: rest => do
    TimeM.tick 1
    let tl ← emitRegion1M idY yLo rest
    if sub.isEmpty then pure tl else pure ((idX', idY, yLo, sub) :: tl)

private theorem emitRegion1M_spec (idY : ℕ) (yLo : ℝ) :
    ∀ bs : List (ℕ × ℝ × List (Point2D × Point2D)),
      (emitRegion1M idY yLo bs).time = bs.length ∧
      (emitRegion1M idY yLo bs).ret =
        bs.filterMap (fun b ↦ if b.2.2.isEmpty then none else some (b.1, idY, yLo, b.2.2)) := by
  intro bs; induction bs with
  | nil => simp [emitRegion1M]
  | cons b rest ih =>
    obtain ⟨idX', xLo, sub⟩ := b
    simp only [emitRegion1M, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons,
      List.filterMap_cons]
    cases h : sub.isEmpty <;> simp [ih.1, ih.2] <;> omega

/-- Region 1 (`idX' ∈ txU`, `idY' ∉ tyU`): loop over `allYOld`, skipping `idY ∈ tyU`, merging
`txU` cells in each untouched row and partitioning by `txNewBounds`. -/
noncomputable def region1LoopM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (txU tyU : List ℕ) (txNewBounds : List (ℕ × ℝ × Option ℝ)) :
    List (ℝ × ℕ) → TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (yLo, idY) :: rest => do
    let tl ← region1LoopM op part2D cells txU tyU txNewBounds rest
    if ← memNatListM idY tyU then
      pure tl
    else
      let ls ← collectRowListsM op part2D cells idY txU
      let merged ← mergePairListsM ls
      let parts ← partitionByBoundsM Prod.fst merged txNewBounds
      let emitted ← emitRegion1M idY yLo parts
      pure (emitted ++ tl)

/-- Helper: filter nonempty `(idX', idY', yLo', sub)` entries emitted from a `partitionByBoundsM`
result for Region 2/3 (`idX'` fixed, `y`-bounds varying), charging `1` tick per entry. -/
def emitRegion2M (idX : ℕ) :
    List (ℕ × ℝ × List (Point2D × Point2D)) →
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (idY', yLo', sub) :: rest => do
    TimeM.tick 1
    let tl ← emitRegion2M idX rest
    if sub.isEmpty then pure tl else pure ((idX, idY', yLo', sub) :: tl)

private theorem emitRegion2M_spec (idX : ℕ) :
    ∀ bs : List (ℕ × ℝ × List (Point2D × Point2D)),
      (emitRegion2M idX bs).time = bs.length ∧
      (emitRegion2M idX bs).ret =
        bs.filterMap (fun b ↦ if b.2.2.isEmpty then none else some (idX, b.1, b.2.1, b.2.2)) := by
  intro bs; induction bs with
  | nil => simp [emitRegion2M]
  | cons b rest ih =>
    obtain ⟨idY', yLo', sub⟩ := b
    simp only [emitRegion2M, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons,
      List.filterMap_cons]
    cases h : sub.isEmpty <;> simp [ih.1, ih.2] <;> omega

/-- Region 2 (`idX' ∉ txU`, `idY' ∈ tyU`): loop over `allXOld`, skipping `idX ∈ txU`, merging
`tyU` cells in each untouched column and partitioning by `tyNewBounds`. -/
noncomputable def region2LoopM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (txU tyU : List ℕ) (tyNewBounds : List (ℕ × ℝ × Option ℝ)) :
    List (ℝ × ℕ) → TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (_, idX) :: rest => do
    let tl ← region2LoopM op part2D cells txU tyU tyNewBounds rest
    if ← memNatListM idX txU then
      pure tl
    else
      let ls ← collectColListsM op part2D cells idX tyU
      let merged ← mergePairListsM ls
      let parts ← partitionByBoundsM Prod.snd merged tyNewBounds
      let emitted ← emitRegion2M idX parts
      pure (emitted ++ tl)

/-- Helper for Region 3: collect and merge `tyU` cells for each `idX ∈ txU`. -/
noncomputable def collectCornerColsM {DS : Type} (op : UpdateOp)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (tyU : List ℕ) : List ℕ → TimeM ℕ (List (List (Point2D × Point2D)))
  | [] => pure []
  | idX :: rest => do
    let ls ← collectColListsM op part2D cells idX tyU
    let m ← mergePairListsM ls
    let tl ← collectCornerColsM op part2D cells tyU rest
    pure (m :: tl)

/-- Helper for Region 3: partition each `x`-slice by `tyNewBounds` and emit nonempty cells. -/
noncomputable def emitCornerSlicesM (tyNewBounds : List (ℕ × ℝ × Option ℝ)) :
    List (ℕ × ℝ × List (Point2D × Point2D)) →
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (idX', _, xSlice) :: rest => do
    let yParts ← partitionByBoundsM Prod.snd xSlice tyNewBounds
    let emitted ← emitRegion2M idX' yParts
    let tl ← emitCornerSlicesM tyNewBounds rest
    pure (emitted ++ tl)

/-- Helper for Region 3: insert `(p, rankPair P' p)` on `.insert p` or leave unchanged on delete. -/
noncomputable def insertNewCornerPairM (op : UpdateOp) (part2D' : DynPartition2D)
    (merged0 : List (Point2D × Point2D)) : TimeM ℕ (List (Point2D × Point2D)) :=
  match op with
  | .insert p => do
    let rx ← btRankM p.1 part2D'.partX.elemTree
    let ry ← btRankM p.2 part2D'.partY.elemTree
    insertSortedPairM (p, (((rx + 1 : ℕ) : ℝ), ((ry + 1 : ℕ) : ℝ))) merged0
  | .delete _ => pure merged0

/-- Region 3 (`idX' ∈ txU`, `idY' ∈ tyU`): collect the `≤ 15 × 15` corner cells, insert the new
point `(p, rankPair P' p)` on `.insert p`, and partition by `txNewBounds × tyNewBounds`. -/
noncomputable def region3CornerM {DS : Type} (op : UpdateOp)
    (part2D part2D' : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (txU tyU : List ℕ)
    (txNewBounds tyNewBounds : List (ℕ × ℝ × Option ℝ)) :
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) := do
  let colLists ← collectCornerColsM op part2D cells tyU txU
  let merged0 ← mergePairListsM colLists
  let merged ← insertNewCornerPairM op part2D' merged0
  let xSlices ← partitionByBoundsM Prod.fst merged txNewBounds
  emitCornerSlicesM tyNewBounds xSlices

private theorem filterMap_sublist_map_fst {α β : Type*} (l : List (α × β))
    (P : α × β → Bool) :
    (l.filterMap (fun b ↦ if P b then none else some b.1)).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.filterMap_cons, List.map_cons]
    split_ifs
    · exact ih.cons _
    · exact ih.cons_cons _

private theorem sum_filter_length_le {α β : Type*} (xs : List α) (B : ℕ) (hB : xs.length ≤ B)
    (bs : List β) (P : β → α → Bool) :
    (bs.map (fun b ↦ (xs.filter (P b)).length)).sum ≤ bs.length * B := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : (xs.filter (P b)).length ≤ B := le_trans (List.length_filter_le _ _) hB
    rw [Nat.succ_mul]; omega

private theorem mem_applyUpdate_of_old {P : Finset Point2D} {op : UpdateOp} {q : Point2D}
    (hq : q ∈ P) (hdel : match op with | .insert _ => True | .delete p => q ≠ p) :
    q ∈ applyUpdate P op := by
  cases op with
  | insert p => exact (mem_applyUpdate_insert P p q).mpr (Or.inr hq)
  | delete p => exact (mem_applyUpdate_delete P p q).mpr ⟨hdel, hq⟩

private theorem mem_old_of_applyUpdate {P : Finset Point2D} {op : UpdateOp} {q : Point2D}
    (hq : q ∈ applyUpdate P op) (hnot : match op with | .insert p => q ≠ p | .delete _ => True) :
    q ∈ P ∧ match op with | .insert _ => True | .delete p => q ≠ p := by
  cases op with
  | insert p =>
    rcases (mem_applyUpdate_insert P p q).mp hq with rfl | hq0
    · exact (hnot rfl).elim
    · exact ⟨hq0, trivial⟩
  | delete p =>
    have h := (mem_applyUpdate_delete P p q).mp hq
    exact ⟨h.2, h.1⟩


private theorem nodup_emit_map {α β : Type*} (bs : List (ℕ × ℝ × Option ℝ))
    (hb : (bs.map Prod.fst).Nodup)
    (mkSlice : (ℕ × ℝ × Option ℝ) → List α)
    (mkItem : (ℕ × ℝ × List α) → β)
    (proj : β → ℕ)
    (hproj : ∀ b, proj (mkItem (b.1, b.2.1, mkSlice b)) = b.1) :
    (((bs.map fun b ↦ (b.1, b.2.1, mkSlice b)).filterMap
      fun b ↦ if b.2.2.isEmpty then none else some (mkItem b)).map proj).Nodup := by
  have hsublist : ((bs.map fun b ↦ (b.1, b.2.1, mkSlice b)).filterMap
      fun b ↦ if b.2.2.isEmpty then none else some (mkItem b)).map proj =
      bs.filterMap fun b ↦ if (mkSlice b).isEmpty then none else some b.1 := by
    rw [List.filterMap_map, List.map_filterMap]
    congr 1; ext b; simp only [Function.comp_apply]
    split_ifs <;> simp [hproj]
  rw [hsublist]
  exact hb.sublist (filterMap_sublist_map_fst bs _)

/-- Exact specification of `region1LoopM`. -/
theorem region1LoopM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D part2D' : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (h' : part2D'.Valid)
    (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (hpts' : part2D'.pts = applyUpdate part2D.pts op)
    (txU tyU : List ℕ) (htx_nd : txU.Nodup) (htx_le : txU.length ≤ 15) (hty_le : tyU.length ≤ 15)
    (huntX : ∀ idX, idX ∉ txU →
      (idX ∈ part2D'.partX.activeIds ↔ idX ∈ part2D.partX.activeIds) ∧
      part2D'.partX.blockElems idX = part2D.partX.blockElems idX)
    (huntY : ∀ idY, idY ∉ tyU →
      (idY ∈ part2D'.partY.activeIds ↔ idY ∈ part2D.partY.activeIds) ∧
      part2D'.partY.blockElems idY = part2D.partY.blockElems idY)
    (hpY_touched : match op with
      | .insert p => ∀ idY, p.2 ∈ part2D'.partY.blockElems idY → idY ∈ tyU
      | .delete _ => True)
    (txNewBounds : List (ℕ × ℝ × Option ℝ))
    (hb_len : txNewBounds.length ≤ 15)
    (hb_nd : (txNewBounds.map Prod.fst).Nodup)
    (hb_spec : ∀ b ∈ txNewBounds, b.1 ∈ txU ∧ b.1 ∈ part2D'.partX.activeIds ∧
      ∀ z ∈ part2D'.partX.elems, inBound b.2.1 b.2.2 z = true ↔ z ∈ part2D'.partX.blockElems b.1)
    (hb_cov : ∀ idX' ∈ txU, idX' ∈ part2D'.partX.activeIds →
      ∃ lo hi?, (idX', lo, hi?) ∈ txNewBounds) :
    ∀ ys : List (ℝ × ℕ),
      (ys.map Prod.snd).Nodup →
      (∀ kv ∈ ys, kv.2 ∈ part2D.partY.activeIds ∧
        ∃ s, part2D.partY.idInfo.lookup kv.2 = some (kv.1, s)) →
      let res := (region1LoopM op part2D cells txU tyU txNewBounds ys).ret
      (region1LoopM op part2D cells txU tyU txNewBounds ys).time ≤
        ys.length * (420 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 30) +
          31 * (ys.map (fun kv ↦ (txU.map (fun idX ↦ (part2D.cell idX kv.2).card)).sum)).sum ∧
      (res.map (fun it ↦ (it.1, it.2.1))).Nodup ∧
      (∀ it ∈ res, it.1 ∈ txU ∧ it.2.1 ∉ tyU ∧ (∃ yLo, (yLo, it.2.1) ∈ ys) ∧
        RebuiltItemValid part2D' it) ∧
      (∀ idX' idY', idX' ∈ txU → idY' ∉ tyU → (∃ yLo, (yLo, idY') ∈ ys) →
        (idX', idY') ∈ part2D'.activeCells → (part2D'.cell idX' idY').Nonempty →
        ∃ yLo' sub, (idX', idY', yLo', sub) ∈ res) := by
  intro ys; induction ys with
  | nil => intro _ _; simp [region1LoopM]
  | cons kv rest ih =>
    obtain ⟨yLo, idY⟩ := kv
    intro hnd hall
    have hnc := List.nodup_cons.mp hnd
    have hrec := ih hnc.2 (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
    have hmem_ty := memNatListM_spec idY tyU
    simp only [region1LoopM, TimeM.time_bind, TimeM.ret_bind, hmem_ty.1, List.length_cons,
      List.map_cons, List.sum_cons]
    by_cases hty : idY ∈ tyU
    · simp only [hty, decide_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨?_, hrec.2.1, fun it hit ↦ ?_, fun idX' idY' hx' hy' hys' hact' hne' ↦ ?_⟩
      · have t1 := hrec.1; have t2 := hmem_ty.2; rw [Nat.succ_mul]; omega
      · have h1 := hrec.2.2.1 it hit
        obtain ⟨yL, hyL⟩ := h1.2.2.1
        exact ⟨h1.1, h1.2.1, ⟨yL, List.mem_cons_of_mem _ hyL⟩, h1.2.2.2⟩
      · obtain ⟨yL, hyL⟩ := hys'
        rcases List.mem_cons.mp hyL with heq | hrest
        · exact (hy' ((Prod.mk.inj heq).2 ▸ hty)).elim
        · exact hrec.2.2.2 idX' idY' hx' hy' ⟨yL, hrest⟩ hact' hne'
    · simp only [hty, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcol := collectRowListsM_spec h ht op hvalidOp idY txU htx_nd
      set ls := (collectRowListsM op part2D cells idY txU).ret
      have hm := mergePairListsM_spec ls hcol.2.2.2.1 hcol.2.2.2.2.1
      set merged := (mergePairListsM ls).ret
      have hpb := partitionByBoundsM_spec Prod.fst merged txNewBounds
      set parts := (partitionByBoundsM Prod.fst merged txNewBounds).ret
      have hem := emitRegion1M_spec idY yLo parts
      set emitted := (emitRegion1M idY yLo parts).ret
      have hrow_sum : merged.length ≤ (txU.map (fun idX ↦ (part2D.cell idX idY).card)).sum := by
        rw [hm.2.1.length_eq, List.length_flatten]; exact hcol.2.2.1
      have huy := huntY idY hty
      have hkv_all := hall (yLo, idY) List.mem_cons_self
      have hidY_act' : idY ∈ part2D'.partY.activeIds := huy.1.mpr hkv_all.1
      obtain ⟨sOld, hsOld⟩ := hkv_all.2
      obtain ⟨sNew, hsNew⟩ : ∃ sNew, part2D'.partY.idInfo.lookup idY = some (yLo, sNew) := by
        rcases List.mem_map.mp hidY_act' with ⟨b, hb, rfl⟩
        obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
        have hl' := (h'.2.2.1.1.idInfo_spec b.2 b.1
          (blockSlice part2D'.partY.elems part2D'.partY.blocks i).length).mpr
          ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩
        have hkeq := untouched_block_firstKey_eq h.2.2.1.1 h'.2.2.1.1 huy.2 hsOld hl'
        exact ⟨_, hkeq ▸ hl'⟩
      have hmem_merged : ∀ pr, pr ∈ merged ↔
          (∃ idX ∈ txU, pr.1 ∈ part2D.cell idX idY) ∧ pr.2 = rankPair part2D'.pts pr.1 ∧
          match op with | .insert _ => True | .delete p => pr.1 ≠ p := fun pr ↦ by
        rw [hm.2.1.mem_iff, hcol.2.2.2.2.2 pr]
        cases op <;> simp only [hpts']
      -- Characterize emitted items
      have hem_mem : ∀ it, it ∈ emitted ↔
          ∃ b ∈ txNewBounds,
            let sub := merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.1)
            sub ≠ [] ∧ it = (b.1, idY, yLo, sub) := by
        intro it
        rw [hem.2, hpb.2, List.mem_filterMap]
        constructor
        · rintro ⟨x, hx, heq⟩
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          dsimp only at heq
          cases hne : (merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.1)).isEmpty
          · rw [hne] at heq; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heq
            exact ⟨b, hb, List.isEmpty_eq_false_iff.mp hne, heq.symm⟩
          · rw [hne] at heq; simp at heq
        · rintro ⟨b, hb, hne, rfl⟩
          refine ⟨(b.1, b.2.1, merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.1)),
            List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
          have hne_b : (merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.1)).isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr hne
          simp [hne_b]
      have hem_sub_iff : ∀ b ∈ txNewBounds, ∀ pr,
          pr ∈ merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.1) ↔
            pr.1 ∈ part2D'.cell b.1 idY ∧ pr.2 = rankPair part2D'.pts pr.1 := by
        intro b hb pr
        have hbi := hb_spec b hb
        rw [List.mem_filter, hmem_merged pr]
        constructor
        · rintro ⟨⟨⟨idX, _, hqc⟩, hrp, hdel⟩, hin⟩
          have hq_pts' : pr.1 ∈ part2D'.pts :=
            hpts' ▸ mem_applyUpdate_of_old (DynPartition2D.mem_cell.mp hqc).1
              (by cases op <;> exact hdel)
          have hq_elX' : pr.1.1 ∈ part2D'.partX.elems :=
            (h'.2.2.2.1 pr.1.1).mpr ⟨pr.1, hq_pts', rfl⟩
          have hqx' : pr.1.1 ∈ part2D'.partX.blockElems b.1 := (hbi.2.2 pr.1.1 hq_elX').mp hin
          have hqy' : pr.1.2 ∈ part2D'.partY.blockElems idY :=
            huy.2.symm ▸ (DynPartition2D.mem_cell.mp hqc).2.2
          exact ⟨DynPartition2D.mem_cell.mpr ⟨hq_pts', hqx', hqy'⟩, hrp⟩
        · rintro ⟨hqc', hrp⟩
          have ⟨hq_pts', hqx', hqy'⟩ := DynPartition2D.mem_cell.mp hqc'
          have hq_elX' : pr.1.1 ∈ part2D'.partX.elems :=
            (h'.2.2.2.1 pr.1.1).mpr ⟨pr.1, hq_pts', rfl⟩
          have hin : inBound b.2.1 b.2.2 pr.1.1 = true := (hbi.2.2 pr.1.1 hq_elX').mpr hqx'
          have hnot_ins : match op with | .insert p => pr.1 ≠ p | .delete _ => True := by
            cases op with
            | insert p => intro hpeq; exact hty (hpY_touched idY (hpeq ▸ hqy'))
            | delete _ => trivial
          have hq_old_and_del := mem_old_of_applyUpdate (hpts' ▸ hq_pts')
            (by cases op <;> exact hnot_ins)
          obtain ⟨idX, hidX_tx, _, hqx_old⟩ :=
            old_xblock_mem_touched h h' huntX hq_old_and_del.1 hbi.2.1 hqx' hbi.1
          have hqy_old : pr.1.2 ∈ part2D.partY.blockElems idY := huy.2 ▸ hqy'
          exact ⟨⟨⟨idX, hidX_tx, DynPartition2D.mem_cell.mpr ⟨hq_old_and_del.1, hqx_old, hqy_old⟩⟩,
            hrp, by cases op <;> exact hq_old_and_del.2⟩, hin⟩
      simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have t0 := hrec.1; have t1 := hmem_ty.2; have t2 := hcol.1
        have t3 := hm.1; have t4 := hpb.1; have t5 := hem.1
        dsimp only [ls, merged, parts] at t3 t4 t5
        have hlen_ls : ls.length ≤ 15 := by rw [hcol.2.1]; exact htx_le
        have hlen_p : parts.length ≤ 15 := by rw [hpb.2, List.length_map]; exact hb_len
        have hmul_tx : txU.length * (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤
            420 * (Nat.log 2 (part2D.pts.card + 1) + 1) := by
          have := Nat.mul_le_mul_right (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) htx_le
          omega
        have hmul_m : ls.length * (ls.map List.length).sum ≤
            15 * (txU.map (fun idX ↦ (part2D.cell idX idY).card)).sum :=
          Nat.mul_le_mul hlen_ls hcol.2.2.1
        have hmul_pb : txNewBounds.length * merged.length ≤
            15 * (txU.map (fun idX ↦ (part2D.cell idX idY).card)).sum :=
          Nat.mul_le_mul hb_len hrow_sum
        dsimp only [ls, merged, parts] at hlen_p hmul_m hmul_pb
        rw [Nat.succ_mul]
        omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨?_, hrec.2.1, fun p1 hp1 p2 hp2 heq_p ↦ ?_⟩
        · have hsub_map : (emitted.map (fun it ↦ (it.1, it.2.1))).map Prod.fst =
              emitted.map Prod.fst := by simp [List.map_map]
          have hnd_fst : (emitted.map Prod.fst).Nodup := by
            rw [hem.2, hpb.2]
            exact nodup_emit_map txNewBounds hb_nd
              (fun b ↦ merged.filter fun pr ↦ inBound b.2.1 b.2.2 pr.1.1)
              (fun b ↦ (b.1, idY, yLo, b.2.2)) Prod.fst (fun _ ↦ rfl)
          exact List.Nodup.of_map Prod.fst (by rwa [hsub_map])
        · rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
          rcases List.mem_map.mp hp2 with ⟨it2, hit2, rfl⟩
          obtain ⟨_, _, _, rfl⟩ := (hem_mem it1).mp hit1
          have h2 := hrec.2.2.1 it2 hit2
          obtain ⟨yL2, hyL2⟩ := h2.2.2.1
          have hid_eq : idY = it2.2.1 := (Prod.mk.inj heq_p).2
          exact hnc.1 (List.mem_map.mpr ⟨(yL2, it2.2.1), hyL2, hid_eq.symm⟩)
      · intro it hit
        rcases List.mem_append.mp hit with hit1 | hit2
        · obtain ⟨b, hb, hne, rfl⟩ := (hem_mem it).mp hit1
          have hbi := hb_spec b hb
          refine ⟨hbi.1, hty, ⟨yLo, List.mem_cons_self⟩,
            DynPartition2D.mem_activeCells.mpr ⟨hbi.2.1, hidY_act'⟩, ⟨sNew, hsNew⟩, hne,
            pairwise_filter_x hm.2.2 _, hem_sub_iff b hb⟩
        · have h1 := hrec.2.2.1 it hit2
          obtain ⟨yL, hyL⟩ := h1.2.2.1
          exact ⟨h1.1, h1.2.1, ⟨yL, List.mem_cons_of_mem _ hyL⟩, h1.2.2.2⟩
      · intro idX' idY' hx' hy' hys' hact' hne'
        obtain ⟨yL, hyL⟩ := hys'
        rcases List.mem_cons.mp hyL with heq | hrest
        · have hid_eq : idY' = idY := (Prod.mk.inj heq).2
          subst hid_eq
          obtain ⟨lo, hi?, hb⟩ := hb_cov idX' hx' (DynPartition2D.mem_activeCells.mp hact').1
          obtain ⟨q, hq⟩ := hne'
          have hsub_ne : merged.filter (fun pr ↦ inBound lo hi? pr.1.1) ≠ [] := by
            intro hnil
            have hm_q := (hem_sub_iff (idX', lo, hi?) hb (q, rankPair part2D'.pts q)).mpr ⟨hq, rfl⟩
            rw [hnil] at hm_q; exact nomatch hm_q
          exact ⟨yLo, _, List.mem_append_left _
            ((hem_mem _).mpr ⟨(idX', lo, hi?), hb, hsub_ne, rfl⟩)⟩
        · obtain ⟨yLo', sub, hmem⟩ := hrec.2.2.2 idX' idY' hx' hy' ⟨yL, hrest⟩ hact' hne'
          exact ⟨yLo', sub, List.mem_append_right _ hmem⟩

/-- Exact specification of `region2LoopM`. -/
theorem region2LoopM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D part2D' : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (h' : part2D'.Valid)
    (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (hpts' : part2D'.pts = applyUpdate part2D.pts op)
    (txU tyU : List ℕ) (hty_nd : tyU.Nodup) (htx_le : txU.length ≤ 15) (hty_le : tyU.length ≤ 15)
    (huntX : ∀ idX, idX ∉ txU →
      (idX ∈ part2D'.partX.activeIds ↔ idX ∈ part2D.partX.activeIds) ∧
      part2D'.partX.blockElems idX = part2D.partX.blockElems idX)
    (huntY : ∀ idY, idY ∉ tyU →
      (idY ∈ part2D'.partY.activeIds ↔ idY ∈ part2D.partY.activeIds) ∧
      part2D'.partY.blockElems idY = part2D.partY.blockElems idY)
    (hpX_touched : match op with
      | .insert p => ∀ idX, p.1 ∈ part2D'.partX.blockElems idX → idX ∈ txU
      | .delete _ => True)
    (tyNewBounds : List (ℕ × ℝ × Option ℝ))
    (hb_len : tyNewBounds.length ≤ 15)
    (hb_nd : (tyNewBounds.map Prod.fst).Nodup)
    (hb_spec : ∀ b ∈ tyNewBounds, b.1 ∈ tyU ∧ b.1 ∈ part2D'.partY.activeIds ∧
      (∃ s, part2D'.partY.idInfo.lookup b.1 = some (b.2.1, s)) ∧
      ∀ z ∈ part2D'.partY.elems, inBound b.2.1 b.2.2 z = true ↔ z ∈ part2D'.partY.blockElems b.1)
    (hb_cov : ∀ idY' ∈ tyU, idY' ∈ part2D'.partY.activeIds →
      ∃ lo hi?, (idY', lo, hi?) ∈ tyNewBounds) :
    ∀ xs : List (ℝ × ℕ),
      (xs.map Prod.snd).Nodup →
      (∀ kv ∈ xs, kv.2 ∈ part2D.partX.activeIds) →
      let res := (region2LoopM op part2D cells txU tyU tyNewBounds xs).ret
      (region2LoopM op part2D cells txU tyU tyNewBounds xs).time ≤
        xs.length * (420 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 30) +
          31 * (xs.map (fun kv ↦ (tyU.map (fun idY ↦ (part2D.cell kv.2 idY).card)).sum)).sum ∧
      (res.map (fun it ↦ (it.1, it.2.1))).Nodup ∧
      (∀ it ∈ res, it.1 ∉ txU ∧ it.2.1 ∈ tyU ∧ (∃ xLo, (xLo, it.1) ∈ xs) ∧
        RebuiltItemValid part2D' it) ∧
      (∀ idX' idY', idX' ∉ txU → idY' ∈ tyU → (∃ xLo, (xLo, idX') ∈ xs) →
        (idX', idY') ∈ part2D'.activeCells → (part2D'.cell idX' idY').Nonempty →
        ∃ yLo' sub, (idX', idY', yLo', sub) ∈ res) := by
  intro xs; induction xs with
  | nil => intro _ _; simp [region2LoopM]
  | cons kv rest ih =>
    obtain ⟨xLo, idX⟩ := kv
    intro hnd hall
    have hnc := List.nodup_cons.mp hnd
    have hrec := ih hnc.2 (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
    have hmem_tx := memNatListM_spec idX txU
    simp only [region2LoopM, TimeM.time_bind, TimeM.ret_bind, hmem_tx.1, List.length_cons,
      List.map_cons, List.sum_cons]
    by_cases htx : idX ∈ txU
    · simp only [htx, decide_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨?_, hrec.2.1, fun it hit ↦ ?_, fun idX' idY' hx' hy' hxs' hact' hne' ↦ ?_⟩
      · have t1 := hrec.1; have t2 := hmem_tx.2; rw [Nat.succ_mul]; omega
      · have h1 := hrec.2.2.1 it hit
        obtain ⟨xL, hxL⟩ := h1.2.2.1
        exact ⟨h1.1, h1.2.1, ⟨xL, List.mem_cons_of_mem _ hxL⟩, h1.2.2.2⟩
      · obtain ⟨xL, hxL⟩ := hxs'
        rcases List.mem_cons.mp hxL with heq | hrest
        · exact (hx' ((Prod.mk.inj heq).2 ▸ htx)).elim
        · exact hrec.2.2.2 idX' idY' hx' hy' ⟨xL, hrest⟩ hact' hne'
    · simp only [htx, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcol := collectColListsM_spec h ht op hvalidOp idX tyU hty_nd
      set ls := (collectColListsM op part2D cells idX tyU).ret
      have hm := mergePairListsM_spec ls hcol.2.2.2.1 hcol.2.2.2.2.1
      set merged := (mergePairListsM ls).ret
      have hpb := partitionByBoundsM_spec Prod.snd merged tyNewBounds
      set parts := (partitionByBoundsM Prod.snd merged tyNewBounds).ret
      have hem := emitRegion2M_spec idX parts
      set emitted := (emitRegion2M idX parts).ret
      have hcol_sum : merged.length ≤ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum := by
        rw [hm.2.1.length_eq, List.length_flatten]; exact hcol.2.2.1
      have hux := huntX idX htx
      have hidX_act' : idX ∈ part2D'.partX.activeIds :=
        hux.1.mpr (hall (xLo, idX) List.mem_cons_self)
      have hmem_merged : ∀ pr, pr ∈ merged ↔
          (∃ idY ∈ tyU, pr.1 ∈ part2D.cell idX idY) ∧ pr.2 = rankPair part2D'.pts pr.1 ∧
          match op with | .insert _ => True | .delete p => pr.1 ≠ p := fun pr ↦ by
        rw [hm.2.1.mem_iff, hcol.2.2.2.2.2 pr]
        cases op <;> simp only [hpts']
      have hem_mem : ∀ it, it ∈ emitted ↔
          ∃ b ∈ tyNewBounds,
            let sub := merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)
            sub ≠ [] ∧ it = (idX, b.1, b.2.1, sub) := by
        intro it
        rw [hem.2, hpb.2, List.mem_filterMap]
        constructor
        · rintro ⟨x, hx, heq⟩
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          dsimp only at heq
          cases hne : (merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)).isEmpty
          · rw [hne] at heq; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heq
            exact ⟨b, hb, List.isEmpty_eq_false_iff.mp hne, heq.symm⟩
          · rw [hne] at heq; simp at heq
        · rintro ⟨b, hb, hne, rfl⟩
          refine ⟨(b.1, b.2.1, merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)),
            List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
          have hne_b : (merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)).isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr hne
          simp [hne_b]
      have hem_sub_iff : ∀ b ∈ tyNewBounds, ∀ pr,
          pr ∈ merged.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2) ↔
            pr.1 ∈ part2D'.cell idX b.1 ∧ pr.2 = rankPair part2D'.pts pr.1 := by
        intro b hb pr
        have hbi := hb_spec b hb
        rw [List.mem_filter, hmem_merged pr]
        constructor
        · rintro ⟨⟨⟨idY, _, hqc⟩, hrp, hdel⟩, hin⟩
          have hq_pts' : pr.1 ∈ part2D'.pts :=
            hpts' ▸ mem_applyUpdate_of_old (DynPartition2D.mem_cell.mp hqc).1
              (by cases op <;> exact hdel)
          have hq_elY' : pr.1.2 ∈ part2D'.partY.elems :=
            (h'.2.2.2.2 pr.1.2).mpr ⟨pr.1, hq_pts', rfl⟩
          have hqy' : pr.1.2 ∈ part2D'.partY.blockElems b.1 := (hbi.2.2.2 pr.1.2 hq_elY').mp hin
          have hqx' : pr.1.1 ∈ part2D'.partX.blockElems idX :=
            hux.2.symm ▸ (DynPartition2D.mem_cell.mp hqc).2.1
          exact ⟨DynPartition2D.mem_cell.mpr ⟨hq_pts', hqx', hqy'⟩, hrp⟩
        · rintro ⟨hqc', hrp⟩
          have ⟨hq_pts', hqx', hqy'⟩ := DynPartition2D.mem_cell.mp hqc'
          have hq_elY' : pr.1.2 ∈ part2D'.partY.elems :=
            (h'.2.2.2.2 pr.1.2).mpr ⟨pr.1, hq_pts', rfl⟩
          have hin : inBound b.2.1 b.2.2 pr.1.2 = true := (hbi.2.2.2 pr.1.2 hq_elY').mpr hqy'
          have hnot_ins : match op with | .insert p => pr.1 ≠ p | .delete _ => True := by
            cases op with
            | insert p => intro hpeq; exact htx (hpX_touched idX (hpeq ▸ hqx'))
            | delete _ => trivial
          have hq_old_and_del := mem_old_of_applyUpdate (hpts' ▸ hq_pts')
            (by cases op <;> exact hnot_ins)
          obtain ⟨idY, hidY_ty, _, hqy_old⟩ :=
            old_yblock_mem_touched h h' huntY hq_old_and_del.1 hbi.2.1 hqy' hbi.1
          have hqx_old : pr.1.1 ∈ part2D.partX.blockElems idX := hux.2 ▸ hqx'
          exact ⟨⟨⟨idY, hidY_ty, DynPartition2D.mem_cell.mpr ⟨hq_old_and_del.1, hqx_old, hqy_old⟩⟩,
            hrp, by cases op <;> exact hq_old_and_del.2⟩, hin⟩
      simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have t0 := hrec.1; have t1 := hmem_tx.2; have t2 := hcol.1
        have t3 := hm.1; have t4 := hpb.1; have t5 := hem.1
        dsimp only [ls, merged, parts] at t3 t4 t5
        have hlen_ls : ls.length ≤ 15 := by rw [hcol.2.1]; exact hty_le
        have hlen_p : parts.length ≤ 15 := by rw [hpb.2, List.length_map]; exact hb_len
        have hmul_ty : tyU.length * (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤
            420 * (Nat.log 2 (part2D.pts.card + 1) + 1) := by
          have := Nat.mul_le_mul_right (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) hty_le
          omega
        have hmul_m : ls.length * (ls.map List.length).sum ≤
            15 * (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum :=
          Nat.mul_le_mul hlen_ls hcol.2.2.1
        have hmul_pb : tyNewBounds.length * merged.length ≤
            15 * (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum :=
          Nat.mul_le_mul hb_len hcol_sum
        dsimp only [ls, merged, parts] at hlen_p hmul_m hmul_pb
        rw [Nat.succ_mul]
        omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨?_, hrec.2.1, fun p1 hp1 p2 hp2 heq_p ↦ ?_⟩
        · have hsub_map : (emitted.map (fun it ↦ (it.1, it.2.1))).map Prod.snd =
              emitted.map (fun it ↦ it.2.1) := by simp [List.map_map]
          have hnd_snd : (emitted.map (fun it ↦ it.2.1)).Nodup := by
            rw [hem.2, hpb.2]
            exact nodup_emit_map tyNewBounds hb_nd
              (fun b ↦ merged.filter fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)
              (fun b ↦ (idX, b.1, b.2.1, b.2.2)) (fun it ↦ it.2.1) (fun _ ↦ rfl)
          exact List.Nodup.of_map Prod.snd (by rwa [hsub_map])
        · rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
          rcases List.mem_map.mp hp2 with ⟨it2, hit2, rfl⟩
          obtain ⟨_, _, _, rfl⟩ := (hem_mem it1).mp hit1
          have h2 := hrec.2.2.1 it2 hit2
          obtain ⟨xL2, hxL2⟩ := h2.2.2.1
          have hid_eq : idX = it2.1 := (Prod.mk.inj heq_p).1
          exact hnc.1 (List.mem_map.mpr ⟨(xL2, it2.1), hxL2, hid_eq.symm⟩)
      · intro it hit
        rcases List.mem_append.mp hit with hit1 | hit2
        · obtain ⟨b, hb, hne, rfl⟩ := (hem_mem it).mp hit1
          have hbi := hb_spec b hb
          refine ⟨htx, hbi.1, ⟨xLo, List.mem_cons_self⟩,
            DynPartition2D.mem_activeCells.mpr ⟨hidX_act', hbi.2.1⟩, hbi.2.2.1, hne,
            pairwise_filter_x hm.2.2 _, hem_sub_iff b hb⟩
        · have h1 := hrec.2.2.1 it hit2
          obtain ⟨xL, hxL⟩ := h1.2.2.1
          exact ⟨h1.1, h1.2.1, ⟨xL, List.mem_cons_of_mem _ hxL⟩, h1.2.2.2⟩
      · intro idX' idY' hx' hy' hxs' hact' hne'
        obtain ⟨xL, hxL⟩ := hxs'
        rcases List.mem_cons.mp hxL with heq | hrest
        · have hid_eq : idX' = idX := (Prod.mk.inj heq).2
          subst hid_eq
          obtain ⟨lo, hi?, hb⟩ := hb_cov idY' hy' (DynPartition2D.mem_activeCells.mp hact').2
          obtain ⟨q, hq⟩ := hne'
          have hsub_ne : merged.filter (fun pr ↦ inBound lo hi? pr.1.2) ≠ [] := by
            intro hnil
            have hm_q := (hem_sub_iff (idY', lo, hi?) hb (q, rankPair part2D'.pts q)).mpr ⟨hq, rfl⟩
            rw [hnil] at hm_q; exact nomatch hm_q
          exact ⟨lo, _, List.mem_append_left _
            ((hem_mem _).mpr ⟨(idY', lo, hi?), hb, hsub_ne, rfl⟩)⟩
        · obtain ⟨yLo', sub, hmem⟩ := hrec.2.2.2 idX' idY' hx' hy' ⟨xL, hrest⟩ hact' hne'
          exact ⟨yLo', sub, List.mem_append_right _ hmem⟩

/-- Helper specification for `collectCornerColsM`. -/
private theorem collectCornerColsM_spec {DS : Type}
    {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (tyU : List ℕ) (hty_nd : tyU.Nodup) (hty_le : tyU.length ≤ 15) :
    ∀ xs : List ℕ, xs.Nodup →
      let ls := (collectCornerColsM op part2D cells tyU xs).ret
      (collectCornerColsM op part2D cells tyU xs).time ≤
        xs.length * (420 * (Nat.log 2 (part2D.pts.card + 1) + 1)) +
          16 * (xs.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum ∧
      ls.length = xs.length ∧
      (ls.map List.length).sum ≤
        (xs.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum ∧
      (∀ l ∈ ls, l.Pairwise (fun u v ↦ u.1.1 < v.1.1)) ∧
      ls.Pairwise (fun a b ↦ ∀ u ∈ a, ∀ v ∈ b, u.1.1 ≠ v.1.1) ∧
      (∀ pr, pr ∈ ls.flatten ↔
        (∃ idX ∈ xs, ∃ idY ∈ tyU, pr.1 ∈ part2D.cell idX idY) ∧
        pr.2 = rankPair (applyUpdate part2D.pts op) pr.1 ∧
        match op with | .insert _ => True | .delete p => pr.1 ≠ p) := by
  intro xs; induction xs with
  | nil => intro _; simp [collectCornerColsM]
  | cons idX rest ih =>
    intro hnd
    have hnc := List.nodup_cons.mp hnd
    have hcol := collectColListsM_spec h ht op hvalidOp idX tyU hty_nd
    set ls0 := (collectColListsM op part2D cells idX tyU).ret
    have hm := mergePairListsM_spec ls0 hcol.2.2.2.1 hcol.2.2.2.2.1
    have hrec := ih hnc.2
    have hlen_m : (mergePairListsM ls0).ret.length ≤
        (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum := by
      rw [hm.2.1.length_eq, List.length_flatten]; exact hcol.2.2.1
    simp only [collectCornerColsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero, List.length_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.mem_cons,
      List.mem_append]
    refine ⟨?_, by omega, by have := hrec.2.2.1; dsimp only [ls0] at hlen_m; omega, ?_, ?_,
      fun pr ↦ ?_⟩
    · have t1 := hcol.1; have t2 := hm.1; have t3 := hrec.1
      have hmul_ty : tyU.length * (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤
          420 * (Nat.log 2 (part2D.pts.card + 1) + 1) := by
        have := Nat.mul_le_mul_right (28 * (Nat.log 2 (part2D.pts.card + 1) + 1)) hty_le; omega
      have hmul_m : ls0.length * (ls0.map List.length).sum ≤
          15 * (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum :=
        Nat.mul_le_mul (by rw [hcol.2.1]; exact hty_le) hcol.2.2.1
      dsimp only [ls0] at t2 hmul_m
      rw [Nat.succ_mul]; omega
    · rintro l (rfl | hl)
      · exact hm.2.2
      · exact hrec.2.2.2.1 l hl
    · refine List.pairwise_cons.mpr ⟨fun b hb u hu v hv ↦ ?_, hrec.2.2.2.2.1⟩
      have hu' := (hcol.2.2.2.2.2 u).mp (hm.2.1.subset hu)
      have hv_flat : v ∈ (collectCornerColsM op part2D cells tyU rest).ret.flatten :=
        List.mem_flatten.mpr ⟨b, hb, hv⟩
      have hv' := (hrec.2.2.2.2.2 v).mp hv_flat
      obtain ⟨idY1, _, hu_cell⟩ := hu'.1
      obtain ⟨idX2, hidX2, idY2, _, hv_cell⟩ := hv'.1
      intro hx_eq
      have huv : u.1 = v.1 := h.1.1 (DynPartition2D.mem_cell.mp hu_cell).1
        (DynPartition2D.mem_cell.mp hv_cell).1 hx_eq
      have hact1 : idX ∈ part2D.partX.activeIds := by
        by_contra hna
        have hmx := (DynPartition2D.mem_cell.mp hu_cell).2.1
        simp [blockElems_eq_nil_of_notMem hna] at hmx
      have hact2 : idX2 ∈ part2D.partX.activeIds := by
        by_contra hna
        have hmx := (DynPartition2D.mem_cell.mp hv_cell).2.1
        simp [blockElems_eq_nil_of_notMem hna] at hmx
      have hne_id : idX ≠ idX2 := fun h0 ↦ hnc.1 (h0 ▸ hidX2)
      rcases blockElems_strict_sep h.2.1.1 hact1 hact2 hne_id
          (DynPartition2D.mem_cell.mp hu_cell).2.1 with hlt | hgt
      · exact lt_irrefl _ (huv ▸ hlt v.1.1 (DynPartition2D.mem_cell.mp hv_cell).2.1)
      · exact lt_irrefl _ (huv ▸ hgt v.1.1 (DynPartition2D.mem_cell.mp hv_cell).2.1)
    · rw [hm.2.1.mem_iff, hcol.2.2.2.2.2 pr, hrec.2.2.2.2.2 pr]
      constructor
      · rintro (⟨⟨idY, hidY, h1⟩, h2, h3⟩ | ⟨⟨idX2, hr, idY, hidY, h1⟩, h2, h3⟩)
        · exact ⟨⟨idX, Or.inl rfl, idY, hidY, h1⟩, h2, h3⟩
        · exact ⟨⟨idX2, Or.inr hr, idY, hidY, h1⟩, h2, h3⟩
      · rintro ⟨⟨idX2, rfl | hr, idY, hidY, h1⟩, h2, h3⟩
        · exact Or.inl ⟨⟨idY, hidY, h1⟩, h2, h3⟩
        · exact Or.inr ⟨⟨idX2, hr, idY, hidY, h1⟩, h2, h3⟩

/-- Helper specification for `emitCornerSlicesM`. -/
private theorem emitCornerSlicesM_spec (tyNewBounds : List (ℕ × ℝ × Option ℝ))
    (hby_nd : (tyNewBounds.map Prod.fst).Nodup) :
    ∀ xSlices : List (ℕ × ℝ × List (Point2D × Point2D)),
      (xSlices.map Prod.fst).Nodup →
      let res := (emitCornerSlicesM tyNewBounds xSlices).ret
      (emitCornerSlicesM tyNewBounds xSlices).time =
        tyNewBounds.length * ((xSlices.map (fun s ↦ s.2.2.length)).sum + xSlices.length) ∧
      (res.map (fun it ↦ (it.1, it.2.1))).Nodup ∧
      (∀ it, it ∈ res ↔
        ∃ s ∈ xSlices, ∃ b ∈ tyNewBounds,
          let sub := s.2.2.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)
          sub ≠ [] ∧ it = (s.1, b.1, b.2.1, sub)) := by
  intro xSlices; induction xSlices with
  | nil => intro _; simp [emitCornerSlicesM]
  | cons s rest ih =>
    obtain ⟨idX', xLo, xSlice⟩ := s
    intro hnd
    have hnc := List.nodup_cons.mp hnd
    have hpb := partitionByBoundsM_spec Prod.snd xSlice tyNewBounds
    set yParts := (partitionByBoundsM Prod.snd xSlice tyNewBounds).ret
    have hem := emitRegion2M_spec idX' yParts
    set emitted := (emitRegion2M idX' yParts).ret
    have hrec := ih hnc.2
    have hem_mem : ∀ it, it ∈ emitted ↔
        ∃ b ∈ tyNewBounds,
          let sub := xSlice.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)
          sub ≠ [] ∧ it = (idX', b.1, b.2.1, sub) := by
      intro it
      rw [hem.2, hpb.2, List.mem_filterMap]
      constructor
      · rintro ⟨x, hx, heq⟩
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        dsimp only at heq
        cases hne : (xSlice.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)).isEmpty
        · rw [hne] at heq; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heq
          exact ⟨b, hb, List.isEmpty_eq_false_iff.mp hne, heq.symm⟩
        · rw [hne] at heq; simp at heq
      · rintro ⟨b, hb, hne, rfl⟩
        refine ⟨(b.1, b.2.1, xSlice.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)),
          List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
        have hne_b : (xSlice.filter (fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr hne
        simp [hne_b]
    simp only [emitCornerSlicesM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero, List.length_cons, List.map_cons, List.sum_cons, List.mem_append, List.mem_cons]
    refine ⟨?_, ?_, fun it ↦ ?_⟩
    · have t1 := hpb.1; have t2 := hem.1; have t3 := hrec.1
      have hlen_yp : yParts.length = tyNewBounds.length := by rw [hpb.2, List.length_map]
      rw [t1, t2, hlen_yp, t3]; ring
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, hrec.2.1, fun p1 hp1 p2 hp2 heq_p ↦ ?_⟩
      · have hsub_map : (emitted.map (fun it ↦ (it.1, it.2.1))).map Prod.snd =
            emitted.map (fun it ↦ it.2.1) := by simp [List.map_map]
        have hnd_snd : (emitted.map (fun it ↦ it.2.1)).Nodup := by
          rw [hem.2, hpb.2]
          exact nodup_emit_map tyNewBounds hby_nd
            (fun b ↦ xSlice.filter fun pr ↦ inBound b.2.1 b.2.2 pr.1.2)
            (fun b ↦ (idX', b.1, b.2.1, b.2.2)) (fun it ↦ it.2.1) (fun _ ↦ rfl)
        exact List.Nodup.of_map Prod.snd (by rwa [hsub_map])
      · rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨it2, hit2, rfl⟩
        obtain ⟨_, _, _, rfl⟩ := (hem_mem it1).mp hit1
        obtain ⟨s2, hs2, _, _, _, rfl⟩ := (hrec.2.2 it2).mp hit2
        have hid_eq : idX' = s2.1 := (Prod.mk.inj heq_p).1
        exact hnc.1 (List.mem_map.mpr ⟨s2, hs2, hid_eq.symm⟩)
    · rw [hem_mem it, hrec.2.2 it]
      constructor
      · rintro (⟨b, hb, hne, rfl⟩ | ⟨s2, hs2, b, hb, hne, rfl⟩)
        · exact ⟨(idX', xLo, xSlice), Or.inl rfl, b, hb, hne, rfl⟩
        · exact ⟨s2, Or.inr hs2, b, hb, hne, rfl⟩
      · rintro ⟨s2, rfl | hs2, b, hb, hne, rfl⟩
        · exact Or.inl ⟨b, hb, hne, rfl⟩
        · exact Or.inr ⟨s2, hs2, b, hb, hne, rfl⟩

/-- Exact specification of `region3CornerM`. -/
theorem region3CornerM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D part2D' : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (h' : part2D'.Valid)
    (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ part2D.pts, q.1 ≠ p.1) ∧ (∀ q ∈ part2D.pts, q.2 ≠ p.2)
      | .delete p => p ∈ part2D.pts)
    (hpts' : part2D'.pts = applyUpdate part2D.pts op)
    (txU tyU : List ℕ) (htx_nd : txU.Nodup) (hty_nd : tyU.Nodup)
    (htx_le : txU.length ≤ 15) (hty_le : tyU.length ≤ 15)
    (huntX : ∀ idX, idX ∉ txU →
      (idX ∈ part2D'.partX.activeIds ↔ idX ∈ part2D.partX.activeIds) ∧
      part2D'.partX.blockElems idX = part2D.partX.blockElems idX)
    (huntY : ∀ idY, idY ∉ tyU →
      (idY ∈ part2D'.partY.activeIds ↔ idY ∈ part2D.partY.activeIds) ∧
      part2D'.partY.blockElems idY = part2D.partY.blockElems idY)
    (txNewBounds tyNewBounds : List (ℕ × ℝ × Option ℝ))
    (hbx_len : txNewBounds.length ≤ 15) (hby_len : tyNewBounds.length ≤ 15)
    (hbx_nd : (txNewBounds.map Prod.fst).Nodup) (hby_nd : (tyNewBounds.map Prod.fst).Nodup)
    (hbx_spec : ∀ b ∈ txNewBounds, b.1 ∈ txU ∧ b.1 ∈ part2D'.partX.activeIds ∧
      ∀ z ∈ part2D'.partX.elems, inBound b.2.1 b.2.2 z = true ↔ z ∈ part2D'.partX.blockElems b.1)
    (hbx_cov : ∀ idX' ∈ txU, idX' ∈ part2D'.partX.activeIds →
      ∃ lo hi?, (idX', lo, hi?) ∈ txNewBounds)
    (hby_spec : ∀ b ∈ tyNewBounds, b.1 ∈ tyU ∧ b.1 ∈ part2D'.partY.activeIds ∧
      (∃ s, part2D'.partY.idInfo.lookup b.1 = some (b.2.1, s)) ∧
      ∀ z ∈ part2D'.partY.elems, inBound b.2.1 b.2.2 z = true ↔ z ∈ part2D'.partY.blockElems b.1)
    (hby_cov : ∀ idY' ∈ tyU, idY' ∈ part2D'.partY.activeIds →
      ∃ lo hi?, (idY', lo, hi?) ∈ tyNewBounds) :
    let res := (region3CornerM op part2D part2D' cells txU tyU txNewBounds tyNewBounds).ret
    (region3CornerM op part2D part2D' cells txU tyU txNewBounds tyNewBounds).time ≤
      6320 * (Nat.log 2 (part2D.pts.card + 2) + 1) + 500 +
        275 * (txU.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum ∧
    (res.map (fun it ↦ (it.1, it.2.1))).Nodup ∧
    (∀ it ∈ res, it.1 ∈ txU ∧ it.2.1 ∈ tyU ∧ RebuiltItemValid part2D' it) ∧
    (∀ idX' idY', idX' ∈ txU → idY' ∈ tyU →
      (idX', idY') ∈ part2D'.activeCells → (part2D'.cell idX' idY').Nonempty →
      ∃ yLo' sub, (idX', idY', yLo', sub) ∈ res) := by
  set cornerSum := (txU.map (fun idX ↦ (tyU.map (fun idY ↦ (part2D.cell idX idY).card)).sum)).sum
  have hcc := collectCornerColsM_spec h ht op hvalidOp tyU hty_nd hty_le txU htx_nd
  set colLists := (collectCornerColsM op part2D cells tyU txU).ret
  have hm0 := mergePairListsM_spec colLists hcc.2.2.2.1 hcc.2.2.2.2.1
  set merged0 := (mergePairListsM colLists).ret
  have hlen_m0 : merged0.length ≤ cornerSum := by
    rw [hm0.2.1.length_eq, List.length_flatten]; exact hcc.2.2.1
  -- Analyze the middle insert/delete step
  have hmid :
      let mRes := insertNewCornerPairM op part2D' merged0
      mRes.time ≤ 16 * (Nat.log 2 (part2D.pts.card + 2) + 1) + cornerSum + 1 ∧
      mRes.ret.length ≤ cornerSum + 1 ∧
      mRes.ret.Pairwise (fun u v ↦ u.1.1 < v.1.1) ∧
      (∀ pr, pr ∈ mRes.ret ↔
        ((match op with | .insert p => pr.1 = p | .delete _ => False) ∨
          ((∃ idX ∈ txU, ∃ idY ∈ tyU, pr.1 ∈ part2D.cell idX idY) ∧
            match op with | .insert _ => True | .delete p => pr.1 ≠ p)) ∧
        pr.2 = rankPair part2D'.pts pr.1) := by
    cases op with
    | delete p =>
      simp only [insertNewCornerPairM, TimeM.time_pure, TimeM.ret_pure, false_or]
      refine ⟨by omega, by omega, hm0.2.2, fun pr ↦ ?_⟩
      rw [hm0.2.1.mem_iff, hcc.2.2.2.2.2 pr, hpts']; tauto
    | insert p =>
      have hp_pts' : p ∈ part2D'.pts :=
        hpts' ▸ (mem_applyUpdate_insert part2D.pts p p).mpr (Or.inl rfl)
      have hsz' := DynPartition2D.sizes_eq_card h'
      have hcard' : part2D'.pts.card ≤ part2D.pts.card + 1 := by
        rw [hpts', show applyUpdate part2D.pts (.insert p) = insert p part2D.pts by
          ext z; exact (mem_applyUpdate_insert part2D.pts p z).trans Finset.mem_insert.symm]
        exact Finset.card_insert_le _ _
      have hrX := btRankM_spec h'.2.1.1.elem_wf p.1
      have hrY := btRankM_spec h'.2.2.1.1.elem_wf p.2
      have hlog' : Nat.log 2 (part2D'.pts.card + 1) ≤ Nat.log 2 (part2D.pts.card + 2) :=
        Nat.log_mono_right (by omega)
      have hrank_p : (((BTree.rank p.1 part2D'.partX.elemTree + 1 : ℕ) : ℝ),
          ((BTree.rank p.2 part2D'.partY.elemTree + 1 : ℕ) : ℝ)) = rankPair part2D'.pts p := by
        ext
        · rw [btree_rank_eq_rankX h' hp_pts', rankPair_fst]
        · rw [btree_rank_eq_rankY h' hp_pts', rankPair_snd]
      have hp_ne : ∀ u ∈ merged0, p.1 ≠ u.1.1 := by
        intro u hu
        have hu' := (hcc.2.2.2.2.2 u).mp (hm0.2.1.subset hu)
        obtain ⟨_, _, _, _, huc⟩ := hu'.1
        exact (hvalidOp.1 u.1 (DynPartition2D.mem_cell.mp huc).1).symm
      have hins_l := insertSortedPairM_spec (p, rankPair part2D'.pts p) merged0 hm0.2.2 hp_ne
      simp only [insertNewCornerPairM, TimeM.time_bind, TimeM.ret_bind, hrX.1, hrY.1, hrank_p]
      refine ⟨?_, by rw [hins_l.2.1.length_eq, List.length_cons]; omega, hins_l.2.2, fun pr ↦ ?_⟩
      · have t1 := hrX.2; have t2 := hrY.2; have t3 := hins_l.1
        rw [show part2D'.partX.elemTree.size = part2D'.pts.card from hsz'.1] at t1
        rw [show part2D'.partY.elemTree.size = part2D'.pts.card from hsz'.2] at t2
        omega
      · rw [hins_l.2.1.mem_iff, List.mem_cons, hm0.2.1.mem_iff, hcc.2.2.2.2.2 pr, hpts']
        constructor
        · rintro (rfl | ⟨h1, h2, _⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr ⟨h1, trivial⟩, h2⟩
        · rintro ⟨rfl | ⟨h1, _⟩, h2⟩
          · exact Or.inl (Prod.ext rfl h2)
          · exact Or.inr ⟨h1, h2, trivial⟩
  dsimp only at hmid
  set merged := (insertNewCornerPairM op part2D' merged0).ret
  have hpbX := partitionByBoundsM_spec Prod.fst merged txNewBounds
  set xSlices := (partitionByBoundsM Prod.fst merged txNewBounds).ret
  have hxSlices_nd : (xSlices.map Prod.fst).Nodup := by
    rw [hpbX.2, List.map_map]; exact hbx_nd
  have hemC := emitCornerSlicesM_spec tyNewBounds hby_nd xSlices hxSlices_nd
  have hsub_iff : ∀ bx ∈ txNewBounds, ∀ by_ ∈ tyNewBounds, ∀ pr,
      pr ∈ (merged.filter (fun pr ↦ inBound bx.2.1 bx.2.2 pr.1.1)).filter
        (fun pr ↦ inBound by_.2.1 by_.2.2 pr.1.2) ↔
      pr.1 ∈ part2D'.cell bx.1 by_.1 ∧ pr.2 = rankPair part2D'.pts pr.1 := by
    intro bx hbx by_ hby pr
    have hbxi := hbx_spec bx hbx
    have hbyi := hby_spec by_ hby
    rw [List.mem_filter, List.mem_filter, hmid.2.2.2 pr]
    constructor
    · rintro ⟨⟨⟨hor, hrp⟩, hinx⟩, hiny⟩
      have hq_pts' : pr.1 ∈ part2D'.pts := by
        rw [hpts']
        rcases hor with hp_eq | ⟨⟨_, _, _, _, hqc⟩, hdel⟩
        · cases op with
          | insert p => exact (mem_applyUpdate_insert part2D.pts p pr.1).mpr (Or.inl hp_eq)
          | delete _ => exact nomatch hp_eq
        · exact mem_applyUpdate_of_old (DynPartition2D.mem_cell.mp hqc).1
            (by cases op <;> exact hdel)
      have hqx' := (hbxi.2.2 pr.1.1 ((h'.2.2.2.1 pr.1.1).mpr ⟨pr.1, hq_pts', rfl⟩)).mp hinx
      have hqy' := (hbyi.2.2.2 pr.1.2 ((h'.2.2.2.2 pr.1.2).mpr ⟨pr.1, hq_pts', rfl⟩)).mp hiny
      exact ⟨DynPartition2D.mem_cell.mpr ⟨hq_pts', hqx', hqy'⟩, hrp⟩
    · rintro ⟨hqc', hrp⟩
      have ⟨hq_pts', hqx', hqy'⟩ := DynPartition2D.mem_cell.mp hqc'
      have hinx := (hbxi.2.2 pr.1.1 ((h'.2.2.2.1 pr.1.1).mpr ⟨pr.1, hq_pts', rfl⟩)).mpr hqx'
      have hiny := (hbyi.2.2.2 pr.1.2 ((h'.2.2.2.2 pr.1.2).mpr ⟨pr.1, hq_pts', rfl⟩)).mpr hqy'
      refine ⟨⟨⟨?_, hrp⟩, hinx⟩, hiny⟩
      rw [hpts'] at hq_pts'
      cases op with
      | insert p =>
        rcases (mem_applyUpdate_insert part2D.pts p pr.1).mp hq_pts' with rfl | hq0
        · exact Or.inl rfl
        · obtain ⟨idX, hx_tx, _, hqx_o⟩ :=
            old_xblock_mem_touched h h' huntX hq0 hbxi.2.1 hqx' hbxi.1
          obtain ⟨idY, hy_ty, _, hqy_o⟩ :=
            old_yblock_mem_touched h h' huntY hq0 hbyi.2.1 hqy' hbyi.1
          exact Or.inr ⟨⟨idX, hx_tx, idY, hy_ty,
            DynPartition2D.mem_cell.mpr ⟨hq0, hqx_o, hqy_o⟩⟩, trivial⟩
      | delete p =>
        obtain ⟨hqp, hq0⟩ := (mem_applyUpdate_delete part2D.pts p pr.1).mp hq_pts'
        obtain ⟨idX, hx_tx, _, hqx_o⟩ :=
          old_xblock_mem_touched h h' huntX hq0 hbxi.2.1 hqx' hbxi.1
        obtain ⟨idY, hy_ty, _, hqy_o⟩ :=
          old_yblock_mem_touched h h' huntY hq0 hbyi.2.1 hqy' hbyi.1
        exact Or.inr ⟨⟨idX, hx_tx, idY, hy_ty,
          DynPartition2D.mem_cell.mpr ⟨hq0, hqx_o, hqy_o⟩⟩, hqp⟩
  simp only [region3CornerM, TimeM.time_bind, TimeM.ret_bind]
  refine ⟨?_, hemC.2.1, ?_, ?_⟩
  · have t1 := hcc.1; have t2 := hm0.1; have t3 := hmid.1; have t4 := hpbX.1; have t5 := hemC.1
    have hlog_mono : Nat.log 2 (part2D.pts.card + 1) ≤ Nat.log 2 (part2D.pts.card + 2) :=
      Nat.log_mono_right (by omega)
    have hmul_tx : txU.length * (420 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤
        6300 * (Nat.log 2 (part2D.pts.card + 2) + 1) := by
      have h1 : txU.length * (420 * (Nat.log 2 (part2D.pts.card + 1) + 1)) ≤
          15 * (420 * (Nat.log 2 (part2D.pts.card + 2) + 1)) :=
        Nat.mul_le_mul htx_le (Nat.mul_le_mul_left 420 (Nat.add_le_add_right hlog_mono 1))
      linarith only [h1]
    have hmul_m0 : colLists.length * (colLists.map List.length).sum ≤ 15 * cornerSum :=
      Nat.mul_le_mul (by rw [hcc.2.1]; exact htx_le) hcc.2.2.1
    have hmul_pbX : txNewBounds.length * merged.length ≤ 15 * (cornerSum + 1) :=
      Nat.mul_le_mul hbx_len hmid.2.1
    have hsum_xSlices : (xSlices.map (fun s ↦ s.2.2.length)).sum ≤ 15 * (cornerSum + 1) := by
      rw [hpbX.2, List.map_map]
      have h1 := sum_filter_length_le merged (cornerSum + 1) hmid.2.1 txNewBounds
        (fun b pr ↦ inBound b.2.1 b.2.2 pr.1.1)
      exact le_trans h1 (Nat.mul_le_mul_right _ hbx_len)
    have hlen_xs : xSlices.length ≤ 15 := by rw [hpbX.2, List.length_map]; exact hbx_len
    have hmul_emC : tyNewBounds.length * ((xSlices.map (fun s ↦ s.2.2.length)).sum +
        xSlices.length) ≤ 15 * (15 * (cornerSum + 1) + 15) :=
      Nat.mul_le_mul hby_len (by omega)
    dsimp only [colLists, merged0, merged, xSlices] at t2 t3 t4 t5 hmul_m0 hmul_pbX hmul_emC
    omega
  · intro it hit
    obtain ⟨s, hs, by_, hby, hne, rfl⟩ := (hemC.2.2 it).mp hit
    rw [hpbX.2] at hs
    rcases List.mem_map.mp hs with ⟨bx, hbx, rfl⟩
    have hbxi := hbx_spec bx hbx
    have hbyi := hby_spec by_ hby
    refine ⟨hbxi.1, hbyi.1,
      DynPartition2D.mem_activeCells.mpr ⟨hbxi.2.1, hbyi.2.1⟩, hbyi.2.2.1, hne,
      pairwise_filter_x (pairwise_filter_x hmid.2.2.1 _) _, hsub_iff bx hbx by_ hby⟩
  · intro idX' idY' hx' hy' hact' hne'
    obtain ⟨xLo, xHi?, hbx⟩ := hbx_cov idX' hx' (DynPartition2D.mem_activeCells.mp hact').1
    obtain ⟨yLo, yHi?, hby⟩ := hby_cov idY' hy' (DynPartition2D.mem_activeCells.mp hact').2
    obtain ⟨q, hq⟩ := hne'
    have hsub_ne : (merged.filter (fun pr ↦ inBound xLo xHi? pr.1.1)).filter
        (fun pr ↦ inBound yLo yHi? pr.1.2) ≠ [] := by
      intro hnil
      have hm_q := (hsub_iff (idX', xLo, xHi?) hbx (idY', yLo, yHi?) hby
        (q, rankPair part2D'.pts q)).mpr ⟨hq, rfl⟩
      rw [hnil] at hm_q; exact nomatch hm_q
    refine ⟨yLo, _, (hemC.2.2 _).mpr ⟨(idX', xLo, merged.filter (fun pr ↦ inBound xLo xHi? pr.1.1)),
      by rw [hpbX.2]; exact List.mem_map.mpr ⟨(idX', xLo, xHi?), hbx, rfl⟩,
      (idY', yLo, yHi?), hby, hsub_ne, rfl⟩⟩


end Papers.arxiv_2007_08123
