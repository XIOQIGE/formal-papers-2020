module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallRepart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rebuilt-Cell Insertion, `GridPartition` Materialization, and Walk Querying

This module bridges the `O(√(n log n))` repartitioning phase (`OverallRepart.lean`) and the
Lemma 10 grid-walk queries (`GridWalk.lean`) for Section 5 (**Theorem 1**, `main.tex:280-296`)
of David Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`).

It provides three generic components shared by both the deterministic minimum-product structure
and the randomized maximum-product structure:
1. `insertBuiltCellsM`: inserts newly built `(idX, idY, yLo, pairs, ds)` cells into
   `(cellsClean, colClean)`, restoring `CellTableValid` in `O(|built| * log n)` ticks.
2. `buildGridDataM` and `mkGridPartition`: materializes the `GridPartition` (column/row ID arrays
   and per-column lowest/highest nonempty row indices) in `O((C + R) * log n)` ticks.
3. `evalWalkCellsM`: evaluates a rigid-subset query structure across all `C + R - 1` cells of a
   `gridMinWalkM` / `gridMaxWalkM` path in `O((C + R) * log n)` ticks and selects the best point.

## Main definitions

* `insertBuiltCellsM`: timed insertion of rebuilt cell entries into `cells` and `colNonempty`.
* `buildGridDataM`, `mkGridPartition`: `O((C + R) * log n)` `GridPartition` construction.
* `evalWalkCellsM`: generic `O((C + R) * log n)` walk-cell query evaluator.

## Main results

* `insertBuiltCellsM_spec`: restores `CellTableValid` in `O(|built| * log n)` ticks.
* `buildGridDataM_spec`, `mkGridPartition_spec`: `G.allPoints = part2D.pts`, exact `G.cellPoints`,
  and `O((C + R) * log n)` construction time.
* `evalWalkCellsM_spec`: exact minimum/maximum optimality across all walked cells in
  `O(|walk| * (log n + qBound))` ticks.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 1: Inserting Rebuilt Cells and Restoring `CellTableValid` -/

/-- Insert a single built cell `(idX, idY, yLo, pairs, ds)` into `(cells, colNonempty)`. -/
noncomputable def insertOneBuiltCellM {DS : Type}
    (item : ℕ × ℕ × ℝ × List (Point2D × Point2D) × DS)
    (cells : BTree PQKey (CellEntry DS))
    (colNonempty : BTree ℕ (BTree ℝ ℕ)) :
    TimeM ℕ (BTree PQKey (CellEntry DS) × BTree ℕ (BTree ℝ ℕ)) := do
  let (idX, idY, yLo, pairs, ds) := item
  let repPr := pairs.headD ((0, 0), (0, 0))
  let entry : CellEntry DS := ⟨pairs, repPr.1, repPr.2, ds⟩
  let cells' ← btInsertM ⟨idX, idY⟩ entry cells
  let rowTr := (← btLookupM idX colNonempty).getD .leaf
  let rowTr' ← btInsertM yLo idY rowTr
  let col' ← btInsertM idX rowTr' colNonempty
  pure (cells', col')

/-- Insert a list of newly built cells into `(cells, colNonempty)`. -/
noncomputable def insertBuiltCellsM {DS : Type} :
    List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × DS) →
    BTree PQKey (CellEntry DS) → BTree ℕ (BTree ℝ ℕ) →
    TimeM ℕ (BTree PQKey (CellEntry DS) × BTree ℕ (BTree ℝ ℕ))
  | [], cells, col => pure (cells, col)
  | item :: rest, cells, col => do
    let (c1, col1) ← insertOneBuiltCellM item cells col
    insertBuiltCellsM rest c1 col1

private theorem btree_isWF_leaf {α β : Type} [LinearOrder α] :
    (BTree.leaf : BTree α β).IsWF 2 :=
  ⟨by omega, by simp [BTree.rootKeys], fun h ↦ absurd rfl h,
    fun _ h ↦ by simp [BTree.children] at h, .leaf,
    by simp [BTree.toList_leaf, List.isSortedAssoc_nil]⟩

/-- Helper: `CellEntryValid` for a freshly built cell whose pairs satisfy `RebuiltItemValid`. -/
theorem cellEntryValid_of_rebuilt {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D' : DynPartition2D} {idX idY : ℕ} {yLo : ℝ}
    {pairs : List (Point2D × Point2D)} {ds : DS}
    (hrev : RebuiltItemValid part2D' (idX, idY, yLo, pairs))
    (hds : dsSpec pairs ds) :
    let repPr := pairs.headD ((0, 0), (0, 0))
    CellEntryValid dsSpec part2D' idX idY ⟨pairs, repPr.1, repPr.2, ds⟩ := by
  obtain ⟨_, _, hne, hpw, hmem⟩ := hrev
  cases pairs with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    refine ⟨List.cons_ne_nil _ _, hpw, fun q ↦ ?_, List.mem_cons_self, ⟨0, 0, fun pr hpr ↦ ?_⟩, hds⟩
    · constructor
      · rintro ⟨r, hr⟩; exact ((hmem (q, r)).mp hr).1
      · intro hq; exact ⟨rankPair part2D'.pts q, (hmem (q, rankPair part2D'.pts q)).mpr ⟨hq, rfl⟩⟩
    · have hrp := ((hmem pr).mp hpr).2
      rw [hrp, rankPair_fst, rankPair_snd]; simp

private theorem insertBuiltCellsM_loop {DS : Type}
    {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D' : DynPartition2D} (h' : part2D'.Valid) (B : ℕ) :
    ∀ (built : List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × DS))
      (cells : BTree PQKey (CellEntry DS)) (col : BTree ℕ (BTree ℝ ℕ)),
      cells.IsWF 2 → cells.size + built.length ≤ B →
      col.IsWF 2 → col.size + built.length ≤ B →
      (∀ idX idY e, cells.lookup ⟨idX, idY⟩ = some e →
        (idX, idY) ∈ part2D'.activeCells ∧ CellEntryValid dsSpec part2D' idX idY e) →
      (∀ idX, idX ∉ part2D'.partX.activeIds → col.lookup idX = none) →
      (∀ idX rowTr, col.lookup idX = some rowTr →
        idX ∈ part2D'.partX.activeIds ∧ rowTr.IsWF 2 ∧ rowTr.size + built.length ≤ B ∧
        ∀ yKey idY, rowTr.lookup yKey = some idY →
          (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
          (part2D'.cell idX idY).Nonempty) →
      (∀ it ∈ built, RebuiltItemValid part2D' (it.1, it.2.1, it.2.2.1, it.2.2.2.1) ∧
        dsSpec it.2.2.2.1 it.2.2.2.2) →
      let (c', col') := (insertBuiltCellsM built cells col).ret
      (insertBuiltCellsM built cells col).time ≤ built.length * (60 * (Nat.log 2 (B + 1) + 1)) ∧
      c'.IsWF 2 ∧ col'.IsWF 2 ∧
      (∀ idX idY e, c'.lookup ⟨idX, idY⟩ = some e →
        (idX, idY) ∈ part2D'.activeCells ∧ CellEntryValid dsSpec part2D' idX idY e) ∧
      (∀ idX idY, (∃ e, cells.lookup ⟨idX, idY⟩ = some e) ∨
        (∃ yLo pairs ds, (idX, idY, yLo, pairs, ds) ∈ built) →
        ∃ e, c'.lookup ⟨idX, idY⟩ = some e) ∧
      (∀ idX, idX ∉ part2D'.partX.activeIds → col'.lookup idX = none) ∧
      (∀ idX rowTr, col'.lookup idX = some rowTr →
        idX ∈ part2D'.partX.activeIds ∧ rowTr.IsWF 2 ∧
        ∀ yKey idY, rowTr.lookup yKey = some idY →
          (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
          (part2D'.cell idX idY).Nonempty) ∧
      (∀ idX idY yKey,
        (∃ rowTr, col.lookup idX = some rowTr ∧ rowTr.lookup yKey = some idY) ∨
        (∃ pairs ds, (idX, idY, yKey, pairs, ds) ∈ built) →
        ∃ rowTr, col'.lookup idX = some rowTr ∧ rowTr.lookup yKey = some idY) := by
  intro built; induction built with
  | nil =>
    intro cells col hwfC _ hwfCol _ hC hColNone hCol _
    simp only [insertBuiltCellsM, TimeM.time_pure, TimeM.ret_pure, List.length_nil, zero_mul,
      le_refl, List.not_mem_nil, exists_false, or_false, true_and]
    exact ⟨hwfC, hwfCol, hC, fun _ _ h ↦ h, hColNone,
      fun idX r hr ↦ let h0 := hCol idX r hr; ⟨h0.1, h0.2.1, h0.2.2.2⟩,
      fun _ _ _ h ↦ h⟩
  | cons item rest ih =>
    obtain ⟨idX0, idY0, yLo0, pairs0, ds0⟩ := item
    intro cells col hwfC hszC hwfCol hszCol hC hColNone hCol hbuilt
    have hitem := hbuilt (idX0, idY0, yLo0, pairs0, ds0) List.mem_cons_self
    have hrev0 : RebuiltItemValid part2D' (idX0, idY0, yLo0, pairs0) := hitem.1
    have hds0 : dsSpec pairs0 ds0 := hitem.2
    have hact0 := DynPartition2D.mem_activeCells.mp hrev0.1
    have hcell_ne0 : (part2D'.cell idX0 idY0).Nonempty := by
      cases hp0 : pairs0 with
      | nil => exact (hrev0.2.2.1 hp0).elim
      | cons pr _ => exact ⟨pr.1, ((hrev0.2.2.2.2 pr).mp (hp0 ▸ List.mem_cons_self)).1⟩
    set repPr := pairs0.headD ((0, 0), (0, 0))
    set entry : CellEntry DS := ⟨pairs0, repPr.1, repPr.2, ds0⟩
    have hinsC := btInsertM_spec hwfC ⟨idX0, idY0⟩ entry
    set c1 := (btInsertM ⟨idX0, idY0⟩ entry cells).ret
    have hluCol := btLookupM_spec hwfCol idX0
    set rowTr := (col.lookup idX0).getD .leaf
    have hrow_wf : rowTr.IsWF 2 ∧ rowTr.size + (rest.length + 1) ≤ B ∧
        ∀ yKey idY, rowTr.lookup yKey = some idY →
          (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
          (part2D'.cell idX0 idY).Nonempty := by
      cases hl : col.lookup idX0 with
      | none =>
        simp only [rowTr, hl, Option.getD_none]
        refine ⟨btree_isWF_leaf, by
          simp only [BTree.size_leaf, zero_add]
          simp only [List.length_cons] at hszC; omega,
          fun _ _ h ↦ by simp [BTree.lookup_leaf] at h⟩
      | some r =>
        simp only [rowTr, hl, Option.getD_some]
        have h0 := hCol idX0 r hl
        exact ⟨h0.2.1, by simpa using h0.2.2.1, h0.2.2.2⟩
    have hinsRow := btInsertM_spec hrow_wf.1 yLo0 idY0
    set rowTr' := (btInsertM yLo0 idY0 rowTr).ret
    have hinsCol := btInsertM_spec hwfCol idX0 rowTr'
    set col1 := (btInsertM idX0 rowTr' col).ret
    have hc1_sz : c1.size + rest.length ≤ B := by
      rw [hinsC.1, BTree.size_insert hwfC]; simp only [List.length_cons] at hszC
      split_ifs <;> omega
    have hcol1_sz : col1.size + rest.length ≤ B := by
      rw [hinsCol.1, BTree.size_insert hwfCol]; simp only [List.length_cons] at hszCol
      split_ifs <;> omega
    have hc1_val : ∀ idX idY e, c1.lookup ⟨idX, idY⟩ = some e →
        (idX, idY) ∈ part2D'.activeCells ∧ CellEntryValid dsSpec part2D' idX idY e := by
      intro idX idY e hl
      rw [hinsC.1, BTree.lookup_insert hwfC] at hl
      split_ifs at hl with heq
      · cases hl; have h1 := (PQKey.ext_iff.mp heq).1; have h2 := (PQKey.ext_iff.mp heq).2
        subst h1; subst h2
        exact ⟨hrev0.1, cellEntryValid_of_rebuilt hrev0 hds0⟩
      · exact hC idX idY e hl
    have hcol1_none : ∀ idX, idX ∉ part2D'.partX.activeIds → col1.lookup idX = none := by
      intro idX hna
      rw [hinsCol.1, BTree.lookup_insert hwfCol]
      have hne : idX ≠ idX0 := fun h0 ↦ hna (h0 ▸ hact0.1)
      simp [hne, hColNone idX hna]
    have hrow'_val : ∀ yKey idY, rowTr'.lookup yKey = some idY →
        (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
        (part2D'.cell idX0 idY).Nonempty := by
      intro yKey idY hl
      rw [hinsRow.1, BTree.lookup_insert hrow_wf.1] at hl
      split_ifs at hl with heq
      · cases hl; subst heq; exact ⟨hrev0.2.1, hcell_ne0⟩
      · exact hrow_wf.2.2 yKey idY hl
    have hcol1_val : ∀ idX r, col1.lookup idX = some r →
        idX ∈ part2D'.partX.activeIds ∧ r.IsWF 2 ∧ r.size + rest.length ≤ B ∧
        ∀ yKey idY, r.lookup yKey = some idY →
          (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
          (part2D'.cell idX idY).Nonempty := by
      intro idX r hl
      rw [hinsCol.1, BTree.lookup_insert hwfCol] at hl
      split_ifs at hl with heq
      · cases hl; subst heq
        have hrsz : rowTr'.size + rest.length ≤ B := by
          rw [hinsRow.1, BTree.size_insert hrow_wf.1]; split_ifs <;> omega
        exact ⟨hact0.1, hinsRow.2.1, hrsz, hrow'_val⟩
      · have h0 := hCol idX r hl
        exact ⟨h0.1, h0.2.1, by simp only [List.length_cons] at h0; omega, h0.2.2.2⟩
    have hrec := ih c1 col1 hinsC.2.1 hc1_sz hinsCol.2.1 hcol1_sz hc1_val hcol1_none hcol1_val
      (fun it hit ↦ hbuilt it (List.mem_cons_of_mem _ hit))
    have hstep_eq : insertOneBuiltCellM (idX0, idY0, yLo0, pairs0, ds0) cells col =
        (do
          let cells' ← btInsertM ⟨idX0, idY0⟩ entry cells
          let rowTr_ ← btLookupM idX0 col
          let rowTr' ← btInsertM yLo0 idY0 (rowTr_.getD .leaf)
          let col' ← btInsertM idX0 rowTr' col
          pure (cells', col')) := rfl
    simp only [insertBuiltCellsM, hstep_eq, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
      TimeM.ret_pure, add_zero, hluCol.1, List.length_cons]
    refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
    · have hlog1 : Nat.log 2 (cells.size + 1) ≤ Nat.log 2 (B + 1) :=
        Nat.log_mono_right (by simp only [List.length_cons] at hszC; omega)
      have hlog2 : Nat.log 2 (col.size + 1) ≤ Nat.log 2 (B + 1) :=
        Nat.log_mono_right (by simp only [List.length_cons] at hszCol; omega)
      have hlog3 : Nat.log 2 (rowTr.size + 1) ≤ Nat.log 2 (B + 1) :=
        Nat.log_mono_right (by omega)
      have t1 := hinsC.2.2; have t2 := hluCol.2; have t3 := hinsRow.2.2
      have t4 := hinsCol.2.2; have t5 := hrec.1
      dsimp only [c1, rowTr, rowTr', col1] at t3 t4 t5 hlog3
      rw [Nat.succ_mul]; omega
    · intro idX idY hor
      apply hrec.2.2.2.2.1 idX idY
      rcases hor with ⟨e, he⟩ | ⟨yL, ps, d, hm⟩
      · left
        by_cases h0 : (⟨idX, idY⟩ : PQKey) = ⟨idX0, idY0⟩
        · exact ⟨entry, by rw [hinsC.1, BTree.lookup_insert hwfC, h0]; simp⟩
        · exact ⟨e, by rw [hinsC.1, BTree.lookup_insert hwfC]; simp [h0, he]⟩
      · rcases List.mem_cons.mp hm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, _⟩
          left; exact ⟨entry, by rw [hinsC.1, BTree.lookup_insert hwfC]; simp⟩
        · exact Or.inr ⟨yL, ps, d, hrest⟩
    · intro idX idY yKey hor
      apply hrec.2.2.2.2.2.2.2 idX idY yKey
      rcases hor with ⟨r, hr, hry⟩ | ⟨ps, d, hm⟩
      · left
        by_cases hx0 : idX = idX0
        · subst hx0
          have hr_eq : rowTr = r := by simp [rowTr, hr]
          by_cases hy0 : yKey = yLo0
          · -- Distinct active blocks cannot share `yLo0`, so `idY = idY0`!
            obtain ⟨⟨s1, hs1⟩, _⟩ := (hCol idX r hr).2.2.2 yKey idY hry
            obtain ⟨s2, hs2⟩ := hrev0.2.1
            rw [hy0] at hs1
            obtain ⟨i1, hi1, hbi1, _⟩ := (h'.2.2.1.1.idInfo_spec idY yLo0 s1).mp hs1
            obtain ⟨i2, hi2, hbi2, _⟩ := (h'.2.2.1.1.idInfo_spec idY0 yLo0 s2).mp hs2
            have hpeq := h'.2.2.1.1.block_wf.sorted.eq_of_fst_eq (List.getElem_mem hi1)
              (List.getElem_mem hi2) (by rw [hbi1, hbi2])
            rw [hbi1, hbi2] at hpeq
            have hid_eq : idY = idY0 := (Prod.mk.inj hpeq).2
            subst hid_eq; subst hy0
            exact ⟨rowTr', by rw [hinsCol.1, BTree.lookup_insert hwfCol]; simp,
              by rw [hinsRow.1, BTree.lookup_insert hrow_wf.1]; simp⟩
          · exact ⟨rowTr', by rw [hinsCol.1, BTree.lookup_insert hwfCol]; simp,
              by rw [hinsRow.1, BTree.lookup_insert hrow_wf.1]; simp [hy0, hr_eq, hry]⟩
        · exact ⟨r, by rw [hinsCol.1, BTree.lookup_insert hwfCol]; simp [hx0, hr], hry⟩
      · rcases List.mem_cons.mp hm with heq | hrest
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, _⟩
          left
          exact ⟨rowTr', by rw [hinsCol.1, BTree.lookup_insert hwfCol]; simp,
            by rw [hinsRow.1, BTree.lookup_insert hrow_wf.1]; simp⟩
        · exact Or.inr ⟨ps, d, hrest⟩

/-- **Complete specification of `insertBuiltCellsM`**:
given the cleaned `(cellsClean, colClean)` from `repartitionPrepareM` and the matching list `built`
of newly built cell structures, restores full `CellTableValid dsSpec part2D' cells' col'` in
`≤ built.length * (60 * (Nat.log 2 (2 * part2D.pts.card + 2 * built.length + 2) + 1))` ticks. -/
theorem insertBuiltCellsM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D part2D' : DynPartition2D} {tx ty : List ℕ}
    (h : part2D.Valid) (h' : part2D'.Valid)
    {cellsClean : BTree PQKey (CellEntry DS)} {colClean : BTree ℕ (BTree ℝ ℕ)}
    (hc_wf : cellsClean.IsWF 2) (hc_sz : cellsClean.size ≤ part2D.pts.card)
    (hc_val : ∀ idX idY e, cellsClean.lookup ⟨idX, idY⟩ = some e →
      idX ∉ tx ∧ idY ∉ ty ∧ (idX, idY) ∈ part2D'.activeCells ∧
      CellEntryValid dsSpec part2D' idX idY e)
    (hc_cov : ∀ idX idY, idX ∉ tx → idY ∉ ty →
      (idX, idY) ∈ part2D'.activeCells → (part2D'.cell idX idY).Nonempty →
      ∃ e, cellsClean.lookup ⟨idX, idY⟩ = some e)
    (hcol_wf : colClean.IsWF 2)
    (hcol_sz : colClean.size ≤ part2D.partX.blocks.length + part2D.partX.blocks.length)
    (hcol_none : ∀ idX, idX ∈ tx ∨ idX ∉ part2D'.partX.activeIds → colClean.lookup idX = none)
    (hcol_val : ∀ idX rowTr, colClean.lookup idX = some rowTr →
      idX ∉ tx ∧ idX ∈ part2D'.partX.activeIds ∧
      rowTr.IsWF 2 ∧ rowTr.size ≤ part2D.partY.blocks.length ∧
      (∀ yKey idY, rowTr.lookup yKey = some idY ↔
        idY ∉ ty ∧ (∃ s, part2D'.partY.idInfo.lookup idY = some (yKey, s)) ∧
        (part2D'.cell idX idY).Nonempty))
    (hcol_cov : ∀ idX idY, idX ∉ tx → idY ∉ ty →
      (idX, idY) ∈ part2D'.activeCells → (part2D'.cell idX idY).Nonempty →
      ∃ rowTr, colClean.lookup idX = some rowTr)
    (built : List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × DS))
    (hb_val : ∀ it ∈ built, RebuiltItemValid part2D' (it.1, it.2.1, it.2.2.1, it.2.2.2.1) ∧
      dsSpec it.2.2.2.1 it.2.2.2.2)
    (hb_cov : ∀ idX' idY', (idX' ∈ tx ∨ idY' ∈ ty) →
      (idX', idY') ∈ part2D'.activeCells → (part2D'.cell idX' idY').Nonempty →
      ∃ yLo' pairs ds, (idX', idY', yLo', pairs, ds) ∈ built) :
    let (cells', col') := (insertBuiltCellsM built cellsClean colClean).ret
    (insertBuiltCellsM built cellsClean colClean).time ≤
      built.length * (60 * (Nat.log 2 (2 * part2D.pts.card + built.length + 2) + 1)) ∧
    CellTableValid dsSpec part2D' cells' col' := by
  have hsz := DynPartition2D.sizes_eq_card h
  have hbx_le : part2D.partX.blocks.length ≤ part2D.pts.card := by
    simpa [DynPartition1D.blocks_eq, BTree.length_toList] using
      h.2.1.1.blockCount_le_size.trans (le_of_eq hsz.1)
  have hby_le : part2D.partY.blocks.length ≤ part2D.pts.card := by
    simpa [DynPartition1D.blocks_eq, BTree.length_toList] using
      h.2.2.1.1.blockCount_le_size.trans (le_of_eq hsz.2)
  set B := 2 * part2D.pts.card + built.length + 1
  have hloop := insertBuiltCellsM_loop h' B built cellsClean colClean
    hc_wf (by omega) hcol_wf (by omega)
    (fun idX idY e hl ↦ let h0 := hc_val idX idY e hl; ⟨h0.2.2.1, h0.2.2.2⟩)
    (fun idX hna ↦ hcol_none idX (Or.inr hna))
    (fun idX r hr ↦ let h0 := hcol_val idX r hr
      ⟨h0.2.1, h0.2.2.1, by omega, fun yKey idY hl ↦
        let h1 := (h0.2.2.2.2 yKey idY).mp hl; ⟨h1.2.1, h1.2.2⟩⟩)
    hb_val
  dsimp only at hloop ⊢
  set cells' := (insertBuiltCellsM built cellsClean colClean).ret.1
  set col' := (insertBuiltCellsM built cellsClean colClean).ret.2
  have hcells_sz' : cells'.size ≤ part2D'.pts.card :=
    cells_size_le_card h' hloop.2.1 hloop.2.2.2.1
  have hcol_sz' : col'.size ≤ part2D'.partX.blocks.length :=
    colNonempty_size_le hloop.2.2.1 (fun idX r hr ↦ (hloop.2.2.2.2.2.2.1 idX r hr).1)
  refine ⟨hloop.1, hloop.2.1, hcells_sz', hloop.2.2.2.1, ?_, hloop.2.2.1, hcol_sz',
    hloop.2.2.2.2.2.1, ?_, ?_⟩
  · intro idX idY hact' hne'
    by_cases hrep : idX ∈ tx ∨ idY ∈ ty
    · exact hloop.2.2.2.2.1 idX idY (Or.inr (hb_cov idX idY hrep hact' hne'))
    · push Not at hrep
      exact hloop.2.2.2.2.1 idX idY (Or.inl (hc_cov idX idY hrep.1 hrep.2 hact' hne'))
  · intro idX rowTr hrow
    have h0 := hloop.2.2.2.2.2.2.1 idX rowTr hrow
    have hrsz := rowTr_size_le h' h0.2.1 (fun yKey idY hl ↦ (h0.2.2 yKey idY hl).1)
    refine ⟨h0.1, h0.2.1, hrsz, fun yKey idY ↦ ⟨h0.2.2 yKey idY, ?_⟩⟩
    rintro ⟨⟨s, hs⟩, hne'⟩
    have hidY_act' : idY ∈ part2D'.partY.activeIds := by
      obtain ⟨i, hi, hbi, _⟩ := (h'.2.2.1.1.idInfo_spec idY yKey s).mp hs
      exact List.mem_map.mpr ⟨(yKey, idY), hbi ▸ List.getElem_mem hi, rfl⟩
    have hact' : (idX, idY) ∈ part2D'.activeCells :=
      DynPartition2D.mem_activeCells.mpr ⟨h0.1, hidY_act'⟩
    have hex : ∃ rowTr2, col'.lookup idX = some rowTr2 ∧ rowTr2.lookup yKey = some idY := by
      apply hloop.2.2.2.2.2.2.2 idX idY yKey
      by_cases hrep : idX ∈ tx ∨ idY ∈ ty
      · obtain ⟨yLo', ps, ds, hm⟩ := hb_cov idX idY hrep hact' hne'
        obtain ⟨s2, hs2⟩ := (hb_val _ hm).1.2.1
        rw [hs] at hs2; cases hs2
        exact Or.inr ⟨ps, ds, hm⟩
      · push Not at hrep
        obtain ⟨r0, hr0⟩ := hcol_cov idX idY hrep.1 hrep.2 hact' hne'
        exact Or.inl ⟨r0, hr0, ((hcol_val idX r0 hr0).2.2.2.2 yKey idY).mpr ⟨hrep.2, ⟨s, hs⟩, hne'⟩⟩
    obtain ⟨rowTr2, hrow2, hlu2⟩ := hex
    rw [hrow] at hrow2; cases hrow2; exact hlu2
  · intro idX idY hact' hne'
    have hidY_act' := (DynPartition2D.mem_activeCells.mp hact').2
    rcases List.mem_map.mp hidY_act' with ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
    have hs := (h'.2.2.1.1.idInfo_spec b.2 b.1
      (blockSlice part2D'.partY.elems part2D'.partY.blocks i).length).mpr
      ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩
    have hex : ∃ rowTr, col'.lookup idX = some rowTr ∧ rowTr.lookup b.1 = some b.2 := by
      apply hloop.2.2.2.2.2.2.2 idX b.2 b.1
      by_cases hrep : idX ∈ tx ∨ b.2 ∈ ty
      · obtain ⟨yLo', ps, ds, hm⟩ := hb_cov idX b.2 hrep hact' hne'
        obtain ⟨s2, hs2⟩ := (hb_val _ hm).1.2.1
        rw [hs] at hs2; cases hs2
        exact Or.inr ⟨ps, ds, hm⟩
      · push Not at hrep
        obtain ⟨r0, hr0⟩ := hcol_cov idX b.2 hrep.1 hrep.2 hact' hne'
        exact Or.inl ⟨r0, hr0, ((hcol_val idX r0 hr0).2.2.2.2 b.1 b.2).mpr ⟨hrep.2, ⟨_, hs⟩, hne'⟩⟩
    obtain ⟨rowTr, hrow, _⟩ := hex
    exact ⟨rowTr, hrow⟩

/-! ### Section 2: `O((C + R) log n)` `GridPartition` Materialization -/

/-- Compute the lowest and highest nonempty row index in column `idX` via `btLookupM`, `btMinM`,
`btMaxM`, and `btRankM` on `part2D.partY.blockTree` (`O(log n)` ticks). -/
noncomputable def colExtremaOneM (part2D : DynPartition2D) (colNonempty : BTree ℕ (BTree ℝ ℕ))
    (idX : ℕ) : TimeM ℕ (Option ℕ × Option ℕ) := do
  match (← btLookupM idX colNonempty) with
  | none => pure (none, none)
  | some rowTr =>
    let lo? ← (do
      match (← btMinM rowTr) with
      | none => pure none
      | some (yKey, _) =>
        let r ← btRankM yKey part2D.partY.blockTree
        pure (some r))
    let hi? ← (do
      match (← btMaxM rowTr) with
      | none => pure none
      | some (yKey, _) =>
        let r ← btRankM yKey part2D.partY.blockTree
        pure (some r))
    pure (lo?, hi?)

/-- Loop `colExtremaOneM` over all `(xLo, idX) ∈ allX`, pushing into an accumulator array. -/
noncomputable def buildColExtremaLoopM
    (part2D : DynPartition2D) (colNonempty : BTree ℕ (BTree ℝ ℕ)) :
    List (ℝ × ℕ) → Array (Option ℕ × Option ℕ) → TimeM ℕ (Array (Option ℕ × Option ℕ))
  | [], acc => pure acc
  | (_, idX) :: rest, acc => do
    let ex ← colExtremaOneM part2D colNonempty idX
    TimeM.tick 1
    buildColExtremaLoopM part2D colNonempty rest (acc.push ex)

/-- Convert a list to an array in `TimeM ℕ`, charging `1` tick per element. -/
def listToArrM {α : Type*} : List α → Array α → TimeM ℕ (Array α)
  | [], acc => pure acc
  | x :: rest, acc => do
    TimeM.tick 1
    listToArrM rest (acc.push x)

private theorem listToArrM_spec {α : Type*} :
    ∀ (xs : List α) (acc : Array α),
      (listToArrM xs acc).time = xs.length ∧
      (listToArrM xs acc).ret.toList = acc.toList ++ xs := by
  intro xs; induction xs with
  | nil => intro acc; simp [listToArrM]
  | cons x rest ih =>
    intro acc
    have hrec := ih (acc.push x)
    simp only [listToArrM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    refine ⟨by omega, ?_⟩
    rw [hrec.2, Array.toList_push, List.append_assoc, List.singleton_append]

/-- Materialize `(allXArr, allYArr, extArr)` from `(part2D, colNonempty)` in `O((C + R) log n)`. -/
noncomputable def buildGridDataM (part2D : DynPartition2D) (colNonempty : BTree ℕ (BTree ℝ ℕ)) :
    TimeM ℕ (Array (ℝ × ℕ) × Array (ℝ × ℕ) × Array (Option ℕ × Option ℕ)) := do
  let allX ← btToListM part2D.partX.blockTree
  let allY ← btToListM part2D.partY.blockTree
  let xArr ← listToArrM allX #[]
  let yArr ← listToArrM allY #[]
  let extArr ← buildColExtremaLoopM part2D colNonempty allX #[]
  pure (xArr, yArr, extArr)

/-- Helper: in a well-formed `BTree`, `BTree.rank tr.toList[i].1 tr = i`. -/
theorem btree_rank_eq_index {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2)
    {i : ℕ} (hi : i < tr.toList.length) :
    BTree.rank tr.toList[i].1 tr = i := by
  rw [BTree.rank_eq h, SortedAssoc.rank_def]
  have hpw := h.sorted.pairwise
  have htake : tr.toList.filter (fun p ↦ decide (p.1 < tr.toList[i].1)) = tr.toList.take i := by
    have hsplit : tr.toList = tr.toList.take i ++ tr.toList.drop i :=
      (List.take_append_drop i _).symm
    conv_lhs => arg 2; rw [hsplit]
    rw [List.filter_append]
    have hf1 : (tr.toList.take i).filter (fun p ↦ decide (p.1 < tr.toList[i].1)) =
        tr.toList.take i := by
      rw [List.filter_eq_self]
      intro p hp
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
      have hji : j < i := by rw [List.length_take] at hj; omega
      have hj_len : j < tr.toList.length := by omega
      have hpeq : tr.toList[j] = p := by simpa [List.getElem_take] using hpj
      rw [← hpeq]
      exact decide_eq_true (List.pairwise_iff_getElem.mp hpw j i hj_len hi hji)
    have hf2 : (tr.toList.drop i).filter (fun p ↦ decide (p.1 < tr.toList[i].1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
      have hji : i + j < tr.toList.length := by rw [List.length_drop] at hj; omega
      have hpeq : tr.toList[i + j] = p := by simpa [List.getElem_drop] using hpj
      rw [← hpeq, decide_eq_true_eq, not_lt]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · exact (List.pairwise_iff_getElem.mp hpw i (i + j) hi hji (by omega)).le
    rw [hf1, hf2, List.append_nil]
  rw [htake, List.length_take]; omega

/-- Helper: exact spec of `colExtremaOneM` on any active `idX`. -/
private theorem colExtremaOneM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    {idX : ℕ} (hidX : idX ∈ part2D.partX.activeIds) :
    let (lo?, hi?) := (colExtremaOneM part2D colNonempty idX).ret
    (colExtremaOneM part2D colNonempty idX).time ≤
      36 * (Nat.log 2 (part2D.pts.card + 1) + 1) ∧
    (match lo? with
      | none => ∀ r (hr : r < part2D.partY.blocks.length),
          part2D.cell idX part2D.partY.blocks[r].2 = ∅
      | some r0 => ∃ hr0 : r0 < part2D.partY.blocks.length,
          (part2D.cell idX part2D.partY.blocks[r0].2).Nonempty ∧
          ∀ r (hr : r < part2D.partY.blocks.length), r < r0 →
            part2D.cell idX part2D.partY.blocks[r].2 = ∅) ∧
    (match hi? with
      | none => ∀ r (hr : r < part2D.partY.blocks.length),
          part2D.cell idX part2D.partY.blocks[r].2 = ∅
      | some r0 => ∃ hr0 : r0 < part2D.partY.blocks.length,
          (part2D.cell idX part2D.partY.blocks[r0].2).Nonempty ∧
          ∀ r (hr : r < part2D.partY.blocks.length), r0 < r →
            part2D.cell idX part2D.partY.blocks[r].2 = ∅) := by
  have hsz := DynPartition2D.sizes_eq_card h
  have hbx_le : part2D.partX.blocks.length ≤ part2D.pts.card := by
    simpa [DynPartition1D.blocks_eq, BTree.length_toList] using
      h.2.1.1.blockCount_le_size.trans (le_of_eq hsz.1)
  have hby_le : part2D.partY.blocks.length ≤ part2D.pts.card := by
    simpa [DynPartition1D.blocks_eq, BTree.length_toList] using
      h.2.2.1.1.blockCount_le_size.trans (le_of_eq hsz.2)
  have hlu := btLookupM_spec ht.2.2.2.2.1 idX
  have hlogC : Nat.log 2 (colNonempty.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
    Nat.log_mono_right (by have := ht.2.2.2.2.2.1; omega)
  have hlogBY : Nat.log 2 (part2D.partY.blockTree.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
    Nat.log_mono_right (by
      have hbc : part2D.partY.blockTree.size ≤ part2D.partY.elemTree.size :=
        h.2.2.1.1.blockCount_le_size
      have hszY : part2D.partY.elemTree.size = part2D.pts.card := hsz.2
      omega)
  simp only [colExtremaOneM, TimeM.time_bind, TimeM.ret_bind, hlu.1]
  cases hlook : colNonempty.lookup idX with
  | none =>
    simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
    have hemp : ∀ r (hr : r < part2D.partY.blocks.length),
        part2D.cell idX part2D.partY.blocks[r].2 = ∅ := by
      intro r hr
      by_contra hne
      have hact : (idX, part2D.partY.blocks[r].2) ∈ part2D.activeCells :=
        DynPartition2D.mem_activeCells.mpr ⟨hidX,
          List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩⟩
      obtain ⟨rTr, hrTr⟩ := ht.2.2.2.2.2.2.2.2 idX _ hact (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [hlook] at hrTr; simp at hrTr
    exact ⟨by have := hlu.2; omega, hemp, hemp⟩
  | some rowTr =>
    have hrow := ht.2.2.2.2.2.2.2.1 idX rowTr hlook
    have hlogR : Nat.log 2 (rowTr.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
      Nat.log_mono_right (by omega)
    have hmin := btMinM_spec hrow.2.1
    have hmax := btMaxM_spec hrow.2.1
    have hcell_lu : ∀ r (hr : r < part2D.partY.blocks.length),
        (part2D.cell idX part2D.partY.blocks[r].2).Nonempty →
        rowTr.lookup part2D.partY.blocks[r].1 = some part2D.partY.blocks[r].2 := by
      intro r hr hne
      have hs := (h.2.2.1.1.idInfo_spec part2D.partY.blocks[r].2 part2D.partY.blocks[r].1
        (blockSlice part2D.partY.elems part2D.partY.blocks r).length).mpr
        ⟨r, hr, (Prod.mk.eta).symm, rfl⟩
      exact (hrow.2.2.2 _ _).mpr ⟨⟨_, hs⟩, hne⟩
    -- Analyze lo? and hi? independently
    have hlo_spec :
        let mLo : TimeM ℕ (Option ℕ) := do
          match (← btMinM rowTr) with
          | none => pure none
          | some (yKey, _) => do
            let r ← btRankM yKey part2D.partY.blockTree
            pure (some r)
        mLo.time ≤ 12 * (Nat.log 2 (part2D.pts.card + 1) + 1) ∧
        match mLo.ret with
        | none => ∀ r (hr : r < part2D.partY.blocks.length),
            part2D.cell idX part2D.partY.blocks[r].2 = ∅
        | some r0 => ∃ hr0 : r0 < part2D.partY.blocks.length,
            (part2D.cell idX part2D.partY.blocks[r0].2).Nonempty ∧
            ∀ r (hr : r < part2D.partY.blocks.length), r < r0 →
              part2D.cell idX part2D.partY.blocks[r].2 = ∅ := by
      simp only [TimeM.time_bind, TimeM.ret_bind, hmin.1]
      cases hm : rowTr.min? with
      | none =>
        simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
        refine ⟨by have := hmin.2; omega, fun r hr ↦ ?_⟩
        by_contra hne
        have hl := hcell_lu r hr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hmem : (part2D.partY.blocks[r].1, part2D.partY.blocks[r].2) ∈ rowTr.toList :=
          hrow.2.1.sorted.lookup_eq_some_iff.mp ((BTree.lookup_eq hrow.2.1 _).symm ▸ hl)
        have hsz0 : rowTr.size = 0 := BTree.min?_eq_none_iff.mp hm
        have hpos : 0 < rowTr.toList.length := List.length_pos_of_mem hmem
        rw [BTree.length_toList] at hpos; omega
      | some kv =>
        obtain ⟨yKey, idY⟩ := kv
        have hrk := btRankM_spec h.2.2.1.1.block_wf yKey
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero,
          hrk.1]
        have hmin_p := (BTree.min?_eq_some_iff hrow.2.1).mp hm
        have hlu_y : rowTr.lookup yKey = some idY := by
          rw [BTree.lookup_eq hrow.2.1]; exact hrow.2.1.sorted.lookup_eq_some_iff.mpr hmin_p.1
        obtain ⟨⟨s, hs⟩, hne0⟩ := (hrow.2.2.2 yKey idY).mp hlu_y
        obtain ⟨r0, hr0, hbr0, _⟩ := (h.2.2.1.1.idInfo_spec idY yKey s).mp hs
        have hrank_eq : BTree.rank yKey part2D.partY.blockTree = r0 := by
          have h1 := btree_rank_eq_index h.2.2.1.1.block_wf hr0
          change BTree.rank part2D.partY.blocks[r0].1 part2D.partY.blockTree = r0 at h1
          rwa [hbr0] at h1
        refine ⟨by have := hmin.2; have := hrk.2; omega, ?_⟩
        rw [hrank_eq]
        refine ⟨hr0, by rwa [hbr0], fun r hr hlt ↦ ?_⟩
        by_contra hne
        have hl := hcell_lu r hr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hmem : (part2D.partY.blocks[r].1, part2D.partY.blocks[r].2) ∈ rowTr :=
          hrow.2.1.sorted.lookup_eq_some_iff.mp ((BTree.lookup_eq hrow.2.1 _).symm ▸ hl)
        have hle := hmin_p.2 _ hmem
        have hlt_k : part2D.partY.blocks[r].1 < part2D.partY.blocks[r0].1 :=
          List.pairwise_iff_getElem.mp h.2.2.1.1.block_wf.sorted.pairwise r r0 hr hr0 hlt
        rw [hbr0] at hlt_k; linarith
    have hhi_spec :
        let mHi : TimeM ℕ (Option ℕ) := do
          match (← btMaxM rowTr) with
          | none => pure none
          | some (yKey, _) => do
            let r ← btRankM yKey part2D.partY.blockTree
            pure (some r)
        mHi.time ≤ 12 * (Nat.log 2 (part2D.pts.card + 1) + 1) ∧
        match mHi.ret with
        | none => ∀ r (hr : r < part2D.partY.blocks.length),
            part2D.cell idX part2D.partY.blocks[r].2 = ∅
        | some r0 => ∃ hr0 : r0 < part2D.partY.blocks.length,
            (part2D.cell idX part2D.partY.blocks[r0].2).Nonempty ∧
            ∀ r (hr : r < part2D.partY.blocks.length), r0 < r →
              part2D.cell idX part2D.partY.blocks[r].2 = ∅ := by
      simp only [TimeM.time_bind, TimeM.ret_bind, hmax.1]
      cases hm : rowTr.max? with
      | none =>
        simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
        refine ⟨by have := hmax.2; omega, fun r hr ↦ ?_⟩
        by_contra hne
        have hl := hcell_lu r hr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hmem : (part2D.partY.blocks[r].1, part2D.partY.blocks[r].2) ∈ rowTr.toList :=
          hrow.2.1.sorted.lookup_eq_some_iff.mp ((BTree.lookup_eq hrow.2.1 _).symm ▸ hl)
        have hsz0 : rowTr.size = 0 := BTree.max?_eq_none_iff.mp hm
        have hpos : 0 < rowTr.toList.length := List.length_pos_of_mem hmem
        rw [BTree.length_toList] at hpos; omega
      | some kv =>
        obtain ⟨yKey, idY⟩ := kv
        have hrk := btRankM_spec h.2.2.1.1.block_wf yKey
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero,
          hrk.1]
        have hmax_p := (BTree.max?_eq_some_iff hrow.2.1).mp hm
        have hlu_y : rowTr.lookup yKey = some idY := by
          rw [BTree.lookup_eq hrow.2.1]; exact hrow.2.1.sorted.lookup_eq_some_iff.mpr hmax_p.1
        obtain ⟨⟨s, hs⟩, hne0⟩ := (hrow.2.2.2 yKey idY).mp hlu_y
        obtain ⟨r0, hr0, hbr0, _⟩ := (h.2.2.1.1.idInfo_spec idY yKey s).mp hs
        have hrank_eq : BTree.rank yKey part2D.partY.blockTree = r0 := by
          have h1 := btree_rank_eq_index h.2.2.1.1.block_wf hr0
          change BTree.rank part2D.partY.blocks[r0].1 part2D.partY.blockTree = r0 at h1
          rwa [hbr0] at h1
        refine ⟨by have := hmax.2; have := hrk.2; omega, ?_⟩
        rw [hrank_eq]
        refine ⟨hr0, by rwa [hbr0], fun r hr hlt ↦ ?_⟩
        by_contra hne
        have hl := hcell_lu r hr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hmem : (part2D.partY.blocks[r].1, part2D.partY.blocks[r].2) ∈ rowTr :=
          hrow.2.1.sorted.lookup_eq_some_iff.mp ((BTree.lookup_eq hrow.2.1 _).symm ▸ hl)
        have hle := hmax_p.2 _ hmem
        have hlt_k : part2D.partY.blocks[r0].1 < part2D.partY.blocks[r].1 :=
          List.pairwise_iff_getElem.mp h.2.2.1.1.block_wf.sorted.pairwise r0 r hr0 hr hlt
        rw [hbr0] at hlt_k; linarith
    dsimp only at hlo_spec hhi_spec
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero]
    exact ⟨by
      have t0 := hlu.2; have t1 := hlo_spec.1; have t2 := hhi_spec.1
      simp only [TimeM.time_bind] at t1 t2
      omega, hlo_spec.2, hhi_spec.2⟩

private theorem buildColExtremaLoopM_spec {DS : Type}
    {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty) :
    ∀ (xs : List (ℝ × ℕ)) (acc : Array (Option ℕ × Option ℕ)),
      (∀ kv ∈ xs, kv.2 ∈ part2D.partX.activeIds) →
      let res := (buildColExtremaLoopM part2D colNonempty xs acc).ret
      (buildColExtremaLoopM part2D colNonempty xs acc).time ≤
        xs.length * (36 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 1) ∧
      res.toList = acc.toList ++ xs.map (fun kv ↦ (colExtremaOneM part2D colNonempty kv.2).ret)
        := by
  intro xs; induction xs with
  | nil => intro acc _; simp [buildColExtremaLoopM]
  | cons kv rest ih =>
    obtain ⟨xLo, idX⟩ := kv
    intro acc hall
    have h1 := colExtremaOneM_spec h ht (hall (xLo, idX) List.mem_cons_self)
    have hrec := ih (acc.push (colExtremaOneM part2D colNonempty idX).ret)
      (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
    simp only [buildColExtremaLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons, List.map_cons]
    refine ⟨?_, ?_⟩
    · have t1 := h1.1; have t2 := hrec.1; dsimp only at t1; rw [Nat.succ_mul]; omega
    · rw [hrec.2, Array.toList_push, List.append_assoc, List.singleton_append]

/-- Construct the `GridPartition` corresponding to a nonempty valid `part2D` and materialized
`(xArr, yArr, extArr)` from `buildGridDataM`. -/
noncomputable def mkGridPartition {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (hne : part2D.pts.Nonempty) : GridPartition := by
  have hsz := DynPartition2D.sizes_eq_card h
  have hposX : 0 < part2D.partX.blocks.length := by
    by_contra h0
    have hnil : part2D.partX.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hhd := h.2.1.1.head_eq
    rw [hnil] at hhd
    obtain ⟨p, hp⟩ := hne
    have hmem : p.1 ∈ part2D.partX.elems := (h.2.2.2.1 p.1).mpr ⟨p, hp, rfl⟩
    cases he : part2D.partX.elems with
    | nil => rw [he] at hmem; exact nomatch hmem
    | cons _ _ => rw [he] at hhd; simp at hhd
  have hposY : 0 < part2D.partY.blocks.length := by
    by_contra h0
    have hnil : part2D.partY.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hhd := h.2.2.1.1.head_eq
    rw [hnil] at hhd
    obtain ⟨p, hp⟩ := hne
    have hmem : p.2 ∈ part2D.partY.elems := (h.2.2.2.2 p.2).mpr ⟨p, hp, rfl⟩
    cases he : part2D.partY.elems with
    | nil => rw [he] at hmem; exact nomatch hmem
    | cons _ _ => rw [he] at hhd; simp at hhd
  let extFn : Fin part2D.partX.blocks.length → Option ℕ × Option ℕ :=
    fun c ↦ (colExtremaOneM part2D colNonempty part2D.partX.blocks[c.1].2).ret
  let toRow : Option ℕ → Option (Fin part2D.partY.blocks.length) := fun o ↦
    match o with
    | none => none
    | some k => if hk : k < part2D.partY.blocks.length then some ⟨k, hk⟩ else none
  refine
    { numCols := part2D.partX.blocks.length
      numRows := part2D.partY.blocks.length
      hCols := hposX
      hRows := hposY
      cellPoints := fun c r ↦
        part2D.cell part2D.partX.blocks[c.1].2 part2D.partY.blocks[r.1].2
      x_mono := ?_
      y_mono := ?_
      lowestCol := fun c ↦ toRow (extFn c).1
      lowestCol_spec := ?_
      highestCol := fun c ↦ toRow (extFn c).2
      highestCol_spec := ?_ }
  · intro c1 c2 r1 r2 p q hc hp hq
    have hp1 : p.1 ∈ blockSlice part2D.partX.elems part2D.partX.blocks c1.1 := by
      rw [← h.2.1.1.blockElems_eq_slice c1.2]; exact (DynPartition2D.mem_cell.mp hp).2.1
    have hq1 : q.1 ∈ blockSlice part2D.partX.elems part2D.partX.blocks c2.1 := by
      rw [← h.2.1.1.blockElems_eq_slice c2.2]; exact (DynPartition2D.mem_cell.mp hq).2.1
    simp only [blockSlice_eq, List.getElem?_eq_getElem c1.2, List.getElem?_eq_getElem c2.2,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp1 hq1
    have hc1' : c1.1 + 1 < part2D.partX.blocks.length := by have : c1.1 < c2.1 := hc; omega
    rw [List.getElem?_eq_getElem hc1'] at hp1
    have hlt1 : p.1 < part2D.partX.blocks[c1.1 + 1].1 := of_decide_eq_true hp1.2.2
    have hle2 : part2D.partX.blocks[c1.1 + 1].1 ≤ part2D.partX.blocks[c2.1].1 := by
      by_cases heq : c1.1 + 1 = c2.1
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp h.2.1.1.block_wf.sorted.pairwise (c1.1 + 1) c2.1
          hc1' c2.2 (by have : c1.1 < c2.1 := hc; omega)).le
    linarith [hq1.2.1]
  · intro c1 c2 r1 r2 p q hr hp hq
    have hp2 : p.2 ∈ blockSlice part2D.partY.elems part2D.partY.blocks r1.1 := by
      rw [← h.2.2.1.1.blockElems_eq_slice r1.2]; exact (DynPartition2D.mem_cell.mp hp).2.2
    have hq2 : q.2 ∈ blockSlice part2D.partY.elems part2D.partY.blocks r2.1 := by
      rw [← h.2.2.1.1.blockElems_eq_slice r2.2]; exact (DynPartition2D.mem_cell.mp hq).2.2
    simp only [blockSlice_eq, List.getElem?_eq_getElem r1.2, List.getElem?_eq_getElem r2.2,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp2 hq2
    have hr1' : r1.1 + 1 < part2D.partY.blocks.length := by have : r1.1 < r2.1 := hr; omega
    rw [List.getElem?_eq_getElem hr1'] at hp2
    have hlt1 : p.2 < part2D.partY.blocks[r1.1 + 1].1 := of_decide_eq_true hp2.2.2
    have hle2 : part2D.partY.blocks[r1.1 + 1].1 ≤ part2D.partY.blocks[r2.1].1 := by
      by_cases heq : r1.1 + 1 = r2.1
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp h.2.2.1.1.block_wf.sorted.pairwise (r1.1 + 1) r2.1
          hr1' r2.2 (by have : r1.1 < r2.1 := hr; omega)).le
    linarith [hq2.2.1]
  · intro c
    have hidX : part2D.partX.blocks[c.1].2 ∈ part2D.partX.activeIds :=
      List.mem_map.mpr ⟨_, List.getElem_mem c.2, rfl⟩
    have hsp := (colExtremaOneM_spec h ht hidX).2.1
    dsimp only [extFn, toRow]
    cases hlo : (colExtremaOneM part2D colNonempty part2D.partX.blocks[c.1].2).ret.1 with
    | none =>
      rw [hlo] at hsp; intro r; exact hsp r.1 r.2
    | some k =>
      rw [hlo] at hsp; obtain ⟨hk, hne0, hbelow⟩ := hsp
      simp only [hk, ↓reduceDIte]
      exact ⟨hne0, fun r hr ↦ hbelow r.1 r.2 hr⟩
  · intro c
    have hidX : part2D.partX.blocks[c.1].2 ∈ part2D.partX.activeIds :=
      List.mem_map.mpr ⟨_, List.getElem_mem c.2, rfl⟩
    have hsp := (colExtremaOneM_spec h ht hidX).2.2
    dsimp only [extFn, toRow]
    cases hhi : (colExtremaOneM part2D colNonempty part2D.partX.blocks[c.1].2).ret.2 with
    | none =>
      rw [hhi] at hsp; intro r; exact hsp r.1 r.2
    | some k =>
      rw [hhi] at hsp; obtain ⟨hk, hne0, habove⟩ := hsp
      simp only [hk, ↓reduceDIte]
      exact ⟨hne0, fun r hr ↦ habove r.1 r.2 hr⟩

/-- Specification of `buildGridDataM` and `mkGridPartition`: exact `allPoints = part2D.pts`,
exact `xArr`/`yArr` alignment with `partX.blocks`/`partY.blocks`, and `O((C + R) * log n)` time. -/
theorem buildGridDataM_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (hne : part2D.pts.Nonempty) :
    let (xArr, yArr, extArr) := (buildGridDataM part2D colNonempty).ret
    let G := mkGridPartition h ht hne
    (buildGridDataM part2D colNonempty).time ≤
      (part2D.partX.blocks.length + part2D.partY.blocks.length) *
        (40 * (Nat.log 2 (part2D.pts.card + 1) + 1) + 3) ∧
    xArr.toList = part2D.partX.blocks ∧
    yArr.toList = part2D.partY.blocks ∧
    extArr.size = part2D.partX.blocks.length ∧
    G.numCols = part2D.partX.blocks.length ∧
    G.numRows = part2D.partY.blocks.length ∧
    G.allPoints = part2D.pts ∧
    ∀ c r, G.cellPoints c r =
      part2D.cell part2D.partX.blocks[c.1].2 part2D.partY.blocks[r.1].2 := by
  have hsz := DynPartition2D.sizes_eq_card h
  have halX := btToListM_spec h.2.1.1.block_wf
  have halY := btToListM_spec h.2.2.1.1.block_wf
  have hax := listToArrM_spec (btToListM part2D.partX.blockTree).ret #[]
  have hay := listToArrM_spec (btToListM part2D.partY.blockTree).ret #[]
  have hex := buildColExtremaLoopM_spec h ht (btToListM part2D.partX.blockTree).ret #[]
    (fun kv hkv ↦ List.mem_map.mpr ⟨kv, by
      change kv ∈ part2D.partX.blockTree.toList; rw [← halX.1]; exact hkv, rfl⟩)
  have hG_all : (mkGridPartition h ht hne).allPoints = part2D.pts := by
    ext p
    rw [GridPartition.mem_allPoints]
    constructor
    · rintro ⟨c, r, hp⟩
      exact (DynPartition2D.mem_cell.mp hp).1
    · intro hp
      obtain ⟨idX, hidX, hpx⟩ := exists_activeId_of_mem_elems h.2.1.1
        ((h.2.2.2.1 p.1).mpr ⟨p, hp, rfl⟩)
      obtain ⟨idY, hidY, hpy⟩ := exists_activeId_of_mem_elems h.2.2.1.1
        ((h.2.2.2.2 p.2).mpr ⟨p, hp, rfl⟩)
      rcases List.mem_map.mp hidX with ⟨bx, hbx, rfl⟩
      rcases List.mem_map.mp hidY with ⟨by_, hby, rfl⟩
      obtain ⟨c, hc, hbc⟩ := List.mem_iff_getElem.mp hbx
      obtain ⟨r, hr, hbr⟩ := List.mem_iff_getElem.mp hby
      refine ⟨⟨c, hc⟩, ⟨r, hr⟩, ?_⟩
      change p ∈ part2D.cell part2D.partX.blocks[c].2 part2D.partY.blocks[r].2
      rw [hbc, hbr]
      exact DynPartition2D.mem_cell.mpr ⟨hp, hpx, hpy⟩
  simp only [buildGridDataM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
    add_zero]
  refine ⟨?_, by rw [hax.2, Array.toList_empty, List.nil_append, halX.1]; rfl,
    by rw [hay.2, Array.toList_empty, List.nil_append, halY.1]; rfl,
    by rw [← Array.length_toList, hex.2, Array.toList_empty, List.nil_append, List.length_map,
      halX.1]; rfl,
    rfl, rfl, hG_all, fun _ _ ↦ rfl⟩
  · set nX := part2D.partX.blocks.length
    set nY := part2D.partY.blocks.length
    set L := Nat.log 2 (part2D.pts.card + 1) + 1
    have hszX : part2D.partX.blockTree.size = nX := by
      simp [nX, DynPartition1D.blocks_eq, BTree.length_toList]
    have hszY : part2D.partY.blockTree.size = nY := by
      simp [nY, DynPartition1D.blocks_eq, BTree.length_toList]
    have hlogX : Nat.log 2 (nX + 1) + 1 ≤ L := by
      have hbc : part2D.partX.blockTree.size ≤ part2D.partX.elemTree.size :=
        h.2.1.1.blockCount_le_size
      have hszX' : part2D.partX.elemTree.size = part2D.pts.card := hsz.1
      have := Nat.log_mono_right (b := 2) (show nX + 1 ≤ part2D.pts.card + 1 by omega)
      omega
    have hlogY : Nat.log 2 (nY + 1) + 1 ≤ L := by
      have hbc : part2D.partY.blockTree.size ≤ part2D.partY.elemTree.size :=
        h.2.2.1.1.blockCount_le_size
      have hszY' : part2D.partY.elemTree.size = part2D.pts.card := hsz.2
      have := Nat.log_mono_right (b := 2) (show nY + 1 ≤ part2D.pts.card + 1 by omega)
      omega
    have t1 : (btToListM part2D.partX.blockTree).time ≤ nX * (4 * L + 1) := by
      rw [hszX] at halX; exact le_trans halX.2 (Nat.mul_le_mul_left nX (by omega))
    have t2 : (btToListM part2D.partY.blockTree).time ≤ nY * (4 * L + 1) := by
      rw [hszY] at halY; exact le_trans halY.2 (Nat.mul_le_mul_left nY (by omega))
    have t3 : (listToArrM (btToListM part2D.partX.blockTree).ret #[]).time = nX := by
      rw [hax.1, halX.1]; rfl
    have t4 : (listToArrM (btToListM part2D.partY.blockTree).ret #[]).time = nY := by
      rw [hay.1, halY.1]; rfl
    have t5 : (buildColExtremaLoopM part2D colNonempty
        (btToListM part2D.partX.blockTree).ret #[]).time ≤ nX * (36 * L + 1) :=
      le_trans hex.1 (le_of_eq (by rw [halX.1]; rfl))
    have hcomb : nX * (4 * L + 1) + nY * (4 * L + 1) + nX + nY + nX * (36 * L + 1) ≤
        (nX + nY) * (40 * L + 3) := by
      calc _ = nX * (40 * L + 3) + nY * (4 * L + 2) := by ring
        _ ≤ nX * (40 * L + 3) + nY * (40 * L + 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left nY (by omega)) _
        _ = (nX + nY) * (40 * L + 3) := by ring
    omega

/-! ### Section 3: Evaluating Rigid Structures Along a Grid-Walk Path -/

/-- Generic walk-cell evaluator: walks a list of `(c, r)` grid cells, looks up each nonempty cell
in `cells`, recovers its current rigid shift `(a, b)` via `2 × btRankM`, runs `queryCell e.ds a b`,
computes its exact `rankProduct` via `2 × btRankM`, and keeps the optimal point according to
`betterScore` (`fun sNew sOld ↦ decide (sNew < sOld)` for min, `decide (sOld < sNew)` for max). -/
noncomputable def evalWalkCellsM {DS : Type} {C R : ℕ}
    (queryCell : DS → ℝ → ℝ → TimeM ℕ Point2D)
    (betterScore : ℕ → ℕ → Bool)
    (part2D : DynPartition2D) (cells : BTree PQKey (CellEntry DS))
    (xArr yArr : Array (ℝ × ℕ)) :
    List (Fin C × Fin R) → Option (Point2D × ℕ) → TimeM ℕ (Option (Point2D × ℕ))
  | [], best => pure best
  | (c, r) :: rest, best => do
    TimeM.tick 1
    let idX := xArr[c.1]!.2
    let idY := yArr[r.1]!.2
    match (← btLookupM ⟨idX, idY⟩ cells) with
    | none => evalWalkCellsM queryCell betterScore part2D cells xArr yArr rest best
    | some e =>
      let rx0 ← btRankM e.rep.1 part2D.partX.elemTree
      let ry0 ← btRankM e.rep.2 part2D.partY.elemTree
      let a : ℝ := e.repRank.1 - ((rx0 + 1 : ℕ) : ℝ)
      let b : ℝ := e.repRank.2 - ((ry0 + 1 : ℕ) : ℝ)
      let pCand ← queryCell e.ds a b
      let rxc ← btRankM pCand.1 part2D.partX.elemTree
      let ryc ← btRankM pCand.2 part2D.partY.elemTree
      let sc := (rxc + 1) * (ryc + 1)
      let best' := match best with
        | none => some (pCand, sc)
        | some (pB, sB) => if betterScore sc sB then some (pCand, sc) else some (pB, sB)
      evalWalkCellsM queryCell betterScore part2D cells xArr yArr rest best'

/-- Specification of `evalWalkCellsM` for **minimum** product of ranks (`betterScore = (· < ·)`). -/
theorem evalWalkCellsM_min_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {queryCell : DS → ℝ → ℝ → TimeM ℕ Point2D} {qBound : ℕ}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (hquery : ∀ pairs ds, dsSpec pairs ds → pairs.length ≤ part2D.pts.card →
      ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
        (queryCell ds a b).time ≤ qBound ∧
        ∃ rStar : Point2D, ((queryCell ds a b).ret, rStar) ∈ pairs ∧
          ∀ pr ∈ pairs, shiftedProduct a b rStar ≤ shiftedProduct a b pr.2)
    {C R : ℕ} {xArr yArr : Array (ℝ × ℕ)}
    (hxArr : xArr.toList = part2D.partX.blocks) (hyArr : yArr.toList = part2D.partY.blocks)
    (hC : C = part2D.partX.blocks.length) (hR : R = part2D.partY.blocks.length) :
    ∀ (walk : List (Fin C × Fin R)) (best : Option (Point2D × ℕ)),
      (∀ p s, best = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p) →
      let res := (evalWalkCellsM queryCell (fun s1 s2 ↦ decide (s1 < s2))
        part2D cells xArr yArr walk best).ret
      (evalWalkCellsM queryCell (fun s1 s2 ↦ decide (s1 < s2))
        part2D cells xArr yArr walk best).time ≤
        walk.length * (44 * (Nat.log 2 (part2D.pts.card + 1) + 1) + qBound + 1) ∧
      (∀ p s, res = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p) ∧
      (∀ p0 s0, best = some (p0, s0) → ∃ p s, res = some (p, s) ∧ s ≤ s0) ∧
      (∀ cr ∈ walk, ∀ q ∈ part2D.cell (part2D.partX.blocks[cr.1.1]'(hC ▸ cr.1.2)).2
          (part2D.partY.blocks[cr.2.1]'(hR ▸ cr.2.2)).2,
        ∃ p s, res = some (p, s) ∧ s ≤ rankProduct part2D.pts q) := by
  have hsz := DynPartition2D.sizes_eq_card h
  have hlogC : Nat.log 2 (cells.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
    Nat.log_mono_right (by have := ht.2.1; omega)
  intro walk; induction walk with
  | nil =>
    intro best hbest
    simp only [evalWalkCellsM, TimeM.time_pure, TimeM.ret_pure, List.length_nil, zero_mul,
      le_refl, true_and, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hbest, fun p0 s0 hb ↦ ⟨p0, s0, hb, le_rfl⟩⟩
  | cons cr rest ih =>
    obtain ⟨c, r⟩ := cr
    intro best hbest
    have hc_lt : c.1 < part2D.partX.blocks.length := hC ▸ c.2
    have hr_lt : r.1 < part2D.partY.blocks.length := hR ▸ r.2
    have hx_get : xArr[c.1]! = part2D.partX.blocks[c.1] := by
      have hc' : c.1 < xArr.size := by rw [← Array.length_toList, hxArr]; exact hc_lt
      rw [getElem!_pos xArr c.1 hc']
      change xArr.toList[c.1]'(by simpa using hc') = _
      simp only [hxArr]
    have hy_get : yArr[r.1]! = part2D.partY.blocks[r.1] := by
      have hr' : r.1 < yArr.size := by rw [← Array.length_toList, hyArr]; exact hr_lt
      rw [getElem!_pos yArr r.1 hr']
      change yArr.toList[r.1]'(by simpa using hr') = _
      simp only [hyArr]
    set idX := part2D.partX.blocks[c.1].2
    set idY := part2D.partY.blocks[r.1].2
    have hx_id : xArr[c.1]!.2 = idX := congrArg Prod.snd hx_get
    have hy_id : yArr[r.1]!.2 = idY := congrArg Prod.snd hy_get
    have hlu := btLookupM_spec ht.1 ⟨idX, idY⟩
    simp only [evalWalkCellsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, hx_id, hy_id,
      hlu.1, List.length_cons, List.mem_cons]
    cases hlook : cells.lookup ⟨idX, idY⟩ with
    | none =>
      dsimp only
      have hrec := ih best hbest
      refine ⟨?_, hrec.2.1, hrec.2.2.1, fun cr' hcr' q hq ↦ ?_⟩
      · have t1 := hlu.2; have t2 := hrec.1; rw [Nat.succ_mul]; omega
      · rcases hcr' with rfl | hrest
        · exfalso
          have hact : (idX, idY) ∈ part2D.activeCells :=
            DynPartition2D.mem_activeCells.mpr ⟨List.mem_map.mpr ⟨_, List.getElem_mem hc_lt, rfl⟩,
              List.mem_map.mpr ⟨_, List.getElem_mem hr_lt, rfl⟩⟩
          obtain ⟨e, he⟩ := ht.2.2.2.1 idX idY hact ⟨q, hq⟩
          rw [hlook] at he; simp at he
        · exact hrec.2.2.2 cr' hrest q hq
    | some e =>
      dsimp only
      simp only [TimeM.time_bind, TimeM.ret_bind]
      obtain ⟨_, hev⟩ := ht.2.2.1 idX idY e hlook
      have hrX0 := btRankM_spec h.2.1.1.elem_wf e.rep.1
      have hrY0 := btRankM_spec h.2.2.1.1.elem_wf e.rep.2
      set a : ℝ := e.repRank.1 - ((BTree.rank e.rep.1 part2D.partX.elemTree + 1 : ℕ) : ℝ)
      set b : ℝ := e.repRank.2 - ((BTree.rank e.rep.2 part2D.partY.elemTree + 1 : ℕ) : ℝ)
      have hoff := cellEntryValid_rep_offset h hev
      dsimp only at hoff
      have hlen_e : e.pairs.length ≤ part2D.pts.card := by
        rw [cellEntryValid_length hev]
        exact Finset.card_le_card fun q hq ↦ (DynPartition2D.mem_cell.mp hq).1
      have hbd : ∀ pr ∈ e.pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2 := fun pr hpr ↦ by
        have h1 := hoff pr hpr
        have hx1 : (1 : ℝ) ≤ (rankX part2D.pts pr.1 : ℝ) := by
          exact_mod_cast rankX_pos_of_mem h1.1
        have hy1 : (1 : ℝ) ≤ (rankY part2D.pts pr.1 : ℝ) := by
          exact_mod_cast rankY_pos_of_mem h1.1
        exact ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩
      have hq_spec := hquery e.pairs e.ds hev.2.2.2.2.2 hlen_e a b hbd
      set pCand := (queryCell e.ds a b).ret
      obtain ⟨rStar, hrStar_mem, hrStar_min⟩ := hq_spec.2
      have hpCand_cell : pCand ∈ part2D.cell idX idY := (hev.2.2.1 pCand).mp ⟨rStar, hrStar_mem⟩
      have hpCand_pts : pCand ∈ part2D.pts := (DynPartition2D.mem_cell.mp hpCand_cell).1
      have hcand_le : ∀ q ∈ part2D.cell idX idY,
          rankProduct part2D.pts pCand ≤ rankProduct part2D.pts q := by
        intro q hq
        obtain ⟨rq, hrq_mem⟩ := (hev.2.2.1 q).mpr hq
        have h1 := hoff (pCand, rStar) hrStar_mem
        have h2 := hoff (q, rq) hrq_mem
        have hsp1 : shiftedProduct a b rStar = (rankProduct part2D.pts pCand : ℝ) := by
          simp only [shiftedProduct_eq, rankProduct_eq, Nat.cast_mul]
          have : rStar.1 - a = (rankX part2D.pts pCand : ℝ) := by linarith [h1.2.1]
          have : rStar.2 - b = (rankY part2D.pts pCand : ℝ) := by linarith [h1.2.2]
          rw [‹rStar.1 - a = _›, ‹rStar.2 - b = _›]
        have hsp2 : shiftedProduct a b rq = (rankProduct part2D.pts q : ℝ) := by
          simp only [shiftedProduct_eq, rankProduct_eq, Nat.cast_mul]
          have : rq.1 - a = (rankX part2D.pts q : ℝ) := by linarith [h2.2.1]
          have : rq.2 - b = (rankY part2D.pts q : ℝ) := by linarith [h2.2.2]
          rw [‹rq.1 - a = _›, ‹rq.2 - b = _›]
        have hle_r : (rankProduct part2D.pts pCand : ℝ) ≤ (rankProduct part2D.pts q : ℝ) := by
          rw [← hsp1, ← hsp2]; exact hrStar_min (q, rq) hrq_mem
        exact_mod_cast hle_r
      have hrXc := btRankM_spec h.2.1.1.elem_wf pCand.1
      have hrYc := btRankM_spec h.2.2.1.1.elem_wf pCand.2
      set sc := (BTree.rank pCand.1 part2D.partX.elemTree + 1) *
        (BTree.rank pCand.2 part2D.partY.elemTree + 1)
      have hsc_eq : sc = rankProduct part2D.pts pCand := by
        rw [rankProduct_eq, ← btree_rank_eq_rankX h hpCand_pts, ← btree_rank_eq_rankY h hpCand_pts]
      set best' := match best with
        | none => some (pCand, sc)
        | some (pB, sB) => if decide (sc < sB) then some (pCand, sc) else some (pB, sB)
      have hbest' : ∀ p s, best' = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p := by
        cases best with
        | none => intro p s h0; simp only [best', Option.some.injEq, Prod.mk.injEq] at h0
                  rcases h0 with ⟨rfl, rfl⟩; exact ⟨hpCand_pts, hsc_eq⟩
        | some bs =>
          obtain ⟨pB, sB⟩ := bs
          intro p s h0; simp only [best'] at h0
          split_ifs at h0
          · cases h0; exact ⟨hpCand_pts, hsc_eq⟩
          · cases h0; exact hbest pB sB rfl
      have hbest'_le_cand : ∃ p1 s1, best' = some (p1, s1) ∧ s1 ≤ sc := by
        cases best with
        | none => exact ⟨pCand, sc, rfl, le_rfl⟩
        | some bs =>
          obtain ⟨pB, sB⟩ := bs
          simp only [best']
          by_cases hlt : sc < sB
          · simp only [hlt, decide_true, ↓reduceIte]; exact ⟨pCand, sc, rfl, le_rfl⟩
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨pB, sB, rfl, Nat.le_of_not_lt hlt⟩
      have hbest'_le_old : ∀ p0 s0, best = some (p0, s0) →
        ∃ p1 s1, best' = some (p1, s1) ∧ s1 ≤ s0 := by
        intro p0 s0 hb; subst hb
        simp only [best']
        by_cases hlt : sc < s0
        · simp only [hlt, decide_true, ↓reduceIte]; exact ⟨pCand, sc, rfl, hlt.le⟩
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨p0, s0, rfl, le_rfl⟩
      have hrec := ih best' hbest'
      simp only [hrX0.1, hrY0.1]
      dsimp only [a, b, pCand] at hrXc hrYc
      simp only [hrXc.1, hrYc.1]
      refine ⟨?_, hrec.2.1, fun p0 s0 hb ↦ ?_, fun cr' hcr' q hq ↦ ?_⟩
      · have t0 := hlu.2; have t1 := hrX0.2; have t2 := hrY0.2
        have t3 := hq_spec.1; have t4 := hrXc.2; have t5 := hrYc.2; have t6 := hrec.1
        rw [show part2D.partX.elemTree.size = part2D.pts.card from hsz.1] at t1 t4
        rw [show part2D.partY.elemTree.size = part2D.pts.card from hsz.2] at t2 t5
        dsimp only [a, b, pCand, sc, best'] at t3 t4 t5 t6
        rw [Nat.succ_mul rest.length]; omega
      · obtain ⟨p1, s1, hb1, hs1⟩ := hbest'_le_old p0 s0 hb
        obtain ⟨p2, s2, hr2, hs2⟩ := hrec.2.2.1 p1 s1 hb1
        exact ⟨p2, s2, hr2, le_trans hs2 hs1⟩
      · rcases hcr' with rfl | hrest
        · obtain ⟨p1, s1, hb1, hs1⟩ := hbest'_le_cand
          obtain ⟨p2, s2, hr2, hs2⟩ := hrec.2.2.1 p1 s1 hb1
          exact ⟨p2, s2, hr2, le_trans hs2 (le_trans hs1 (hsc_eq ▸ hcand_le q hq))⟩
        · exact hrec.2.2.2 cr' hrest q hq

/-- Specification of `evalWalkCellsM` for **maximum** product of ranks (`betterScore = (· > ·)`). -/
theorem evalWalkCellsM_max_spec {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {queryCell : DS → ℝ → ℝ → TimeM ℕ Point2D} {qBound : ℕ}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (hquery : ∀ pairs ds, dsSpec pairs ds → pairs.length ≤ part2D.pts.card →
      ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
        (queryCell ds a b).time ≤ qBound ∧
        ∃ rStar : Point2D, ((queryCell ds a b).ret, rStar) ∈ pairs ∧
          ∀ pr ∈ pairs, shiftedProduct a b pr.2 ≤ shiftedProduct a b rStar)
    {C R : ℕ} {xArr yArr : Array (ℝ × ℕ)}
    (hxArr : xArr.toList = part2D.partX.blocks) (hyArr : yArr.toList = part2D.partY.blocks)
    (hC : C = part2D.partX.blocks.length) (hR : R = part2D.partY.blocks.length) :
    ∀ (walk : List (Fin C × Fin R)) (best : Option (Point2D × ℕ)),
      (∀ p s, best = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p) →
      let res := (evalWalkCellsM queryCell (fun s1 s2 ↦ decide (s2 < s1))
        part2D cells xArr yArr walk best).ret
      (evalWalkCellsM queryCell (fun s1 s2 ↦ decide (s2 < s1))
        part2D cells xArr yArr walk best).time ≤
        walk.length * (44 * (Nat.log 2 (part2D.pts.card + 1) + 1) + qBound + 1) ∧
      (∀ p s, res = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p) ∧
      (∀ p0 s0, best = some (p0, s0) → ∃ p s, res = some (p, s) ∧ s0 ≤ s) ∧
      (∀ cr ∈ walk, ∀ q ∈ part2D.cell (part2D.partX.blocks[cr.1.1]'(hC ▸ cr.1.2)).2
          (part2D.partY.blocks[cr.2.1]'(hR ▸ cr.2.2)).2,
        ∃ p s, res = some (p, s) ∧ rankProduct part2D.pts q ≤ s) := by
  have hsz := DynPartition2D.sizes_eq_card h
  have hlogC : Nat.log 2 (cells.size + 1) ≤ Nat.log 2 (part2D.pts.card + 1) :=
    Nat.log_mono_right (by have := ht.2.1; omega)
  intro walk; induction walk with
  | nil =>
    intro best hbest
    simp only [evalWalkCellsM, TimeM.time_pure, TimeM.ret_pure, List.length_nil, zero_mul,
      le_refl, true_and, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hbest, fun p0 s0 hb ↦ ⟨p0, s0, hb, le_rfl⟩⟩
  | cons cr rest ih =>
    obtain ⟨c, r⟩ := cr
    intro best hbest
    have hc_lt : c.1 < part2D.partX.blocks.length := hC ▸ c.2
    have hr_lt : r.1 < part2D.partY.blocks.length := hR ▸ r.2
    have hx_get : xArr[c.1]! = part2D.partX.blocks[c.1] := by
      have hc' : c.1 < xArr.size := by rw [← Array.length_toList, hxArr]; exact hc_lt
      rw [getElem!_pos xArr c.1 hc']
      change xArr.toList[c.1]'(by simpa using hc') = _
      simp only [hxArr]
    have hy_get : yArr[r.1]! = part2D.partY.blocks[r.1] := by
      have hr' : r.1 < yArr.size := by rw [← Array.length_toList, hyArr]; exact hr_lt
      rw [getElem!_pos yArr r.1 hr']
      change yArr.toList[r.1]'(by simpa using hr') = _
      simp only [hyArr]
    set idX := part2D.partX.blocks[c.1].2
    set idY := part2D.partY.blocks[r.1].2
    have hx_id : xArr[c.1]!.2 = idX := congrArg Prod.snd hx_get
    have hy_id : yArr[r.1]!.2 = idY := congrArg Prod.snd hy_get
    have hlu := btLookupM_spec ht.1 ⟨idX, idY⟩
    simp only [evalWalkCellsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, hx_id, hy_id,
      hlu.1, List.length_cons, List.mem_cons]
    cases hlook : cells.lookup ⟨idX, idY⟩ with
    | none =>
      dsimp only
      have hrec := ih best hbest
      refine ⟨?_, hrec.2.1, hrec.2.2.1, fun cr' hcr' q hq ↦ ?_⟩
      · have t1 := hlu.2; have t2 := hrec.1; rw [Nat.succ_mul]; omega
      · rcases hcr' with rfl | hrest
        · exfalso
          have hact : (idX, idY) ∈ part2D.activeCells :=
            DynPartition2D.mem_activeCells.mpr ⟨List.mem_map.mpr ⟨_, List.getElem_mem hc_lt, rfl⟩,
              List.mem_map.mpr ⟨_, List.getElem_mem hr_lt, rfl⟩⟩
          obtain ⟨e, he⟩ := ht.2.2.2.1 idX idY hact ⟨q, hq⟩
          rw [hlook] at he; simp at he
        · exact hrec.2.2.2 cr' hrest q hq
    | some e =>
      dsimp only
      simp only [TimeM.time_bind, TimeM.ret_bind]
      obtain ⟨_, hev⟩ := ht.2.2.1 idX idY e hlook
      have hrX0 := btRankM_spec h.2.1.1.elem_wf e.rep.1
      have hrY0 := btRankM_spec h.2.2.1.1.elem_wf e.rep.2
      set a : ℝ := e.repRank.1 - ((BTree.rank e.rep.1 part2D.partX.elemTree + 1 : ℕ) : ℝ)
      set b : ℝ := e.repRank.2 - ((BTree.rank e.rep.2 part2D.partY.elemTree + 1 : ℕ) : ℝ)
      have hoff := cellEntryValid_rep_offset h hev
      dsimp only at hoff
      have hlen_e : e.pairs.length ≤ part2D.pts.card := by
        rw [cellEntryValid_length hev]
        exact Finset.card_le_card fun q hq ↦ (DynPartition2D.mem_cell.mp hq).1
      have hbd : ∀ pr ∈ e.pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2 := fun pr hpr ↦ by
        have h1 := hoff pr hpr
        have hx1 : (1 : ℝ) ≤ (rankX part2D.pts pr.1 : ℝ) := by
          exact_mod_cast rankX_pos_of_mem h1.1
        have hy1 : (1 : ℝ) ≤ (rankY part2D.pts pr.1 : ℝ) := by
          exact_mod_cast rankY_pos_of_mem h1.1
        exact ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩
      have hq_spec := hquery e.pairs e.ds hev.2.2.2.2.2 hlen_e a b hbd
      set pCand := (queryCell e.ds a b).ret
      obtain ⟨rStar, hrStar_mem, hrStar_max⟩ := hq_spec.2
      have hpCand_cell : pCand ∈ part2D.cell idX idY := (hev.2.2.1 pCand).mp ⟨rStar, hrStar_mem⟩
      have hpCand_pts : pCand ∈ part2D.pts := (DynPartition2D.mem_cell.mp hpCand_cell).1
      have hcand_ge : ∀ q ∈ part2D.cell idX idY,
          rankProduct part2D.pts q ≤ rankProduct part2D.pts pCand := by
        intro q hq
        obtain ⟨rq, hrq_mem⟩ := (hev.2.2.1 q).mpr hq
        have h1 := hoff (pCand, rStar) hrStar_mem
        have h2 := hoff (q, rq) hrq_mem
        have hsp1 : shiftedProduct a b rStar = (rankProduct part2D.pts pCand : ℝ) := by
          simp only [shiftedProduct_eq, rankProduct_eq, Nat.cast_mul]
          have : rStar.1 - a = (rankX part2D.pts pCand : ℝ) := by linarith [h1.2.1]
          have : rStar.2 - b = (rankY part2D.pts pCand : ℝ) := by linarith [h1.2.2]
          rw [‹rStar.1 - a = _›, ‹rStar.2 - b = _›]
        have hsp2 : shiftedProduct a b rq = (rankProduct part2D.pts q : ℝ) := by
          simp only [shiftedProduct_eq, rankProduct_eq, Nat.cast_mul]
          have : rq.1 - a = (rankX part2D.pts q : ℝ) := by linarith [h2.2.1]
          have : rq.2 - b = (rankY part2D.pts q : ℝ) := by linarith [h2.2.2]
          rw [‹rq.1 - a = _›, ‹rq.2 - b = _›]
        have hle_r : (rankProduct part2D.pts q : ℝ) ≤ (rankProduct part2D.pts pCand : ℝ) := by
          rw [← hsp1, ← hsp2]; exact hrStar_max (q, rq) hrq_mem
        exact_mod_cast hle_r
      have hrXc := btRankM_spec h.2.1.1.elem_wf pCand.1
      have hrYc := btRankM_spec h.2.2.1.1.elem_wf pCand.2
      set sc := (BTree.rank pCand.1 part2D.partX.elemTree + 1) *
        (BTree.rank pCand.2 part2D.partY.elemTree + 1)
      have hsc_eq : sc = rankProduct part2D.pts pCand := by
        rw [rankProduct_eq, ← btree_rank_eq_rankX h hpCand_pts, ← btree_rank_eq_rankY h hpCand_pts]
      set best' := match best with
        | none => some (pCand, sc)
        | some (pB, sB) => if decide (sB < sc) then some (pCand, sc) else some (pB, sB)
      have hbest' : ∀ p s, best' = some (p, s) → p ∈ part2D.pts ∧ s = rankProduct part2D.pts p := by
        cases best with
        | none => intro p s h0; simp only [best', Option.some.injEq, Prod.mk.injEq] at h0
                  rcases h0 with ⟨rfl, rfl⟩; exact ⟨hpCand_pts, hsc_eq⟩
        | some bs =>
          obtain ⟨pB, sB⟩ := bs
          intro p s h0; simp only [best'] at h0
          split_ifs at h0
          · cases h0; exact ⟨hpCand_pts, hsc_eq⟩
          · cases h0; exact hbest pB sB rfl
      have hbest'_ge_cand : ∃ p1 s1, best' = some (p1, s1) ∧ sc ≤ s1 := by
        cases best with
        | none => exact ⟨pCand, sc, rfl, le_rfl⟩
        | some bs =>
          obtain ⟨pB, sB⟩ := bs
          simp only [best']
          by_cases hlt : sB < sc
          · simp only [hlt, decide_true, ↓reduceIte]; exact ⟨pCand, sc, rfl, le_rfl⟩
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨pB, sB, rfl, Nat.le_of_not_lt hlt⟩
      have hbest'_ge_old : ∀ p0 s0, best = some (p0, s0) →
        ∃ p1 s1, best' = some (p1, s1) ∧ s0 ≤ s1 := by
        intro p0 s0 hb; subst hb
        simp only [best']
        by_cases hlt : s0 < sc
        · simp only [hlt, decide_true, ↓reduceIte]; exact ⟨pCand, sc, rfl, hlt.le⟩
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨p0, s0, rfl, le_rfl⟩
      have hrec := ih best' hbest'
      simp only [hrX0.1, hrY0.1]
      dsimp only [a, b, pCand] at hrXc hrYc
      simp only [hrXc.1, hrYc.1]
      refine ⟨?_, hrec.2.1, fun p0 s0 hb ↦ ?_, fun cr' hcr' q hq ↦ ?_⟩
      · have t0 := hlu.2; have t1 := hrX0.2; have t2 := hrY0.2
        have t3 := hq_spec.1; have t4 := hrXc.2; have t5 := hrYc.2; have t6 := hrec.1
        rw [show part2D.partX.elemTree.size = part2D.pts.card from hsz.1] at t1 t4
        rw [show part2D.partY.elemTree.size = part2D.pts.card from hsz.2] at t2 t5
        dsimp only [a, b, pCand, sc, best'] at t3 t4 t5 t6
        rw [Nat.succ_mul rest.length]; omega
      · obtain ⟨p1, s1, hb1, hs1⟩ := hbest'_ge_old p0 s0 hb
        obtain ⟨p2, s2, hr2, hs2⟩ := hrec.2.2.1 p1 s1 hb1
        exact ⟨p2, s2, hr2, le_trans hs1 hs2⟩
      · rcases hcr' with rfl | hrest
        · obtain ⟨p1, s1, hb1, hs1⟩ := hbest'_ge_cand
          obtain ⟨p2, s2, hr2, hs2⟩ := hrec.2.2.1 p1 s1 hb1
          exact ⟨p2, s2, hr2, le_trans (hsc_eq ▸ hcand_ge q hq) (le_trans hs1 hs2)⟩
        · exact hrec.2.2.2 cr' hrest q hq

end Papers.arxiv_2007_08123
