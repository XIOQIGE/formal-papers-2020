module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallBounds
public import Papers.arxiv_2007_08123.RigidHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall Dynamic Product-of-Ranks Data Structure (Theorem 1, `main.tex:278-296`)

Assembles all six components of Section 5 of David Eppstein's *Dynamic Products of Ranks*
(`arXiv:2007.08123`, `main.tex:278-296`):

1. Two rank-augmented 2-3-4 B-trees on `x`- and `y`-coordinates (`part2D.partX.elemTree` and
   `part2D.partY.elemTree`),
2. Two Lemma 8 (`lem_1d`) 1D partitions with `f2D n = √(n log (n + 2))`,
3. The Lemma 9 (`lem_2d`) 2D grid partition `DynPartition2D`,
4. The per-column nonempty-cell B-tree `colNonempty` and grid-walk structure (`buildGridDataM`,
   `mkGridPartition`, `gridMinWalkM`, `gridMaxWalkM`, Lemma 10 `lem_gridmin` and `lem_gridmax`),
5. The `x`-sorted point list stored in every nonempty cell `CellEntry`, and
6. Per-cell rigid extreme-point structures built deterministically via Lemma 3 (`buildMinRigidM`)
   for minimum and in expected linear time via Lemma 7 (`buildMaxRigidRandM`) for maximum.

## Main definitions
* `DynMinRankProdStruct`, `DynMinRankProdStruct.empty`, `DynMinRankProdStruct.Valid`,
  `DynMinRankProdStruct.updateM`: deterministic `O(√(n log n))` dynamic minimum product-of-ranks
  data structure.
* `RebuiltSeed`, `MaxUpdateSeed`, `DynMaxRankProdStruct`, `DynMaxRankProdStruct.empty`,
  `DynMaxRankProdStruct.Valid`, `DynMaxRankProdStruct.updateRandM`: randomized `O(√(n log n))`
  expected-time dynamic maximum product-of-ranks data structure.

## Main results
* `thm_dynamic_product_of_ranks`: **Theorem 1** (`main.tex:290-296`) — maintains the point
  minimizing the product of ranks in deterministic `O(√(n log n))` worst-case time per update, and
  maintains the point maximizing the product of ranks in `O(√(n log n))` expected time per update
  with unconditional correctness for every random seed.
* `witness_dynamic_min_four_points`, `witness_dynamic_max_four_points`: concrete unconditional
  non-degenerate multi-point witnesses exercising insertions and deletion from `.empty`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 1: Overall Dynamic Minimum and Maximum Data Structures -/

/-- Overall dynamic data structure maintaining the point with **minimum** product of ranks in
deterministic `O(√(n log n))` worst-case time per update (`main.tex:278-296`). -/
structure DynMinRankProdStruct where
  /-- 2D grid partition (`lem_2d`) backed by two rank-augmented 2-3-4 B-trees and two `lem_1d`
  1D partitions with `f2D n = √(n log (n + 2))`. -/
  part2D : DynPartition2D
  /-- Per-cell `x`-sorted point list, rigid rank representative, and `MinRigidStruct`. -/
  cells : BTree PQKey (CellEntry MinRigidStruct)
  /-- Per-column B-tree of nonempty cells indexed by `y`-block `firstKey` (for Lemma 10). -/
  colNonempty : BTree ℕ (BTree ℝ ℕ)

/-- Structural invariant for `DynMinRankProdStruct`. -/
def DynMinRankProdStruct.Valid (st : DynMinRankProdStruct) : Prop :=
  st.part2D.Valid ∧ CellTableValid dsMinSpec st.part2D st.cells st.colNonempty

/-- Empty initial `DynMinRankProdStruct`. -/
def DynMinRankProdStruct.empty : DynMinRankProdStruct :=
  ⟨DynPartition2D.empty, .leaf, .leaf⟩

/-- The empty `DynMinRankProdStruct` satisfies `Valid`. -/
theorem DynMinRankProdStruct.valid_empty : DynMinRankProdStruct.empty.Valid :=
  ⟨DynPartition2D.valid_empty, cellTableValid_empty dsMinSpec⟩

/-- Deterministically build `MinRigidStruct` via Lemma 3 (`buildMinRigidM`) for each rebuilt cell
in a list. -/
noncomputable def buildMinCellsM :
    List (ℕ × ℕ × ℝ × List (Point2D × Point2D)) →
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × MinRigidStruct))
  | [] => pure []
  | (idX, idY, yLo, pairs) :: rest => do
    let ds ← buildMinRigidM pairs
    let tl ← buildMinCellsM rest
    pure ((idX, idY, yLo, pairs, ds) :: tl)

/-- Apply one update `op` to `part2D` via `insertM` or `deleteM`. -/
noncomputable def stepPart2D (part2D : DynPartition2D) (op : UpdateOp) :
    TimeM ℕ (DynPartition2D × List ℕ × List ℕ) :=
  match op with
  | .insert p => part2D.insertM p
  | .delete p => part2D.deleteM p

/-- Post-repartitioning phase for `DynMinRankProdStruct`: rebuilds touched cells via Lemma 3,
inserts them into `(cells, colNonempty)`, and runs the Lemma 10 minimum grid walk. -/
noncomputable def minPostRepartM (part2D' : DynPartition2D)
    (cellsClean : BTree PQKey (CellEntry MinRigidStruct))
    (colClean : BTree ℕ (BTree ℝ ℕ))
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) :
    TimeM ℕ (DynMinRankProdStruct × Option Point2D) := do
  let built ← buildMinCellsM rebuilt
  let (cells', col') ← insertBuiltCellsM built cellsClean colClean
  let st' : DynMinRankProdStruct := ⟨part2D', cells', col'⟩
  @dite _ (part2D'.Valid ∧ CellTableValid dsMinSpec part2D' cells' col' ∧
      part2D'.pts.Nonempty) (Classical.propDecidable _)
    (fun hG ↦ do
      let (xArr, yArr, _extArr) ← buildGridDataM part2D' col'
      let G := mkGridPartition hG.1 hG.2.1 hG.2.2
      let walk ← gridMinWalkM G
      let best? ← evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
        part2D' cells' xArr yArr walk none
      pure (st', best?.map Prod.fst))
    (fun _ ↦ pure (st', none))

/-- Perform one dynamic update (`insert` or `delete`) on `DynMinRankProdStruct` and return the
updated structure together with the point minimizing the product of ranks (or `none` if empty). -/
noncomputable def DynMinRankProdStruct.updateM (op : UpdateOp) (st : DynMinRankProdStruct) :
    TimeM ℕ (DynMinRankProdStruct × Option Point2D) := do
  let (part2D', tx, ty) ← stepPart2D st.part2D op
  let (cellsClean, colClean, rebuilt) ←
    repartitionPrepareM op st.part2D part2D' tx ty st.cells st.colNonempty
  minPostRepartM part2D' cellsClean colClean rebuilt

/-- Product probability space of independent uniform random permutations (one per rebuilt cell's
maximal chain, as used by Chew's randomized incremental hull in Lemma 7). -/
abbrev RebuiltSeed (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) : Type :=
  (i : Fin rebuilt.length) → Equiv.Perm (Fin (maximalPairScanM rebuilt[i].2.2.2).ret.1.size)

/-- Build `MaxRigidStruct` via Lemma 7 (`buildMaxRigidRandM`) for the first `k` rebuilt cells using
the corresponding component of `ω`. -/
noncomputable def buildMaxCellsRandAuxM
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) (ω : RebuiltSeed rebuilt) :
    (k : ℕ) → k ≤ rebuilt.length →
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × MaxRigidStruct))
  | 0, _ => pure []
  | k + 1, hk => do
    let tl ← buildMaxCellsRandAuxM rebuilt ω k (Nat.le_of_succ_le hk)
    let item := rebuilt[k]'(Nat.lt_of_succ_le hk)
    let ds ← buildMaxRigidRandM item.2.2.2 (ω ⟨k, Nat.lt_of_succ_le hk⟩)
    pure ((item.1, item.2.1, item.2.2.1, item.2.2.2, ds) :: tl)

/-- Build `MaxRigidStruct` via Lemma 7 (`buildMaxRigidRandM`) for every rebuilt cell in `rebuilt`.
-/
noncomputable def buildMaxCellsRandM
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))) (ω : RebuiltSeed rebuilt) :
    TimeM ℕ (List (ℕ × ℕ × ℝ × List (Point2D × Point2D) × MaxRigidStruct)) :=
  buildMaxCellsRandAuxM rebuilt ω rebuilt.length le_rfl

/-- Overall dynamic data structure maintaining the point with **maximum** product of ranks in
`O(√(n log n))` expected time per update (`main.tex:278-296`). -/
structure DynMaxRankProdStruct where
  /-- 2D grid partition (`lem_2d`) backed by two rank-augmented 2-3-4 B-trees and two `lem_1d`
  1D partitions with `f2D n = √(n log (n + 2))`. -/
  part2D : DynPartition2D
  /-- Per-cell `x`-sorted point list, rigid rank representative, and `MaxRigidStruct`. -/
  cells : BTree PQKey (CellEntry MaxRigidStruct)
  /-- Per-column B-tree of nonempty cells indexed by `y`-block `firstKey` (for Lemma 10 dual). -/
  colNonempty : BTree ℕ (BTree ℝ ℕ)

/-- Structural invariant for `DynMaxRankProdStruct`. -/
def DynMaxRankProdStruct.Valid (st : DynMaxRankProdStruct) : Prop :=
  st.part2D.Valid ∧ CellTableValid dsMaxSpec st.part2D st.cells st.colNonempty

/-- Empty initial `DynMaxRankProdStruct`. -/
def DynMaxRankProdStruct.empty : DynMaxRankProdStruct :=
  ⟨DynPartition2D.empty, .leaf, .leaf⟩

/-- The empty `DynMaxRankProdStruct` satisfies `Valid`. -/
theorem DynMaxRankProdStruct.valid_empty : DynMaxRankProdStruct.empty.Valid :=
  ⟨DynPartition2D.valid_empty, cellTableValid_empty dsMaxSpec⟩

/-- Deterministic list of cells requiring rebuild when updating `st` by `op`. -/
noncomputable def DynMaxRankProdStruct.rebuiltCells (st : DynMaxRankProdStruct)
    (op : UpdateOp) : List (ℕ × ℕ × ℝ × List (Point2D × Point2D)) :=
  let (part2D', tx, ty) := (stepPart2D st.part2D op).ret
  (repartitionPrepareM op st.part2D part2D' tx ty st.cells st.colNonempty).ret.2.2

/-- Canonical finite uniform random seed space for a randomized update `(st, op)` on
`DynMaxRankProdStruct`: one independent uniform permutation per rebuilt cell's maximal chain. -/
abbrev MaxUpdateSeed (st : DynMaxRankProdStruct) (op : UpdateOp) : Type :=
  RebuiltSeed (st.rebuiltCells op)

/-- Post-repartitioning phase for `DynMaxRankProdStruct`: rebuilds touched cells via Lemma 7 using
seed `ω`, inserts them into `(cells, colNonempty)`, and runs the Lemma 10 dual maximum walk. -/
noncomputable def maxPostRepartM (part2D' : DynPartition2D)
    (cellsClean : BTree PQKey (CellEntry MaxRigidStruct))
    (colClean : BTree ℕ (BTree ℝ ℕ))
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
    (ω : RebuiltSeed rebuilt) :
    TimeM ℕ (DynMaxRankProdStruct × Option Point2D) := do
  let built ← buildMaxCellsRandM rebuilt ω
  let (cells', col') ← insertBuiltCellsM built cellsClean colClean
  let st' : DynMaxRankProdStruct := ⟨part2D', cells', col'⟩
  @dite _ (part2D'.Valid ∧ CellTableValid dsMaxSpec part2D' cells' col' ∧
      part2D'.pts.Nonempty) (Classical.propDecidable _)
    (fun hG ↦ do
      let (xArr, yArr, _extArr) ← buildGridDataM part2D' col'
      let G := mkGridPartition hG.1 hG.2.1 hG.2.2
      let walk ← gridMaxWalkM G
      let best? ← evalWalkCellsM queryMaxRigidM (fun s1 s2 ↦ decide (s2 < s1))
        part2D' cells' xArr yArr walk none
      pure (st', best?.map Prod.fst))
    (fun _ ↦ pure (st', none))

/-- Perform one randomized dynamic update (`insert` or `delete`) on `DynMaxRankProdStruct` with
seed `ω : MaxUpdateSeed st op` and return the updated structure together with the point maximizing
the product of ranks (or `none` if empty). -/
noncomputable def DynMaxRankProdStruct.updateRandM (op : UpdateOp) (st : DynMaxRankProdStruct)
    (ω : MaxUpdateSeed st op) :
    TimeM ℕ (DynMaxRankProdStruct × Option Point2D) := do
  let (part2D', tx, ty) ← stepPart2D st.part2D op
  let (cellsClean, colClean, rebuilt) ←
    repartitionPrepareM op st.part2D part2D' tx ty st.cells st.colNonempty
  @dite _ (rebuilt = st.rebuiltCells op) (Classical.propDecidable _)
    (fun _ ↦ maxPostRepartM part2D' cellsClean colClean (st.rebuiltCells op) ω)
    (fun _ ↦ pure (st, none))

/-! ### Section 2: Rebuilt-Cell Builder & Repartitioning Helpers -/

private theorem buildMinCellsM_spec {part2D' : DynPartition2D} :
    ∀ (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))),
      (∀ it ∈ rebuilt, RebuiltItemValid part2D' it) →
      let built := (buildMinCellsM rebuilt).ret
      (buildMinCellsM rebuilt).time ≤
        2000020 * (rebuilt.map (fun it ↦ it.2.2.2.length)).sum + 5 * rebuilt.length ∧
      built.length = rebuilt.length ∧
      (∀ it ∈ built, RebuiltItemValid part2D' (it.1, it.2.1, it.2.2.1, it.2.2.2.1) ∧
        dsMinSpec it.2.2.2.1 it.2.2.2.2) ∧
      (∀ idX idY yLo pairs, (idX, idY, yLo, pairs) ∈ rebuilt →
        ∃ ds, (idX, idY, yLo, pairs, ds) ∈ built) := by
  intro rebuilt; induction rebuilt with
  | nil =>
    intro _; simp [buildMinCellsM]
  | cons item rest ih =>
    obtain ⟨idX, idY, yLo, pairs⟩ := item
    intro hall
    have hrev := hall (idX, idY, yLo, pairs) List.mem_cons_self
    have hbm := buildMinRigidM_spec pairs hrev.2.2.1 (rebuiltItemValid_pairwise_rank hrev)
    have hrec := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    simp only [buildMinCellsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero, List.length_cons, List.map_cons, List.sum_cons, List.mem_cons]
    refine ⟨by have t1 := hbm.1; have t2 := hrec.1; omega, by omega, ?_, ?_⟩
    · intro it hit
      rcases hit with rfl | hrest
      · exact ⟨hrev, hbm.2⟩
      · exact hrec.2.2.1 it hrest
    · intro x y yl ps hmem
      rcases hmem with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact ⟨(buildMinRigidM ps).ret, Or.inl rfl⟩
      · obtain ⟨ds, hds⟩ := hrec.2.2.2 x y yl ps hrest
        exact ⟨ds, Or.inr hds⟩

private theorem buildMaxCellsRandAuxM_spec {part2D' : DynPartition2D}
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
    (hall : ∀ it ∈ rebuilt, RebuiltItemValid part2D' it)
    (ω : RebuiltSeed rebuilt) :
    ∀ (k : ℕ) (hk : k ≤ rebuilt.length),
      let built := (buildMaxCellsRandAuxM rebuilt ω k hk).ret
      (buildMaxCellsRandAuxM rebuilt ω k hk).time =
        ∑ i : Fin k, (buildMaxRigidRandM (rebuilt[i.1]'(Nat.lt_of_lt_of_le i.2 hk)).2.2.2
          (ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).time ∧
      built.length = k ∧
      (∀ it ∈ built, RebuiltItemValid part2D' (it.1, it.2.1, it.2.2.1, it.2.2.2.1) ∧
        dsMaxSpec it.2.2.2.1 it.2.2.2.2) ∧
      (∀ i (hi : i < k),
        let item := rebuilt[i]'(Nat.lt_of_lt_of_le hi hk)
        ∃ ds, (item.1, item.2.1, item.2.2.1, item.2.2.2, ds) ∈ built) := by
  intro k; induction k with
  | zero =>
    intro _; simp [buildMaxCellsRandAuxM]
  | succ k ih =>
    intro hk
    have hk' : k < rebuilt.length := Nat.lt_of_succ_le hk
    have hrec := ih (Nat.le_of_succ_le hk)
    set item := rebuilt[k]'hk'
    have hrev := hall item (List.getElem_mem hk')
    have hbm := (buildMaxRigidRandM_spec hrev.2.2.1 (rebuiltItemValid_pairwise_rank hrev)).2
      (ω ⟨k, hk'⟩)
    simp only [buildMaxCellsRandAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
      TimeM.ret_pure, add_zero, List.length_cons, List.mem_cons]
    refine ⟨?_, by omega, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, hrec.1]; rfl
    · intro it hit
      rcases hit with rfl | hrest
      · exact ⟨hrev, hbm⟩
      · exact hrec.2.2.1 it hrest
    · intro i hi
      by_cases hik : i = k
      · subst hik
        exact ⟨(buildMaxRigidRandM item.2.2.2 (ω ⟨i, hk'⟩)).ret, Or.inl rfl⟩
      · obtain ⟨ds, hds⟩ := hrec.2.2.2 i (by omega)
        exact ⟨ds, Or.inr hds⟩

private theorem buildMaxCellsRandM_spec {part2D' : DynPartition2D}
    (rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D)))
    (hall : ∀ it ∈ rebuilt, RebuiltItemValid part2D' it) :
    (∑ ω : RebuiltSeed rebuilt, (buildMaxCellsRandM rebuilt ω).time) ≤
      (50200 * (rebuilt.map (fun it ↦ it.2.2.2.length)).sum + 50100 * rebuilt.length) *
        Fintype.card (RebuiltSeed rebuilt) ∧
    ∀ ω : RebuiltSeed rebuilt,
      let built := (buildMaxCellsRandM rebuilt ω).ret
      built.length = rebuilt.length ∧
      (∀ it ∈ built, RebuiltItemValid part2D' (it.1, it.2.1, it.2.2.1, it.2.2.2.1) ∧
        dsMaxSpec it.2.2.2.1 it.2.2.2.2) ∧
      (∀ idX idY yLo pairs, (idX, idY, yLo, pairs) ∈ rebuilt →
        ∃ ds, (idX, idY, yLo, pairs, ds) ∈ built) := by
  constructor
  · have htime_eq : ∀ ω : RebuiltSeed rebuilt, (buildMaxCellsRandM rebuilt ω).time =
        ∑ i : Fin rebuilt.length, (buildMaxRigidRandM rebuilt[i].2.2.2 (ω i)).time := fun ω ↦
      (buildMaxCellsRandAuxM_spec rebuilt hall ω rebuilt.length le_rfl).1
    have hsum_eq : (∑ ω : RebuiltSeed rebuilt, (buildMaxCellsRandM rebuilt ω).time) =
        ∑ ω : RebuiltSeed rebuilt,
          ∑ i : Fin rebuilt.length, (buildMaxRigidRandM rebuilt[i].2.2.2 (ω i)).time :=
      Finset.sum_congr rfl fun ω _ ↦ htime_eq ω
    rw [hsum_eq]
    have hpi := sum_pi_expectation_le
      (fun i π ↦ (buildMaxRigidRandM rebuilt[i].2.2.2 π).time)
      (fun i ↦ 50200 * rebuilt[i].2.2.2.length + 50100)
      (fun i ↦ by
        have hrev := hall rebuilt[i] (List.getElem_mem i.2)
        exact (buildMaxRigidRandM_spec hrev.2.2.1 (rebuiltItemValid_pairwise_rank hrev)).1)
    have hB_eq : (∑ i : Fin rebuilt.length, (50200 * rebuilt[i].2.2.2.length + 50100)) =
        50200 * (rebuilt.map (fun it ↦ it.2.2.2.length)).sum + 50100 * rebuilt.length := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm rebuilt.length 50100]
      congr 2
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hB_eq] at hpi
    exact hpi
  · intro ω
    have haux := buildMaxCellsRandAuxM_spec rebuilt hall ω rebuilt.length le_rfl
    refine ⟨haux.2.1, haux.2.2.1, fun idX idY yLo pairs hmem ↦ ?_⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨ds, hds⟩ := haux.2.2.2 i hi
    rw [hget] at hds
    exact ⟨ds, hds⟩

private theorem stepPart2D_spec {part2D : DynPartition2D} (h : part2D.Valid) (op : UpdateOp)
    (hvalidOp : ValidUpdateOp part2D.pts op) :
    let updM := stepPart2D part2D op
    let part2D' := updM.ret.1
    let tx := updM.ret.2.1
    let ty := updM.ret.2.2
    let n := max part2D.pts.card 1
    part2D'.Valid ∧ part2D'.pts = applyUpdate part2D.pts op ∧
    part2D'.pts.card ≤ n + 1 ∧ tx.length ≤ 15 ∧ ty.length ≤ 15 ∧
    updM.time ≤ 14800 * (Nat.log 2 (n + 2) + 1) := by
  set n := max part2D.pts.card 1
  have hcard_le : part2D.pts.card ≤ n := le_max_left _ _
  have hlog : Nat.log 2 (part2D.pts.card + 2) ≤ Nat.log 2 (n + 2) :=
    Nat.log_mono_right (by omega)
  cases op with
  | insert p =>
    dsimp only [stepPart2D]
    have hi := DynPartition2D.insertM_spec h hvalidOp.1 hvalidOp.2
    have hpts : (part2D.insertM p).ret.1.pts = applyUpdate part2D.pts (.insert p) := by
      rw [hi.2.1]; ext z
      exact Finset.mem_insert.trans (mem_applyUpdate_insert part2D.pts p z).symm
    have hcard' : (part2D.insertM p).ret.1.pts.card ≤ n + 1 := by
      rw [hi.2.1]; have := Finset.card_insert_le p part2D.pts; omega
    exact ⟨hi.1, hpts, hcard', hi.2.2.1, hi.2.2.2.1, by
      have h1 := hi.2.2.2.2.2; change (part2D.insertM p).time ≤ _; omega⟩
  | delete p =>
    dsimp only [stepPart2D]
    have hd := DynPartition2D.deleteM_spec h hvalidOp
    have hpts : (part2D.deleteM p).ret.1.pts = applyUpdate part2D.pts (.delete p) := by
      rw [hd.2.1]; ext z
      exact Finset.mem_erase.trans (mem_applyUpdate_delete part2D.pts p z).symm
    have hcard' : (part2D.deleteM p).ret.1.pts.card ≤ n + 1 := by
      rw [hd.2.1]; have := Finset.card_erase_le (s := part2D.pts) (a := p); omega
    exact ⟨hd.1, hpts, hcard', hd.2.2.1, hd.2.2.2.1, by
      have h1 := hd.2.2.2.2.2; change (part2D.deleteM p).time ≤ _; omega⟩

private theorem repart_spec_updM {DS : Type} {dsSpec : List (Point2D × Point2D) → DS → Prop}
    {part2D : DynPartition2D} {cells : BTree PQKey (CellEntry DS)}
    {colNonempty : BTree ℕ (BTree ℝ ℕ)}
    (h : part2D.Valid) (ht : CellTableValid dsSpec part2D cells colNonempty)
    (op : UpdateOp) (hvalidOp : ValidUpdateOp part2D.pts op) :
    let updM := stepPart2D part2D op
    let part2D' := updM.ret.1
    let tx := updM.ret.2.1
    let ty := updM.ret.2.2
    let replacedOld : Finset (ℕ × ℕ) :=
      (tx.toFinset ×ˢ part2D.partY.activeIds.toFinset) ∪
      (part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)
    let res := repartitionPrepareM op part2D part2D' tx ty cells colNonempty
    let cellsClean := res.ret.1
    let colClean := res.ret.2.1
    let rebuilt := res.ret.2.2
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
  cases op with
  | insert p => exact repartitionPrepareM_spec h ht (.insert p) hvalidOp
  | delete p => exact repartitionPrepareM_spec h ht (.delete p) hvalidOp

private theorem replacedNew_card_le_30 {part2D' : DynPartition2D} {tx ty : List ℕ} {n : ℕ}
    (h' : part2D'.Valid) (hcard' : part2D'.pts.card ≤ n + 1)
    (htx : tx.length ≤ 15) (hty : ty.length ≤ 15) :
    ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
      (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card ≤ 30 * (n + 1) := by
  classical
  have hsz' := DynPartition2D.sizes_eq_card h'
  have hax' : part2D'.partX.activeIds.toFinset.card ≤ n + 1 := by
    have h1 : part2D'.partX.blockTree.size ≤ part2D'.partX.elemTree.size :=
      h'.2.1.1.blockCount_le_size
    have h2 : part2D'.partX.elemTree.size = part2D'.pts.card := hsz'.1
    have h3 : part2D'.partX.activeIds.length = part2D'.partX.blockTree.size := by
      simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
    exact (List.toFinset_card_le _).trans (by omega)
  have hay' : part2D'.partY.activeIds.toFinset.card ≤ n + 1 := by
    have h1 : part2D'.partY.blockTree.size ≤ part2D'.partY.elemTree.size :=
      h'.2.2.1.1.blockCount_le_size
    have h2 : part2D'.partY.elemTree.size = part2D'.pts.card := hsz'.2
    have h3 : part2D'.partY.activeIds.length = part2D'.partY.blockTree.size := by
      simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
    exact (List.toFinset_card_le _).trans (by omega)
  have htx_c : tx.toFinset.card ≤ 15 := (List.toFinset_card_le tx).trans htx
  have hty_c : ty.toFinset.card ≤ 15 := (List.toFinset_card_le ty).trans hty
  calc _ ≤ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset).card +
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset).card := Finset.card_union_le _ _
    _ = tx.toFinset.card * part2D'.partY.activeIds.toFinset.card +
        part2D'.partX.activeIds.toFinset.card * ty.toFinset.card := by
      rw [Finset.card_product, Finset.card_product]
    _ ≤ 15 * (n + 1) + (n + 1) * 15 := by nlinarith
    _ = 30 * (n + 1) := by ring

/-! ### Section 3: Theorem 1 — Minimum & Maximum Sub-proofs and Main Theorem -/

private theorem thm_dynamic_min_rank_prod :
    ∃ C_min : ℝ, 0 < C_min ∧
    ∀ (st : DynMinRankProdStruct) (op : UpdateOp),
      st.Valid → ValidUpdateOp st.part2D.pts op →
      let n : ℕ := max st.part2D.pts.card 1
      let (st', ans) := (st.updateM op).ret
      st'.Valid ∧
      st'.part2D.pts = applyUpdate st.part2D.pts op ∧
      (ans = none ↔ st'.part2D.pts = ∅) ∧
      (st'.part2D.pts.Nonempty →
        ∃ pMin ∈ st'.part2D.pts, ans = some pMin ∧
          ∀ q ∈ st'.part2D.pts, rankProduct st'.part2D.pts pMin ≤ rankProduct st'.part2D.pts q) ∧
      ((st.updateM op).time : ℝ) ≤
        C_min * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  classical
  obtain ⟨K_blk, K_cnt, K_sz, hKblk, hKcnt, hKsz, h2d_uni⟩ := lem2d_unified_bounds
  set C_min : ℝ := 500000 * K_blk + 10000 * K_cnt + 2001000 * K_sz + 500000
  refine ⟨C_min, by positivity, ?_⟩
  intro st op hst hvalidOp
  obtain ⟨h, ht⟩ := hst
  set n : ℕ := max st.part2D.pts.card 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hcard_le_n : st.part2D.pts.card ≤ n := le_max_left _ _
  set L : ℕ := Nat.log 2 (n + 2) + 1
  set sDiv : ℝ := Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1
  set sMul : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))
  have hsDiv_log : sDiv * (L : ℝ) ≤ 12 * sMul := sqrt_div_log_add_one_mul_log_le hn1
  have hsDiv_le : sDiv ≤ 12 * sMul := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hnn : 0 ≤ sDiv := by positivity
    nlinarith only [hsDiv_log, h1, hnn]
  have hone_le : (1 : ℝ) ≤ 2 * sMul := one_le_two_sqrt_mul_log hn1
  have hlog_le : (L : ℝ) ≤ 8 * sMul := by
    have h1 := nat_log2_add_one_le_four_real_log hn1
    have h2 := real_log_le_two_sqrt_mul_log hn1
    linarith
  have h2d0 := h2d_uni st.part2D op h hvalidOp
  obtain ⟨h', hpts', hcard'_le, htx_le, hty_le, hupd_time⟩ := stepPart2D_spec h op hvalidOp
  have hrep := repart_spec_updM h ht op hvalidOp
  set updM := stepPart2D st.part2D op
  set part2D' := updM.ret.1
  set tx := updM.ret.2.1
  set ty := updM.ret.2.2
  have h2d : (st.part2D.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (st.part2D.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (((tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
        (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
        (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (st.part2D.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul ∧
      (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul := by
    cases op <;> exact h2d0
  dsimp only at hrep
  obtain ⟨hrep_t0, hc_wf, hc_sz, hc_val, hc_cov, hcol_wf, hcol_sz, hcol_none, hcol_val, hcol_cov,
    hreb_nd, hreb_val, hreb_cov⟩ := hrep
  set repRes := repartitionPrepareM op st.part2D part2D' tx ty st.cells st.colNonempty
  set cellsClean := repRes.ret.1
  set colClean := repRes.ret.2.1
  set rebuilt := repRes.ret.2.2
  have hbm := buildMinCellsM_spec rebuilt (fun it hit ↦ (hreb_val it hit).2)
  set built := (buildMinCellsM rebuilt).ret
  have hins := insertBuiltCellsM_spec h h' hc_wf hc_sz hc_val hc_cov
    hcol_wf hcol_sz hcol_none hcol_val hcol_cov built hbm.2.2.1
    (fun idX' idY' hxy hact' hne' ↦ by
      obtain ⟨yLo', sub, hmem⟩ := hreb_cov idX' idY' hxy hact' hne'
      obtain ⟨ds, hds⟩ := hbm.2.2.2 idX' idY' yLo' sub hmem
      exact ⟨yLo', sub, ds, hds⟩)
  dsimp only at hins
  set cells' := (insertBuiltCellsM built cellsClean colClean).ret.1
  set col' := (insertBuiltCellsM built cellsClean colClean).ret.2
  have ht' : CellTableValid dsMinSpec part2D' cells' col' := hins.2
  have hreblt := rebuilt_length_and_sum_le hreb_nd hreb_val
  dsimp only at hreblt
  have hreblt_le_30 : rebuilt.length ≤ 30 * (n + 1) :=
    hreblt.1.trans (replacedNew_card_le_30 h' hcard'_le htx_le hty_le)
  have hlog_ins : Nat.log 2 (2 * st.part2D.pts.card + built.length + 2) + 1 ≤ 6 * L := by
    have hle : 2 * st.part2D.pts.card + built.length + 2 ≤ 2 ^ 5 * (n + 2) := by
      rw [hbm.2.1]; omega
    have h1 := (Nat.log_mono_right hle).trans (nat_log2_mul_le (k := 5) (a := n + 2) (by omega))
    omega
  have hphase14 : ((updM.time + repRes.time + (buildMinCellsM rebuilt).time +
      (insertBuiltCellsM built cellsClean colClean).time : ℕ) : ℝ) ≤
      (50000 * K_blk + 5000 * K_cnt + 2001000 * K_sz + 250000) * sMul := by
    have hL_old : Nat.log 2 (st.part2D.pts.card + 2) + 1 ≤ L := by
      have := Nat.log_mono_right (b := 2) (show st.part2D.pts.card + 2 ≤ n + 2 by omega); omega
    have hrep_t : repRes.time ≤
        (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) * (1200 * L + 50) +
        7600 * L + 1000 +
        340 * (∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
          (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (st.part2D.cell c.1 c.2).card) := by
      have hm1 : (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) *
          (1200 * (Nat.log 2 (st.part2D.pts.card + 2) + 1) + 50) ≤
          (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) *
            (1200 * L + 50) := Nat.mul_le_mul_left _ (by omega)
      have hm2 : 7600 * (Nat.log 2 (st.part2D.pts.card + 2) + 1) ≤ 7600 * L :=
        Nat.mul_le_mul_left _ hL_old
      exact le_trans hrep_t0 (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add hm1 hm2) 1000) _)
    have hbm_t : (buildMinCellsM rebuilt).time ≤
        2000025 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (part2D'.cell c.1 c.2).card) := by
      have h1 := hbm.1; have h2 := hreblt.2.1; have h3 := hreblt.2.2
      dsimp only [part2D', tx, ty] at h2 h3 ⊢; omega
    have hins_t : (insertBuiltCellsM built cellsClean colClean).time ≤
        ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) := by
      calc (insertBuiltCellsM built cellsClean colClean).time
          ≤ built.length * (60 * (Nat.log 2 (2 * st.part2D.pts.card + built.length + 2) + 1)) :=
            hins.1
        _ ≤ built.length * (360 * L) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
            (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) :=
            Nat.mul_le_mul_right _ (by rw [hbm.2.1]; exact hreblt.1)
    have htot_nat : updM.time + repRes.time + (buildMinCellsM rebuilt).time +
        (insertBuiltCellsM built cellsClean colClean).time ≤
        (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) * (1200 * L + 50) +
        22400 * L + 1000 +
        340 * (∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
          (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (st.part2D.cell c.1 c.2).card) +
        2000025 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (part2D'.cell c.1 c.2).card) +
        ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) := by
      have hu : updM.time ≤ 14800 * L := hupd_time
      omega
    have htot_r : ((updM.time + repRes.time + (buildMinCellsM rebuilt).time +
        (insertBuiltCellsM built cellsClean colClean).time : ℕ) : ℝ) ≤
        ((st.part2D.partX.blocks.length : ℝ) + (st.part2D.partY.blocks.length : ℝ) + 1) *
          (1200 * (L : ℝ) + 50) + 22400 * (L : ℝ) + 1000 +
        340 * ((∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
          (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (st.part2D.cell c.1 c.2).card : ℕ) : ℝ) +
        2000025 * ((∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (part2D'.cell c.1 c.2).card : ℕ) : ℝ) +
        (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) * (360 * (L : ℝ)) := by
      exact_mod_cast htot_nat
    have hterm1 : ((st.part2D.partX.blocks.length : ℝ) + (st.part2D.partY.blocks.length : ℝ) + 1) *
        (1200 * (L : ℝ) + 50) ≤ (2 * K_blk * sDiv + 1) * (1200 * (L : ℝ) + 50) :=
      mul_le_mul_of_nonneg_right (by linarith [h2d.1, h2d.2.1]) (by positivity)
    have hterm2 : (2 * K_blk * sDiv + 1) * (1200 * (L : ℝ) + 50) ≤
        (50000 * K_blk + 10000) * sMul := by
      nlinarith only [hsDiv_log, hsDiv_le, hone_le, hlog_le, hKblk]
    have hterm3 : (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) * (360 * (L : ℝ)) ≤
        5000 * K_cnt * sMul := by
      have h1 := mul_le_mul_of_nonneg_right h2d.2.2.2.2.2.2.1
        (by positivity : (0 : ℝ) ≤ 360 * (L : ℝ))
      nlinarith only [h1, hsDiv_log, hKcnt]
    have h2d_sz1 := h2d.2.2.2.2.2.1
    have h2d_sz2 := h2d.2.2.2.2.2.2.2
    nlinarith only [htot_r, hterm1, hterm2, hterm3, h2d_sz1, h2d_sz2, hlog_le, hone_le]
  -- Unfold `updateM` into `minPostRepartM`
  simp only [DynMinRankProdStruct.updateM, minPostRepartM, TimeM.ret_bind, TimeM.time_bind]
  split_ifs with hG
  · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    have hne' : part2D'.pts.Nonempty := hG.2.2
    have hgd := buildGridDataM_spec hG.1 hG.2.1 hG.2.2
    dsimp only at hgd
    set G := mkGridPartition hG.1 hG.2.1 hG.2.2
    set xArr := (buildGridDataM part2D' col').ret.1
    set yArr := (buildGridDataM part2D' col').ret.2.1
    have hgw := lem_gridmin G
    set walk := (gridMinWalkM G).ret
    have hq_min : ∀ pairs ds, dsMinSpec pairs ds → pairs.length ≤ part2D'.pts.card →
        ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
          (queryMinRigidM ds a b).time ≤ 12 * Nat.log 2 part2D'.pts.card + 12 ∧
          ∃ rStar : Point2D, ((queryMinRigidM ds a b).ret, rStar) ∈ pairs ∧
            ∀ pr ∈ pairs, shiftedProduct a b rStar ≤ shiftedProduct a b pr.2 := by
      intro pairs ds hds hlen a b hbd
      have h1 := hds a b hbd
      have hlog := Nat.log_mono_right (b := 2) hlen
      exact ⟨by omega, h1.2⟩
    have hev := evalWalkCellsM_min_spec hG.1 hG.2.1 hq_min hgd.2.1 hgd.2.2.1
      hgd.2.2.2.2.1 hgd.2.2.2.2.2.1 walk none (fun _ _ h0 ↦ by simp at h0)
    dsimp only at hev
    obtain ⟨p0, hp0, hp0_min⟩ := exists_min_nat_finset (rankProduct part2D'.pts) hne'
    have hp0_minimal : IsMinimal (G.allPoints : Set Point2D) p0 := by
      rw [hgd.2.2.2.2.2.2.1]
      exact isMinimal_of_rankProduct_min h'.1 hp0 hp0_min
    obtain ⟨cell, hcell_walk, hp0_cell⟩ := hgw.2.2 p0 hp0_minimal
    have hp0_cell' : p0 ∈ part2D'.cell (part2D'.partX.blocks[cell.1.1]'(hgd.2.2.2.2.1 ▸
        cell.1.2)).2 (part2D'.partY.blocks[cell.2.1]'(hgd.2.2.2.2.2.1 ▸ cell.2.2)).2 := by
      have hcp := hgd.2.2.2.2.2.2.2 cell.1 cell.2
      change p0 ∈ (mkGridPartition hG.1 hG.2.1 hG.2.2).cellPoints cell.1 cell.2 at hp0_cell
      rw [hcp] at hp0_cell; exact hp0_cell
    obtain ⟨pMin, sMin, hbest_eq, hsMin_le⟩ := hev.2.2.2 cell hcell_walk p0 hp0_cell'
    have hpMin_spec := hev.2.1 pMin sMin hbest_eq
    refine ⟨⟨h', ht'⟩, hpts', ?_, ?_, ?_⟩
    · constructor
      · intro hnone; rw [hbest_eq] at hnone; simp at hnone
      · intro hemp; exfalso; exact Finset.not_nonempty_empty (hemp ▸ hne')
    · intro _
      refine ⟨pMin, hpMin_spec.1, by rw [hbest_eq]; rfl, fun q hq ↦ ?_⟩
      rw [← hpMin_spec.2]
      exact le_trans hsMin_le (hp0_min q hq)
    · have hL'_le : Nat.log 2 ((stepPart2D st.part2D op).ret.1.pts.card + 1) + 1 ≤ L := by
        have h1 : (stepPart2D st.part2D op).ret.1.pts.card + 1 ≤ n + 2 := by
          change part2D'.pts.card + 1 ≤ n + 2; omega
        have := Nat.log_mono_right (b := 2) h1; omega
      have hL'0 : Nat.log 2 part2D'.pts.card ≤ L := by
        have := Nat.log_mono_right (b := 2) (show part2D'.pts.card ≤ n + 2 by omega); omega
      have hlines_le : G.numLines + 1 ≤
          part2D'.partX.blocks.length + part2D'.partY.blocks.length := by
        simp only [GridPartition.numLines_eq]
        have h1 : 0 < G.numCols := G.hCols
        have h2 : 0 < G.numRows := G.hRows
        have hc : G.numCols = part2D'.partX.blocks.length := hgd.2.2.2.2.1
        have hr : G.numRows = part2D'.partY.blocks.length := hgd.2.2.2.2.2.1
        omega
      have hphase56_nat : (buildGridDataM part2D' col').time + (gridMinWalkM G).time +
          (evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
            part2D' cells' xArr yArr walk none).time ≤
          (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (100 * L + 20) := by
        have t1 : (buildGridDataM part2D' col').time ≤
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (40 * L + 3) :=
          le_trans hgd.1 (Nat.mul_le_mul_left _ (by omega))
        have t2 : (gridMinWalkM G).time ≤
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * 3 := by
          have := hgw.2.1; omega
        have t3 : (evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
            part2D' cells' xArr yArr walk none).time ≤
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (56 * L + 14) := by
          calc _ ≤ walk.length * (44 * (Nat.log 2 ((stepPart2D st.part2D op).ret.1.pts.card + 1) +
            1)
                + (12 * Nat.log 2 part2D'.pts.card + 12) + 1) := hev.1
            _ ≤ (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (56 * L + 14) := by
              rw [hgw.1]
              exact Nat.mul_le_mul hlines_le (by omega)
        have hsum_step : (buildGridDataM part2D' col').time + (gridMinWalkM G).time +
            (evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
              part2D' cells' xArr yArr walk none).time ≤
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (40 * L + 3) +
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * 3 +
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (56 * L + 14) := by
          omega
        have hcoef : 40 * L + 3 + 3 + (56 * L + 14) ≤ 100 * L + 20 := by omega
        calc _ ≤ _ := hsum_step
          _ = (part2D'.partX.blocks.length + part2D'.partY.blocks.length) *
                (40 * L + 3 + 3 + (56 * L + 14)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hcoef
      have hphase56_r : (((buildGridDataM part2D' col').time + (gridMinWalkM G).time +
          (evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
            part2D' cells' xArr yArr walk none).time : ℕ) : ℝ) ≤
          100000 * K_blk * sMul := by
        have h1 : (((buildGridDataM part2D' col').time + (gridMinWalkM G).time +
            (evalWalkCellsM queryMinRigidM (fun s1 s2 ↦ decide (s1 < s2))
              part2D' cells' xArr yArr walk none).time : ℕ) : ℝ) ≤
            ((part2D'.partX.blocks.length : ℝ) + (part2D'.partY.blocks.length : ℝ)) *
              (100 * (L : ℝ) + 20) := by exact_mod_cast hphase56_nat
        have h2 : ((part2D'.partX.blocks.length : ℝ) + (part2D'.partY.blocks.length : ℝ)) *
            (100 * (L : ℝ) + 20) ≤ (2 * K_blk * sDiv) * (100 * (L : ℝ) + 20) :=
          mul_le_mul_of_nonneg_right (by linarith [h2d.2.2.1, h2d.2.2.2.1]) (by positivity)
        nlinarith only [h1, h2, hsDiv_log, hsDiv_le, hKblk]
      have hsMul_nn : 0 ≤ sMul := Real.sqrt_nonneg _
      push_cast at hphase14 hphase56_r ⊢
      nlinarith only [hphase14, hphase56_r, hKblk, hKcnt, hKsz, hsMul_nn]
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    have hne' : ¬part2D'.pts.Nonempty := fun hne ↦ hG ⟨h', ht', hne⟩
    refine ⟨⟨h', ht'⟩, hpts',
      ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp hne', fun _ ↦ trivial⟩,
      fun h0 ↦ (hne' h0).elim, ?_⟩
    have hsMul_nn : 0 ≤ sMul := Real.sqrt_nonneg _
    push_cast at hphase14 ⊢
    nlinarith only [hphase14, hKblk, hKcnt, hKsz, hsMul_nn]

private theorem thm_dynamic_max_rank_prod :
    ∃ C_max : ℝ, 0 < C_max ∧
    ∀ (st : DynMaxRankProdStruct) (op : UpdateOp),
      st.Valid → ValidUpdateOp st.part2D.pts op →
      let n : ℕ := max st.part2D.pts.card 1
      0 < Fintype.card (MaxUpdateSeed st op) ∧
      (∀ ω : MaxUpdateSeed st op,
        let (st', ans) := (st.updateRandM op ω).ret
        st'.Valid ∧
        st'.part2D.pts = applyUpdate st.part2D.pts op ∧
        (ans = none ↔ st'.part2D.pts = ∅) ∧
        (st'.part2D.pts.Nonempty →
          ∃ pMax ∈ st'.part2D.pts, ans = some pMax ∧
            ∀ q ∈ st'.part2D.pts,
              rankProduct st'.part2D.pts q ≤ rankProduct st'.part2D.pts pMax)) ∧
      ((∑ ω : MaxUpdateSeed st op, (st.updateRandM op ω).time : ℕ) : ℝ) ≤
        C_max * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) *
          (Fintype.card (MaxUpdateSeed st op) : ℝ) := by
  classical
  obtain ⟨K_blk, K_cnt, K_sz, hKblk, hKcnt, hKsz, h2d_uni⟩ := lem2d_unified_bounds
  set C_max : ℝ := 500000 * K_blk + 10000 * K_cnt + 110000 * K_sz + 500000
  refine ⟨C_max, by positivity, ?_⟩
  intro st op hst hvalidOp
  obtain ⟨h, ht⟩ := hst
  set n : ℕ := max st.part2D.pts.card 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hcard_le_n : st.part2D.pts.card ≤ n := le_max_left _ _
  set L : ℕ := Nat.log 2 (n + 2) + 1
  set sDiv : ℝ := Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1
  set sMul : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))
  have hsDiv_log : sDiv * (L : ℝ) ≤ 12 * sMul := sqrt_div_log_add_one_mul_log_le hn1
  have hsDiv_le : sDiv ≤ 12 * sMul := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hnn : 0 ≤ sDiv := by positivity
    nlinarith only [hsDiv_log, h1, hnn]
  have hone_le : (1 : ℝ) ≤ 2 * sMul := one_le_two_sqrt_mul_log hn1
  have hlog_le : (L : ℝ) ≤ 8 * sMul := by
    have h1 := nat_log2_add_one_le_four_real_log hn1
    have h2 := real_log_le_two_sqrt_mul_log hn1
    linarith
  have hcard_seed_pos : 0 < Fintype.card (MaxUpdateSeed st op) :=
    Fintype.card_pos_iff.mpr ⟨fun _ ↦ Equiv.refl _⟩
  have h2d0 := h2d_uni st.part2D op h hvalidOp
  obtain ⟨h', hpts', hcard'_le, htx_le, hty_le, hupd_time⟩ := stepPart2D_spec h op hvalidOp
  have hrep := repart_spec_updM h ht op hvalidOp
  set updM := stepPart2D st.part2D op
  set part2D' := updM.ret.1
  set tx := updM.ret.2.1
  set ty := updM.ret.2.2
  have h2d : (st.part2D.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (st.part2D.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (((tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
        (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
        (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (st.part2D.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul ∧
      (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul := by
    cases op <;> exact h2d0
  dsimp only at hrep
  obtain ⟨hrep_t0, hc_wf, hc_sz, hc_val, hc_cov, hcol_wf, hcol_sz, hcol_none, hcol_val, hcol_cov,
    hreb_nd, hreb_val, hreb_cov⟩ := hrep
  set repRes := repartitionPrepareM op st.part2D part2D' tx ty st.cells st.colNonempty
  set cellsClean := repRes.ret.1
  set colClean := repRes.ret.2.1
  set rebuilt := repRes.ret.2.2
  have hreb_eq : rebuilt = st.rebuiltCells op := rfl
  have hbm := buildMaxCellsRandM_spec (st.rebuiltCells op)
    (fun it hit ↦ (hreb_val it (hreb_eq ▸ hit)).2)
  have hreblt := rebuilt_length_and_sum_le hreb_nd hreb_val
  dsimp only at hreblt
  have hreblt_le_30 : rebuilt.length ≤ 30 * (n + 1) :=
    hreblt.1.trans (replacedNew_card_le_30 h' hcard'_le htx_le hty_le)
  set detBound : ℕ :=
    updM.time + repRes.time +
    ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
      (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) +
    (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (440 * L + 1600)
  have hper_seed : ∀ ω : MaxUpdateSeed st op,
      let (st', ans) := (st.updateRandM op ω).ret
      st'.Valid ∧
      st'.part2D.pts = applyUpdate st.part2D.pts op ∧
      (ans = none ↔ st'.part2D.pts = ∅) ∧
      (st'.part2D.pts.Nonempty →
        ∃ pMax ∈ st'.part2D.pts, ans = some pMax ∧
          ∀ q ∈ st'.part2D.pts,
            rankProduct st'.part2D.pts q ≤ rankProduct st'.part2D.pts pMax) ∧
      (st.updateRandM op ω).time ≤
        detBound + (buildMaxCellsRandM (st.rebuiltCells op) ω).time := by
    intro ω
    have hreb_eq' : (repartitionPrepareM op st.part2D (stepPart2D st.part2D op).ret.1
        (stepPart2D st.part2D op).ret.2.1 (stepPart2D st.part2D op).ret.2.2
        st.cells st.colNonempty).ret.2.2 = st.rebuiltCells op := rfl
    simp only [DynMaxRankProdStruct.updateRandM, maxPostRepartM, TimeM.ret_bind, TimeM.time_bind,
      hreb_eq', ↓reduceDIte]
    have hbmω := hbm.2 ω
    set built := (buildMaxCellsRandM (st.rebuiltCells op) ω).ret
    have hins := insertBuiltCellsM_spec h h' hc_wf hc_sz hc_val hc_cov
      hcol_wf hcol_sz hcol_none hcol_val hcol_cov built hbmω.2.1
      (fun idX' idY' hxy hact' hne' ↦ by
        obtain ⟨yLo', sub, hmem⟩ := hreb_cov idX' idY' hxy hact' hne'
        obtain ⟨ds, hds⟩ := hbmω.2.2 idX' idY' yLo' sub (hreb_eq ▸ hmem)
        exact ⟨yLo', sub, ds, hds⟩)
    dsimp only at hins
    set cells' := (insertBuiltCellsM built cellsClean colClean).ret.1
    set col' := (insertBuiltCellsM built cellsClean colClean).ret.2
    have ht' : CellTableValid dsMaxSpec part2D' cells' col' := hins.2
    have hbuilt_len : built.length = rebuilt.length := by rw [hbmω.1, hreb_eq]
    have hlog_ins : Nat.log 2 (2 * st.part2D.pts.card + built.length + 2) + 1 ≤ 6 * L := by
      have hle : 2 * st.part2D.pts.card + built.length + 2 ≤ 2 ^ 5 * (n + 2) := by
        rw [hbuilt_len]; omega
      have h1 := (Nat.log_mono_right hle).trans (nat_log2_mul_le (k := 5) (a := n + 2) (by omega))
      omega
    have hins_t : (insertBuiltCellsM built cellsClean colClean).time ≤
        ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) := by
      calc (insertBuiltCellsM built cellsClean colClean).time
          ≤ built.length * (60 * (Nat.log 2 (2 * st.part2D.pts.card + built.length + 2) + 1)) :=
            hins.1
        _ ≤ built.length * (360 * L) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
            (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) :=
            Nat.mul_le_mul_right _ (by rw [hbuilt_len]; exact hreblt.1)
    split_ifs with hG
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hne' : part2D'.pts.Nonempty := hG.2.2
      have hgd := buildGridDataM_spec hG.1 hG.2.1 hG.2.2
      dsimp only at hgd
      set G := mkGridPartition hG.1 hG.2.1 hG.2.2
      set xArr := (buildGridDataM part2D' col').ret.1
      set yArr := (buildGridDataM part2D' col').ret.2.1
      have hgw := lem_gridmax G
      set walk := (gridMaxWalkM G).ret
      have hq_max : ∀ pairs ds, dsMaxSpec pairs ds → pairs.length ≤ part2D'.pts.card →
          ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
            (queryMaxRigidM ds a b).time ≤ 350 * Nat.log 2 part2D'.pts.card + 1500 ∧
            ∃ rStar : Point2D, ((queryMaxRigidM ds a b).ret, rStar) ∈ pairs ∧
              ∀ pr ∈ pairs, shiftedProduct a b pr.2 ≤ shiftedProduct a b rStar := by
        intro pairs ds hds hlen a b hbd
        have h1 := hds a b hbd
        have hlog := Nat.log_mono_right (b := 2) hlen
        exact ⟨by omega, h1.2⟩
      have hev := evalWalkCellsM_max_spec hG.1 hG.2.1 hq_max hgd.2.1 hgd.2.2.1
        hgd.2.2.2.2.1 hgd.2.2.2.2.2.1 walk none (fun _ _ h0 ↦ by simp at h0)
      dsimp only at hev
      obtain ⟨p0, hp0, hp0_max⟩ := exists_max_nat_finset (rankProduct part2D'.pts) hne'
      have hp0_maximal : IsMaximal (G.allPoints : Set Point2D) p0 := by
        rw [hgd.2.2.2.2.2.2.1]
        exact isMaximal_of_rankProduct_max h'.1 hp0 hp0_max
      obtain ⟨cell, hcell_walk, hp0_cell⟩ := hgw.2.2 p0 hp0_maximal
      have hp0_cell' : p0 ∈ part2D'.cell (part2D'.partX.blocks[cell.1.1]'(hgd.2.2.2.2.1 ▸
          cell.1.2)).2 (part2D'.partY.blocks[cell.2.1]'(hgd.2.2.2.2.2.1 ▸ cell.2.2)).2 := by
        have hcp := hgd.2.2.2.2.2.2.2 cell.1 cell.2
        change p0 ∈ (mkGridPartition hG.1 hG.2.1 hG.2.2).cellPoints cell.1 cell.2 at hp0_cell
        rw [hcp] at hp0_cell; exact hp0_cell
      obtain ⟨pMax, sMax, hbest_eq, hsMax_ge⟩ := hev.2.2.2 cell hcell_walk p0 hp0_cell'
      have hpMax_spec := hev.2.1 pMax sMax hbest_eq
      refine ⟨⟨h', ht'⟩, hpts', ?_, ?_, ?_⟩
      · constructor
        · intro hnone; rw [hbest_eq] at hnone; simp at hnone
        · intro hemp; exfalso; exact Finset.not_nonempty_empty (hemp ▸ hne')
      · intro _
        refine ⟨pMax, hpMax_spec.1, by rw [hbest_eq]; rfl, fun q hq ↦ ?_⟩
        rw [← hpMax_spec.2]
        exact le_trans (hp0_max q hq) hsMax_ge
      · have hL'_le : Nat.log 2 ((stepPart2D st.part2D op).ret.1.pts.card + 1) + 1 ≤ L := by
          have h1 : (stepPart2D st.part2D op).ret.1.pts.card + 1 ≤ n + 2 := by
            change part2D'.pts.card + 1 ≤ n + 2; omega
          have := Nat.log_mono_right (b := 2) h1; omega
        have hL'0 : Nat.log 2 part2D'.pts.card ≤ L := by
          have := Nat.log_mono_right (b := 2) (show part2D'.pts.card ≤ n + 2 by omega); omega
        have hlines_le : G.numLines + 1 ≤
            part2D'.partX.blocks.length + part2D'.partY.blocks.length := by
          simp only [GridPartition.numLines_eq]
          have h1 : 0 < G.numCols := G.hCols
          have h2 : 0 < G.numRows := G.hRows
          have hc : G.numCols = part2D'.partX.blocks.length := hgd.2.2.2.2.1
          have hr : G.numRows = part2D'.partY.blocks.length := hgd.2.2.2.2.2.1
          omega
        have hphase56 : (buildGridDataM part2D' col').time + (gridMaxWalkM G).time +
            (evalWalkCellsM queryMaxRigidM (fun s1 s2 ↦ decide (s2 < s1))
              part2D' cells' xArr yArr walk none).time ≤
            (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (440 * L + 1600) := by
          have t1 : (buildGridDataM part2D' col').time ≤
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (40 * L + 3) :=
            le_trans hgd.1 (Nat.mul_le_mul_left _ (by omega))
          have t2 : (gridMaxWalkM G).time ≤
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * 3 := by
            have := hgw.2.1; omega
          have t3 : (evalWalkCellsM queryMaxRigidM (fun s1 s2 ↦ decide (s2 < s1))
              part2D' cells' xArr yArr walk none).time ≤
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (394 * L + 1501) := by
            calc _ ≤ walk.length *
                  (44 * (Nat.log 2 ((stepPart2D st.part2D op).ret.1.pts.card + 1) + 1) +
                    (350 * Nat.log 2 part2D'.pts.card + 1500) + 1) := hev.1
              _ ≤ (part2D'.partX.blocks.length + part2D'.partY.blocks.length) *
                    (394 * L + 1501) := by
                rw [hgw.1]
                exact Nat.mul_le_mul hlines_le (by omega)
          have hsum_step : (buildGridDataM part2D' col').time + (gridMaxWalkM G).time +
              (evalWalkCellsM queryMaxRigidM (fun s1 s2 ↦ decide (s2 < s1))
                part2D' cells' xArr yArr walk none).time ≤
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (40 * L + 3) +
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * 3 +
              (part2D'.partX.blocks.length + part2D'.partY.blocks.length) *
                (394 * L + 1501) := by omega
          have hcoef : 40 * L + 3 + 3 + (394 * L + 1501) ≤ 440 * L + 1600 := by omega
          calc _ ≤ _ := hsum_step
            _ = (part2D'.partX.blocks.length + part2D'.partY.blocks.length) *
                  (40 * L + 3 + 3 + (394 * L + 1501)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hcoef
        have hgoal_t : updM.time + (repRes.time +
            ((buildMaxCellsRandM (st.rebuiltCells op) ω).time +
              ((insertBuiltCellsM built cellsClean colClean).time +
                ((buildGridDataM part2D' col').time + ((gridMaxWalkM G).time +
                  (evalWalkCellsM queryMaxRigidM (fun s1 s2 ↦ decide (s2 < s1))
                    part2D' cells' xArr yArr walk none).time))))) ≤
            detBound + (buildMaxCellsRandM (st.rebuiltCells op) ω).time := by
          dsimp only [detBound]; omega
        exact hgoal_t
    · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hne' : ¬part2D'.pts.Nonempty := fun hne ↦ hG ⟨h', ht', hne⟩
      refine ⟨⟨h', ht'⟩, hpts',
        ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp hne', fun _ ↦ trivial⟩,
        fun h0 ↦ (hne' h0).elim, ?_⟩
      have hgoal_t : updM.time + (repRes.time +
          ((buildMaxCellsRandM (st.rebuiltCells op) ω).time +
            (insertBuiltCellsM built cellsClean colClean).time)) ≤
          detBound + (buildMaxCellsRandM (st.rebuiltCells op) ω).time := by
        dsimp only [detBound]; omega
      exact hgoal_t
  refine ⟨hcard_seed_pos, fun ω ↦ let h0 := hper_seed ω; ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩, ?_⟩
  have hsum_nat : (∑ ω : MaxUpdateSeed st op, (st.updateRandM op ω).time) ≤
      (detBound + 100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card)) * Fintype.card (MaxUpdateSeed st op) := by
    calc ∑ ω : MaxUpdateSeed st op, (st.updateRandM op ω).time
        ≤ ∑ ω : MaxUpdateSeed st op,
            (detBound + (buildMaxCellsRandM (st.rebuiltCells op) ω).time) :=
          Finset.sum_le_sum fun ω _ ↦ (hper_seed ω).2.2.2.2
      _ = detBound * Fintype.card (MaxUpdateSeed st op) +
            ∑ ω : MaxUpdateSeed st op, (buildMaxCellsRandM (st.rebuiltCells op) ω).time := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ detBound * Fintype.card (MaxUpdateSeed st op) +
            (50200 * ((st.rebuiltCells op).map (fun it ↦ it.2.2.2.length)).sum +
              50100 * (st.rebuiltCells op).length) * Fintype.card (MaxUpdateSeed st op) :=
          Nat.add_le_add_left hbm.1 _
      _ = (detBound + (50200 * ((st.rebuiltCells op).map (fun it ↦ it.2.2.2.length)).sum +
            50100 * (st.rebuiltCells op).length)) * Fintype.card (MaxUpdateSeed st op) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by
          rw [← hreb_eq]
          have h1 := hreblt.2.1; have h2 := hreblt.2.2
          dsimp only [part2D', tx, ty] at h1 h2 ⊢; omega)
  have hL_old : Nat.log 2 (st.part2D.pts.card + 2) + 1 ≤ L := by
    have := Nat.log_mono_right (b := 2) (show st.part2D.pts.card + 2 ≤ n + 2 by omega); omega
  have hrep_t : repRes.time ≤
      (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) * (1200 * L + 50) +
      7600 * L + 1000 +
      340 * (∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
        (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (st.part2D.cell c.1 c.2).card) := by
    have hm1 : (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) *
        (1200 * (Nat.log 2 (st.part2D.pts.card + 2) + 1) + 50) ≤
        (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) *
          (1200 * L + 50) := Nat.mul_le_mul_left _ (by omega)
    have hm2 : 7600 * (Nat.log 2 (st.part2D.pts.card + 2) + 1) ≤ 7600 * L :=
      Nat.mul_le_mul_left _ hL_old
    exact le_trans hrep_t0 (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add hm1 hm2) 1000) _)
  have hcoef_r : ((detBound + 100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
      (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
      (part2D'.cell c.1 c.2).card) : ℕ) : ℝ) ≤ C_max * sMul := by
    have hnat : detBound + 100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card) ≤
        (st.part2D.partX.blocks.length + st.part2D.partY.blocks.length + 1) * (1200 * L + 50) +
        22400 * L + 1000 +
        340 * (∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
          (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (st.part2D.cell c.1 c.2).card) +
        ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card * (360 * L) +
        (part2D'.partX.blocks.length + part2D'.partY.blocks.length) * (440 * L + 1600) +
        100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (part2D'.cell c.1 c.2).card) := by
      have hu : updM.time ≤ 14800 * L := hupd_time
      dsimp only [detBound]; omega
    have hcast : ((detBound + 100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card) : ℕ) : ℝ) ≤
        ((st.part2D.partX.blocks.length : ℝ) + (st.part2D.partY.blocks.length : ℝ) + 1) *
          (1200 * (L : ℝ) + 50) + 22400 * (L : ℝ) + 1000 +
        340 * ((∑ c ∈ (tx.toFinset ×ˢ st.part2D.partY.activeIds.toFinset) ∪
          (st.part2D.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (st.part2D.cell c.1 c.2).card : ℕ) : ℝ) +
        (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) * (360 * (L : ℝ)) +
        ((part2D'.partX.blocks.length : ℝ) + (part2D'.partY.blocks.length : ℝ)) *
          (440 * (L : ℝ) + 1600) +
        100300 * ((∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
          (part2D'.cell c.1 c.2).card : ℕ) : ℝ) := by exact_mod_cast hnat
    have ht1 : ((st.part2D.partX.blocks.length : ℝ) + (st.part2D.partY.blocks.length : ℝ) + 1) *
        (1200 * (L : ℝ) + 50) ≤ (50000 * K_blk + 10000) * sMul := by
      have h1 := mul_le_mul_of_nonneg_right
        (show (st.part2D.partX.blocks.length : ℝ) + (st.part2D.partY.blocks.length : ℝ) + 1 ≤
          2 * K_blk * sDiv + 1 by linarith [h2d.1, h2d.2.1])
        (by positivity : (0 : ℝ) ≤ 1200 * (L : ℝ) + 50)
      nlinarith only [h1, hsDiv_log, hsDiv_le, hone_le, hlog_le, hKblk]
    have ht2 : (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) * (360 * (L : ℝ)) ≤
        5000 * K_cnt * sMul := by
      have h1 := mul_le_mul_of_nonneg_right h2d.2.2.2.2.2.2.1
        (by positivity : (0 : ℝ) ≤ 360 * (L : ℝ))
      nlinarith only [h1, hsDiv_log, hKcnt]
    have ht3 : ((part2D'.partX.blocks.length : ℝ) + (part2D'.partY.blocks.length : ℝ)) *
        (440 * (L : ℝ) + 1600) ≤ 100000 * K_blk * sMul := by
      have h1 := mul_le_mul_of_nonneg_right
        (show (part2D'.partX.blocks.length : ℝ) + (part2D'.partY.blocks.length : ℝ) ≤
          2 * K_blk * sDiv by linarith [h2d.2.2.1, h2d.2.2.2.1])
        (by positivity : (0 : ℝ) ≤ 440 * (L : ℝ) + 1600)
      nlinarith only [h1, hsDiv_log, hsDiv_le, hKblk]
    have h2d_sz1 := h2d.2.2.2.2.2.1
    have h2d_sz2 := h2d.2.2.2.2.2.2.2
    have hsMul_nn : 0 ≤ sMul := Real.sqrt_nonneg _
    nlinarith only [hcast, ht1, ht2, ht3, h2d_sz1, h2d_sz2, hlog_le, hone_le,
      hKblk, hKcnt, hKsz, hsMul_nn]
  have hsum_r : ((∑ ω : MaxUpdateSeed st op, (st.updateRandM op ω).time : ℕ) : ℝ) ≤
      ((detBound + 100300 * (∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
        (part2D'.cell c.1 c.2).card) : ℕ) : ℝ) *
      (Fintype.card (MaxUpdateSeed st op) : ℝ) := by exact_mod_cast hsum_nat
  exact le_trans hsum_r (mul_le_mul_of_nonneg_right hcoef_r (Nat.cast_nonneg _))

/-- **Theorem 1 (`main.tex:290-296`)**:
The partitioned dynamic product-of-ranks data structures (`DynMinRankProdStruct` and
`DynMaxRankProdStruct`) maintain a dynamic set of planar points under insertions (with distinct
coordinates) and deletions, starting from `.empty`:
* For the **minimum** product of ranks (`DynMinRankProdStruct.updateM`), every update preserves
  `Valid`, updates the point set to `applyUpdate st.part2D.pts op`, returns `none` iff the new set
  is empty and `some pMin` minimizing `rankProduct` whenever nonempty, in deterministic worst-case
  time `≤ C_min * √(n log (n + 2))` (`O(√(n log n))`, where `n = max st.part2D.pts.card 1`).
* For the **maximum** product of ranks (`DynMaxRankProdStruct.updateRandM`), for EVERY random seed
  `ω : MaxUpdateSeed st op`, the update preserves `Valid`, updates the point set, and returns
  `none` iff empty and `some pMax` maximizing `rankProduct` whenever nonempty, with exact expected
  running time over the uniform distribution on `MaxUpdateSeed st op` bounded by
  `C_max * √(n log (n + 2))` (`O(√(n log n))`). -/
theorem thm_dynamic_product_of_ranks :
    ∃ C_min C_max : ℝ, 0 < C_min ∧ 0 < C_max ∧
    DynMinRankProdStruct.empty.Valid ∧
    DynMaxRankProdStruct.empty.Valid ∧
    (∀ (st : DynMinRankProdStruct) (op : UpdateOp),
      st.Valid → ValidUpdateOp st.part2D.pts op →
      let n : ℕ := max st.part2D.pts.card 1
      let (st', ans) := (st.updateM op).ret
      st'.Valid ∧
      st'.part2D.pts = applyUpdate st.part2D.pts op ∧
      (ans = none ↔ st'.part2D.pts = ∅) ∧
      (st'.part2D.pts.Nonempty →
        ∃ pMin ∈ st'.part2D.pts, ans = some pMin ∧
          ∀ q ∈ st'.part2D.pts, rankProduct st'.part2D.pts pMin ≤ rankProduct st'.part2D.pts q) ∧
      ((st.updateM op).time : ℝ) ≤
        C_min * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))) ∧
    (∀ (st : DynMaxRankProdStruct) (op : UpdateOp),
      st.Valid → ValidUpdateOp st.part2D.pts op →
      let n : ℕ := max st.part2D.pts.card 1
      0 < Fintype.card (MaxUpdateSeed st op) ∧
      (∀ ω : MaxUpdateSeed st op,
        let (st', ans) := (st.updateRandM op ω).ret
        st'.Valid ∧
        st'.part2D.pts = applyUpdate st.part2D.pts op ∧
        (ans = none ↔ st'.part2D.pts = ∅) ∧
        (st'.part2D.pts.Nonempty →
          ∃ pMax ∈ st'.part2D.pts, ans = some pMax ∧
            ∀ q ∈ st'.part2D.pts,
              rankProduct st'.part2D.pts q ≤ rankProduct st'.part2D.pts pMax)) ∧
      ((∑ ω : MaxUpdateSeed st op, (st.updateRandM op ω).time : ℕ) : ℝ) ≤
        C_max * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) *
          (Fintype.card (MaxUpdateSeed st op) : ℝ)) := by
  obtain ⟨C_min, hCmin, hmin⟩ := thm_dynamic_min_rank_prod
  obtain ⟨C_max, hCmax, hmax⟩ := thm_dynamic_max_rank_prod
  exact ⟨C_min, C_max, hCmin, hCmax,
    DynMinRankProdStruct.valid_empty, DynMaxRankProdStruct.valid_empty, hmin, hmax⟩

/-! ### Section 4: Concrete Non-Degenerate Multi-Point Witnesses -/

private theorem min_step_exists {st : DynMinRankProdStruct} {op : UpdateOp}
    (hst : st.Valid) (hop : ValidUpdateOp st.part2D.pts op) :
    ∃ st' : DynMinRankProdStruct,
      st'.Valid ∧ st'.part2D.pts = applyUpdate st.part2D.pts op ∧
      (st'.part2D.pts.Nonempty →
        ∃ pMin ∈ st'.part2D.pts,
          ∀ q ∈ st'.part2D.pts, rankProduct st'.part2D.pts pMin ≤
            rankProduct st'.part2D.pts q) := by
  obtain ⟨_, _, _, _, _, _, hmin, _⟩ := thm_dynamic_product_of_ranks
  have h1 := hmin st op hst hop
  refine ⟨(st.updateM op).ret.1, h1.1, h1.2.1, fun hne ↦ ?_⟩
  obtain ⟨pMin, hp, _, hopt⟩ := h1.2.2.2.1 hne
  exact ⟨pMin, hp, hopt⟩

private theorem max_step_exists {st : DynMaxRankProdStruct} {op : UpdateOp}
    (hst : st.Valid) (hop : ValidUpdateOp st.part2D.pts op) :
    ∃ st' : DynMaxRankProdStruct,
      st'.Valid ∧ st'.part2D.pts = applyUpdate st.part2D.pts op ∧
      (st'.part2D.pts.Nonempty →
        ∃ pMax ∈ st'.part2D.pts,
          ∀ q ∈ st'.part2D.pts, rankProduct st'.part2D.pts q ≤
            rankProduct st'.part2D.pts pMax) := by
  obtain ⟨_, _, _, _, _, _, _, hmax⟩ := thm_dynamic_product_of_ranks
  have h1 := (hmax st op hst hop).2.1 (fun _ ↦ Equiv.refl _)
  refine ⟨(st.updateRandM op (fun _ ↦ Equiv.refl _)).ret.1, h1.1, h1.2.1, fun hne ↦ ?_⟩
  obtain ⟨pMax, hp, _, hopt⟩ := h1.2.2.2 hne
  exact ⟨pMax, hp, hopt⟩

/-- Unconditional concrete 4-point non-degenerate witness for `DynMinRankProdStruct` and
`thm_dynamic_product_of_ranks`: inserts `{(1,4), (2,2), (3,3), (4,1)}` sequentially from
`.empty` and deletes `(3,3)`, verifying `Valid`, exact point-set tracking, non-vacuity of
`ValidUpdateOp`, and a genuine minimizer `pMin` of `rankProduct` on the resulting 3-point set. -/
theorem witness_dynamic_min_four_points :
    ∃ (st : DynMinRankProdStruct) (pMin : Point2D),
      st.Valid ∧
      st.part2D.pts = ({(1, 4), (2, 2), (4, 1)} : Finset Point2D) ∧
      pMin ∈ st.part2D.pts ∧
      ∀ q ∈ st.part2D.pts, rankProduct st.part2D.pts pMin ≤ rankProduct st.part2D.pts q := by
  classical
  have hemp0 : DynMinRankProdStruct.empty.part2D.pts = ∅ := DynPartition2D.empty_spec.1
  have hv0 : ValidUpdateOp DynMinRankProdStruct.empty.part2D.pts (.insert (1, 4)) := by
    rw [hemp0]; simp [validUpdateOp_iff]
  obtain ⟨st1, hst1, hpts1', _⟩ := min_step_exists DynMinRankProdStruct.valid_empty hv0
  have hpts1 : st1.part2D.pts = {(1, 4)} := by
    rw [hpts1', hemp0]; ext z; simp [mem_applyUpdate_insert]
  have hv1 : ValidUpdateOp st1.part2D.pts (.insert (2, 2)) := by
    rw [hpts1]; simp only [validUpdateOp_iff, Finset.mem_singleton, forall_eq]
    constructor <;> norm_num
  obtain ⟨st2, hst2, hpts2', _⟩ := min_step_exists hst1 hv1
  have hpts2 : st2.part2D.pts = {(1, 4), (2, 2)} := by
    rw [hpts2', hpts1]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv2 : ValidUpdateOp st2.part2D.pts (.insert (3, 3)) := by
    rw [hpts2]; simp only [validUpdateOp_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> (rintro q (rfl | rfl) <;> norm_num)
  obtain ⟨st3, hst3, hpts3', _⟩ := min_step_exists hst2 hv2
  have hpts3 : st3.part2D.pts = {(1, 4), (2, 2), (3, 3)} := by
    rw [hpts3', hpts2]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv3 : ValidUpdateOp st3.part2D.pts (.insert (4, 1)) := by
    rw [hpts3]; simp only [validUpdateOp_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> (rintro q (rfl | rfl | rfl) <;> norm_num)
  obtain ⟨st4, hst4, hpts4', _⟩ := min_step_exists hst3 hv3
  have hpts4 : st4.part2D.pts = {(1, 4), (2, 2), (3, 3), (4, 1)} := by
    rw [hpts4', hpts3]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv4 : ValidUpdateOp st4.part2D.pts (.delete (3, 3)) := by
    rw [hpts4]; simp [validUpdateOp_iff]
  obtain ⟨st5, hst5, hpts5', hopt5⟩ := min_step_exists hst4 hv4
  have hpts5 : st5.part2D.pts = {(1, 4), (2, 2), (4, 1)} := by
    rw [hpts5', hpts4]; ext z
    simp only [mem_applyUpdate_delete, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, Or.inl rfl⟩
      · exact ⟨by norm_num, Or.inr (Or.inl rfl)⟩
      · exact ⟨by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩
  have hne5 : st5.part2D.pts.Nonempty := by rw [hpts5]; exact ⟨(1, 4), by simp⟩
  obtain ⟨pMin, hpMin_mem, hpMin_opt⟩ := hopt5 hne5
  exact ⟨st5, pMin, hst5, hpts5, hpMin_mem, hpMin_opt⟩

/-- Unconditional concrete 4-point non-degenerate witness for `DynMaxRankProdStruct` and
`thm_dynamic_product_of_ranks`: inserts `{(1,4), (2,2), (3,3), (4,1)}` sequentially from
`.empty` and deletes `(3,3)` using the canonical identity seed at each step, verifying `Valid`,
nonempty `MaxUpdateSeed`, exact point-set tracking, and a genuine maximizer `pMax`. -/
theorem witness_dynamic_max_four_points :
    ∃ (st : DynMaxRankProdStruct) (pMax : Point2D),
      st.Valid ∧
      st.part2D.pts = ({(1, 4), (2, 2), (4, 1)} : Finset Point2D) ∧
      pMax ∈ st.part2D.pts ∧
      ∀ q ∈ st.part2D.pts, rankProduct st.part2D.pts q ≤ rankProduct st.part2D.pts pMax := by
  classical
  have hemp0 : DynMaxRankProdStruct.empty.part2D.pts = ∅ := DynPartition2D.empty_spec.1
  have hv0 : ValidUpdateOp DynMaxRankProdStruct.empty.part2D.pts (.insert (1, 4)) := by
    rw [hemp0]; simp [validUpdateOp_iff]
  obtain ⟨st1, hst1, hpts1', _⟩ := max_step_exists DynMaxRankProdStruct.valid_empty hv0
  have hpts1 : st1.part2D.pts = {(1, 4)} := by
    rw [hpts1', hemp0]; ext z; simp [mem_applyUpdate_insert]
  have hv1 : ValidUpdateOp st1.part2D.pts (.insert (2, 2)) := by
    rw [hpts1]; simp only [validUpdateOp_iff, Finset.mem_singleton, forall_eq]
    constructor <;> norm_num
  obtain ⟨st2, hst2, hpts2', _⟩ := max_step_exists hst1 hv1
  have hpts2 : st2.part2D.pts = {(1, 4), (2, 2)} := by
    rw [hpts2', hpts1]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv2 : ValidUpdateOp st2.part2D.pts (.insert (3, 3)) := by
    rw [hpts2]; simp only [validUpdateOp_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> (rintro q (rfl | rfl) <;> norm_num)
  obtain ⟨st3, hst3, hpts3', _⟩ := max_step_exists hst2 hv2
  have hpts3 : st3.part2D.pts = {(1, 4), (2, 2), (3, 3)} := by
    rw [hpts3', hpts2]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv3 : ValidUpdateOp st3.part2D.pts (.insert (4, 1)) := by
    rw [hpts3]; simp only [validUpdateOp_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> (rintro q (rfl | rfl | rfl) <;> norm_num)
  obtain ⟨st4, hst4, hpts4', _⟩ := max_step_exists hst3 hv3
  have hpts4 : st4.part2D.pts = {(1, 4), (2, 2), (3, 3), (4, 1)} := by
    rw [hpts4', hpts3]; ext z
    simp only [mem_applyUpdate_insert, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv4 : ValidUpdateOp st4.part2D.pts (.delete (3, 3)) := by
    rw [hpts4]; simp [validUpdateOp_iff]
  obtain ⟨st5, hst5, hpts5', hopt5⟩ := max_step_exists hst4 hv4
  have hpts5 : st5.part2D.pts = {(1, 4), (2, 2), (4, 1)} := by
    rw [hpts5', hpts4]; ext z
    simp only [mem_applyUpdate_delete, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, Or.inl rfl⟩
      · exact ⟨by norm_num, Or.inr (Or.inl rfl)⟩
      · exact ⟨by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩
  have hne5 : st5.part2D.pts.Nonempty := by rw [hpts5]; exact ⟨(1, 4), by simp⟩
  obtain ⟨pMax, hpMax_mem, hpMax_opt⟩ := hopt5 hne5
  exact ⟨st5, pMax, hst5, hpts5, hpMax_mem, hpMax_opt⟩

end Papers.arxiv_2007_08123
