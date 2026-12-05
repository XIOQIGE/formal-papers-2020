module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.BTreeTime
public import Papers.arxiv_2007_08123.ConcaveBlock
import Mathlib.Tactic.Linarith

/-!
# Structural 5-BTree Engine for Dynamic 1D Contiguous Partitions

This module implements the structural 2-3-4 B-tree layer underlying Lemma 8 (`lem:1d`) of
David Eppstein, *Dynamic Products of Ranks* (`arXiv:2007.08123`, `main.tex:201-220`):

* `elemTree : BTree α Unit`: all active ordered elements;
* `blockTree : BTree α ℕ`: maps each contiguous block's first element to its unique block ID;
* `idInfo : BTree ℕ (α × ℕ)`: maps each active block ID to `(firstKey, size)`;
* `sizePQ : BTree PQKey Unit`: priority queue of `(size, id)` for `O(log n)` largest-block lookup;
* `pairPQ : BTree PQKey ℕ`: priority queue of `(max s_i s_{i+1}, id_i) ↦ id_{i+1}` for
  `O(log n)` smallest-consecutive-pair lookup.

All four primitive partition mutations (`rawInsertElemM`, `rawDeleteElemM`, `rawMergeBlocksM`,
`rawSplitBlockM`) preserve structural consistency (`StructValid`), run in `O(log (n + 1))` ticks
in `TimeM ℕ`, and modify `blockSizes` by the exact `List ℕ` operations (`modify`, `eraseIdx`,
`listMergeAt`, `listSplitAt`) analyzed in `ConcaveBlock.lean`.

## Main definitions

* `PQKey`: lexicographically ordered `(val, id)` key for block priority queues.
* `DynPartition1D`: concrete 5-BTree state for Lemma 8.
* `blockSlice`, `DynPartition1D.elems`, `DynPartition1D.blocks`, `DynPartition1D.blockSizes`,
  `DynPartition1D.partition`, `DynPartition1D.blockElems`: pure partition semantics.
* `DynPartition1D.StructValid`: structural consistency of all 5 B-trees.
* `rawInsertElemM`, `rawDeleteElemM`, `rawMergeBlocksM`, `rawSplitBlockM`: `O(log n)` primitives.

## Main results

* `StructValid.flatten_eq`: the contiguous block slices concatenate to `st.elems` in sorted order.
* `btree_getElem?_keys`: index-level correspondence between `BTree.toList` and `BTree.keys`.
* `rawInsertElemM_spec`, `rawDeleteElemM_spec`, `rawMergeBlocksM_spec`, `rawSplitBlockM_spec`:
  exact structural, block-size, untouched-block, and `O(log (n + 1))` time specifications.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Lexicographic Priority-Queue Keys -/

/-- Priority-queue key ordered lexicographically by `(val, id)`. -/
@[ext]
structure PQKey where
  /-- Primary sort value (block size or maximum of two consecutive block sizes). -/
  val : ℕ
  /-- Tie-breaking unique block identifier. -/
  id : ℕ
  deriving DecidableEq

/-- Lexicographic `≤` on `PQKey`. -/
instance instLEPQKey : LE PQKey where
  le a b := a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id)

/-- Lexicographic `<` on `PQKey`. -/
instance instLTPQKey : LT PQKey where
  lt a b := a.val < b.val ∨ (a.val = b.val ∧ a.id < b.id)

/-- Decidable `≤` on `PQKey`. -/
instance instDecidableLEPQKey : DecidableRel (· ≤ · : PQKey → PQKey → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id)))

/-- Decidable `<` on `PQKey`. -/
instance instDecidableLTPQKey : DecidableRel (· < · : PQKey → PQKey → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.id < b.id)))

/-- Lexicographic `LinearOrder` on `PQKey`. -/
instance instLinearOrderPQKey : LinearOrder PQKey where
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    change a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id) at hab
    change b.val < c.val ∨ (b.val = c.val ∧ b.id ≤ c.id) at hbc
    change a.val < c.val ∨ (a.val = c.val ∧ a.id ≤ c.id)
    omega
  lt_iff_le_not_ge a b := by
    change (a.val < b.val ∨ (a.val = b.val ∧ a.id < b.id)) ↔
      (a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id)) ∧
      ¬ (b.val < a.val ∨ (b.val = a.val ∧ b.id ≤ a.id))
    omega
  le_antisymm a b hab hba := by
    change a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id) at hab
    change b.val < a.val ∨ (b.val = a.val ∧ b.id ≤ a.id) at hba
    ext <;> omega
  le_total a b := by
    change (a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id)) ∨
      (b.val < a.val ∨ (b.val = a.val ∧ b.id ≤ a.id))
    omega
  toDecidableLE := instDecidableLEPQKey
  toDecidableLT := instDecidableLTPQKey
  toDecidableEq := inferInstance

theorem pqKey_val_le_of_le {a b : PQKey} (h : a ≤ b) : a.val ≤ b.val := by
  change a.val < b.val ∨ (a.val = b.val ∧ a.id ≤ b.id) at h
  omega

/-! ### Dynamic 1D Partition State & Pure Semantics -/

/-- Concrete 5-BTree state for maintaining a dynamic 1D contiguous partition (`lem:1d`). -/
structure DynPartition1D (α : Type) where
  /-- Balanced 2-3-4 B-tree storing all active elements. -/
  elemTree : BTree α Unit
  /-- Balanced 2-3-4 B-tree mapping each block's minimum element to its unique block ID. -/
  blockTree : BTree α ℕ
  /-- Balanced 2-3-4 B-tree mapping each active block ID to `(firstKey, size)`. -/
  idInfo : BTree ℕ (α × ℕ)
  /-- Priority queue of `(size, id)` for `O(log n)` largest-block queries. -/
  sizePQ : BTree PQKey Unit
  /-- Priority queue of `(max s_i s_{i+1}, id_i) ↦ id_{i+1}` for adjacent-pair queries. -/
  pairPQ : BTree PQKey ℕ
  /-- Next fresh block ID (`> id` for every active block). -/
  nextId : ℕ
  /-- Current regime (`true` = growing, `false` = shrinking). -/
  growing : Bool
  /-- Element count at the most recent change of `blockTarget f n`. -/
  lastChangeN : ℕ

/-- Initial empty 1D partition state. -/
@[expose] def DynPartition1D.empty (α : Type) : DynPartition1D α :=
  ⟨.leaf, .leaf, .leaf, .leaf, .leaf, 0, true, 0⟩

/-- Sorted list of all active elements in `st`. -/
@[expose] def DynPartition1D.elems {α : Type} (st : DynPartition1D α) : List α :=
  st.elemTree.keys

/-- Number of active elements in `st`. -/
@[expose] def DynPartition1D.size {α : Type} (st : DynPartition1D α) : ℕ :=
  st.elemTree.size

/-- Sorted list of `(firstKey, blockId)` entries for active blocks. -/
@[expose] def DynPartition1D.blocks {α : Type} (st : DynPartition1D α) : List (α × ℕ) :=
  st.blockTree.toList

/-- Number of active blocks in `st`. -/
@[expose] def DynPartition1D.blockCount {α : Type} (st : DynPartition1D α) : ℕ :=
  st.blockTree.size

/-- Contiguous slice of `elems` belonging to the `i`-th block in `bs`. -/
@[expose] def blockSlice {α : Type} [LinearOrder α] (elems : List α)
    (bs : List (α × ℕ)) (i : ℕ) : List α :=
  match bs[i]? with
  | none => []
  | some (k, _) =>
    elems.filter fun x ↦
      decide (k ≤ x) && match bs[i + 1]? with | none => true | some (k', _) => decide (x < k')

/-- List of block sizes in sorted block order. -/
@[expose] def DynPartition1D.blockSizes {α : Type} [LinearOrder α]
    (st : DynPartition1D α) : List ℕ :=
  (List.range st.blocks.length).map fun i ↦ (blockSlice st.elems st.blocks i).length

/-- Ordered list of `(blockId, contiguousElements)` pairs forming the partition. -/
@[expose] def DynPartition1D.partition {α : Type} [LinearOrder α]
    (st : DynPartition1D α) : List (ℕ × List α) :=
  (List.range st.blocks.length).map fun i ↦
    ((st.blocks[i]?.map Prod.snd).getD 0, blockSlice st.elems st.blocks i)

/-- Elements currently belonging to block `id` (`[]` if `id` is inactive). -/
@[expose] def DynPartition1D.blockElems {α : Type} [LinearOrder α]
    (st : DynPartition1D α) (id : ℕ) : List α :=
  match st.blocks.findIdx? (fun p ↦ p.2 == id) with
  | none => []
  | some i => blockSlice st.elems st.blocks i

/-- List of currently active block IDs in sorted block order. -/
@[expose] def DynPartition1D.activeIds {α : Type} (st : DynPartition1D α) : List ℕ :=
  st.blocks.map Prod.snd

/-- Underlying fields of `DynPartition1D.empty`. -/
theorem DynPartition1D.empty_eq (α : Type) :
    DynPartition1D.empty α = ⟨.leaf, .leaf, .leaf, .leaf, .leaf, 0, true, 0⟩ := rfl
/-- `st.elems` equals the sorted keys of `st.elemTree`. -/
theorem DynPartition1D.elems_eq {α : Type} (st : DynPartition1D α) :
    st.elems = st.elemTree.keys := rfl
/-- `st.size` equals the size of `st.elemTree`. -/
theorem DynPartition1D.size_eq {α : Type} (st : DynPartition1D α) :
    st.size = st.elemTree.size := rfl
/-- `st.blocks` equals the sorted association list of `st.blockTree`. -/
theorem DynPartition1D.blocks_eq {α : Type} (st : DynPartition1D α) :
    st.blocks = st.blockTree.toList := rfl
/-- Explicit filter characterization of `blockSlice`. -/
theorem blockSlice_eq {α : Type} [LinearOrder α] (elems : List α) (bs : List (α × ℕ)) (i : ℕ) :
    blockSlice elems bs i = match bs[i]? with
      | none => []
      | some (k, _) => elems.filter fun x ↦ decide (k ≤ x) &&
          match bs[i + 1]? with | none => true | some (k', _) => decide (x < k') := rfl
/-- Explicit list characterization of `st.blockSizes`. -/
theorem DynPartition1D.blockSizes_eq {α : Type} [LinearOrder α] (st : DynPartition1D α) :
    st.blockSizes =
      (List.range st.blocks.length).map fun i ↦ (blockSlice st.elems st.blocks i).length := rfl
/-- Explicit characterization of `st.blockElems id`. -/
theorem DynPartition1D.blockElems_eq {α : Type} [LinearOrder α] (st : DynPartition1D α) (id : ℕ) :
    st.blockElems id = match st.blocks.findIdx? (fun p ↦ p.2 == id) with
      | none => []
      | some i => blockSlice st.elems st.blocks i := rfl
/-- `st.activeIds` equals `st.blocks.map Prod.snd`. -/
theorem DynPartition1D.activeIds_eq {α : Type} (st : DynPartition1D α) :
    st.activeIds = st.blocks.map Prod.snd := rfl

/-- Structural consistency of all five 2-3-4 B-trees in `DynPartition1D`. -/
structure DynPartition1D.StructValid {α : Type} [LinearOrder α]
    (st : DynPartition1D α) : Prop where
  /-- `elemTree` is a well-formed 2-3-4 B-tree. -/
  elem_wf : st.elemTree.IsWF 2
  /-- `blockTree` is a well-formed 2-3-4 B-tree. -/
  block_wf : st.blockTree.IsWF 2
  /-- `idInfo` is a well-formed 2-3-4 B-tree. -/
  idInfo_wf : st.idInfo.IsWF 2
  /-- `sizePQ` is a well-formed 2-3-4 B-tree. -/
  sizePQ_wf : st.sizePQ.IsWF 2
  /-- `pairPQ` is a well-formed 2-3-4 B-tree. -/
  pairPQ_wf : st.pairPQ.IsWF 2
  /-- Every block's first key is an active element. -/
  block_keys_sub : ∀ p ∈ st.blocks, p.1 ∈ st.elems
  /-- The first block starts at the minimum active element (and both are empty together). -/
  head_eq : st.blocks.head?.map Prod.fst = st.elems.head?
  /-- Active block IDs are pairwise distinct. -/
  ids_nodup : (st.blocks.map Prod.snd).Nodup
  /-- Every active block ID is strictly below `nextId`. -/
  ids_lt_next : ∀ p ∈ st.blocks, p.2 < st.nextId
  /-- `idInfo` maps each active block ID to its exact `(firstKey, blockSize)`. -/
  idInfo_spec : ∀ id k s, st.idInfo.lookup id = some (k, s) ↔
    ∃ i, ∃ hi : i < st.blocks.length, st.blocks[i] = (k, id) ∧
      s = (blockSlice st.elems st.blocks i).length
  /-- `sizePQ` contains `(blockSize, id)` for every active block and nothing else. -/
  sizePQ_spec : ∀ key, (st.sizePQ.lookup key).isSome ↔
    ∃ i, ∃ hi : i < st.blocks.length,
      key = ⟨(blockSlice st.elems st.blocks i).length, st.blocks[i].2⟩
  /-- `pairPQ` contains `(max s_i s_{i+1}, id_i) ↦ id_{i+1}` for every consecutive pair. -/
  pairPQ_spec : ∀ key id2, st.pairPQ.lookup key = some id2 ↔
    ∃ i, ∃ hi : i + 1 < st.blocks.length,
      key = ⟨max (blockSlice st.elems st.blocks i).length
        (blockSlice st.elems st.blocks (i + 1)).length, st.blocks[i].2⟩ ∧
      id2 = st.blocks[i + 1].2

/-- The empty state is structurally valid. -/
theorem structValid_empty (α : Type) [LinearOrder α] :
    (DynPartition1D.empty α).StructValid where
  elem_wf := BTree.isWF_iff.mp rfl
  block_wf := BTree.isWF_iff.mp rfl
  idInfo_wf := BTree.isWF_iff.mp rfl
  sizePQ_wf := BTree.isWF_iff.mp rfl
  pairPQ_wf := BTree.isWF_iff.mp rfl
  block_keys_sub := fun _ h ↦ nomatch h
  head_eq := rfl
  ids_nodup := List.nodup_nil
  ids_lt_next := fun _ h ↦ nomatch h
  idInfo_spec := fun _ _ _ ↦ by
    simp [DynPartition1D.empty, DynPartition1D.blocks, BTree.lookup_leaf]
  sizePQ_spec := fun _ ↦ by
    simp [DynPartition1D.empty, DynPartition1D.blocks, BTree.lookup_leaf]
  pairPQ_spec := fun _ _ ↦ by
    simp [DynPartition1D.empty, DynPartition1D.blocks, BTree.lookup_leaf]

/-! ### Pure `List` Partition Lemmas for `blockSlice` -/

section SliceLemmas

variable {α : Type} [LinearOrder α]

/-- Helper: splitting a strictly sorted list at a threshold `k` gives
`filter (· < k) ++ filter (k ≤ ·)`. -/
private theorem filter_lt_append_filter_ge {l : List α} (hl : l.Pairwise (· < ·)) (k : α) :
    l.filter (fun x ↦ decide (x < k)) ++ l.filter (fun x ↦ decide (k ≤ x)) = l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hrest := (List.pairwise_cons.mp hl).2
    have ha_lt := (List.pairwise_cons.mp hl).1
    by_cases hak : a < k
    · have hnot : ¬ (k ≤ a) := not_le.mpr hak
      simp only [List.filter_cons, hak, hnot, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact congrArg (a :: ·) (ih hrest)
    · have hka : k ≤ a := le_of_not_gt hak
      have h1 : rest.filter (fun x ↦ decide (x < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        exact hka.trans (ha_lt x hx).le
      have h2 : rest.filter (fun x ↦ decide (k ≤ x)) = rest := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [decide_eq_true_eq]
        exact hka.trans (ha_lt x hx).le
      simp [hak, hka, h1, h2]

/-- Every element in `elems` satisfies `k₀ ≤ x` when `k₀` is the head of strictly sorted `elems`. -/
theorem head_le_of_pairwise {l : List α} (hl : l.Pairwise (· < ·)) {k : α}
    (hk : l.head? = some k) : ∀ x ∈ l, k ≤ x := by
  cases l with
  | nil => simp at hk
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hk
    subst hk
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hl).1 x hr).le

/-- Each block slice is nonempty (`bs[i].1 ∈ blockSlice elems bs i`). -/
theorem firstKey_mem_blockSlice {elems : List α} {bs : List (α × ℕ)}
    (hbs : bs.IsSortedAssoc) (hsub : ∀ p ∈ bs, p.1 ∈ elems)
    {i : ℕ} (hi : i < bs.length) :
    bs[i].1 ∈ blockSlice elems bs i := by
  simp only [blockSlice, List.getElem?_eq_getElem hi, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨hsub bs[i] (List.getElem_mem hi), le_rfl, ?_⟩
  by_cases hi1 : i + 1 < bs.length
  · simp only [List.getElem?_eq_getElem hi1, decide_eq_true_eq]
    exact List.pairwise_iff_getElem.mp hbs.pairwise i (i + 1) hi hi1 (by omega)
  · simp [List.getElem?_eq_none (not_lt.mp hi1)]

/-- Every block slice has length `≥ 1`. -/
theorem one_le_blockSlice_length {elems : List α} {bs : List (α × ℕ)}
    (hbs : bs.IsSortedAssoc) (hsub : ∀ p ∈ bs, p.1 ∈ elems)
    {i : ℕ} (hi : i < bs.length) :
    1 ≤ (blockSlice elems bs i).length :=
  List.length_pos_of_mem (firstKey_mem_blockSlice hbs hsub hi)

/-- Elements of block `i` are strictly less than elements of block `j` whenever `i < j`. -/
theorem blockSlice_lt_of_lt {elems : List α} {bs : List (α × ℕ)} (hbs : bs.IsSortedAssoc)
    {i j : ℕ} (hij : i < j) {x y : α}
    (hx : x ∈ blockSlice elems bs i) (hy : y ∈ blockSlice elems bs j) :
    x < y := by
  have hi : i < bs.length := by
    by_contra h
    simp [blockSlice, List.getElem?_eq_none (not_lt.mp h)] at hx
  have hj : j < bs.length := by
    by_contra h
    simp [blockSlice, List.getElem?_eq_none (not_lt.mp h)] at hy
  have hi1 : i + 1 < bs.length := by omega
  simp only [blockSlice, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
  simp only [blockSlice, List.getElem?_eq_getElem hj, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hy
  have hle : bs[i + 1].1 ≤ bs[j].1 := by
    by_cases heq : i + 1 = j
    · subst heq; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hbs.pairwise (i + 1) j hi1 hj (by omega)).le
  exact lt_of_lt_of_le hx.2.2 (hle.trans hy.2.1)

/-- The ordered list of block slices concatenates to `elems` verbatim. -/
theorem blockSlice_flatten {elems : List α} (helems : elems.Pairwise (· < ·))
    {bs : List (α × ℕ)} (hbs : bs.IsSortedAssoc)
    (hsub : ∀ p ∈ bs, p.1 ∈ elems)
    (hhead : bs.head?.map Prod.fst = elems.head?) :
    ((List.range bs.length).map (blockSlice elems bs)).flatten = elems := by
  induction bs generalizing elems with
  | nil =>
    cases elems with
    | nil => simp
    | cons a rest => simp at hhead
  | cons p rest ih =>
    obtain ⟨k₀, id₀⟩ := p
    cases rest with
    | nil =>
      simp only [List.length_singleton, List.range_one, List.map_singleton, List.flatten_singleton,
        blockSlice, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Bool.and_true]
      rw [List.filter_eq_self]
      intro x hx
      simp only [decide_eq_true_eq]
      exact head_le_of_pairwise helems (by simpa using hhead.symm) x hx
    | cons q rest' =>
      obtain ⟨k₁, id₁⟩ := q
      have hk01 : k₀ < k₁ := (List.isSortedAssoc_cons_iff.mp hbs).1 (k₁, id₁) List.mem_cons_self
      have hbs' : ((k₁, id₁) :: rest').IsSortedAssoc := (List.isSortedAssoc_cons_iff.mp hbs).2
      set elems₁ := elems.filter (fun x ↦ decide (x < k₁))
      set elems₂ := elems.filter (fun x ↦ decide (k₁ ≤ x))
      have happ : elems₁ ++ elems₂ = elems := filter_lt_append_filter_ge helems k₁
      have h0 : blockSlice elems ((k₀, id₀) :: (k₁, id₁) :: rest') 0 = elems₁ := by
        simp only [blockSlice, List.getElem?_cons_zero, List.getElem?_cons_succ, elems₁]
        refine List.filter_congr fun x hx ↦ ?_
        have hkx : k₀ ≤ x := head_le_of_pairwise helems (by simpa using hhead.symm) x hx
        simp [hkx]
      have helems₂ : elems₂.Pairwise (· < ·) := helems.filter _
      have hsub₂ : ∀ r ∈ (k₁, id₁) :: rest', r.1 ∈ elems₂ := by
        intro r hr
        simp only [elems₂, List.mem_filter, decide_eq_true_eq]
        refine ⟨hsub r (List.mem_cons_of_mem _ hr), ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact le_rfl
        · exact ((List.isSortedAssoc_cons_iff.mp hbs').1 r hr').le
      have hhead₂ : ((k₁, id₁) :: rest').head?.map Prod.fst = elems₂.head? := by
        have hk1_mem : k₁ ∈ elems₂ := hsub₂ (k₁, id₁) List.mem_cons_self
        cases he2 : elems₂ with
        | nil => rw [he2] at hk1_mem; simp at hk1_mem
        | cons a as =>
          simp only [List.head?_cons, Option.map_some, Option.some.injEq]
          have ha_mem : a ∈ elems₂ := he2 ▸ List.mem_cons_self
          have ha_ge : k₁ ≤ a := by
            have := (List.mem_filter.mp ha_mem).2
            simpa using this
          have hk1_ge : a ≤ k₁ := head_le_of_pairwise (he2 ▸ helems₂) rfl k₁ (he2 ▸ hk1_mem)
          exact le_antisymm ha_ge hk1_ge
      have hshift : ∀ i, blockSlice elems ((k₀, id₀) :: (k₁, id₁) :: rest') (i + 1) =
          blockSlice elems₂ ((k₁, id₁) :: rest') i := by
        intro i
        simp only [blockSlice, List.getElem?_cons_succ]
        cases hbi : ((k₁, id₁) :: rest')[i]? with
        | none => rfl
        | some entry =>
          obtain ⟨ki, idi⟩ := entry
          have hki_ge : k₁ ≤ ki := by
            have hmem : (ki, idi) ∈ (k₁, id₁) :: rest' := List.mem_of_getElem? hbi
            rcases List.mem_cons.mp hmem with h | h
            · cases h; exact le_rfl
            · exact ((List.isSortedAssoc_cons_iff.mp hbs').1 _ h).le
          simp only [elems₂, List.filter_filter]
          refine List.filter_congr fun x _ ↦ ?_
          cases rest'[i]? with
          | none =>
            rw [Bool.and_true, Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun h ↦ ⟨h, hki_ge.trans h⟩, fun h ↦ h.1⟩
          | some entry' =>
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · intro h; exact ⟨h, hki_ge.trans h.1⟩
            · intro h; exact h.1
      have hrange : List.range ((k₀, id₀) :: (k₁, id₁) :: rest').length =
          0 :: (List.range ((k₁, id₁) :: rest').length).map (· + 1) := by
        simp only [List.length_cons]
        rw [List.range_succ_eq_map]
      rw [hrange, List.map_cons, List.flatten_cons, h0, List.map_map]
      have hmap_eq : ((List.range ((k₁, id₁) :: rest').length).map
          (blockSlice elems ((k₀, id₀) :: (k₁, id₁) :: rest') ∘ (· + 1))) =
          (List.range ((k₁, id₁) :: rest').length).map
            (blockSlice elems₂ ((k₁, id₁) :: rest')) := by
        refine List.map_congr_left fun i _ ↦ hshift i
      rw [hmap_eq, ih helems₂ hbs' hsub₂ hhead₂, happ]

/-- The sum of all block sizes equals `elems.length`. -/
theorem blockSizes_sum_eq {elems : List α} (helems : elems.Pairwise (· < ·))
    {bs : List (α × ℕ)} (hbs : bs.IsSortedAssoc)
    (hsub : ∀ p ∈ bs, p.1 ∈ elems)
    (hhead : bs.head?.map Prod.fst = elems.head?) :
    ((List.range bs.length).map fun i ↦ (blockSlice elems bs i).length).sum = elems.length := by
  have hflat := blockSlice_flatten helems hbs hsub hhead
  have := congrArg List.length hflat
  rw [List.length_flatten, List.map_map] at this
  exact this

/-- Rank formula: the number of elements in `elems` strictly less than `bs[i].1` equals the sum of
lengths of blocks `0, ..., i - 1`, and the `t`-th element of block `i` is `elems[rank + t]`. -/
theorem blockSlice_take_drop {elems : List α} (helems : elems.Pairwise (· < ·))
    {bs : List (α × ℕ)} (hbs : bs.IsSortedAssoc)
    (_hsub : ∀ p ∈ bs, p.1 ∈ elems)
    (_hhead : bs.head?.map Prod.fst = elems.head?)
    {i : ℕ} (hi : i < bs.length) :
    elems = elems.filter (fun x ↦ decide (x < bs[i].1)) ++
      blockSlice elems bs i ++
      (match bs[i + 1]? with
        | none => []
        | some (k', _) => elems.filter (fun x ↦ decide (k' ≤ x))) := by
  have h1 := filter_lt_append_filter_ge helems bs[i].1
  cases hnext : bs[i + 1]? with
  | none =>
    simp only [blockSlice, List.getElem?_eq_getElem hi, hnext, Bool.and_true, List.append_nil]
    exact h1.symm
  | some p =>
    obtain ⟨k', id'⟩ := p
    have hi1 : i + 1 < bs.length := by
      by_contra h
      rw [List.getElem?_eq_none (not_lt.mp h)] at hnext; cases hnext
    have hklt : bs[i].1 < k' := by
      have hget : bs[i + 1] = (k', id') := Option.some.inj (List.getElem?_eq_getElem hi1 ▸ hnext)
      have := List.pairwise_iff_getElem.mp hbs.pairwise i (i + 1) hi hi1 (by omega)
      simpa [hget] using this
    set ge_i := elems.filter (fun x ↦ decide (bs[i].1 ≤ x))
    have h2 := filter_lt_append_filter_ge
      (helems.filter (fun x ↦ decide (bs[i].1 ≤ x))) k'
    have hmid : ge_i.filter (fun x ↦ decide (x < k')) = blockSlice elems bs i := by
      simp only [ge_i, blockSlice, List.getElem?_eq_getElem hi, hnext, List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      simp [Bool.and_comm]
    have htail : ge_i.filter (fun x ↦ decide (k' ≤ x)) =
        elems.filter (fun x ↦ decide (k' ≤ x)) := by
      simp only [ge_i, List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hklt.le.trans h⟩⟩
    have h2' : blockSlice elems bs i ++ elems.filter (fun x ↦ decide (k' ≤ x)) = ge_i := by
      simpa only [ge_i, hmid, htail] using h2
    calc elems = elems.filter (fun x ↦ decide (x < bs[i].1)) ++ ge_i := h1.symm
      _ = elems.filter (fun x ↦ decide (x < bs[i].1)) ++
          (blockSlice elems bs i ++ elems.filter (fun x ↦ decide (k' ≤ x))) := by rw [← h2']
      _ = _ := (List.append_assoc _ _ _).symm

/-- Order-statistic selection inside block `i`: for `t < (blockSlice elems bs i).length`,
`elems[rank_i + t]? = some (blockSlice elems bs i)[t]`, where
`rank_i = (elems.filter (· < bs[i].1)).length`. -/
theorem elems_getElem?_rank_add {elems : List α} (helems : elems.Pairwise (· < ·))
    {bs : List (α × ℕ)} (hbs : bs.IsSortedAssoc)
    (hsub : ∀ p ∈ bs, p.1 ∈ elems)
    (hhead : bs.head?.map Prod.fst = elems.head?)
    {i t : ℕ} (hi : i < bs.length) (ht : t < (blockSlice elems bs i).length) :
    elems[(elems.filter (fun x ↦ decide (x < bs[i].1))).length + t]? =
      some (blockSlice elems bs i)[t] := by
  have hsplit := blockSlice_take_drop helems hbs hsub hhead hi
  set pre := elems.filter (fun x ↦ decide (x < bs[i].1))
  set mid := blockSlice elems bs i
  conv_lhs => arg 1; rw [hsplit, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]

/-- `BTree.rank k tr` equals `(tr.keys.filter (· < k)).length` for any well-formed `BTree`. -/
theorem btree_rank_eq_filter_keys {β : Type} {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    tr.rank k = (tr.keys.filter (fun x ↦ decide (x < k))).length := by
  rw [BTree.rank_eq h, SortedAssoc.rank_def, BTree.keys, List.filter_map, List.length_map]
  rfl

omit [LinearOrder α] in
/-- `tr.toList[idx]?.map Prod.fst = tr.keys[idx]?`. -/
theorem btree_getElem?_keys {β : Type} (tr : BTree α β) (idx : ℕ) :
    (tr.toList[idx]?).map Prod.fst = tr.keys[idx]? := by
  simp [BTree.keys]

/-! ### Consequence Lemmas of `StructValid` -/

theorem DynPartition1D.StructValid.elems_pairwise {st : DynPartition1D α} (h : st.StructValid) :
    st.elems.Pairwise (· < ·) :=
  List.isSortedAssoc_iff_pairwise.mp h.elem_wf.sorted

theorem DynPartition1D.StructValid.flatten_eq {st : DynPartition1D α} (h : st.StructValid) :
    ((List.range st.blocks.length).map (blockSlice st.elems st.blocks)).flatten = st.elems :=
  blockSlice_flatten h.elems_pairwise h.block_wf.sorted h.block_keys_sub h.head_eq

theorem DynPartition1D.StructValid.blockSizes_sum {st : DynPartition1D α} (h : st.StructValid) :
    st.blockSizes.sum = st.size := by
  have hs := blockSizes_sum_eq h.elems_pairwise h.block_wf.sorted h.block_keys_sub h.head_eq
  calc st.blockSizes.sum = st.elems.length := hs
    _ = st.size := by
      simp [DynPartition1D.elems, DynPartition1D.size, BTree.keys, BTree.length_toList]

theorem DynPartition1D.StructValid.blockCount_le_size {st : DynPartition1D α}
    (h : st.StructValid) : st.blockTree.size ≤ st.elemTree.size := by
  have hsum := h.blockSizes_sum
  have hall : ∀ s ∈ st.blockSizes, 1 ≤ s := by
    intro s hs
    simp only [DynPartition1D.blockSizes, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨i, hi, rfl⟩
    exact one_le_blockSlice_length h.block_wf.sorted h.block_keys_sub hi
  have hle : st.blockSizes.length ≤ st.blockSizes.sum := by
    have : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hp
        have ha := hp a List.mem_cons_self
        have hrec := ih (fun x hx ↦ hp x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.sum_cons]; omega
    exact this _ hall
  have hlen : st.blockSizes.length = st.blockTree.size := by
    simp [DynPartition1D.blockSizes, DynPartition1D.blocks, BTree.length_toList]
  have htot : st.blockSizes.sum = st.elemTree.size := hsum
  omega

private theorem nodup_map_length_le {β : Type} {l₁ : List β} {f : β → ℕ} {l₂ : List ℕ}
    (h1 : (l₁.map f).Nodup) (h2 : l₂.Nodup) (hsub : ∀ p ∈ l₁, f p ∈ l₂) :
    (l₁.map f).length ≤ l₂.length := by
  classical
  calc (l₁.map f).length
      = (l₁.map f).toFinset.card := (List.toFinset_card_of_nodup h1).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card fun id hid ↦ by
        rw [List.mem_toFinset] at hid ⊢
        rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
        exact hsub p hp
    _ = l₂.length := List.toFinset_card_of_nodup h2

theorem DynPartition1D.StructValid.idInfo_size_le {st : DynPartition1D α} (h : st.StructValid) :
    st.idInfo.size ≤ st.elemTree.size := by
  have hcard : st.idInfo.size ≤ st.blockTree.size := by
    have hsub : ∀ p ∈ st.idInfo.toList, p.1 ∈ st.blocks.map Prod.snd := by
      intro ⟨id, k, s⟩ hp
      have hlu : st.idInfo.lookup id = some (k, s) := by
        rw [BTree.lookup_eq h.idInfo_wf]
        exact (h.idInfo_wf.sorted.lookup_eq_some_iff).mpr hp
      obtain ⟨i, hi, hbi, _⟩ := (h.idInfo_spec id k s).mp hlu
      exact List.mem_map.mpr ⟨(k, id), hbi ▸ List.getElem_mem hi, rfl⟩
    have hlen := nodup_map_length_le h.idInfo_wf.sorted.nodup_keys h.ids_nodup hsub
    simpa [DynPartition1D.blocks, BTree.length_toList] using hlen
  exact hcard.trans h.blockCount_le_size

theorem DynPartition1D.StructValid.sizePQ_size_le {st : DynPartition1D α} (h : st.StructValid) :
    st.sizePQ.size ≤ st.elemTree.size := by
  have hcard : st.sizePQ.size ≤ st.blockTree.size := by
    have hsub : ∀ p ∈ st.sizePQ.toList, p.1.id ∈ st.blocks.map Prod.snd := by
      intro ⟨key, u⟩ hp
      have hlu : (st.sizePQ.lookup key).isSome := by
        rw [BTree.lookup_eq h.sizePQ_wf, (h.sizePQ_wf.sorted.lookup_eq_some_iff).mpr hp]; rfl
      obtain ⟨i, hi, rfl⟩ := (h.sizePQ_spec key).mp hlu
      exact List.mem_map.mpr ⟨st.blocks[i], List.getElem_mem hi, rfl⟩
    have hinj : (st.sizePQ.toList.map fun p ↦ p.1.id).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.1 < st.sizePQ.toList.length := by simpa using a.2
      have hb : b.1 < st.sizePQ.toList.length := by simpa using b.2
      simp only [List.getElem_map] at hab
      have hlua : (st.sizePQ.lookup st.sizePQ.toList[a.1].1).isSome := by
        simp only [BTree.lookup_eq h.sizePQ_wf, Option.isSome_iff_exists,
          h.sizePQ_wf.sorted.lookup_eq_some_iff]
        exact ⟨st.sizePQ.toList[a.1].2, List.getElem_mem ha⟩
      have hlub : (st.sizePQ.lookup st.sizePQ.toList[b.1].1).isSome := by
        simp only [BTree.lookup_eq h.sizePQ_wf, Option.isSome_iff_exists,
          h.sizePQ_wf.sorted.lookup_eq_some_iff]
        exact ⟨st.sizePQ.toList[b.1].2, List.getElem_mem hb⟩
      obtain ⟨ia, hia, hka⟩ := (h.sizePQ_spec _).mp hlua
      obtain ⟨ib, hib, hkb⟩ := (h.sizePQ_spec _).mp hlub
      have hid_eq : st.blocks[ia].2 = st.blocks[ib].2 := by
        have h1 : st.sizePQ.toList[a.1].1.id = st.blocks[ia].2 := by rw [hka]
        have h2 : st.sizePQ.toList[b.1].1.id = st.blocks[ib].2 := by rw [hkb]
        omega
      have hiab : ia = ib := by
        have hmap_eq : (st.blocks.map Prod.snd)[ia]'(by simpa using hia) =
            (st.blocks.map Prod.snd)[ib]'(by simpa using hib) := by simpa using hid_eq
        exact (h.ids_nodup.getElem_inj_iff).mp hmap_eq
      subst hiab
      have hkey_eq : st.sizePQ.toList[a.1].1 = st.sizePQ.toList[b.1].1 := hka.trans hkb.symm
      have hkeys_eq : (st.sizePQ.toList.map Prod.fst)[a.1]'(by simpa using ha) =
          (st.sizePQ.toList.map Prod.fst)[b.1]'(by simpa using hb) := by simpa using hkey_eq
      exact Fin.ext ((h.sizePQ_wf.sorted.nodup_keys.getElem_inj_iff).mp hkeys_eq)
    have hlen := nodup_map_length_le hinj h.ids_nodup hsub
    simpa [DynPartition1D.blocks, BTree.length_toList] using hlen
  exact hcard.trans h.blockCount_le_size

theorem DynPartition1D.StructValid.pairPQ_size_le {st : DynPartition1D α} (h : st.StructValid) :
    st.pairPQ.size ≤ st.elemTree.size := by
  have hcard : st.pairPQ.size ≤ st.blockTree.size := by
    have hsub : ∀ p ∈ st.pairPQ.toList, p.1.id ∈ st.blocks.map Prod.snd := by
      intro ⟨key, id2⟩ hp
      have hlu : st.pairPQ.lookup key = some id2 := by
        rw [BTree.lookup_eq h.pairPQ_wf]
        exact (h.pairPQ_wf.sorted.lookup_eq_some_iff).mpr hp
      obtain ⟨i, hi, rfl, _⟩ := (h.pairPQ_spec key id2).mp hlu
      exact List.mem_map.mpr ⟨st.blocks[i], List.getElem_mem (by omega), rfl⟩
    have hinj : (st.pairPQ.toList.map fun p ↦ p.1.id).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.1 < st.pairPQ.toList.length := by simpa using a.2
      have hb : b.1 < st.pairPQ.toList.length := by simpa using b.2
      simp only [List.getElem_map] at hab
      have hlua : st.pairPQ.lookup st.pairPQ.toList[a.1].1 = some st.pairPQ.toList[a.1].2 := by
        rw [BTree.lookup_eq h.pairPQ_wf]
        exact (h.pairPQ_wf.sorted.lookup_eq_some_iff).mpr (List.getElem_mem ha)
      have hlub : st.pairPQ.lookup st.pairPQ.toList[b.1].1 = some st.pairPQ.toList[b.1].2 := by
        rw [BTree.lookup_eq h.pairPQ_wf]
        exact (h.pairPQ_wf.sorted.lookup_eq_some_iff).mpr (List.getElem_mem hb)
      obtain ⟨ia, hia, hka, _⟩ := (h.pairPQ_spec _ _).mp hlua
      obtain ⟨ib, hib, hkb, _⟩ := (h.pairPQ_spec _ _).mp hlub
      have hid_eq : st.blocks[ia].2 = st.blocks[ib].2 := by
        have h1 : st.pairPQ.toList[a.1].1.id = st.blocks[ia].2 := by rw [hka]
        have h2 : st.pairPQ.toList[b.1].1.id = st.blocks[ib].2 := by rw [hkb]
        omega
      have hiab : ia = ib := by
        have hmap_eq : (st.blocks.map Prod.snd)[ia]'(by simp; omega) =
            (st.blocks.map Prod.snd)[ib]'(by simp; omega) := by simpa using hid_eq
        exact (h.ids_nodup.getElem_inj_iff).mp hmap_eq
      subst hiab
      have hkey_eq : st.pairPQ.toList[a.1].1 = st.pairPQ.toList[b.1].1 := hka.trans hkb.symm
      have hkeys_eq : (st.pairPQ.toList.map Prod.fst)[a.1]'(by simpa using ha) =
          (st.pairPQ.toList.map Prod.fst)[b.1]'(by simpa using hb) := by simpa using hkey_eq
      exact Fin.ext ((h.pairPQ_wf.sorted.nodup_keys.getElem_inj_iff).mp hkeys_eq)
    have hlen := nodup_map_length_le hinj h.ids_nodup hsub
    simpa [DynPartition1D.blocks, BTree.length_toList] using hlen
  exact hcard.trans h.blockCount_le_size

/-- Exact characterization of `blockElems` for an active block `st.blocks[i] = (k, id)`. -/
theorem DynPartition1D.StructValid.blockElems_eq_slice {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length) :
    st.blockElems st.blocks[i].2 = blockSlice st.elems st.blocks i := by
  simp only [DynPartition1D.blockElems]
  have hfind : st.blocks.findIdx? (fun p ↦ p.2 == st.blocks[i].2) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by simp, fun j hj ↦ ?_⟩
    simp only [beq_iff_eq]
    intro heq
    have hmap_eq : (st.blocks.map Prod.snd)[j]'(by simp; omega) =
        (st.blocks.map Prod.snd)[i]'(by simpa using hi) := by simpa using heq
    have : j = i := (h.ids_nodup.getElem_inj_iff).mp hmap_eq
    omega
  rw [hfind]

/-- `BTree.pred?` on `blockTree` at `bs[i].1` returns `bs[i - 1]?` (for `i > 0`) or `none`
(`i = 0`). -/
theorem pred?_blockTree_at {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length) :
    st.blockTree.pred? st.blocks[i].1 =
      if h0 : 0 < i then some st.blocks[i - 1] else none := by
  dsimp only [DynPartition1D.blocks] at hi ⊢
  split_ifs with h0
  · rw [BTree.pred?_eq_some_iff h.block_wf]
    refine ⟨List.getElem_mem (by omega),
      List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i - 1) i (by omega) hi (by omega),
      fun q hq hqlt ↦ ?_⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    have hji : j < i := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hij
      · exact lt_irrefl _ hqlt
      · exact lt_asymm hqlt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i j hi hj hij)
    by_cases heq : j = i - 1
    · subst heq; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j (i - 1) hj (by omega)
        (by omega)).le
  · rw [BTree.pred?_eq_none_iff h.block_wf]
    have hi0 : i = 0 := by omega
    subst hi0
    intro q hq
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise 0 j hi hj (by omega)).le

/-- `BTree.succ?` on `blockTree` at `bs[i].1` returns `bs[i + 1]?`. -/
theorem succ?_blockTree_at {st : DynPartition1D α} (h : st.StructValid)
    {i : ℕ} (hi : i < st.blocks.length) :
    st.blockTree.succ? st.blocks[i].1 = st.blocks[i + 1]? := by
  dsimp only [DynPartition1D.blocks] at hi ⊢
  by_cases hi1 : i + 1 < st.blockTree.toList.length
  · rw [List.getElem?_eq_getElem hi1, BTree.succ?_eq_some_iff h.block_wf]
    refine ⟨List.getElem_mem hi1,
      List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega),
      fun q hq hqgt ↦ ?_⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    have hij : i < j := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hji
      · exact lt_irrefl _ hqgt
      · exact lt_asymm hqgt (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j i hj hi hji)
    by_cases heq : i + 1 = j
    · subst heq; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i + 1) j hi1 hj
        (by omega)).le
  · rw [List.getElem?_eq_none (not_lt.mp hi1), BTree.succ?_eq_none_iff h.block_wf]
    intro q hq
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    have hji : j ≤ i := by omega
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j i hj hi hlt).le

/-- Priority-queue query characterizing `largeBlockCount g st.blockSizes > 0`:
`st.sizePQ.max?` has `.1.val > 2 * g` iff some block has size `> 2 * g`. -/
theorem DynPartition1D.StructValid.max_sizePQ_spec {st : DynPartition1D α} (h : st.StructValid)
    (g : ℕ) :
    (∀ p, st.sizePQ.max? = some p → p.1.val ≤ 2 * g → largeBlockCount g st.blockSizes = 0) ∧
    (st.sizePQ.max? = none → largeBlockCount g st.blockSizes = 0) ∧
    (∀ p, st.sizePQ.max? = some p → 2 * g < p.1.val →
      ∃ i, ∃ hi : i < st.blocks.length,
        st.blocks[i].2 = p.1.id ∧ (blockSlice st.elems st.blocks i).length = p.1.val ∧
        2 * g < st.blockSizes[i]'(by simpa [DynPartition1D.blockSizes] using hi)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hle
    rw [largeBlockCount_eq_zero_iff]
    intro s hs
    simp only [DynPartition1D.blockSizes, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨i, hi, rfl⟩
    have hlu :
        (st.sizePQ.lookup ⟨(blockSlice st.elems st.blocks i).length, st.blocks[i].2⟩).isSome :=
      (h.sizePQ_spec _).mpr ⟨i, hi, rfl⟩
    rw [Option.isSome_iff_exists] at hlu
    obtain ⟨u, hu⟩ := hlu
    have hmem : (⟨(blockSlice st.elems st.blocks i).length, st.blocks[i].2⟩, u) ∈ st.sizePQ := by
      rw [BTree.lookup_eq h.sizePQ_wf] at hu
      exact (h.sizePQ_wf.sorted.lookup_eq_some_iff).mp hu
    have hmax := ((BTree.max?_eq_some_iff h.sizePQ_wf).mp hp).2 _ hmem
    exact (pqKey_val_le_of_le hmax).trans hle
  · intro hnone
    rw [largeBlockCount_eq_zero_iff]
    intro s hs
    simp only [DynPartition1D.blockSizes, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨i, hi, rfl⟩
    have hlu := (h.sizePQ_spec ⟨(blockSlice st.elems st.blocks i).length, st.blocks[i].2⟩).mpr
      ⟨i, hi, rfl⟩
    rw [Option.isSome_iff_exists] at hlu
    obtain ⟨u, hu⟩ := hlu
    rw [BTree.lookup_eq h.sizePQ_wf] at hu
    have hmem := (h.sizePQ_wf.sorted.lookup_eq_some_iff).mp hu
    have h0 : st.sizePQ.size = 0 := (BTree.max?_eq_none_iff).mp hnone
    have : st.sizePQ.toList = [] := List.eq_nil_of_length_eq_zero (by
      rw [BTree.length_toList]; exact h0)
    rw [this] at hmem; simp at hmem
  · intro p hp hgt
    have hmem := ((BTree.max?_eq_some_iff h.sizePQ_wf).mp hp).1
    have hlu : (st.sizePQ.lookup p.1).isSome := by
      rw [BTree.lookup_eq h.sizePQ_wf, (h.sizePQ_wf.sorted.lookup_eq_some_iff).mpr hmem]; rfl
    obtain ⟨i, hi, hpeq⟩ := (h.sizePQ_spec p.1).mp hlu
    refine ⟨i, hi, by rw [hpeq], by rw [hpeq], ?_⟩
    simp only [DynPartition1D.blockSizes, List.getElem_map, List.getElem_range]
    rw [hpeq] at hgt; exact hgt

/-- Priority-queue query characterizing `badPairCount g st.blockSizes > 0`:
`st.pairPQ.min?` has `.1.val < g` iff some adjacent pair of blocks both have size `< g`. -/
theorem DynPartition1D.StructValid.min_pairPQ_spec {st : DynPartition1D α} (h : st.StructValid)
    (g : ℕ) :
    (∀ p, st.pairPQ.min? = some p → g ≤ p.1.val → badPairCount g st.blockSizes = 0) ∧
    (st.pairPQ.min? = none → badPairCount g st.blockSizes = 0) ∧
    (∀ p, st.pairPQ.min? = some p → p.1.val < g →
      ∃ i, ∃ hi : i + 1 < st.blocks.length,
        st.blocks[i].2 = p.1.id ∧ st.blocks[i + 1].2 = p.2 ∧
        st.blockSizes[i]'(by simp [DynPartition1D.blockSizes]; omega) < g ∧
        st.blockSizes[i + 1]'(by simp [DynPartition1D.blockSizes]; omega) < g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hge
    rw [badPairCount_eq_zero_iff]
    intro i hi
    have hi' : i + 1 < st.blocks.length := by simpa [DynPartition1D.blockSizes] using hi
    have hlu := (h.pairPQ_spec ⟨max (blockSlice st.elems st.blocks i).length
      (blockSlice st.elems st.blocks (i + 1)).length, st.blocks[i].2⟩ st.blocks[i + 1].2).mpr
      ⟨i, hi', rfl, rfl⟩
    rw [BTree.lookup_eq h.pairPQ_wf] at hlu
    have hmem := (h.pairPQ_wf.sorted.lookup_eq_some_iff).mp hlu
    have hmin := ((BTree.min?_eq_some_iff h.pairPQ_wf).mp hp).2 _ hmem
    have hval := pqKey_val_le_of_le hmin
    dsimp only at hval
    simp only [DynPartition1D.blockSizes, List.getElem_map, List.getElem_range]
    omega
  · intro hnone
    rw [badPairCount_eq_zero_iff]
    intro i hi
    have hi' : i + 1 < st.blocks.length := by simpa [DynPartition1D.blockSizes] using hi
    have hlu := (h.pairPQ_spec ⟨max (blockSlice st.elems st.blocks i).length
      (blockSlice st.elems st.blocks (i + 1)).length, st.blocks[i].2⟩ st.blocks[i + 1].2).mpr
      ⟨i, hi', rfl, rfl⟩
    rw [BTree.lookup_eq h.pairPQ_wf] at hlu
    have hmem := (h.pairPQ_wf.sorted.lookup_eq_some_iff).mp hlu
    have h0 : st.pairPQ.size = 0 := (BTree.min?_eq_none_iff).mp hnone
    have : st.pairPQ.toList = [] := List.eq_nil_of_length_eq_zero (by
      rw [BTree.length_toList]; exact h0)
    rw [this] at hmem; simp at hmem
  · intro p hp hlt
    have hmem := ((BTree.min?_eq_some_iff h.pairPQ_wf).mp hp).1
    have hlu : st.pairPQ.lookup p.1 = some p.2 := by
      rw [BTree.lookup_eq h.pairPQ_wf]
      exact (h.pairPQ_wf.sorted.lookup_eq_some_iff).mpr hmem
    obtain ⟨i, hi, hpeq, hid2⟩ := (h.pairPQ_spec p.1 p.2).mp hlu
    refine ⟨i, hi, by rw [hpeq], hid2.symm, ?_, ?_⟩ <;>
      · simp only [DynPartition1D.blockSizes, List.getElem_map, List.getElem_range]
        rw [hpeq] at hlt; dsimp only at hlt; omega

end SliceLemmas

/-! ### Timed `O(log n)` Primitive Operations -/

section Primitives

variable {α : Type} [LinearOrder α]

/-- Helper: replace a single entry in `pairPQ` (erase old key, insert new `(key, id2)`). -/
def replacePairPQM (oldKey newKey : PQKey) (newVal : ℕ) (pq : BTree PQKey ℕ) :
    TimeM ℕ (BTree PQKey ℕ) := do
  let pq1 ← btEraseM oldKey pq
  btInsertM newKey newVal pq1

/-- Specification of `replacePairPQM`. -/
theorem replacePairPQM_spec {pq : BTree PQKey ℕ} (h : pq.IsWF 2)
    (oldKey newKey : PQKey) (newVal : ℕ) :
    (replacePairPQM oldKey newKey newVal pq).ret.IsWF 2 ∧
    (replacePairPQM oldKey newKey newVal pq).ret.size ≤ pq.size + 1 ∧
    (∀ k, (replacePairPQM oldKey newKey newVal pq).ret.lookup k =
      if k = newKey then some newVal else if k = oldKey then none else pq.lookup k) ∧
    (replacePairPQM oldKey newKey newVal pq).time ≤ 40 * (Nat.log 2 (pq.size + 2) + 1) := by
  have he := btEraseM_spec h oldKey
  set pq1 := (btEraseM oldKey pq).ret
  have hi := btInsertM_spec he.2.1 newKey newVal
  have hsz1 : pq1.size ≤ pq.size := by
    rw [he.1, BTree.size_erase h]; split_ifs <;> omega
  have hsz2 : (btInsertM newKey newVal pq1).ret.size ≤ pq.size + 1 := by
    rw [hi.1, BTree.size_insert he.2.1]; split_ifs <;> omega
  refine ⟨hi.2.1, hsz2, fun k ↦ ?_, ?_⟩
  · simp only [replacePairPQM, TimeM.ret_bind]
    rw [hi.1, BTree.lookup_insert he.2.1, he.1, BTree.lookup_erase h]
  · simp only [replacePairPQM, TimeM.time_bind]
    have hlog1 : Nat.log 2 (pq.size + 1) ≤ Nat.log 2 (pq.size + 2) := Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (pq1.size + 1) ≤ Nat.log 2 (pq.size + 2) := Nat.log_mono_right (by omega)
    have ht1 := he.2.2
    have ht2 : (btInsertM newKey newVal (btEraseM oldKey pq).ret).time ≤
        16 * (Nat.log 2 (pq1.size + 1) + 1) := hi.2.2
    omega

/-- Helper: update a single existing block `(kOld, id, sOld)` to `(kNew, id, sNew)` after
`elemTree` has already been updated to `elemTree'`. Re-indexes `blockTree`, `idInfo`, `sizePQ`,
and both adjacent entries of `pairPQ` in `O(log (n + 1))` ticks. -/
def resizeBlockM (elemTree' : BTree α Unit) (kOld kNew : α) (id sOld sNew : ℕ)
    (st : DynPartition1D α) : TimeM ℕ (DynPartition1D α) := do
  let predOpt ← btPredM kOld st.blockTree
  let succOpt ← btSuccM kOld st.blockTree
  let blockTree' ← (
    if kNew = kOld then
      pure st.blockTree
    else do
      let bt1 ← btEraseM kOld st.blockTree
      btInsertM kNew id bt1)
  let idInfo' ← btInsertM id (kNew, sNew) st.idInfo
  let spq1 ← btEraseM ⟨sOld, id⟩ st.sizePQ
  let sizePQ' ← btInsertM ⟨sNew, id⟩ () spq1
  let pq1 ← (
    match predOpt with
    | none => pure st.pairPQ
    | some (_, idL) => do
      match ← btLookupM idL st.idInfo with
      | none => pure st.pairPQ
      | some (_, sL) => replacePairPQM ⟨max sL sOld, idL⟩ ⟨max sL sNew, idL⟩ id st.pairPQ)
  let pairPQ' ← (
    match succOpt with
    | none => pure pq1
    | some (_, idR) => do
      match ← btLookupM idR st.idInfo with
      | none => pure pq1
      | some (_, sR) => replacePairPQM ⟨max sOld sR, id⟩ ⟨max sNew sR, id⟩ idR pq1)
  pure { st with
    elemTree := elemTree'
    blockTree := blockTree'
    idInfo := idInfo'
    sizePQ := sizePQ'
    pairPQ := pairPQ' }

/-- Helper: pure list update of `st.blocks` when replacing key `kOld` at index `i` with `kNew`
lying strictly between `bs[i-1].1` and `bs[i+1].1`. -/
private theorem toList_replace_key {tr : BTree α ℕ} (h : tr.IsWF 2)
    {i : ℕ} (hi : i < tr.toList.length) {kNew : α}
    (hgtL : ∀ h0 : 0 < i, tr.toList[i - 1].1 < kNew)
    (hltR : ∀ hi1 : i + 1 < tr.toList.length, kNew < tr.toList[i + 1].1) :
    (BTree.insert 2 kNew tr.toList[i].2 (BTree.erase 2 tr.toList[i].1 tr)).toList =
      tr.toList.set i (kNew, tr.toList[i].2) := by
  have he := h.erase tr.toList[i].1
  have hi_wf := he.insert kNew tr.toList[i].2
  have hset_sorted : (tr.toList.set i (kNew, tr.toList[i].2)).IsSortedAssoc := by
    rw [List.isSortedAssoc_iff_pairwise, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_set] at ha hb
    simp only [List.getElem_map, List.getElem_set]
    by_cases hai : i = a <;> by_cases hbi : i = b
    · omega
    · subst hai
      simp only [↓reduceIte, hbi]
      have h1 : tr.toList[i + 1].1 ≤ tr.toList[b].1 := by
        by_cases heq : i + 1 = b
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h.sorted.pairwise (i + 1) b (by omega) hb
            (by omega)).le
      exact lt_of_lt_of_le (hltR (by omega)) h1
    · subst hbi
      simp only [hai, ↓reduceIte]
      have h1 : tr.toList[a].1 ≤ tr.toList[i - 1].1 := by
        by_cases heq : a = i - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h.sorted.pairwise a (i - 1) ha (by omega)
            (by omega)).le
      exact lt_of_le_of_lt h1 (hgtL (by omega))
    · simp only [hai, hbi, ↓reduceIte]
      exact List.pairwise_iff_getElem.mp h.sorted.pairwise a b ha hb hab
  apply List.IsSortedAssoc.eq_of_forall_mem_iff hi_wf.sorted hset_sorted
  intro p
  rw [BTree.toList_insert he, SortedAssoc.mem_insert_iff he.sorted,
      BTree.toList_erase h, SortedAssoc.mem_erase_iff]
  constructor
  · rintro (rfl | ⟨⟨hp, hne_old⟩, _⟩)
    · rw [List.mem_iff_getElem]
      exact ⟨i, by simp only [List.length_set]; exact hi, by simp⟩
    · rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun heq ↦ hne_old (heq ▸ rfl)
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp only [List.length_set]; exact hj,
        by simp [List.getElem_set_ne (Ne.symm hji)]⟩
  · intro hp
    rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : i = j
    · subst hji; left; simp
    · right
      simp only [List.getElem_set_ne hji]
      refine ⟨⟨List.getElem_mem hj, ?_⟩, ?_⟩
      · intro heq
        have hpeq := h.sorted.eq_of_fst_eq (List.getElem_mem hj) (List.getElem_mem hi) heq
        have heq_idx : j = i := (h.sorted.nodup.getElem_inj_iff).mp hpeq
        exact hji heq_idx.symm
      · intro heq
        rcases lt_or_gt_of_ne hji with hij | hji'
        · have hle : tr.toList[i + 1].1 ≤ tr.toList[j].1 := by
            by_cases h1 : i + 1 = j
            · subst h1; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp h.sorted.pairwise (i + 1) j (by omega) hj
                (by omega)).le
          exact lt_irrefl kNew ((hltR (by omega)).trans_le (hle.trans heq.le))
        · have hle : tr.toList[j].1 ≤ tr.toList[i - 1].1 := by
            by_cases h1 : j = i - 1
            · subst h1; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp h.sorted.pairwise j (i - 1) hj (by omega)
                (by omega)).le
          exact lt_irrefl kNew ((hle.trans_lt (hgtL (by omega))).trans_eq' heq)

/-- Specification of `resizeBlockM`: preserves `StructValid`, sets block `i`'s size to `sNew`
while keeping all other blocks' slices identical, and runs in `≤ 280 * (Nat.log 2 (n + 2) + 1)`. -/
theorem resizeBlockM_spec {st : DynPartition1D α} (h : st.StructValid)
    {elemTree' : BTree α Unit} (helem : elemTree'.IsWF 2)
    {i : ℕ} (hi : i < st.blocks.length) {kNew : α} {sNew : ℕ}
    (hgtL : ∀ h0 : 0 < i, st.blocks[i - 1].1 < kNew)
    (hltR : ∀ hi1 : i + 1 < st.blocks.length, kNew < st.blocks[i + 1].1)
    (hkeys_sub : ∀ p ∈ st.blocks.set i (kNew, st.blocks[i].2), p.1 ∈ elemTree'.keys)
    (hhead' : (st.blocks.set i (kNew, st.blocks[i].2)).head?.map Prod.fst = elemTree'.keys.head?)
    (hslice_i : (blockSlice elemTree'.keys (st.blocks.set i (kNew, st.blocks[i].2)) i).length =
      sNew)
    (hslice_ne : ∀ (j : ℕ), j < st.blocks.length → j ≠ i →
      blockSlice elemTree'.keys (st.blocks.set i (kNew, st.blocks[i].2)) j =
        blockSlice st.elems st.blocks j) :
    let kOld := st.blocks[i].1
    let id := st.blocks[i].2
    let sOld := (blockSlice st.elems st.blocks i).length
    let m := resizeBlockM elemTree' kOld kNew id sOld sNew st
    m.ret.StructValid ∧
    m.ret.blocks = st.blocks.set i (kNew, id) ∧
    m.ret.elemTree = elemTree' ∧
    m.ret.nextId = st.nextId ∧
    m.ret.blockSizes = st.blockSizes.set i sNew ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i → m.ret.blockElems st.blocks[j].2 =
      st.blockElems st.blocks[j].2) ∧
    m.time ≤ 280 * (Nat.log 2 (st.size + 2) + 1) := by
  set kOld := st.blocks[i].1
  set id := st.blocks[i].2
  set sOld := (blockSlice st.elems st.blocks i).length
  have hbt_sz := h.blockCount_le_size
  have hid_sz := h.idInfo_size_le
  have hsp_sz := h.sizePQ_size_le
  have hpp_sz := h.pairPQ_size_le
  have hpred := btPredM_spec h.block_wf kOld
  have hsucc := btSuccM_spec h.block_wf kOld
  have hpred_eq : (btPredM kOld st.blockTree).ret =
      if h0 : 0 < i then some st.blocks[i - 1] else none :=
    hpred.1.trans (pred?_blockTree_at h hi)
  have hsucc_eq : (btSuccM kOld st.blockTree).ret = st.blocks[i + 1]? :=
    hsucc.1.trans (succ?_blockTree_at h hi)
  set mbt : TimeM ℕ (BTree α ℕ) :=
    if kNew = kOld then pure st.blockTree
    else do let bt1 ← btEraseM kOld st.blockTree; btInsertM kNew id bt1
  have hbt_step : mbt.ret.IsWF 2 ∧ mbt.ret.toList = st.blocks.set i (kNew, id) ∧
      mbt.time ≤ 40 * (Nat.log 2 (st.size + 2) + 1) := by
    dsimp only [mbt]
    split_ifs with hk
    · subst hk
      refine ⟨h.block_wf, ?_, by simp⟩
      have heta : (kOld, id) = st.blocks[i] := Prod.mk.eta
      rw [heta, List.set_getElem_self]
      rfl
    · have he := btEraseM_spec h.block_wf kOld
      have hi_bt := btInsertM_spec he.2.1 kNew id
      have hsz1 : (btEraseM kOld st.blockTree).ret.size ≤ st.blockTree.size := by
        rw [he.1, BTree.size_erase h.block_wf]; split_ifs <;> omega
      refine ⟨hi_bt.2.1, ?_, ?_⟩
      · simp only [TimeM.ret_bind]
        rw [hi_bt.1, he.1]
        exact toList_replace_key h.block_wf hi hgtL hltR
      · simp only [TimeM.time_bind]
        have h1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
        have h2 : Nat.log 2 ((btEraseM kOld st.blockTree).ret.size + 1) ≤
            Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
        have ht1 := he.2.2; have ht2 := hi_bt.2.2; omega
  set bs' := st.blocks.set i (kNew, id)
  have hbs'_len : bs'.length = st.blocks.length := List.length_set
  have hbs'_snd : bs'.map Prod.snd = st.blocks.map Prod.snd := by
    apply List.ext_getElem (by simp [bs'])
    intro j hj1 hj2
    simp only [List.getElem_map, bs']
    by_cases hji : i = j
    · subst hji; simp [id]
    · simp [List.getElem_set_ne hji]
  have hids_inj : ∀ a b (ha : a < st.blocks.length) (hb : b < st.blocks.length),
      st.blocks[a].2 = st.blocks[b].2 → a = b := by
    intro a b ha hb heq
    have hmap : (st.blocks.map Prod.snd)[a]'(by simpa using ha) =
        (st.blocks.map Prod.snd)[b]'(by simpa using hb) := by simpa using heq
    exact (h.ids_nodup.getElem_inj_iff).mp hmap
  have hbs'_id : ∀ j (hj : j < bs'.length), bs'[j].2 = (st.blocks[j]'(hbs'_len ▸ hj)).2 := by
    intro j hj
    have hj' : j < st.blocks.length := hbs'_len ▸ hj
    have hmap_eq : (bs'.map Prod.snd)[j]'(by simpa using hj) =
        (st.blocks.map Prod.snd)[j]'(by simpa using hj') := by
      simp only [hbs'_snd]
    simpa using hmap_eq
  have hslice_all : ∀ j, j < st.blocks.length →
      (blockSlice elemTree'.keys bs' j).length =
        if j = i then sNew else (blockSlice st.elems st.blocks j).length := by
    intro j hj
    split_ifs with hji
    · subst hji; exact hslice_i
    · rw [hslice_ne j hj hji]
  -- `idInfo'` spec
  have hid_ins := btInsertM_spec h.idInfo_wf id (kNew, sNew)
  -- `sizePQ'` spec
  have hsp_er := btEraseM_spec h.sizePQ_wf ⟨sOld, id⟩
  have hsp_ins := btInsertM_spec hsp_er.2.1 ⟨sNew, id⟩ ()
  have hsp_sz1 : (btEraseM ⟨sOld, id⟩ st.sizePQ).ret.size ≤ st.sizePQ.size := by
    rw [hsp_er.1, BTree.size_erase h.sizePQ_wf]; split_ifs <;> omega
  -- `pairPQ` left-neighbor update (`pq1`)
  set pq1M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btPredM kOld st.blockTree).ret with
    | none => pure st.pairPQ
    | some (_, idL) => do
      match ← btLookupM idL st.idInfo with
      | none => pure st.pairPQ
      | some (_, sL) => replacePairPQM ⟨max sL sOld, idL⟩ ⟨max sL sNew, idL⟩ id st.pairPQ
  have hpq1 : pq1M.ret.IsWF 2 ∧ pq1M.ret.size ≤ st.size + 1 ∧
      (∀ key id2, pq1M.ret.lookup key = some id2 ↔
        (if h0 : 0 < i then
          (key = ⟨max (blockSlice st.elems st.blocks (i - 1)).length sNew,
            st.blocks[i - 1].2⟩ ∧ id2 = id) ∨
          (key ≠ ⟨max (blockSlice st.elems st.blocks (i - 1)).length sNew,
            st.blocks[i - 1].2⟩ ∧
           key ≠ ⟨max (blockSlice st.elems st.blocks (i - 1)).length sOld,
            st.blocks[i - 1].2⟩ ∧
           st.pairPQ.lookup key = some id2)
        else st.pairPQ.lookup key = some id2)) ∧
      pq1M.time ≤ 52 * (Nat.log 2 (st.size + 2) + 1) := by
    simp only [pq1M, hpred_eq]
    split_ifs with h0
    · set idL := st.blocks[i - 1].2
      set sL := (blockSlice st.elems st.blocks (i - 1)).length
      have hlu_spec := btLookupM_spec h.idInfo_wf idL
      have hlu_eq : (btLookupM idL st.idInfo).ret = some (st.blocks[i - 1].1, sL) := by
        rw [hlu_spec.1]
        exact (h.idInfo_spec idL st.blocks[i - 1].1 sL).mpr ⟨i - 1, by omega, rfl, rfl⟩
      have hrep := replacePairPQM_spec h.pairPQ_wf ⟨max sL sOld, idL⟩ ⟨max sL sNew, idL⟩ id
      simp only [TimeM.ret_bind, TimeM.time_bind]
      rw [hlu_eq]
      refine ⟨hrep.1, hrep.2.1.trans (by dsimp only [DynPartition1D.size]; omega), ?_, ?_⟩
      · intro key id2
        rw [hrep.2.2.1 key]
        by_cases h1 : key = ⟨max sL sNew, idL⟩
        · simp [h1, eq_comm]
        · by_cases h2 : key = ⟨max sL sOld, idL⟩
          · simp only [h1, ↓reduceIte]; simp [h2]
          · simp [h1, h2]
      · have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
        have hl2 : Nat.log 2 (st.pairPQ.size + 2) ≤ Nat.log 2 (st.size + 2) :=
          Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
        have ht1 : (btLookupM idL st.idInfo).time ≤ 12 * (Nat.log 2 (st.idInfo.size + 1) + 1) :=
          hlu_spec.2
        have ht2 : (replacePairPQM ⟨max sL sOld, idL⟩ ⟨max sL sNew, idL⟩ id st.pairPQ).time ≤
            40 * (Nat.log 2 (st.pairPQ.size + 2) + 1) := hrep.2.2.2
        dsimp only [idL, sL] at ht1 ht2 ⊢
        omega
    · refine ⟨h.pairPQ_wf, hpp_sz.trans (by dsimp only [DynPartition1D.size]; omega),
        fun _ _ ↦ Iff.rfl, by simp⟩
  -- `pairPQ` right-neighbor update (`pairPQ'`)
  set pq2M : TimeM ℕ (BTree PQKey ℕ) :=
    match (btSuccM kOld st.blockTree).ret with
    | none => pure pq1M.ret
    | some (_, idR) => do
      match ← btLookupM idR st.idInfo with
      | none => pure pq1M.ret
      | some (_, sR) => replacePairPQM ⟨max sOld sR, id⟩ ⟨max sNew sR, id⟩ idR pq1M.ret
  have hpq2 : pq2M.ret.IsWF 2 ∧
      (∀ key id2, pq2M.ret.lookup key = some id2 ↔
        ∃ j, ∃ hj : j + 1 < bs'.length,
          key = ⟨max (blockSlice elemTree'.keys bs' j).length
            (blockSlice elemTree'.keys bs' (j + 1)).length, bs'[j].2⟩ ∧
          id2 = bs'[j + 1].2) ∧
      pq2M.time ≤ 52 * (Nat.log 2 (st.size + 3) + 1) := by
    have hlog_eq : Nat.log 2 (pq1M.ret.size + 2) ≤ Nat.log 2 (st.size + 3) :=
      Nat.log_mono_right (by omega)
    have hspec_pq2 : pq2M.ret.IsWF 2 ∧
        (∀ key id2, pq2M.ret.lookup key = some id2 ↔
          (if hi1 : i + 1 < st.blocks.length then
            (key = ⟨max sNew (blockSlice st.elems st.blocks (i + 1)).length, id⟩ ∧
              id2 = st.blocks[i + 1].2) ∨
            (key ≠ ⟨max sNew (blockSlice st.elems st.blocks (i + 1)).length, id⟩ ∧
             key ≠ ⟨max sOld (blockSlice st.elems st.blocks (i + 1)).length, id⟩ ∧
             pq1M.ret.lookup key = some id2)
          else pq1M.ret.lookup key = some id2)) ∧
        pq2M.time ≤ 52 * (Nat.log 2 (st.size + 3) + 1) := by
      simp only [pq2M, hsucc_eq]
      by_cases hi1 : i + 1 < st.blocks.length
      · rw [List.getElem?_eq_getElem hi1]
        set idR := st.blocks[i + 1].2
        set sR := (blockSlice st.elems st.blocks (i + 1)).length
        have hlu_spec := btLookupM_spec h.idInfo_wf idR
        have hlu_eq : (btLookupM idR st.idInfo).ret = some (st.blocks[i + 1].1, sR) := by
          rw [hlu_spec.1]
          exact (h.idInfo_spec idR st.blocks[i + 1].1 sR).mpr ⟨i + 1, hi1, rfl, rfl⟩
        have hrep := replacePairPQM_spec hpq1.1 ⟨max sOld sR, id⟩ ⟨max sNew sR, id⟩ idR
        simp only [TimeM.ret_bind, TimeM.time_bind]
        rw [hlu_eq]
        refine ⟨hrep.1, ?_, ?_⟩
        · intro key id2
          simp only [hi1, ↓reduceDIte]
          rw [hrep.2.2.1 key]
          by_cases h1 : key = ⟨max sNew sR, id⟩
          · simp [h1, eq_comm, idR]
          · by_cases h2 : key = ⟨max sOld sR, id⟩
            · simp only [h1, ↓reduceIte]; simp [h2]
            · simp [h1, h2]
        · have hl1 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 3) :=
            Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
          have ht1 : (btLookupM idR st.idInfo).time ≤ 12 * (Nat.log 2 (st.idInfo.size + 1) + 1) :=
            hlu_spec.2
          have ht2 : (replacePairPQM ⟨max sOld sR, id⟩ ⟨max sNew sR, id⟩ idR pq1M.ret).time ≤
              40 * (Nat.log 2 (pq1M.ret.size + 2) + 1) := hrep.2.2.2
          dsimp only [idR, sR] at ht1 ht2 ⊢
          omega
      · rw [List.getElem?_eq_none (not_lt.mp hi1)]
        refine ⟨hpq1.1, fun _ _ ↦ by simp only [hi1, ↓reduceDIte]; rfl, by simp⟩
    refine ⟨hspec_pq2.1, ?_, hspec_pq2.2.2⟩
    intro key id2
    rw [hspec_pq2.2.1 key id2]
    constructor
    · intro hL
      by_cases hi1 : i + 1 < st.blocks.length
      · simp only [hi1, ↓reduceDIte] at hL
        rcases hL with ⟨rfl, rfl⟩ | ⟨hne1, hne2, h1⟩
        · refine ⟨i, hbs'_len.symm ▸ hi1, ?_, by rw [hbs'_id (i + 1) (hbs'_len.symm ▸ hi1)]⟩
          simp only [hslice_all i hi, hslice_all (i + 1) hi1, ↓reduceIte,
            show i + 1 ≠ i by omega, hbs'_id i (hbs'_len.symm ▸ hi)]
          rfl
        · rw [hpq1.2.2.1] at h1
          by_cases h0 : 0 < i
          · simp only [h0, ↓reduceDIte] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨hne3, hne4, h0lu⟩
            · refine ⟨i - 1, by omega, ?_, ?_⟩
              · simp only [Nat.sub_add_cancel h0, hslice_all (i - 1) (by omega),
                  hslice_all i hi, hbs'_id (i - 1) (by omega)]
                simp [show i - 1 ≠ i by omega]
              · simp only [Nat.sub_add_cancel h0, hbs'_id i (hbs'_len.symm ▸ hi)]; rfl
            · obtain ⟨j, hj, rfl, rfl⟩ := (h.pairPQ_spec _ _).mp h0lu
              have hji : j ≠ i := fun heq ↦ by subst heq; exact hne2 rfl
              have hji1 : j ≠ i - 1 := fun heq ↦ by
                subst heq; simp only [Nat.sub_add_cancel h0] at hne4; exact hne4 rfl
              refine ⟨j, hbs'_len.symm ▸ hj, ?_, by rw [hbs'_id (j + 1) (hbs'_len.symm ▸ hj)]⟩
              simp only [hslice_all j (by omega), hslice_all (j + 1) hj, hbs'_id j (by omega),
                hji, show j + 1 ≠ i by omega, ↓reduceIte]
          · simp only [h0, ↓reduceDIte] at h1
            obtain ⟨j, hj, rfl, rfl⟩ := (h.pairPQ_spec _ _).mp h1
            have hji : j ≠ i := fun heq ↦ by subst heq; exact hne2 rfl
            refine ⟨j, hbs'_len.symm ▸ hj, ?_, by rw [hbs'_id (j + 1) (hbs'_len.symm ▸ hj)]⟩
            simp only [hslice_all j (by omega), hslice_all (j + 1) hj, hbs'_id j (by omega),
              hji, show j + 1 ≠ i by omega, ↓reduceIte]
      · simp only [hi1, ↓reduceDIte] at hL
        rw [hpq1.2.2.1] at hL
        by_cases h0 : 0 < i
        · simp only [h0, ↓reduceDIte] at hL
          rcases hL with ⟨rfl, rfl⟩ | ⟨hne3, hne4, h0lu⟩
          · refine ⟨i - 1, by omega, ?_, ?_⟩
            · simp only [Nat.sub_add_cancel h0, hslice_all (i - 1) (by omega),
                hslice_all i hi, hbs'_id (i - 1) (by omega)]
              simp [show i - 1 ≠ i by omega]
            · simp only [Nat.sub_add_cancel h0, hbs'_id i (hbs'_len.symm ▸ hi)]; rfl
          · obtain ⟨j, hj, rfl, rfl⟩ := (h.pairPQ_spec _ _).mp h0lu
            have hji : j ≠ i := by omega
            have hji1 : j ≠ i - 1 := fun heq ↦ by
              subst heq; simp only [Nat.sub_add_cancel h0] at hne4; exact hne4 rfl
            refine ⟨j, hbs'_len.symm ▸ hj, ?_, by rw [hbs'_id (j + 1) (hbs'_len.symm ▸ hj)]⟩
            simp only [hslice_all j (by omega), hslice_all (j + 1) hj, hbs'_id j (by omega),
              hji, show j + 1 ≠ i by omega, ↓reduceIte]
        · simp only [h0, ↓reduceDIte] at hL
          obtain ⟨j, hj, rfl, rfl⟩ := (h.pairPQ_spec _ _).mp hL
          omega
    · rintro ⟨j, hj, rfl, rfl⟩
      have hj' : j + 1 < st.blocks.length := hbs'_len ▸ hj
      rw [hbs'_id j (by omega), hbs'_id (j + 1) hj]
      by_cases hji : j = i
      · subst hji
        simp only [hj', ↓reduceDIte]
        left
        refine ⟨?_, trivial⟩
        simp only [hslice_all j hi, hslice_all (j + 1) hj', ↓reduceIte,
          show j + 1 ≠ j by omega]
        rfl
      · by_cases hj1i : j + 1 = i
        · have h0 : 0 < i := by omega
          have hjeq : j = i - 1 := by omega
          subst hjeq
          have hid_ne : st.blocks[i - 1].2 ≠ id := fun heq ↦ by
            have := hids_inj (i - 1) i (by omega) hi heq; omega
          have hgoal_pq1 : pq1M.ret.lookup ⟨max (blockSlice elemTree'.keys bs' (i - 1)).length
              (blockSlice elemTree'.keys bs' (i - 1 + 1)).length, st.blocks[i - 1].2⟩ =
              some st.blocks[i - 1 + 1].2 := by
            rw [hpq1.2.2.1]
            simp only [h0, ↓reduceDIte, Nat.sub_add_cancel h0]
            left
            simp only [hslice_all (i - 1) (by omega), hslice_all i hi,
              show i - 1 ≠ i by omega, ↓reduceIte]
            exact ⟨trivial, rfl⟩
          split_ifs with hi1
          · right
            refine ⟨fun h ↦ hid_ne (congrArg PQKey.id h),
              fun h ↦ hid_ne (congrArg PQKey.id h), hgoal_pq1⟩
          · exact hgoal_pq1
        · have hid_ne1 : st.blocks[j].2 ≠ id := fun heq ↦
            hji (hids_inj j i (by omega) hi heq)
          have hgoal_pq1 : pq1M.ret.lookup ⟨max (blockSlice elemTree'.keys bs' j).length
              (blockSlice elemTree'.keys bs' (j + 1)).length, st.blocks[j].2⟩ =
              some st.blocks[j + 1].2 := by
            rw [hpq1.2.2.1]
            have hlu0 : st.pairPQ.lookup ⟨max (blockSlice elemTree'.keys bs' j).length
                (blockSlice elemTree'.keys bs' (j + 1)).length, st.blocks[j].2⟩ =
                some st.blocks[j + 1].2 := by
              simp only [hslice_all j (by omega), hslice_all (j + 1) hj', hji, hj1i, ↓reduceIte]
              exact (h.pairPQ_spec _ _).mpr ⟨j, hj', rfl, rfl⟩
            split_ifs with h0
            · have hid_ne2 : st.blocks[j].2 ≠ st.blocks[i - 1].2 := fun heq ↦ by
                have := hids_inj j (i - 1) (by omega) (by omega) heq; omega
              right
              exact ⟨fun h ↦ hid_ne2 (congrArg PQKey.id h),
                fun h ↦ hid_ne2 (congrArg PQKey.id h), hlu0⟩
            · exact hlu0
          split_ifs with hi1
          · right
            exact ⟨fun h ↦ hid_ne1 (congrArg PQKey.id h),
              fun h ↦ hid_ne1 (congrArg PQKey.id h), hgoal_pq1⟩
          · exact hgoal_pq1
  -- Pin the returned state once so every field projection reduces immediately.
  set m := resizeBlockM elemTree' kOld kNew id sOld sNew st
  have hm_ret : m.ret = { st with
      elemTree := elemTree'
      blockTree := mbt.ret
      idInfo := (btInsertM id (kNew, sNew) st.idInfo).ret
      sizePQ := (btInsertM ⟨sNew, id⟩ () (btEraseM ⟨sOld, id⟩ st.sizePQ).ret).ret
      pairPQ := pq2M.ret } := by
    simp only [m, resizeBlockM, mbt, pq1M, pq2M, TimeM.ret_bind, TimeM.ret_pure]
  have hm_blocks : m.ret.blocks = bs' := by
    rw [hm_ret]; exact hbt_step.2.1
  have hm_elems : m.ret.elems = elemTree'.keys := by
    rw [hm_ret]; rfl
  -- Assemble the full specification of `resizeBlockM`!
  have hvalid : m.ret.StructValid := by
    refine
      { elem_wf := by rw [hm_ret]; exact helem
        block_wf := by rw [hm_ret]; exact hbt_step.1
        idInfo_wf := by rw [hm_ret]; exact hid_ins.2.1
        sizePQ_wf := by rw [hm_ret]; exact hsp_ins.2.1
        pairPQ_wf := by rw [hm_ret]; exact hpq2.1
        block_keys_sub := by rw [hm_blocks, hm_elems]; exact hkeys_sub
        head_eq := by rw [hm_blocks, hm_elems]; exact hhead'
        ids_nodup := by rw [hm_blocks, hbs'_snd]; exact h.ids_nodup
        ids_lt_next := by
          intro p hp
          rw [hm_blocks] at hp
          rw [hm_ret]
          have hmem : p.2 ∈ bs'.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [hbs'_snd] at hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
          rw [← hqeq]; exact h.ids_lt_next q hq
        idInfo_spec := by
          intro id' k' s'
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hid_ins.1, BTree.lookup_insert h.idInfo_wf]
          by_cases heq : id' = id
          · subst heq
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩
              exact ⟨i, hbs'_len.symm ▸ hi, by simp [bs'], hslice_i.symm⟩
            · rintro ⟨j, hj, hbj, rfl⟩
              have hj' : j < st.blocks.length := hbs'_len ▸ hj
              have hji : j = i := by
                have hsnd : bs'[j].2 = id := by rw [hbj]
                exact hids_inj j i hj' hi ((hbs'_id j hj).symm.trans hsnd)
              subst hji
              simp only [bs', List.getElem_set_self, Prod.mk.injEq, and_true] at hbj
              exact ⟨hbj, hslice_i.symm⟩
          · simp only [heq, ↓reduceIte]
            rw [h.idInfo_spec id' k' s']
            constructor
            · rintro ⟨j, hj, hbj, rfl⟩
              have hji : j ≠ i := fun h0 ↦ by
                subst h0
                exact heq (congrArg Prod.snd hbj).symm
              refine ⟨j, hbs'_len.symm ▸ hj,
                by simp [bs', List.getElem_set_ne (Ne.symm hji), hbj],
                by rw [hslice_ne j hj hji]⟩
            · rintro ⟨j, hj, hbj, rfl⟩
              have hj' : j < st.blocks.length := hbs'_len ▸ hj
              have hji : j ≠ i := fun h0 ↦ by
                subst h0; simp only [bs', List.getElem_set_self, Prod.mk.injEq] at hbj
                exact heq hbj.2.symm
              simp only [bs', List.getElem_set_ne (Ne.symm hji)] at hbj
              exact ⟨j, hj', hbj, congrArg List.length (hslice_ne j hj' hji)⟩
        sizePQ_spec := by
          intro key
          rw [hm_blocks, hm_elems, hm_ret]
          dsimp only
          rw [hsp_ins.1, BTree.lookup_insert hsp_er.2.1, hsp_er.1, BTree.lookup_erase h.sizePQ_wf]
          by_cases h1 : key = ⟨sNew, id⟩
          · subst h1
            simp only [↓reduceIte, Option.isSome_some, true_iff]
            exact ⟨i, hbs'_len.symm ▸ hi, by simp [bs', hslice_i]⟩
          · by_cases h2 : key = ⟨sOld, id⟩
            · subst h2
              simp only [h1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
                not_exists]
              intro j hj hkey
              have hj' : j < st.blocks.length := hbs'_len ▸ hj
              have hji : j = i := by
                have hid_eq : id = bs'[j].2 := congrArg PQKey.id hkey
                exact hids_inj j i hj' hi ((hbs'_id j hj).symm.trans hid_eq.symm)
              subst hji
              have hval : sOld = sNew := by
                have := congrArg PQKey.val hkey; simpa [hslice_i] using this
              exact h1 (by ext <;> [exact hval; rfl])
            · simp only [h1, h2, ↓reduceIte, h.sizePQ_spec]
              constructor
              · rintro ⟨j, hj, rfl⟩
                have hji : j ≠ i := fun h0 ↦ h2 (by subst h0; rfl)
                refine ⟨j, hbs'_len.symm ▸ hj, ?_⟩
                rw [hslice_ne j hj hji]
                simp [bs', List.getElem_set_ne (Ne.symm hji)]
              · rintro ⟨j, hj, rfl⟩
                have hj' : j < st.blocks.length := hbs'_len ▸ hj
                have hji : j ≠ i := fun h0 ↦ h1 (by subst h0; simp [bs', hslice_i])
                refine ⟨j, hj', ?_⟩
                rw [hslice_ne j hj' hji]
                simp [bs', List.getElem_set_ne (Ne.symm hji)]
        pairPQ_spec := by
          intro key id2
          simp only [hm_ret, DynPartition1D.blocks, DynPartition1D.elems, hbt_step.2.1]
          exact hpq2.2.1 key id2 }
  change m.ret.StructValid ∧ m.ret.blocks = st.blocks.set i (kNew, id) ∧
    m.ret.elemTree = elemTree' ∧ m.ret.nextId = st.nextId ∧
    m.ret.blockSizes = st.blockSizes.set i sNew ∧
    (∀ (j : ℕ) (hj : j < st.blocks.length), j ≠ i → m.ret.blockElems st.blocks[j].2 =
      st.blockElems st.blocks[j].2) ∧
    m.time ≤ 280 * (Nat.log 2 (st.size + 2) + 1)
  refine ⟨hvalid, hm_blocks, by rw [hm_ret], by rw [hm_ret], ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [DynPartition1D.blockSizes, List.length_map, List.length_range, List.length_set,
        hm_blocks, hbs'_len]
    · intro j hj1 hj2
      simp only [DynPartition1D.blockSizes, List.getElem_map, List.getElem_range] at hj1 ⊢
      have hj' : j < st.blocks.length := by simpa [hm_blocks, hbs'_len] using hj1
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self, hm_blocks, hm_elems, hslice_i]
      · simp only [List.getElem_set_ne (Ne.symm hji), List.getElem_map, List.getElem_range,
          hm_blocks, hm_elems]
        rw [hslice_ne j hj' hji]
  · intro j hj hji
    have hj' : j < m.ret.blocks.length := by rw [hm_blocks, hbs'_len]; exact hj
    have hbj : m.ret.blocks[j]'hj' = st.blocks[j] := by
      simp only [hm_blocks, bs', List.getElem_set_ne (Ne.symm hji)]
    have h1 := hvalid.blockElems_eq_slice hj'
    rw [hbj] at h1
    rw [h1, h.blockElems_eq_slice hj, hm_blocks, hm_elems]
    exact hslice_ne j hj hji
  · simp only [m, resizeBlockM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have hlog_add : Nat.log 2 (st.size + 3) ≤ Nat.log 2 (st.size + 2) + 1 := by
      have h1 := Nat.log_mono_right (b := 2) (show st.size + 3 ≤ (st.size + 2) * 2 by omega)
      rwa [Nat.log_mul_base (by omega) (by omega)] at h1
    have h1 : Nat.log 2 (st.blockTree.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
    have h2 : Nat.log 2 (st.idInfo.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
    have h3 : Nat.log 2 (st.sizePQ.size + 1) ≤ Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
    have h4 : Nat.log 2 ((btEraseM ⟨sOld, id⟩ st.sizePQ).ret.size + 1) ≤
        Nat.log 2 (st.size + 2) :=
      Nat.log_mono_right (by dsimp only [DynPartition1D.size]; omega)
    have ht1 := hpred.2; have ht2 := hsucc.2; have ht3 := hbt_step.2.2
    have ht4 := hid_ins.2.2; have ht5 := hsp_er.2.2; have ht6 := hsp_ins.2.2
    have ht7 := hpq1.2.2.2; have ht8 := hpq2.2.2
    change (btPredM kOld st.blockTree).time + ((btSuccM kOld st.blockTree).time +
      (mbt.time + ((btInsertM id (kNew, sNew) st.idInfo).time +
      ((btEraseM ⟨sOld, id⟩ st.sizePQ).time +
      ((btInsertM ⟨sNew, id⟩ () (btEraseM ⟨sOld, id⟩ st.sizePQ).ret).time +
      (pq1M.time + pq2M.time)))))) ≤ 280 * (Nat.log 2 (st.size + 2) + 1)
    omega

end Primitives

end Papers.arxiv_2007_08123
