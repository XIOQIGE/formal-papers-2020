module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Array-with-Holes vs. Node Lists and `BigArray` Data Structure Bounds

Formalizes the data-structure and iteration-complexity results from §1.4 (`sec:bakcompiler`,
`main.tex:289-305`) and §2.2 (`sec:arraystolists`, `main.tex:379-398`) of *Improving the GP 2
Compiler* (Campbell, Romo, Plump, `arXiv:2002.02914`).

## Main definitions

- `firstLiveProbes`, `deleteFirstLive`, `holeArrayDeleteAllProbes`: probe-count model of Bak's
  node array with holes (`main.tex:289-304`).
- `LiveNodeList`: linked list of live nodes skipping deleted slots in constant time
  (`main.tex:381, 395`).
- `bigArrayChunkSize`, `bigArrayCapacity`, `bigArrayChunk`, `bigArrayOffset`, `bigArrayIndex`:
  geometric chunk layout (`2, 4, 8, ...`) and MSB-based `O(1)` address computation of
  `BigArray` (`main.tex:387`).
- `BigArrayStore`: pointer-stable `BigArray` store with embedded hole free list
  (`main.tex:391-393`).

## Main results

- `holeArray_deleteAll_probes_eq`: deleting all `n` nodes in Bak's array-with-holes
  (`is-discrete.gp2`) takes exactly `n * (n + 1) / 2` probes (quadratic time, `main.tex:304`).
- `liveNodeList_deleteAll_steps_eq` & `holeArray_vs_liveNodeList_ratio`: linked-list iteration
  takes exactly `n` steps (linear time, `main.tex:381`), skipping `h` holes in `1` step vs.
  `h + 1` probes.
- `bigArrayCapacity_eq` & `bigArrayLocateEquiv`: exact capacity `2 ^ (m + 1) - 2` and bijection
  `ℕ ≃ (k : ℕ) × Fin (bigArrayChunkSize k)` validating `O(1)` MSB lookup (`main.tex:387`).
- `bigArray_subarray_allocs_bound` & `bigArray_outer_reallocs_bound`: `O(log n)` sub-array
  allocations and `O(log log n)` outer pointer-table reallocations (`main.tex:387`).
- `BigArrayStore.alloc_pointer_stable` & `BigArrayStore.delete_pointer_stable`: `O(1)` hole
  deletion/reuse and pointer stability under growth (`main.tex:391-393`).
-/

public section

namespace Papers.arxiv_2002_02914

/-! ### Part 1: Array-with-Holes vs. Live Node List Iteration (§1.4 & §2.2) -/

/-- Number of slot probes needed to scan from index `0` to the first live entry (`true`) in
Bak's node array with holes (`false` = hole, `true` = live node; `main.tex:291-293`). -/
@[expose] def firstLiveProbes : List Bool → ℕ
  | [] => 0
  | true :: _ => 1
  | false :: rest => 1 + firstLiveProbes rest

/-- Index of the first live entry in a hole-array, if any. -/
@[expose] def firstLiveIndex : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: rest => (firstLiveIndex rest).map (· + 1)

/-- One match-and-delete step of `is-discrete.gp2` in Bak's array-with-holes (`main.tex:293`):
scan from index `0` to the first live node, charge `firstLiveProbes a`, and overwrite that
entry with a hole (`false`). -/
@[expose] def deleteFirstLive (a : List Bool) : List Bool × ℕ :=
  match firstLiveIndex a with
  | none => (a, firstLiveProbes a)
  | some idx => (a.set idx false, firstLiveProbes a)

/-- Total scan probes for `k` sequential match-and-delete steps on a hole-array. -/
@[expose] def holeArrayDeleteSteps : ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, a =>
      let res := deleteFirstLive a
      res.2 + holeArrayDeleteSteps k res.1

/-- Total scan probes required by Bak's array-with-holes to delete all `n` nodes of a discrete
graph (`is-discrete.gp2`, `main.tex:296-304`). -/
@[expose] def holeArrayDeleteAllProbes (n : ℕ) : ℕ :=
  holeArrayDeleteSteps n (List.replicate n true)

lemma firstLiveProbes_holes_prefix (h m : ℕ) :
    firstLiveProbes (List.replicate h false ++ List.replicate (m + 1) true) = h + 1 := by
  induction h with
  | zero => simp [List.replicate_succ, firstLiveProbes]
  | succ h ih =>
      rw [List.replicate_succ, List.cons_append, firstLiveProbes, ih]
      omega

lemma firstLiveIndex_holes_prefix (h m : ℕ) :
    firstLiveIndex (List.replicate h false ++ List.replicate (m + 1) true) = some h := by
  induction h with
  | zero => simp [List.replicate_succ, firstLiveIndex]
  | succ h ih =>
      rw [List.replicate_succ, List.cons_append, firstLiveIndex, ih]
      rfl

lemma set_holes_prefix (h m : ℕ) :
    (List.replicate h false ++ List.replicate (m + 1) true).set h false =
      List.replicate (h + 1) false ++ List.replicate m true := by
  induction h with
  | zero => simp [List.replicate_succ]
  | succ h ih =>
      rw [List.replicate_succ, List.cons_append, List.set_cons_succ, ih]
      rfl

lemma deleteFirstLive_holes_prefix (h m : ℕ) :
    deleteFirstLive (List.replicate h false ++ List.replicate (m + 1) true) =
      (List.replicate (h + 1) false ++ List.replicate m true, h + 1) := by
  simp only [deleteFirstLive, firstLiveIndex_holes_prefix, firstLiveProbes_holes_prefix,
    set_holes_prefix]

private lemma holeArrayDeleteSteps_holes_prefix (m h : ℕ) :
    2 * holeArrayDeleteSteps m (List.replicate h false ++ List.replicate m true) =
      m * (2 * h + m + 1) := by
  induction m generalizing h with
  | zero => simp [holeArrayDeleteSteps]
  | succ m ih =>
      simp only [holeArrayDeleteSteps, deleteFirstLive_holes_prefix]
      have hrec := ih (h + 1)
      nlinarith

/-- Exact quadratic scan cost of `is-discrete.gp2` in Bak's array-with-holes (`main.tex:304`):
deleting all `n` nodes performs `n * (n + 1) / 2` slot probes. -/
theorem holeArray_deleteAll_probes_eq (n : ℕ) :
    2 * holeArrayDeleteAllProbes n = n * (n + 1) := by
  have h := holeArrayDeleteSteps_holes_prefix n 0
  simp only [List.replicate_zero, List.nil_append, mul_zero, zero_add] at h
  exact h

/-- Quadratic lower bound `n ^ 2 ≤ 2 * holeArrayDeleteAllProbes n` (`main.tex:304`). -/
theorem holeArray_deleteAll_quadratic_lower (n : ℕ) :
    n ^ 2 ≤ 2 * holeArrayDeleteAllProbes n := by
  rw [holeArray_deleteAll_probes_eq]
  nlinarith

/-- State of the improved compiler's live node linked list (`NodeList`, `main.tex:381, 395`),
tracking the duplicate-free list of currently live nodes together with the count of deleted
hole slots skipped in `O(1)`. -/
@[ext] structure LiveNodeList (V : Type*) where
  /-- Currently live nodes in iteration order. -/
  live : List V
  /-- Live list contains no duplicates. -/
  live_nodup : live.Nodup
  /-- Count of deleted node slots (holes) skipped by the linked list. -/
  holeCount : ℕ

/-- Deleting the head live node in `LiveNodeList` takes `1` step regardless of `holeCount`
(`main.tex:381`). -/
def LiveNodeList.deleteHead {V : Type*} (L : LiveNodeList V) : LiveNodeList V × ℕ :=
  match h : L.live with
  | [] => (L, 0)
  | _ :: rest =>
      (⟨rest, (List.nodup_cons.mp (h ▸ L.live_nodup)).2, L.holeCount + 1⟩, 1)

/-- Total node-access steps for `k` sequential head deletions in `LiveNodeList`. -/
def LiveNodeList.deleteSteps {V : Type*} : ℕ → LiveNodeList V → ℕ
  | 0, _ => 0
  | k + 1, L =>
      let res := L.deleteHead
      res.2 + deleteSteps k res.1

/-- Initial `LiveNodeList` of `n` nodes `Fin n` with `0` holes. -/
def LiveNodeList.ofFin (n : ℕ) : LiveNodeList (Fin n) where
  live := List.finRange n
  live_nodup := List.nodup_finRange n
  holeCount := 0

/-- Total node-access steps to delete all `n` nodes using `LiveNodeList` (`main.tex:381`). -/
def liveNodeListDeleteAllSteps (n : ℕ) : ℕ :=
  LiveNodeList.deleteSteps n (LiveNodeList.ofFin n)

lemma LiveNodeList.deleteHead_steps_of_nonempty {V : Type*} (L : LiveNodeList V)
    (hne : L.live ≠ []) :
    L.deleteHead.2 = 1 := by
  rcases L with ⟨live, nodup, holes⟩
  cases live with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Skipping a prefix of `h` deleted slots before the next live node takes `1` step in
`LiveNodeList`, versus `h + 1` probes in Bak's array-with-holes (`main.tex:381`). -/
theorem liveNodeList_skip_holes_const {V : Type*} (L : LiveNodeList V) (hne : L.live ≠ [])
    (h m : ℕ) :
    L.deleteHead.2 = 1 ∧
    firstLiveProbes (List.replicate h false ++ List.replicate (m + 1) true) = h + 1 :=
  ⟨L.deleteHead_steps_of_nonempty hne, firstLiveProbes_holes_prefix h m⟩

private lemma liveNodeList_deleteSteps_eq_length {V : Type*} :
    ∀ (k : ℕ) (L : LiveNodeList V), L.live.length = k → LiveNodeList.deleteSteps k L = k
  | 0, _, _ => rfl
  | k + 1, ⟨live, nodup, holes⟩, hlen => by
      cases live with
      | nil => simp at hlen
      | cons x rest =>
          have hrest : rest.length = k := by
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            exact hlen
          have hrec := liveNodeList_deleteSteps_eq_length k
            ⟨rest, (List.nodup_cons.mp nodup).2, holes + 1⟩ hrest
          simp only [LiveNodeList.deleteSteps, LiveNodeList.deleteHead]
          omega

/-- Exact linear step count of `is-discrete.gp2` using `LiveNodeList` (`main.tex:381`):
deleting all `n` nodes takes exactly `n` steps. -/
theorem liveNodeList_deleteAll_steps_eq (n : ℕ) :
    liveNodeListDeleteAllSteps n = n := by
  apply liveNodeList_deleteSteps_eq_length
  simp [LiveNodeList.ofFin]

/-- Exact separation between Bak's array-with-holes and the new `NodeList` representation
(`main.tex:304, 381`): `2 * holeArrayDeleteAllProbes n = (n + 1) * liveNodeListDeleteAllSteps n`,
and for all `n ≥ 2` the linked list is strictly faster. -/
theorem holeArray_vs_liveNodeList_ratio (n : ℕ) :
    2 * holeArrayDeleteAllProbes n = (n + 1) * liveNodeListDeleteAllSteps n := by
  rw [holeArray_deleteAll_probes_eq, liveNodeList_deleteAll_steps_eq]
  ring

theorem liveNodeList_strictly_faster_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    liveNodeListDeleteAllSteps n < holeArrayDeleteAllProbes n := by
  have h := holeArray_vs_liveNodeList_ratio n
  rw [liveNodeList_deleteAll_steps_eq] at h ⊢
  nlinarith

/-! ### Part 2: `BigArray` Geometric Chunk Layout, MSB Indexing, and Pointer Stability (§2.2) -/

/-- Size of sub-array `k` in `BigArray` (`main.tex:387`): chunk `0` stores `2` elements,
chunk `1` stores `4`, chunk `k` stores `2 ^ (k + 1)`. -/
@[expose] def bigArrayChunkSize (k : ℕ) : ℕ :=
  2 ^ (k + 1)

/-- Total element capacity of the first `m` sub-arrays in `BigArray`. -/
def bigArrayCapacity (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, bigArrayChunkSize k

/-- Exact closed form for the capacity of `m` `BigArray` sub-arrays: `2 ^ (m + 1) - 2`. -/
theorem bigArrayCapacity_eq (m : ℕ) :
    bigArrayCapacity m = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp [bigArrayCapacity]
  | succ m ih =>
      rw [bigArrayCapacity, Finset.sum_range_succ, ← bigArrayCapacity, ih, bigArrayChunkSize]
      have hpow : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
      have hnext : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
        rw [pow_succ, mul_two]
      omega

/-- Sub-array index of global index `i` computed in `O(1)` from the MSB position of `i + 2`
(`main.tex:387`). -/
@[expose] def bigArrayChunk (i : ℕ) : ℕ :=
  Nat.log2 (i + 2) - 1

/-- Within-chunk offset of global index `i` computed in `O(1)` (`main.tex:387`). -/
@[expose] def bigArrayOffset (i : ℕ) : ℕ :=
  (i + 2) - 2 ^ Nat.log2 (i + 2)

/-- Inverse map recovering global index from `(chunk, offset)`. -/
@[expose] def bigArrayIndex (k : ℕ) (o : Fin (bigArrayChunkSize k)) : ℕ :=
  (2 ^ (k + 1) - 2) + o.val

private lemma one_le_log2_add_two (i : ℕ) : 1 ≤ Nat.log2 (i + 2) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

/-- The computed offset of index `i` lies strictly within the computed chunk size. -/
theorem bigArrayOffset_lt (i : ℕ) :
    bigArrayOffset i < bigArrayChunkSize (bigArrayChunk i) := by
  have h1 : 1 ≤ Nat.log2 (i + 2) := one_le_log2_add_two i
  have hchunk : bigArrayChunk i + 1 = Nat.log2 (i + 2) := by
    simp only [bigArrayChunk]
    omega
  rw [bigArrayChunkSize, hchunk, bigArrayOffset]
  have hle : 2 ^ Nat.log2 (i + 2) ≤ i + 2 := Nat.log2_self_le (by omega)
  have hlt : i + 2 < 2 ^ (Nat.log2 (i + 2) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) (i + 2)
  rw [pow_succ, mul_two] at hlt
  omega

/-- The MSB-based `BigArray` locator maps `(chunk i, offset i)` back to `i`. -/
theorem bigArrayIndex_locate (i : ℕ) :
    bigArrayIndex (bigArrayChunk i) ⟨bigArrayOffset i, bigArrayOffset_lt i⟩ = i := by
  have h1 : 1 ≤ Nat.log2 (i + 2) := one_le_log2_add_two i
  have hchunk : bigArrayChunk i + 1 = Nat.log2 (i + 2) := by
    simp only [bigArrayChunk]
    omega
  have hle : 2 ^ Nat.log2 (i + 2) ≤ i + 2 := Nat.log2_self_le (by omega)
  have h2 : 2 ≤ 2 ^ Nat.log2 (i + 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Nat.log2 (i + 2) := Nat.pow_le_pow_right (by norm_num) h1
  simp only [bigArrayIndex, bigArrayOffset, hchunk]
  omega

/-- `bigArrayChunk` is a left inverse to `bigArrayIndex`. -/
theorem bigArrayChunk_index (k : ℕ) (o : Fin (bigArrayChunkSize k)) :
    bigArrayChunk (bigArrayIndex k o) = k := by
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  have hadd : bigArrayIndex k o + 2 = 2 ^ (k + 1) + o.val := by
    simp only [bigArrayIndex]
    omega
  have hlog : Nat.log2 (bigArrayIndex k o + 2) = k + 1 := by
    rw [hadd, Nat.log2_eq_log_two]
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by omega)
      have ho : o.val < 2 ^ (k + 1) := o.isLt
      rw [pow_succ, mul_two]
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  simp only [bigArrayChunk, hlog]
  omega

/-- `bigArrayOffset` is a left inverse to `bigArrayIndex`. -/
theorem bigArrayOffset_index (k : ℕ) (o : Fin (bigArrayChunkSize k)) :
    bigArrayOffset (bigArrayIndex k o) = o.val := by
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  have hadd : bigArrayIndex k o + 2 = 2 ^ (k + 1) + o.val := by
    simp only [bigArrayIndex]
    omega
  have hlog : Nat.log2 (bigArrayIndex k o + 2) = k + 1 := by
    have hc := bigArrayChunk_index k o
    have h1 := one_le_log2_add_two (bigArrayIndex k o)
    simp only [bigArrayChunk] at hc
    omega
  rw [bigArrayOffset, hlog, hadd]
  omega

/-- Exact bijection `ℕ ≃ (k : ℕ) × Fin (bigArrayChunkSize k)` validating `O(1)` MSB-based
`BigArray` addressing (`main.tex:387`). -/
def bigArrayLocateEquiv : ℕ ≃ (k : ℕ) × Fin (bigArrayChunkSize k) where
  toFun i := ⟨bigArrayChunk i, ⟨bigArrayOffset i, bigArrayOffset_lt i⟩⟩
  invFun p := bigArrayIndex p.1 p.2
  left_inv i := bigArrayIndex_locate i
  right_inv p := by
    rcases p with ⟨k, o⟩
    apply Sigma.ext (bigArrayChunk_index k o)
    refine (Fin.heq_ext_iff ?_).mpr ?_
    · dsimp only
      rw [bigArrayChunk_index k o]
    · exact bigArrayOffset_index k o

/-- Global index `i` fits within the first `m` sub-arrays iff `bigArrayChunk i < m`. -/
theorem lt_bigArrayCapacity_iff_chunk_lt (i m : ℕ) :
    i < bigArrayCapacity m ↔ bigArrayChunk i < m := by
  rw [bigArrayCapacity_eq]
  have h1 : 1 ≤ Nat.log 2 (i + 2) := by
    rw [← Nat.log2_eq_log_two]
    exact one_le_log2_add_two i
  have h2 : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
  constructor
  · intro hi
    have hlt : i + 2 < 2 ^ (m + 1) := by omega
    have hlog : Nat.log 2 (i + 2) < m + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
    rw [bigArrayChunk, Nat.log2_eq_log_two]
    omega
  · intro hlt
    have hlog : Nat.log 2 (i + 2) < m + 1 := by
      rw [bigArrayChunk, Nat.log2_eq_log_two] at hlt
      omega
    have hpow : i + 2 < 2 ^ (m + 1) := by
      have hsucc : Nat.log 2 (i + 2) + 1 ≤ m + 1 := hlog
      calc i + 2 < 2 ^ (Nat.log 2 (i + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hsucc
    omega

/-- Minimum number of `BigArray` sub-arrays needed to store `n` elements. -/
def bigArraySubarraysNeeded (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2) - 1

/-- Logarithmic sub-array allocation theorem for `BigArray` (`main.tex:387`): storing `n`
elements uses `m = bigArraySubarraysNeeded n` sub-arrays, which is tight (`cap (m - 1) < n ≤
cap m` for `n > 0`) and satisfies `m ≤ Nat.log2 (n + 1) + 1 = O(log n)`. -/
theorem bigArray_subarray_allocs_bound (n : ℕ) :
    n ≤ bigArrayCapacity (bigArraySubarraysNeeded n) ∧
    (0 < n → bigArrayCapacity (bigArraySubarraysNeeded n - 1) < n) ∧
    bigArraySubarraysNeeded n ≤ Nat.log2 (n + 1) + 1 := by
  have h1 : 1 ≤ Nat.clog 2 (n + 2) := by
    have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hm1 : bigArraySubarraysNeeded n + 1 = Nat.clog 2 (n + 2) := by
    simp only [bigArraySubarraysNeeded]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [bigArrayCapacity_eq, hm1]
    have hle : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) (n + 2)
    omega
  · intro hn
    rw [bigArrayCapacity_eq]
    have h2 : 2 ≤ Nat.clog 2 (n + 2) := by
      have hlt : 1 < Nat.clog 2 (n + 2) := by
        rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
        omega
      omega
    have hsub : bigArraySubarraysNeeded n - 1 + 1 = Nat.clog 2 (n + 2) - 1 := by
      simp only [bigArraySubarraysNeeded]
      omega
    rw [hsub]
    have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
      rw [← Nat.lt_clog_iff_pow_lt (by norm_num)]
      omega
    omega
  · simp only [bigArraySubarraysNeeded]
    have hclog : Nat.clog 2 (n + 2) ≤ Nat.log2 (n + 1) + 2 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.log2_eq_log_two]
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hle : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (Nat.log 2 (n + 1) + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

/-- Doubly-logarithmic outer pointer-array reallocation bound (`main.tex:387`): when the outer
pointer array starts with capacity `c₀ ≥ 1` and doubles on overflow, accommodating all
`bigArraySubarraysNeeded n` sub-array pointers requires `r ≤ Nat.clog 2 (Nat.log2 (n + 1) + 1)`
reallocations (`O(log log n)`). -/
theorem bigArray_outer_reallocs_bound {c₀ : ℕ} (hc₀ : 1 ≤ c₀) (n : ℕ) :
    ∃ r : ℕ,
      bigArraySubarraysNeeded n ≤ c₀ * 2 ^ r ∧
      r ≤ Nat.clog 2 (Nat.log2 (n + 1) + 1) := by
  refine ⟨Nat.clog 2 (bigArraySubarraysNeeded n), ?_, ?_⟩
  · calc bigArraySubarraysNeeded n
        ≤ 2 ^ Nat.clog 2 (bigArraySubarraysNeeded n) := Nat.le_pow_clog (by norm_num) _
      _ = 1 * 2 ^ Nat.clog 2 (bigArraySubarraysNeeded n) := (one_mul _).symm
      _ ≤ c₀ * 2 ^ Nat.clog 2 (bigArraySubarraysNeeded n) := Nat.mul_le_mul_right _ hc₀
  · exact Nat.clog_mono_right 2 (bigArray_subarray_allocs_bound n).2.2

/-- Pointer-stable `BigArray` store with embedded linked list of holes (`main.tex:391-393`).
Every live entry stays permanently at its physical `(chunk, offset)` address across all
subsequent allocations, chunk additions, and deletions. -/
structure BigArrayStore (α : Type*) where
  /-- Number of allocated geometric sub-arrays. -/
  numChunks : ℕ
  /-- High-water mark of ever-used indices (`0 .. usedSlots - 1`). -/
  usedSlots : ℕ
  /-- All used indices fit inside the allocated chunks. -/
  used_le_cap : usedSlots ≤ bigArrayCapacity numChunks
  /-- Physical chunk storage indexed by `(chunk, offset)`. -/
  chunks : (k : ℕ) → Fin (bigArrayChunkSize k) → Option α
  /-- Slots at or beyond `usedSlots` are empty. -/
  unused_none : ∀ i : ℕ, usedSlots ≤ i →
    chunks (bigArrayChunk i) ⟨bigArrayOffset i, bigArrayOffset_lt i⟩ = none
  /-- Embedded free list of deleted hole indices (`main.tex:391`). -/
  freeList : List ℕ
  /-- Free list contains no duplicate hole indices. -/
  freeList_nodup : freeList.Nodup
  /-- Every entry in `freeList` is an in-range hole (`< usedSlots` and `none`). -/
  mem_freeList_iff : ∀ i : ℕ, i ∈ freeList ↔
    i < usedSlots ∧ chunks (bigArrayChunk i) ⟨bigArrayOffset i, bigArrayOffset_lt i⟩ = none

/-- Constant-time read of logical index `i` via its fixed physical `(chunk, offset)` address. -/
def BigArrayStore.read {α : Type*} (s : BigArrayStore α) (i : ℕ) : Option α :=
  s.chunks (bigArrayChunk i) ⟨bigArrayOffset i, bigArrayOffset_lt i⟩

/-- Empty `BigArrayStore`. -/
def BigArrayStore.empty (α : Type*) : BigArrayStore α where
  numChunks := 0
  usedSlots := 0
  used_le_cap := by simp [bigArrayCapacity]
  chunks _ _ := none
  unused_none _ _ := rfl
  freeList := []
  freeList_nodup := List.nodup_nil
  mem_freeList_iff i := by simp

private def updateChunks {α : Type*}
    (chunks : (k : ℕ) → Fin (bigArrayChunkSize k) → Option α)
    (idx : ℕ) (val : Option α) (k : ℕ) (o : Fin (bigArrayChunkSize k)) : Option α :=
  if bigArrayIndex k o = idx then val else chunks k o

private lemma updateChunks_at {α : Type*}
    (chunks : (k : ℕ) → Fin (bigArrayChunkSize k) → Option α)
    (idx : ℕ) (val : Option α) :
    updateChunks chunks idx val (bigArrayChunk idx) ⟨bigArrayOffset idx, bigArrayOffset_lt idx⟩ =
      val := by
  simp [updateChunks, bigArrayIndex_locate]

private lemma updateChunks_ne {α : Type*}
    (chunks : (k : ℕ) → Fin (bigArrayChunkSize k) → Option α)
    {idx j : ℕ} (hne : j ≠ idx) (val : Option α) :
    updateChunks chunks idx val (bigArrayChunk j) ⟨bigArrayOffset j, bigArrayOffset_lt j⟩ =
      chunks (bigArrayChunk j) ⟨bigArrayOffset j, bigArrayOffset_lt j⟩ := by
  simp [updateChunks, bigArrayIndex_locate, hne]

/-- Constant-time deletion of a live entry at index `i`: clears
`(bigArrayChunk i, bigArrayOffset i)` and prepends `i` to the embedded hole list
(`main.tex:391`). -/
def BigArrayStore.delete {α : Type*} (s : BigArrayStore α) (i : ℕ)
    (hi : i < s.usedSlots) (hlive : s.read i ≠ none) : BigArrayStore α where
  numChunks := s.numChunks
  usedSlots := s.usedSlots
  used_le_cap := s.used_le_cap
  chunks := updateChunks s.chunks i none
  unused_none j hj := by
    have hne : j ≠ i := by omega
    rw [updateChunks_ne s.chunks hne]
    exact s.unused_none j hj
  freeList := i :: s.freeList
  freeList_nodup := by
    refine List.nodup_cons.mpr ⟨?_, s.freeList_nodup⟩
    intro hmem
    have hnone := ((s.mem_freeList_iff i).mp hmem).2
    exact hlive hnone
  mem_freeList_iff j := by
    by_cases hji : j = i
    · subst hji
      simp [updateChunks_at, hi]
    · simp only [List.mem_cons, hji, false_or, updateChunks_ne s.chunks hji]
      exact s.mem_freeList_iff j

/-- Pointer stability and `O(1)` hole-list update of `BigArrayStore.delete` (`main.tex:391`). -/
theorem BigArrayStore.delete_pointer_stable {α : Type*} (s : BigArrayStore α) (i : ℕ)
    (hi : i < s.usedSlots) (hlive : s.read i ≠ none) :
    (s.delete i hi hlive).read i = none ∧
    (s.delete i hi hlive).freeList = i :: s.freeList ∧
    ∀ j : ℕ, j ≠ i → (s.delete i hi hlive).read j = s.read j := by
  refine ⟨?_, rfl, ?_⟩
  · exact updateChunks_at s.chunks i none
  · intro j hne
    exact updateChunks_ne s.chunks hne none

/-- Constant-time allocation in `BigArrayStore` (`main.tex:391-393`): pops the head of `freeList`
when non-empty, otherwise appends at `usedSlots` (adding at most one new geometric chunk if at
capacity, without moving any existing chunk). Returns the updated store and the allocated index. -/
def BigArrayStore.alloc {α : Type*} (s : BigArrayStore α) (a : α) : BigArrayStore α × ℕ :=
  match hf : s.freeList with
  | idx :: rest =>
      (⟨s.numChunks, s.usedSlots, s.used_le_cap, updateChunks s.chunks idx (some a),
        by
          intro j hj
          have hidx_lt : idx < s.usedSlots :=
            ((s.mem_freeList_iff idx).mp (by simp [hf])).1
          have hne : j ≠ idx := by omega
          rw [updateChunks_ne s.chunks hne]
          exact s.unused_none j hj,
        rest,
        (List.nodup_cons.mp (hf ▸ s.freeList_nodup)).2,
        by
          intro j
          by_cases hji : j = idx
          · subst hji
            have hnotin : j ∉ rest := (List.nodup_cons.mp (hf ▸ s.freeList_nodup)).1
            simp [hnotin, updateChunks_at]
          · have hmem_iff := s.mem_freeList_iff j
            rw [hf, List.mem_cons] at hmem_iff
            simp only [hji, false_or] at hmem_iff
            rw [updateChunks_ne s.chunks hji]
            exact hmem_iff⟩, idx)
  | [] =>
      let newChunks :=
        if s.usedSlots < bigArrayCapacity s.numChunks then s.numChunks else s.numChunks + 1
      (⟨newChunks, s.usedSlots + 1,
        by
          dsimp only [newChunks]
          split_ifs with hlt
          · omega
          · have hcap : bigArrayCapacity s.numChunks + 1 ≤ bigArrayCapacity (s.numChunks + 1) := by
              rw [bigArrayCapacity_eq, bigArrayCapacity_eq]
              have h2 : 2 ≤ 2 ^ (s.numChunks + 1) := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (s.numChunks + 1) :=
                    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
              have hnext : 2 ^ (s.numChunks + 1 + 1) =
                  2 ^ (s.numChunks + 1) + 2 ^ (s.numChunks + 1) := by
                rw [pow_succ, mul_two]
              omega
            have hle := s.used_le_cap
            omega,
        updateChunks s.chunks s.usedSlots (some a),
        by
          intro j hj
          have hne : j ≠ s.usedSlots := by omega
          rw [updateChunks_ne s.chunks hne]
          exact s.unused_none j (by omega),
        [],
        List.nodup_nil,
        by
          intro j
          simp only [List.not_mem_nil, false_iff, not_and]
          intro hj hnone
          by_cases hju : j = s.usedSlots
          · subst hju
            simp [updateChunks_at] at hnone
          · have hlt : j < s.usedSlots := by omega
            rw [updateChunks_ne s.chunks hju] at hnone
            have hmem := (s.mem_freeList_iff j).mpr ⟨hlt, hnone⟩
            simp [hf] at hmem⟩, s.usedSlots)

/-- Pointer stability of `BigArrayStore.alloc` (`main.tex:393`): inserting a new element never
alters the physical `(chunk, offset)` address or stored value of any previously allocated entry,
and stores `a` at the returned index. -/
theorem BigArrayStore.alloc_pointer_stable {α : Type*} (s : BigArrayStore α) (a : α) :
    let res := s.alloc a
    res.1.read res.2 = some a ∧
    ∀ j : ℕ, j ≠ res.2 → res.1.read j = s.read j := by
  rcases s with ⟨nc, us, hcap, ch, hun, fl, hnodup, hmem⟩
  cases fl with
  | nil =>
      refine ⟨updateChunks_at ch us (some a), ?_⟩
      intro j hne
      exact updateChunks_ne ch hne (some a)
  | cons idx rest =>
      refine ⟨updateChunks_at ch idx (some a), ?_⟩
      intro j hne
      exact updateChunks_ne ch hne (some a)

/-- Semantic properties of the empty `BigArrayStore`. -/
lemma BigArrayStore.empty_spec (α : Type*) :
    (BigArrayStore.empty α).numChunks = 0 ∧
    (BigArrayStore.empty α).usedSlots = 0 ∧
    (BigArrayStore.empty α).freeList = [] ∧
    ∀ i : ℕ, (BigArrayStore.empty α).read i = none :=
  ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Allocation with an empty free list appends at `s.usedSlots` and grows `numChunks` by at most
one when at capacity (`main.tex:391-393`). -/
lemma BigArrayStore.alloc_of_freeList_nil {α : Type*} (s : BigArrayStore α) (a : α)
    (hfl : s.freeList = []) :
    (s.alloc a).2 = s.usedSlots ∧
    (s.alloc a).1.usedSlots = s.usedSlots + 1 ∧
    (s.alloc a).1.freeList = [] ∧
    (s.alloc a).1.numChunks =
      (if s.usedSlots < bigArrayCapacity s.numChunks then s.numChunks else s.numChunks + 1) := by
  rcases s with ⟨nc, us, hcap, ch, hun, fl, hnodup, hmem⟩
  cases hfl
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Allocation with a non-empty free list pops `idx` without allocating any new chunk or raising
`usedSlots` (`main.tex:391`). -/
lemma BigArrayStore.alloc_of_freeList_cons {α : Type*} (s : BigArrayStore α) (a : α)
    {idx : ℕ} {rest : List ℕ} (hfl : s.freeList = idx :: rest) :
    (s.alloc a).2 = idx ∧
    (s.alloc a).1.usedSlots = s.usedSlots ∧
    (s.alloc a).1.freeList = rest ∧
    (s.alloc a).1.numChunks = s.numChunks := by
  rcases s with ⟨nc, us, hcap, ch, hun, fl, hnodup, hmem⟩
  cases hfl
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `BigArrayStore.delete` preserves `numChunks` and `usedSlots`. -/
lemma BigArrayStore.delete_meta {α : Type*} (s : BigArrayStore α) (i : ℕ)
    (hi : i < s.usedSlots) (hlive : s.read i ≠ none) :
    (s.delete i hi hlive).numChunks = s.numChunks ∧
    (s.delete i hi hlive).usedSlots = s.usedSlots :=
  ⟨rfl, rfl⟩

end Papers.arxiv_2002_02914
