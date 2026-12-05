module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Díaz-Domínguez, Gonzalo Navarro, "A
   grammar compressor for collections of reads with applications to the construction of the
   BWT", arXiv:2011.07999, https://arxiv.org/abs/2011.07999. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import CslibFrontier.Foundations.Data.List.FilterMap
import Mathlib.Data.List.Sort

/-!
# Suffix Array, BWT, and Extended BWT for String Collections

This module formalizes Section 2 ("Related concepts — Suffix Array and Burrows-Wheeler Transform")
of Diego Díaz-Domínguez and Gonzalo Navarro, *A grammar compressor for collections of reads with
applications to the construction of the BWT* (`arXiv:2011.07999`, `main.tex:95-102`).

We reuse the upstream `CslibFrontier` suffix array (`Cslib.Algorithms.Lean.SuffixArray`) and
Burrows–Wheeler transform (`Cslib.Algorithms.Lean.BurrowsWheeler`) carriers directly, prove that
for any sentinel-terminated string $T$ (whose last symbol is strictly smaller than every preceding
symbol) the suffix-array definition $BWT[i] = T[SA[i] - 1]$ (with wrap-around $T[0] = T[n]$)
coincides with `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`, and formalize the extended BWT
(eBWT) for collections of circular sentinel-terminated reads.

## Main definitions

* `HasUniqueMinSentinel`: `T` is nonempty and its last symbol is strictly smaller than every
  earlier symbol.
* `bwtFromSuffixArray`: the suffix-array BWT formula `T[(sa[i] + n - 1) % n]`.
* `ebwtRotations`, `ebwtMatrix`, `ebwtLast`: the extended BWT of a collection of reads regarded as
  independent circular strings.

## Main results

* `rotate_lt_rotate_iff_drop_lt_drop`: under `HasUniqueMinSentinel`, cyclic rotation order agrees
  with suffix lexicographic order.
* `bwtMatrix_eq_map_rotate_suffixArray`: the sorted BWT matrix rows are the rotations indexed by
  `Cslib.Algorithms.Lean.SuffixArray.suffixArray`.
* `bwtLast_eq_bwtFromSuffixArray`: `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T` agrees with
  `bwtFromSuffixArray T (suffixArray T)`.
* `ebwtLast_singleton`: for a single read `[w]`, `ebwtLast [w]` equals `bwtLast w`.
* `ebwtLast_perm_flatten`: `ebwtLast reads` is a permutation of `reads.flatten`.
-/

public section

namespace Papers.arxiv_2011_07999

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

section SentinelBridge

variable {α : Type*} [LinearOrder α]

/-- A string `T` has a unique strictly smallest sentinel at its final position (`main.tex:97`). -/
def HasUniqueMinSentinel (T : List α) : Prop :=
  0 < T.length ∧ ∀ (i : ℕ) (hi : i + 1 < T.length), T[T.length - 1] < T[i]

/-- Characterization of `HasUniqueMinSentinel` in terms of length and element comparison. -/
theorem hasUniqueMinSentinel_iff {T : List α} :
    HasUniqueMinSentinel T ↔
      0 < T.length ∧ ∀ (i : ℕ) (hi : i + 1 < T.length), T[T.length - 1] < T[i] :=
  Iff.rfl

/-- Under `HasUniqueMinSentinel`, the last character occurs only at the final position. -/
theorem HasUniqueMinSentinel.ne_last {T : List α} (h : HasUniqueMinSentinel T) {i : ℕ}
    (hi : i + 1 < T.length) : T[i] ≠ T[T.length - 1]'(by omega) :=
  ne_of_gt (h.2 i hi)

/-- Helper: comparing two lists that agree up to a strict first mismatch. -/
private theorem list_lt_of_first_diff {u v : List α} {k : ℕ} (hu : k < u.length)
    (hv : k < v.length) (heq : ∀ (t : ℕ) (_ht : t < k), u[t]'(by omega) = v[t]'(by omega))
    (hlt : u[k] < v[k]) : u < v := by
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        exact List.Lex.rel hlt
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        have hab : a = b := heq 0 (Nat.zero_lt_succ k)
        subst hab
        refine List.Lex.cons ?_
        refine ih (by simpa using hu) (by simpa using hv) (fun t ht => ?_) (by simpa using hlt)
        exact heq (t + 1) (Nat.succ_lt_succ ht)

/-- Under `HasUniqueMinSentinel`, two suffixes `T.drop i` and `T.drop j` for `i ≠ j` must differ
at some index strictly before either suffix ends. -/
private theorem exists_diff_before_end {T : List α} (h : HasUniqueMinSentinel T) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) (hij : i ≠ j) :
    ∃ (k : ℕ) (hik : i + k < T.length) (hjk : j + k < T.length),
      (∀ (t : ℕ) (_ht : t < k), T[i + t]'(by omega) = T[j + t]'(by omega)) ∧
      T[i + k]'hik ≠ T[j + k]'hjk := by
  classical
  have hex : ∃ (k : ℕ), ∃ (hik : i + k < T.length) (hjk : j + k < T.length),
      T[i + k]'hik ≠ T[j + k]'hjk := by
    by_cases hlt : i < j
    · refine ⟨T.length - 1 - j, by omega, by omega, ?_⟩
      have h1 : i + (T.length - 1 - j) + 1 < T.length := by omega
      have h2 : j + (T.length - 1 - j) = T.length - 1 := by omega
      simp only [h2]
      exact h.ne_last h1
    · refine ⟨T.length - 1 - i, by omega, by omega, ?_⟩
      have h1 : j + (T.length - 1 - i) + 1 < T.length := by omega
      have h2 : i + (T.length - 1 - i) = T.length - 1 := by omega
      simp only [h2]
      exact (h.ne_last h1).symm
  let k := Nat.find hex
  obtain ⟨hik, hjk, hne⟩ := Nat.find_spec hex
  refine ⟨k, hik, hjk, fun t ht => ?_, hne⟩
  have hnot := Nat.find_min hex ht
  by_contra hneq
  exact hnot ⟨by omega, by omega, hneq⟩

/-- Under `HasUniqueMinSentinel`, two cyclic rotations compare lexicographically in the exact same
way as the corresponding suffixes (`main.tex:97-98`). -/
theorem rotate_lt_rotate_iff_drop_lt_drop {T : List α} (h : HasUniqueMinSentinel T) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) :
    T.rotate i < T.rotate j ↔ T.drop i < T.drop j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  obtain ⟨k, hik, hjk, heq, hne⟩ := exists_diff_before_end h hi hj hij
  have hrot_i : ∀ (t : ℕ) (ht : t ≤ k),
      (T.rotate i)[t]'(by simp; omega) = T[i + t]'(by omega) := by
    intro t ht
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hrot_j : ∀ (t : ℕ) (ht : t ≤ k),
      (T.rotate j)[t]'(by simp; omega) = T[j + t]'(by omega) := by
    intro t ht
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : T.rotate i < T.rotate j := by
      refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
      · rw [hrot_i t ht.le, hrot_j t ht.le]; exact heq t ht
      · rw [hrot_i k le_rfl, hrot_j k le_rfl]; exact hlt
    have h2 : T.drop i < T.drop j := by
      refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
      · simp only [List.getElem_drop]; exact heq t ht
      · simp only [List.getElem_drop]; exact hlt
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h1 : T.rotate j < T.rotate i := by
      refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
      · rw [hrot_j t ht.le, hrot_i t ht.le]; exact (heq t ht).symm
      · rw [hrot_j k le_rfl, hrot_i k le_rfl]; exact hgt
    have h2 : T.drop j < T.drop i := by
      refine list_lt_of_first_diff (k := k) (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
      · simp only [List.getElem_drop]; exact (heq t ht).symm
      · simp only [List.getElem_drop]; exact hgt
    exact ⟨fun h' => absurd (lt_trans h' h1) (lt_irrefl _),
      fun h' => absurd (lt_trans h' h2) (lt_irrefl _)⟩

omit [LinearOrder α] in
/-- The cyclic permutations of a nonempty list `T` are the rotations `T.rotate i` for
`i ∈ List.range T.length`. -/
private theorem cyclicPermutations_eq_map_rotate {T : List α} (hT : 0 < T.length) :
    T.cyclicPermutations = (List.range T.length).map (fun i => T.rotate i) := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT
  refine List.ext_getElem ?_ ?_
  · rw [List.length_cyclicPermutations_of_ne_nil T hne, List.length_map, List.length_range]
  · intro i h1 h2
    rw [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]

/-- Under `HasUniqueMinSentinel`, the sorted BWT matrix `bwtMatrix T` is the list of rotations of
`T` ordered by `suffixArray T` (`main.tex:97-98`). -/
theorem bwtMatrix_eq_map_rotate_suffixArray {T : List α} (h : HasUniqueMinSentinel T) :
    bwtMatrix T = (suffixArray T).map (fun i => T.rotate i) := by
  have hsa : IsSuffixArray T (suffixArray T) := isSuffixArray_suffixArray T
  have hperm : (bwtMatrix T).Perm ((suffixArray T).map (fun i => T.rotate i)) := by
    refine (bwtMatrix_perm T).trans ?_
    rw [cyclicPermutations_eq_map_rotate h.1]
    exact (hsa.perm.symm).map _
  have hpw : ((suffixArray T).map (fun i => T.rotate i)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.mp hsa.sorted).imp ?_
    rintro i j ⟨hi, hj, hij⟩
    have hi' : i < T.length := hsa.mem_iff.mp hi
    have hj' : j < T.length := hsa.mem_iff.mp hj
    exact ((rotate_lt_rotate_iff_drop_lt_drop h hi' hj').mpr hij).le
  exact hperm.eq_of_pairwise' (pairwise_bwtMatrix T) hpw

/-- The suffix-array formula for the BWT (`main.tex:98`): `BWT[i] = T[SA[i] - 1]` with wrap-around
`T[0] = T[n]` (in 0-based indexing: `T[(sa[i] + T.length - 1) % T.length]`). -/
def bwtFromSuffixArray (T : List α) (sa : List ℕ) : List α :=
  sa.filterMap fun i => T[(i + T.length - 1) % T.length]?

omit [LinearOrder α] in
/-- The last element of `T.rotate i` (for `T ≠ []` and `i < T.length`) is
`T[(i + T.length - 1) % T.length]`. -/
private theorem getLast?_rotate_eq {T : List α} (hT : 0 < T.length) (i : ℕ) :
    (T.rotate i).getLast? = T[(i + T.length - 1) % T.length]? := by
  rw [List.getLast?_eq_getElem?, List.length_rotate]
  have hlt : T.length - 1 < T.length := by omega
  rw [List.getElem?_rotate hlt]
  congr 1
  have : T.length - 1 + i = i + T.length - 1 := by omega
  rw [this]

/-- **Section 2 BWT–SA identity (`main.tex:97-98`)**: for any string `T` ending with a unique
strictly smallest sentinel, `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T` equals
`bwtFromSuffixArray T (suffixArray T)`. -/
theorem bwtLast_eq_bwtFromSuffixArray {T : List α} (h : HasUniqueMinSentinel T) :
    bwtLast T = bwtFromSuffixArray T (suffixArray T) := by
  have hsa : IsSuffixArray T (suffixArray T) := isSuffixArray_suffixArray T
  have hmat := bwtMatrix_eq_map_rotate_suffixArray h
  refine List.ext_getElem? fun r => ?_
  rw [getElem?_bwtLast, hmat, bwtFromSuffixArray]
  have hsome : ∀ i ∈ suffixArray T, (T[(i + T.length - 1) % T.length]?).isSome := by
    intro i _
    have hmod : (i + T.length - 1) % T.length < T.length := Nat.mod_lt _ h.1
    simp [List.getElem?_eq_getElem hmod]
  rw [List.getElem?_filterMap_of_forall_isSome hsome, List.getElem?_map]
  cases hget : (suffixArray T)[r]? with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.bind_some]
    exact getLast?_rotate_eq h.1 i

end SentinelBridge

section ExtendedBWT

variable {α : Type*} [LinearOrder α]

/-- All cyclic rotations across a collection of strings `reads` (`main.tex:102`). -/
def ebwtRotations (reads : List (List α)) : List (List α) :=
  (reads.map List.cyclicPermutations).flatten

/-- The sorted eBWT matrix of a collection of circular strings (`main.tex:102`, Cox et al. 2012):
all rotations of all strings in `reads` sorted in lexicographical order. -/
def ebwtMatrix (reads : List (List α)) : List (List α) :=
  (ebwtRotations reads).mergeSort (· ≤ ·)

/-- The extended Burrows–Wheeler transform (eBWT) of a string collection `reads`: the last column
of `ebwtMatrix reads` (`main.tex:102`). -/
def ebwtLast (reads : List (List α)) : List α :=
  (ebwtMatrix reads).filterMap List.getLast?

/-- The eBWT matrix is a permutation of all cyclic rotations of all reads. -/
theorem ebwtMatrix_perm (reads : List (List α)) :
    (ebwtMatrix reads).Perm (ebwtRotations reads) :=
  List.mergeSort_perm _ _

/-- The rows of `ebwtMatrix reads` are lexicographically sorted. -/
theorem pairwise_ebwtMatrix (reads : List (List α)) :
    (ebwtMatrix reads).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' _ _

/-- On a single string `[w]`, `ebwtMatrix [w]` coincides with `bwtMatrix w`. -/
theorem ebwtMatrix_singleton (w : List α) :
    ebwtMatrix [w] = bwtMatrix w := by
  have hperm : (ebwtMatrix [w]).Perm (bwtMatrix w) := by
    refine (ebwtMatrix_perm [w]).trans ?_
    simpa [ebwtRotations] using (bwtMatrix_perm w).symm
  exact hperm.eq_of_pairwise' (pairwise_ebwtMatrix [w]) (pairwise_bwtMatrix w)

/-- On a single string `[w]`, `ebwtLast [w]` coincides with `bwtLast w`. -/
theorem ebwtLast_singleton (w : List α) :
    ebwtLast [w] = bwtLast w := by
  rw [ebwtLast, ebwtMatrix_singleton]
  rcases eq_or_ne w [] with rfl | hw
  · simp [bwtMatrix_nil, bwtLast_nil]
  · refine List.ext_getElem? fun r => ?_
    rw [getElem?_bwtLast]
    refine List.getElem?_filterMap_of_forall_isSome ?_ r
    intro u hu
    have hlen : u.length = w.length := length_of_mem_bwtMatrix hu
    have hne : u ≠ [] := fun h0 => hw (List.eq_nil_of_length_eq_zero (by rw [← hlen, h0]; rfl))
    exact Option.isSome_iff_ne_none.mpr (mt List.getLast?_eq_none_iff.mp hne)

/-- Helper: rotating every rotation of `w` left by 1 preserves `w.cyclicPermutations` up to
permutation. -/
private theorem map_rotate_one_cyclicPermutations_perm (w : List α) :
    (w.cyclicPermutations.map (·.rotate 1)).Perm w.cyclicPermutations := by
  have h1 := (bwtMatrix_perm w).symm.map (·.rotate 1)
  exact h1.trans ((map_rotate_one_bwtMatrix_perm w).trans (bwtMatrix_perm w))

/-- Rotating every row of `ebwtMatrix reads` left by 1 permutes the rows, showing that each read
in `reads` acts as an independent circular string (`main.tex:102`). -/
theorem map_rotate_one_ebwtMatrix_perm (reads : List (List α)) :
    ((ebwtMatrix reads).map (·.rotate 1)).Perm (ebwtMatrix reads) := by
  have hmid : ((ebwtRotations reads).map (·.rotate 1)).Perm (ebwtRotations reads) := by
    simp only [ebwtRotations, List.map_flatten, List.map_map]
    induction reads with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact (map_rotate_one_cyclicPermutations_perm w).append ih
  exact ((ebwtMatrix_perm reads).map _).trans (hmid.trans (ebwtMatrix_perm reads).symm)

omit [LinearOrder α] in
/-- Extracting the first symbol of every cyclic permutation of `w` recovers `w`. -/
private theorem filterMap_head?_cyclicPermutations_eq (w : List α) :
    w.cyclicPermutations.filterMap List.head? = w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  refine List.ext_getElem? fun i => ?_
  have hsome : ∀ u ∈ w.cyclicPermutations, u.head?.isSome := by
    intro u hu
    have hlen : u.length = w.length := List.length_mem_cyclicPermutations w hu
    have hne : u ≠ [] := fun h0 => hw (List.eq_nil_of_length_eq_zero (by rw [← hlen, h0]; rfl))
    exact Option.isSome_iff_ne_none.mpr (mt List.head?_eq_none_iff.mp hne)
  rw [List.getElem?_filterMap_of_forall_isSome hsome]
  rcases lt_or_ge i w.length with hi | hi
  · rw [List.getElem?_eq_getElem (by rwa [List.length_cyclicPermutations_of_ne_nil w hw]),
      List.getElem_cyclicPermutations, Option.bind_some, List.head?_rotate hi]
  · simp [List.length_cyclicPermutations_of_ne_nil w hw, hi]

/-- The last-symbol column `ebwtLast reads` is a permutation of `reads.flatten` (all symbols of
the collection). -/
theorem ebwtLast_perm_flatten (reads : List (List α)) :
    (ebwtLast reads).Perm reads.flatten := by
  have hhead : (ebwtRotations reads).filterMap List.head? = reads.flatten := by
    simp only [ebwtRotations]
    induction reads with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.flatten_cons, List.filterMap_append,
        filterMap_head?_cyclicPermutations_eq, ih]
  have hrot := (map_rotate_one_ebwtMatrix_perm reads).filterMap List.getLast?
  have hget : ∀ u : List α, (u.rotate 1).getLast? = u.head? := by
    intro u; cases u <;> simp
  rw [List.filterMap_map, Function.comp_def] at hrot
  have hfun : (fun x : List α => (x.rotate 1).getLast?) = List.head? := funext hget
  rw [hfun] at hrot
  have hfirst : ((ebwtMatrix reads).filterMap List.head?).Perm reads.flatten :=
    hhead ▸ (ebwtMatrix_perm reads).filterMap List.head?
  exact hrot.symm.trans hfirst

/-- Length of `ebwtLast reads` equals the total number of symbols in `reads`. -/
theorem length_ebwtLast (reads : List (List α)) :
    (ebwtLast reads).length = reads.flatten.length :=
  (ebwtLast_perm_flatten reads).length_eq

end ExtendedBWT

/-- Concrete non-degenerate joint witness for `bwtLast_eq_bwtFromSuffixArray` and
`ebwtLast_singleton` on the sentinel-terminated word `[1, 2, 3, 1, 2, 0]` (`$ = 0`). -/
theorem witness_bwt_sa_bridge :
    let T : List ℕ := [1, 2, 3, 1, 2, 0]
    HasUniqueMinSentinel T ∧
      Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast T =
        bwtFromSuffixArray T (Cslib.Algorithms.Lean.SuffixArray.suffixArray T) := by
  intro T
  have hsent : HasUniqueMinSentinel T := by
    refine ⟨by simp [T], fun i hi => ?_⟩
    simp only [T, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | _ | _ <;> first | omega | (simp [T])
  exact ⟨hsent, bwtLast_eq_bwtFromSuffixArray hsent⟩

end Papers.arxiv_2011_07999
