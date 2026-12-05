module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewInsert
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chew's Randomized Incremental 3D Lower Hull & Exact Backward Analysis

Implements Paul Chew's (1990) randomized incremental construction of the 3D lifted lower hull
(dual to the maximization diagram of a maximal chain `R` in `x`-sorted order), together with
the reverse doubly-linked-list deletion schedule from Eppstein's proof of Lemma 7 (`lem:linmax`,
`main.tex:188-194`) and an exact permutation-average backward analysis over
`Equiv.Perm (Fin R.size)`.

## Main definitions
* `canonNbr`: canonical `x`-neighbor of `r` in a nonempty subset `S ⊆ Finset.range k`.
* `buildChewScheduleM`: deterministic `O(k)` reverse doubly-linked-list deletion schedule.
* `canonFaceSet`, `canonVertDeg`: permutation-independent canonical faces and vertex degrees.
* `chewMaxDualTriM`: complete randomized incremental hull builder returning `Array (ℕ × ℕ × ℕ)`.

## Main results
* `chewMaxDualTriM_spec`: for every maximal chain `R` with `3 ≤ R.size`,
  1. `IsPerturbedLowerHull R (chewMaxDualTriM R π).ret` holds unconditionally for every
     `π : Equiv.Perm (Fin R.size)`, and
  2. the exact sum of running times over all `π : Equiv.Perm (Fin R.size)` satisfies
     `∑ π, (chewMaxDualTriM R π).time ≤ (120 * R.size + 30) * card (Equiv.Perm (Fin R.size))`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Prefix sets, canonical `x`-neighbor & reverse DLL deletion schedule -/

/-- Set of the first `t` site indices inserted under permutation `π : Equiv.Perm (Fin k)`. -/
def prefixSet {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin k ↦ j.val < t)).image (fun j ↦ (π j).val)

/-- Canonical `x`-neighbor of `r` in a nonempty set `S`: the predecessor `max' {x ∈ S | x < r}`
if one exists, otherwise the successor `min' {x ∈ S | r < x}`. -/
noncomputable def canonNbr (S : Finset ℕ) (r : ℕ) : ℕ :=
  if h : (S.filter (· < r)).Nonempty then (S.filter (· < r)).max' h
  else if h2 : (S.filter (r < ·)).Nonempty then (S.filter (r < ·)).min' h2
  else 0

private theorem arrSet_size' {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := Array.size_setIfInBounds

private theorem arrSet_get_self' {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  rw [getElem!_pos _ i (by rw [arrSet_size']; exact hi)]
  exact Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hi)

private theorem arrSet_get_ne' {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  rw [getElem!_pos _ j (by rw [arrSet_size']; exact hj), getElem!_pos _ j hj]
  exact Array.getElem_setIfInBounds_ne hj hne

private theorem prefixSet_subset_range {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) :
    prefixSet π t ⊆ Finset.range k := by
  intro x hx
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact Finset.mem_range.mpr (π j).isLt

private theorem prefixSet_full {k : ℕ} (π : Equiv.Perm (Fin k)) :
    prefixSet π k = Finset.range k := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩; exact (π j).isLt
  · intro hx
    refine ⟨π.symm ⟨x, hx⟩, (π.symm ⟨x, hx⟩).isLt, ?_⟩
    simp

private theorem prefixSet_succ {k : ℕ} (π : Equiv.Perm (Fin k)) {t : ℕ} (ht : t < k) :
    prefixSet π (t + 1) = insert (π ⟨t, ht⟩).val (prefixSet π t) := by
  ext x
  simp only [prefixSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjt : j.val = t
    · left; exact congrArg (fun x : Fin k ↦ (π x).val) (Fin.ext hjt)
    · right; exact ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨t, ht⟩, by simp, rfl⟩
    · exact ⟨j, by omega, rfl⟩

private theorem notMem_prefixSet {k : ℕ} (π : Equiv.Perm (Fin k)) {t : ℕ} (ht : t < k) :
    (π ⟨t, ht⟩).val ∉ prefixSet π t := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨j, hj, heq⟩
  have hfin : π j = π ⟨t, ht⟩ := Fin.ext heq
  have hj_eq : j = ⟨t, ht⟩ := π.injective hfin
  have : j.val = t := congrArg Fin.val hj_eq
  omega

private theorem prefixSet_card {k : ℕ} (π : Equiv.Perm (Fin k)) {t : ℕ} (ht : t ≤ k) :
    (prefixSet π t).card = t := by
  induction t with
  | zero =>
    have : prefixSet π 0 = ∅ := by ext x; simp [prefixSet]
    rw [this]; rfl
  | succ m ih =>
    rw [prefixSet_succ π (by omega), Finset.card_insert_of_notMem (notMem_prefixSet π (by omega)),
      ih (by omega)]

private theorem prefixSet_three {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 3 ≤ k) :
    prefixSet π 3 =
      {(π ⟨0, by omega⟩).val, (π ⟨1, by omega⟩).val, (π ⟨2, by omega⟩).val} := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, hjk⟩, hj3, rfl⟩
    change j < 3 at hj3
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp, rfl⟩
    · exact ⟨⟨1, by omega⟩, by simp, rfl⟩
    · exact ⟨⟨2, by omega⟩, by simp, rfl⟩

/-- `canonNbr S r` belongs to `S` and has no element of `S` strictly between it and `r`. -/
theorem canonNbr_mem_and_adj {S : Finset ℕ} (hSne : S.Nonempty) {r : ℕ} (hrS : r ∉ S) :
    canonNbr S r ∈ S ∧ ∀ m ∈ S, ¬(canonNbr S r < m ∧ m < r) ∧ ¬(r < m ∧ m < canonNbr S r) := by
  simp only [canonNbr]
  by_cases h1 : (S.filter (· < r)).Nonempty
  · simp only [h1, ↓reduceDIte]
    have hmem := Finset.max'_mem (S.filter (· < r)) h1
    have hmf := Finset.mem_filter.mp hmem
    refine ⟨hmf.1, fun m hm ↦ ⟨fun ⟨hlt1, hlt2⟩ ↦ ?_, fun ⟨hlt1, _⟩ ↦ by omega⟩⟩
    have hle := Finset.le_max' (S.filter (· < r)) m (Finset.mem_filter.mpr ⟨hm, hlt2⟩)
    omega
  · have h2 : (S.filter (r < ·)).Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
      have hne : x ≠ r := fun h ↦ hrS (h ▸ hx)
      have hnotlt : ¬x < r := fun hlt ↦ h1 ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩
      omega
    simp only [h1, h2, ↓reduceDIte]
    have hmem := Finset.min'_mem (S.filter (r < ·)) h2
    have hmf := Finset.mem_filter.mp hmem
    refine ⟨hmf.1, fun m hm ↦ ⟨fun ⟨hlt1, _⟩ ↦ by omega, fun ⟨hlt1, hlt2⟩ ↦ ?_⟩⟩
    have hle := Finset.min'_le (S.filter (r < ·)) m (Finset.mem_filter.mpr ⟨hm, hlt1⟩)
    omega

/-- For any set `A` of size `≥ 2` and any `w ∈ A`, at most `2` sites `r ∈ A` select `w` as their
canonical neighbor in `A.erase r`. -/
theorem canonNbr_preimage_card_le_two {A : Finset ℕ} (hA2 : 2 ≤ A.card) {w : ℕ} (_hw : w ∈ A) :
    (by classical exact (A.filter (fun r ↦ canonNbr (A.erase r) r = w)).card) ≤ 2 := by
  classical
  have hsub : A.filter (fun r ↦ canonNbr (A.erase r) r = w) ⊆
      (A.filter (fun r ↦ w < r ∧ canonNbr (A.erase r) r = w)) ∪
      (A.filter (fun r ↦ r < w ∧ canonNbr (A.erase r) r = w)) := by
    intro r hr
    obtain ⟨hrA, heq⟩ := Finset.mem_filter.mp hr
    have hne_er : (A.erase r).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hrA]; omega)
    have hmem := (canonNbr_mem_and_adj hne_er (Finset.notMem_erase r A)).1
    rw [heq] at hmem
    have hwr : w ≠ r := (Finset.mem_erase.mp hmem).1
    rcases lt_or_gt_of_ne hwr with hlt | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrA, hlt, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrA, hgt, heq⟩)
  have hle1 : (A.filter (fun r ↦ w < r ∧ canonNbr (A.erase r) r = w)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    obtain ⟨hr1A, hw1, heq1⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨hr2A, hw2, heq2⟩ := Finset.mem_filter.mp hr₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne_er := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr2A]; omega)
      have hadj := (canonNbr_mem_and_adj hne_er (Finset.notMem_erase r₂ A)).2 r₁
        (Finset.mem_erase.mpr ⟨hne, hr1A⟩)
      rw [heq2] at hadj
      exact hadj.1 ⟨hw1, hlt⟩
    · have hne_er := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1A]; omega)
      have hadj := (canonNbr_mem_and_adj hne_er (Finset.notMem_erase r₁ A)).2 r₂
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hr2A⟩)
      rw [heq1] at hadj
      exact hadj.1 ⟨hw2, hgt⟩
  have hle2 : (A.filter (fun r ↦ r < w ∧ canonNbr (A.erase r) r = w)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    obtain ⟨hr1A, hw1, heq1⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨hr2A, hw2, heq2⟩ := Finset.mem_filter.mp hr₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne_er := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1A]; omega)
      have hadj := (canonNbr_mem_and_adj hne_er (Finset.notMem_erase r₁ A)).2 r₂
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hr2A⟩)
      rw [heq1] at hadj
      exact hadj.2 ⟨hlt, hw2⟩
    · have hne_er := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr2A]; omega)
      have hadj := (canonNbr_mem_and_adj hne_er (Finset.notMem_erase r₂ A)).2 r₁
        (Finset.mem_erase.mpr ⟨hne, hr1A⟩)
      rw [heq2] at hadj
      exact hadj.2 ⟨hgt, hw1⟩
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

/-- Initialize doubly-linked-list arrays `(prev, next, nbrs)` on `{0, ..., k - 1}` in `k` ticks. -/
def initDLLLoopM (k : ℕ) : ℕ → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ × Array ℕ × Array ℕ)
  | 0, prev, next, nbrs => pure (prev, next, nbrs)
  | n + 1, prev, next, nbrs => do
    TimeM.tick 1
    let i := prev.size
    let p := if i = 0 then k else i - 1
    let q := if i + 1 = k then k else i + 1
    initDLLLoopM k n (prev.push p) (next.push q) (nbrs.push 0)

/-- Delete sites in reverse permutation order `k - 1, k - 2, ..., 3` from the doubly linked list,
recording each site's `x`-neighbor `nbrs[t]` in `O(1)` ticks per deletion. -/
def deleteRevLoopM {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ∀ (rem : ℕ), rem + 3 ≤ k → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, _, _, nbrs => pure nbrs
  | m + 1, hle, prev, next, nbrs => do
    TimeM.tick 1
    let s := m + 3
    let r := (π ⟨s, by omega⟩).val
    let p := prev[r]!
    let q := next[r]!
    let nbrs1 := nbrs.set! s (if p < k then p else q)
    let next1 := if p < k then next.set! p q else next
    let prev1 := if q < k then prev.set! q p else prev
    deleteRevLoopM π m (by omega) prev1 next1 nbrs1

/-- Complete deterministic `O(k)` reverse doubly-linked-list schedule builder for `π`. -/
def buildChewScheduleM {k : ℕ} (hk : 3 ≤ k) (π : Equiv.Perm (Fin k)) : TimeM ℕ (Array ℕ) := do
  let (prev, next, nbrs) ← initDLLLoopM k k #[] #[] #[]
  deleteRevLoopM π (k - 3) (by omega) prev next nbrs

private theorem initDLLLoopM_spec (k : ℕ) :
    ∀ n prev next nbrs, prev.size = next.size → next.size = nbrs.size →
      (∀ i < prev.size, prev[i]! = if i = 0 then k else i - 1) →
      (∀ i < next.size, next[i]! = if i + 1 = k then k else i + 1) →
      let res := initDLLLoopM k n prev next nbrs
      res.time = n ∧
      res.ret.1.size = prev.size + n ∧
      res.ret.2.1.size = prev.size + n ∧
      res.ret.2.2.size = prev.size + n ∧
      (∀ i < prev.size + n, res.ret.1[i]! = if i = 0 then k else i - 1) ∧
      (∀ i < prev.size + n, res.ret.2.1[i]! = if i + 1 = k then k else i + 1) := by
  intro n; induction n with
  | zero =>
    intro prev next nbrs h1 h2 hp hq
    simp only [initDLLLoopM, TimeM.time_pure, TimeM.ret_pure, add_zero]
    exact ⟨trivial, trivial, h1.symm, (h1.trans h2).symm, hp, fun i hi ↦ hq i (by omega)⟩
  | succ m ih =>
    intro prev next nbrs h1 h2 hp hq
    have hrec := ih (prev.push (if prev.size = 0 then k else prev.size - 1))
      (next.push (if prev.size + 1 = k then k else prev.size + 1)) (nbrs.push 0)
      (by simp [h1]) (by simp [h2])
      (fun i hi ↦ by
        simp only [Array.size_push] at hi
        by_cases hlt : i < prev.size
        · rw [getElem!_pos _ i (by simp; omega), Array.getElem_push_lt hlt,
            ← getElem!_pos prev i hlt, hp i hlt]
        · have heq : i = prev.size := by omega
          subst heq
          rw [getElem!_pos _ prev.size (by simp), Array.getElem_push_eq])
      (fun i hi ↦ by
        simp only [Array.size_push] at hi
        by_cases hlt : i < next.size
        · rw [getElem!_pos _ i (by simp; omega), Array.getElem_push_lt hlt,
            ← getElem!_pos next i hlt, hq i hlt]
        · have heq : i = next.size := by omega
          subst heq
          rw [getElem!_pos _ next.size (by simp), Array.getElem_push_eq, ← h1])
    simp only [initDLLLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    have hsz : (prev.push (if prev.size = 0 then k else prev.size - 1)).size + m =
        prev.size + (m + 1) := by simp; omega
    refine ⟨by rw [hrec.1]; omega, by rw [hrec.2.1, hsz], by rw [hrec.2.2.1, hsz],
      by rw [hrec.2.2.2.1, hsz], fun i hi ↦ hrec.2.2.2.2.1 i (by omega),
      fun i hi ↦ hrec.2.2.2.2.2 i (by omega)⟩

private theorem deleteRevLoopM_spec {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ∀ (rem : ℕ) (hle : rem + 3 ≤ k) (prev next nbrs : Array ℕ),
      prev.size = k → next.size = k → nbrs.size = k →
      (∀ x ∈ prefixSet π (rem + 3), prev[x]! =
        if h : ((prefixSet π (rem + 3)).filter (· < x)).Nonempty then
          ((prefixSet π (rem + 3)).filter (· < x)).max' h else k) →
      (∀ x ∈ prefixSet π (rem + 3), next[x]! =
        if h : ((prefixSet π (rem + 3)).filter (x < ·)).Nonempty then
          ((prefixSet π (rem + 3)).filter (x < ·)).min' h else k) →
      (∀ t (ht : t < k), rem + 3 ≤ t → nbrs[t]! = canonNbr (prefixSet π t) (π ⟨t, ht⟩).val) →
      let res := deleteRevLoopM π rem hle prev next nbrs
      res.time = rem ∧
      res.ret.size = k ∧
      ∀ t (ht : t < k), 3 ≤ t → res.ret[t]! = canonNbr (prefixSet π t) (π ⟨t, ht⟩).val := by
  intro rem; induction rem with
  | zero =>
    intro hle prev next nbrs hpsz hnsz hnbrsz _ _ hrec
    simp only [deleteRevLoopM, TimeM.time_pure, TimeM.ret_pure, zero_add] at hrec ⊢
    exact ⟨trivial, hnbrsz, hrec⟩
  | succ m ih =>
    intro hle prev next nbrs hpsz hnsz hnbrsz hp_inv hq_inv hnbr_inv
    set s := m + 3
    have hs_lt : s < k := by omega
    set r := (π ⟨s, hs_lt⟩).val
    set S := prefixSet π (m + 1 + 3)
    set S' := prefixSet π (m + 3)
    have hS_eq : S = insert r S' := by
      have : m + 1 + 3 = s + 1 := by omega
      dsimp only [S, S']; rw [this]; exact prefixSet_succ π hs_lt
    have hr_notS' : r ∉ S' := notMem_prefixSet π hs_lt
    have hr_inS : r ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self r S'
    have hS'_er : S' = S.erase r := by rw [hS_eq, Finset.erase_insert hr_notS']
    have hS'_lt_eq : S'.filter (· < r) = S.filter (· < r) := by
      ext x; simp only [Finset.mem_filter, hS_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩
      · rintro ⟨rfl | hx, hlt⟩
        · omega
        · exact ⟨hx, hlt⟩
    have hS'_gt_eq : S'.filter (r < ·) = S.filter (r < ·) := by
      ext x; simp only [Finset.mem_filter, hS_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩
      · rintro ⟨rfl | hx, hlt⟩
        · omega
        · exact ⟨hx, hlt⟩
    set p := prev[r]!
    set q := next[r]!
    have hp_val := hp_inv r hr_inS
    have hq_val := hq_inv r hr_inS
    have hp_lt_iff : p < k ↔ (S.filter (· < r)).Nonempty := by
      rw [show p = prev[r]! from rfl, hp_val]
      by_cases h : (S.filter (· < r)).Nonempty
      · simp only [h, ↓reduceDIte, iff_true]
        have hm := (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
        exact Finset.mem_range.mp (prefixSet_subset_range π _ hm)
      · simp [h]
    have hq_lt_iff : q < k ↔ (S.filter (r < ·)).Nonempty := by
      rw [show q = next[r]! from rfl, hq_val]
      by_cases h : (S.filter (r < ·)).Nonempty
      · simp only [h, ↓reduceDIte, iff_true]
        have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
        exact Finset.mem_range.mp (prefixSet_subset_range π _ hm)
      · simp [h]
    have hnbr_s : (if p < k then p else q) = canonNbr S' r := by
      simp only [canonNbr, hS'_lt_eq, hS'_gt_eq]
      by_cases h1 : (S.filter (· < r)).Nonempty
      · have hp1 : p < k := hp_lt_iff.mpr h1
        simp only [hp1, h1, ↓reduceIte, ↓reduceDIte]
        change prev[r]! = _; rw [hp_val]; simp only [h1, ↓reduceDIte]
      · have hp0 : ¬p < k := fun h ↦ h1 (hp_lt_iff.mp h)
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by rw [prefixSet_card π (by omega)]; omega)
        have h2 : (S.filter (r < ·)).Nonempty := by
          obtain ⟨x, hx⟩ := hS'_ne
          have hxr : x ≠ r := fun heq ↦ hr_notS' (heq ▸ hx)
          have hnotlt : ¬x < r := fun hlt ↦ h1 ⟨x, Finset.mem_filter.mpr
            ⟨by rw [hS_eq]; exact Finset.mem_insert_of_mem hx, hlt⟩⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨by rw [hS_eq]; exact Finset.mem_insert_of_mem hx,
            by omega⟩⟩
        simp only [hp0, h1, h2, ↓reduceIte, ↓reduceDIte]
        change next[r]! = _; rw [hq_val]; simp only [h2, ↓reduceDIte]
    set nbrs1 := nbrs.set! s (if p < k then p else q)
    set next1 := if p < k then next.set! p q else next
    set prev1 := if q < k then prev.set! q p else prev
    have hprev1_sz : prev1.size = k := by
      dsimp only [prev1]; split_ifs <;> simp [hpsz]
    have hnext1_sz : next1.size = k := by
      dsimp only [next1]; split_ifs <;> simp [hnsz]
    have hnbrs1_sz : nbrs1.size = k := by rw [arrSet_size', hnbrsz]
    -- Preserve `prev1` invariant on `S'`:
    have hp1_inv : ∀ x ∈ S', prev1[x]! =
        if h : (S'.filter (· < x)).Nonempty then (S'.filter (· < x)).max' h else k := by
      intro x hx
      have hx_inS : x ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem hx
      have hxr : x ≠ r := fun h ↦ hr_notS' (h ▸ hx)
      have hx_lt : x < k := Finset.mem_range.mp (prefixSet_subset_range π _ hx)
      by_cases hxq : q < k ∧ x = q
      · rcases hxq with ⟨hqk, rfl⟩
        have h2 : (S.filter (r < ·)).Nonempty := hq_lt_iff.mp hqk
        have hq_min : q = (S.filter (r < ·)).min' h2 := by
          change next[r]! = _; rw [hq_val]; simp only [h2, ↓reduceDIte]
        have hprev1_q : prev1[q]! = p := by
          dsimp only [prev1]; simp only [hqk, ↓reduceIte]
          exact arrSet_get_self' prev q p (by omega)
        rw [hprev1_q]
        have hflt_eq : S'.filter (· < q) = S.filter (· < r) := by
          ext y; simp only [Finset.mem_filter, hS'_er, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hyr, hyS⟩, hyq⟩
            refine ⟨hyS, ?_⟩
            by_contra hge
            have hgt : r < y := by omega
            have hle' := Finset.min'_le (S.filter (r < ·)) y (Finset.mem_filter.mpr ⟨hyS, hgt⟩)
            rw [← hq_min] at hle'; omega
          · rintro ⟨hyS, hyr⟩
            have hqr : r < q := by
              rw [hq_min]; exact (Finset.mem_filter.mp (Finset.min'_mem _ h2)).2
            exact ⟨⟨by omega, hyS⟩, by omega⟩
        rw [hflt_eq]; exact hp_val
      · have hprev1_x : prev1[x]! = prev[x]! := by
          dsimp only [prev1]
          by_cases hqk : q < k
          · simp only [hqk, ↓reduceIte]
            have hne : q ≠ x := fun h ↦ hxq ⟨hqk, h.symm⟩
            exact arrSet_get_ne' prev q x p (by omega) hne
          · simp only [hqk, ↓reduceIte]
        rw [hprev1_x, hp_inv x hx_inS]
        by_cases hlt : x < r
        · have hflt_eq : S'.filter (· < x) = S.filter (· < x) := by
            ext y; simp only [Finset.mem_filter, hS'_er, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h1⟩, h2⟩⟩
          rw [hflt_eq]
        · have hrx : r < x := by omega
          have h2 : (S.filter (r < ·)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx_inS, hrx⟩⟩
          have hqk : q < k := hq_lt_iff.mpr h2
          have hq_min : q = (S.filter (r < ·)).min' h2 := by
            change next[r]! = _; rw [hq_val]; simp only [h2, ↓reduceDIte]
          have hq_inS : q ∈ S :=
            (Finset.mem_filter.mp (by rw [hq_min]; exact Finset.min'_mem _ h2)).1
          have hq_gt : r < q :=
            (Finset.mem_filter.mp (by rw [hq_min]; exact Finset.min'_mem _ h2)).2
          have hq_le_x : q ≤ x := by
            rw [hq_min]; exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx_inS, hrx⟩)
          have hq_lt_x : q < x := lt_of_le_of_ne hq_le_x (fun h ↦ hxq ⟨hqk, h.symm⟩)
          have hq_inS' : q ∈ S' := by rw [hS'_er]; exact Finset.mem_erase.mpr ⟨by omega, hq_inS⟩
          have hne1 : (S.filter (· < x)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq_inS, hq_lt_x⟩⟩
          have hne2 : (S'.filter (· < x)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq_inS', hq_lt_x⟩⟩
          simp only [hne1, hne2, ↓reduceDIte]
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
            by_cases hyr : y = r
            · subst hyr
              exact le_trans hq_gt.le (Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hq_inS',
                hq_lt_x⟩))
            · exact Finset.le_max' _ y (Finset.mem_filter.mpr
                ⟨by rw [hS'_er]; exact Finset.mem_erase.mpr ⟨hyr, hyS⟩, hyx⟩)
          · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            obtain ⟨hyS', hyx⟩ := Finset.mem_filter.mp hy
            exact Finset.le_max' _ y (Finset.mem_filter.mpr
              ⟨by rw [hS_eq]; exact Finset.mem_insert_of_mem hyS', hyx⟩)
    -- Symmetrically preserve `next1` invariant on `S'`:
    have hq1_inv : ∀ x ∈ S', next1[x]! =
        if h : (S'.filter (x < ·)).Nonempty then (S'.filter (x < ·)).min' h else k := by
      intro x hx
      have hx_inS : x ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem hx
      have hxr : x ≠ r := fun h ↦ hr_notS' (h ▸ hx)
      have hx_lt : x < k := Finset.mem_range.mp (prefixSet_subset_range π _ hx)
      by_cases hxp : p < k ∧ x = p
      · rcases hxp with ⟨hpk, rfl⟩
        have h1 : (S.filter (· < r)).Nonempty := hp_lt_iff.mp hpk
        have hp_max : p = (S.filter (· < r)).max' h1 := by
          change prev[r]! = _; rw [hp_val]; simp only [h1, ↓reduceDIte]
        have hnext1_p : next1[p]! = q := by
          dsimp only [next1]; simp only [hpk, ↓reduceIte]
          exact arrSet_get_self' next p q (by omega)
        rw [hnext1_p]
        have hflt_eq : S'.filter (p < ·) = S.filter (r < ·) := by
          ext y; simp only [Finset.mem_filter, hS'_er, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hyr, hyS⟩, hpy⟩
            refine ⟨hyS, ?_⟩
            by_contra hle'
            have hlt : y < r := by omega
            have hle'' := Finset.le_max' (S.filter (· < r)) y (Finset.mem_filter.mpr ⟨hyS, hlt⟩)
            rw [← hp_max] at hle''; omega
          · rintro ⟨hyS, hry⟩
            have hpr : p < r := by
              rw [hp_max]; exact (Finset.mem_filter.mp (Finset.max'_mem _ h1)).2
            exact ⟨⟨by omega, hyS⟩, by omega⟩
        rw [hflt_eq]; exact hq_val
      · have hnext1_x : next1[x]! = next[x]! := by
          dsimp only [next1]
          by_cases hpk : p < k
          · simp only [hpk, ↓reduceIte]
            have hne : p ≠ x := fun h ↦ hxp ⟨hpk, h.symm⟩
            exact arrSet_get_ne' next p x q (by omega) hne
          · simp only [hpk, ↓reduceIte]
        rw [hnext1_x, hq_inv x hx_inS]
        by_cases hgt : r < x
        · have hflt_eq : S'.filter (x < ·) = S.filter (x < ·) := by
            ext y; simp only [Finset.mem_filter, hS'_er, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h1⟩, h2⟩⟩
          rw [hflt_eq]
        · have hxr_lt : x < r := by omega
          have h1 : (S.filter (· < r)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx_inS, hxr_lt⟩⟩
          have hpk : p < k := hp_lt_iff.mpr h1
          have hp_max : p = (S.filter (· < r)).max' h1 := by
            change prev[r]! = _; rw [hp_val]; simp only [h1, ↓reduceDIte]
          have hp_mem : p ∈ S.filter (· < r) := by rw [hp_max]; exact Finset.max'_mem _ h1
          have hp_inS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
          have hp_lt : p < r := (Finset.mem_filter.mp hp_mem).2
          have hx_le_p : x ≤ p := by
            rw [hp_max]; exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx_inS, hxr_lt⟩)
          have hx_lt_p : x < p := lt_of_le_of_ne hx_le_p (fun h ↦ hxp ⟨hpk, h⟩)
          have hp_inS' : p ∈ S' := by rw [hS'_er]; exact Finset.mem_erase.mpr ⟨by omega, hp_inS⟩
          have hne1 : (S.filter (x < ·)).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp_inS, hx_lt_p⟩⟩
          have hne2 : (S'.filter (x < ·)).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp_inS', hx_lt_p⟩⟩
          simp only [hne1, hne2, ↓reduceDIte]
          apply le_antisymm
          · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
            obtain ⟨hyS', hxy⟩ := Finset.mem_filter.mp hy
            exact Finset.min'_le _ y (Finset.mem_filter.mpr
              ⟨by rw [hS_eq]; exact Finset.mem_insert_of_mem hyS', hxy⟩)
          · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
            obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
            by_cases hyr : y = r
            · subst hyr
              exact le_trans (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨hp_inS',
                hx_lt_p⟩)) hp_lt.le
            · exact Finset.min'_le _ y (Finset.mem_filter.mpr
                ⟨by rw [hS'_er]; exact Finset.mem_erase.mpr ⟨hyr, hyS⟩, hxy⟩)
    have hnbr1_inv : ∀ t (ht : t < k), m + 3 ≤ t →
        nbrs1[t]! = canonNbr (prefixSet π t) (π ⟨t, ht⟩).val := by
      intro t ht hmt
      by_cases hts : t = s
      · have hfin : (⟨t, ht⟩ : Fin k) = ⟨s, hs_lt⟩ := Fin.ext hts
        rw [hfin, hts, arrSet_get_self' nbrs s _ (by omega), hnbr_s]
      · rw [arrSet_get_ne' nbrs s t _ (by omega) (Ne.symm hts)]
        exact hnbr_inv t ht (by omega)
    have hrec := ih (by omega) prev1 next1 nbrs1 hprev1_sz hnext1_sz hnbrs1_sz hp1_inv hq1_inv
      hnbr1_inv
    simp only [deleteRevLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    exact ⟨by rw [hrec.1]; omega, hrec.2.1, hrec.2.2⟩

/-- Complete specification of `buildChewScheduleM`: deterministic `2 * k - 3` ticks producing
exact canonical neighbors `nbrs[t]! = canonNbr (prefixSet π t) (π ⟨t, ht⟩).val` for `3 ≤ t < k`. -/
theorem buildChewScheduleM_spec {k : ℕ} (hk : 3 ≤ k) (π : Equiv.Perm (Fin k)) :
    (buildChewScheduleM hk π).time ≤ 2 * k ∧
    (buildChewScheduleM hk π).ret.size = k ∧
    ∀ t (ht : t < k), 3 ≤ t →
      (buildChewScheduleM hk π).ret[t]! = canonNbr (prefixSet π t) (π ⟨t, ht⟩).val := by
  have hinit := initDLLLoopM_spec k k #[] #[] #[] rfl rfl (by simp) (by simp)
  dsimp only at hinit
  simp only [Array.size_empty, zero_add] at hinit
  set res0 := (initDLLLoopM k k #[] #[] #[]).ret
  have hSfull : prefixSet π (k - 3 + 3) = Finset.range k := by
    rw [show k - 3 + 3 = k by omega]; exact prefixSet_full π
  have hdel := deleteRevLoopM_spec π (k - 3) (by omega) res0.1 res0.2.1 res0.2.2
    hinit.2.1 hinit.2.2.1 hinit.2.2.2.1
    (fun x hx ↦ by
      rw [hSfull] at hx ⊢
      have hxk := Finset.mem_range.mp hx
      rw [hinit.2.2.2.2.1 x hxk]
      by_cases hx0 : x = 0
      · subst hx0
        have hemp : ¬((Finset.range k).filter (· < 0)).Nonempty := by simp
        simp only [↓reduceIte, hemp, ↓reduceDIte]
      · have hne : ((Finset.range k).filter (· < x)).Nonempty :=
          ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
        simp only [hx0, ↓reduceIte, hne, ↓reduceDIte]
        apply le_antisymm
        · exact Finset.le_max' _ (x - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
        · refine Finset.max'_le _ _ _ fun y hy ↦ by
            have := (Finset.mem_filter.mp hy).2; omega)
    (fun x hx ↦ by
      rw [hSfull] at hx ⊢
      have hxk := Finset.mem_range.mp hx
      rw [hinit.2.2.2.2.2 x hxk]
      by_cases hxk1 : x + 1 = k
      · have hemp : ¬((Finset.range k).filter (x < ·)).Nonempty := by
          intro ⟨y, hy⟩
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          have h2 := (Finset.mem_filter.mp hy).2; omega
        simp only [hxk1, ↓reduceIte, hemp, ↓reduceDIte]
      · have hne : ((Finset.range k).filter (x < ·)).Nonempty :=
          ⟨x + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
        simp only [hxk1, ↓reduceIte, hne, ↓reduceDIte]
        apply le_antisymm
        · refine Finset.le_min' _ _ _ fun y hy ↦ by
            have := (Finset.mem_filter.mp hy).2; omega
        · exact Finset.min'_le _ (x + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩))
    (fun t ht hge ↦ by omega)
  simp only [buildChewScheduleM, TimeM.time_bind, TimeM.ret_bind]
  exact ⟨by rw [hinit.1, hdel.1]; omega, hdel.2.1, hdel.2.2⟩

/-! ### Section 2: Canonical faces, permutation-independent degrees & `∑ deg ≤ 9 |S|` -/

/-- Canonical cyclic representative of a sphere face triple `(a, b, c)`: infinite faces (`c = k`)
stay unchanged; finite faces are rotated so their minimum vertex sits in slot 0. -/
def canonTriRep (k : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.2.2 = k then t
  else if t.1 ≤ t.2.1 ∧ t.1 ≤ t.2.2 then t
  else if t.2.1 ≤ t.1 ∧ t.2.1 ≤ t.2.2 then (t.2.1, t.2.2, t.1)
  else (t.2.2, t.1, t.2.1)

/-- Canonical set of all valid sphere faces on subset `S ⊆ Finset.range R.size`, independent of
insertion order. -/
noncomputable def canonFaceSet (R : Array Point2D) (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (Finset.range (R.size + 1) ×ˢ
    (Finset.range (R.size + 1) ×ˢ Finset.range (R.size + 1))).filter
    (fun t ↦ ValidSphereFace R S t ∧ canonTriRep R.size t = t)

/-- Permutation-independent canonical vertex degree `canonVertDeg R S v`. -/
noncomputable def canonVertDeg (R : Array Point2D) (S : Finset ℕ) (v : ℕ) : ℕ := by
  classical exact ((canonFaceSet R S).filter (fun t ↦ triHasVert v t)).card

private theorem canonTriRep_cycEq (k : ℕ) (t : ℕ × ℕ × ℕ) :
    triCycEq (canonTriRep k t) t := by
  simp only [canonTriRep, triCycEq_iff]
  split_ifs <;> tauto

private theorem canonTriRep_idemp (k : ℕ) {t : ℕ × ℕ × ℕ}
    (h1 : t.1 ≠ t.2.1) (h2 : t.2.1 ≠ t.2.2) (h3 : t.2.2 ≠ t.1)
    (hinf : t.2.2 = k ∨ (t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k)) :
    canonTriRep k (canonTriRep k t) = canonTriRep k t := by
  rcases t with ⟨a, b, c⟩
  dsimp only at h1 h2 h3 hinf
  rcases hinf with hk | ⟨ha, hb, hc⟩
  · simp [canonTriRep, hk]
  · simp only [canonTriRep]
    split_ifs <;> first | rfl | (dsimp only at *; omega)

private theorem canonTriRep_eq_imp_cycEq (k : ℕ) {t₁ t₂ : ℕ × ℕ × ℕ}
    (h : canonTriRep k t₁ = canonTriRep k t₂) : triCycEq t₁ t₂ := by
  have h1 := canonTriRep_cycEq k t₁
  have h2 := canonTriRep_cycEq k t₂
  rw [h] at h1
  rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
  set c := canonTriRep k (a2, b2, c2)
  rcases c with ⟨x, y, z⟩
  simp only [triCycEq_iff, Prod.mk.injEq] at h1 h2 ⊢
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases h2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ <;>
  subst h1' h2' h3' <;> tauto

private theorem triHasVert_canonTriRep (k v : ℕ) (t : ℕ × ℕ × ℕ) :
    triHasVert v (canonTriRep k t) ↔ triHasVert v t := by
  simp only [canonTriRep, triHasVert_iff]
  split_ifs <;> tauto

private theorem validSphereFace_canonTriRep {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    {t : ℕ × ℕ × ℕ} (ht : ValidSphereFace R S t) :
    ValidSphereFace R S (canonTriRep R.size t) := by
  rcases ht.2.2.2 with hfin | hinf
  · obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ := exists_eps_realizing_lex R
      (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne) one_pos
    have hlt1 := hS_lt _ hfin.1
    have hlt2 := hS_lt _ hfin.2.1
    have hlt3 := hS_lt _ hfin.2.2.1
    have hccw := (h2D _ _ _ hlt1 hlt2 hlt3 ht.1 ht.2.1 ht.2.2.1).2.mpr hfin.2.2.2.1
    simp only [canonTriRep, show t.2.2 ≠ R.size by omega, ↓reduceIte]
    split_ifs with h1 h2
    · exact ht
    · refine ⟨ht.2.1, ht.2.2.1, ht.1, Or.inl ⟨hfin.2.1, hfin.2.2.1, hfin.1, ?_,
      fun m hm hm1 hm2 hm3 ↦ ?_⟩⟩
      · exact (h2D _ _ _ hlt2 hlt3 hlt1 ht.2.1 ht.2.2.1 ht.1).2.mp
          (by rw [← cross2D_cyc]; exact hccw)
      · have h0 := (h3D _ _ _ _ hlt1 hlt2 hlt3 (hS_lt m hm) ht.1 ht.2.2.1.symm hm3.symm ht.2.1
          hm1.symm hm2.symm).2.mpr (hfin.2.2.2.2 m hm hm3 hm1 hm2)
        exact (h3D _ _ _ _ hlt2 hlt3 hlt1 (hS_lt m hm) ht.2.1 ht.1.symm hm1.symm ht.2.2.1
          hm2.symm hm3.symm).2.mp (by rw [det4Pt_cyc1]; exact h0)
    · refine ⟨ht.2.2.1, ht.1, ht.2.1, Or.inl ⟨hfin.2.2.1, hfin.1, hfin.2.1, ?_,
      fun m hm hm1 hm2 hm3 ↦ ?_⟩⟩
      · exact (h2D _ _ _ hlt3 hlt1 hlt2 ht.2.2.1 ht.1 ht.2.1).2.mp (by rw [cross2D_cyc]; exact hccw)
      · have h0 := (h3D _ _ _ _ hlt1 hlt2 hlt3 (hS_lt m hm) ht.1 ht.2.2.1.symm hm2.symm ht.2.1
          hm3.symm hm1.symm).2.mpr (hfin.2.2.2.2 m hm hm2 hm3 hm1)
        exact (h3D _ _ _ _ hlt3 hlt1 hlt2 (hS_lt m hm) ht.2.2.1 ht.2.1.symm hm1.symm ht.1
          hm2.symm hm3.symm).2.mp (by rw [det4Pt_cyc2]; exact h0)
  · simp only [canonTriRep, hinf.2.2.1, ↓reduceIte]; exact ht

/-- Every triangulation `SphereTriValid R S st` has vertex degree bounded by the
permutation-independent canonical degree `canonVertDeg R S v`. -/
theorem vertDeg_le_canonVertDeg {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) (v : ℕ) :
    vertDeg st v ≤ canonVertDeg R S v := by
  classical
  refine Finset.card_le_card_of_injOn (fun f ↦ canonTriRep R.size st.faces[f]!) ?_ ?_
  · intro f hf
    obtain ⟨hfa, hv⟩ := Finset.mem_filter.mp hf
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hal := (Finset.mem_filter.mp hfa).2
    have hsp := hV.2.2.2.2.2.2.1 f hlt hal
    have hval := validSphereFace_canonTriRep hV.1 hV.2.2.1 hsp
    have hinf_or : st.faces[f]!.2.2 = R.size ∨
        (st.faces[f]!.1 < R.size ∧ st.faces[f]!.2.1 < R.size ∧ st.faces[f]!.2.2 < R.size) := by
      rcases hsp.2.2.2 with hfin | hinf
      · exact Or.inr ⟨hV.2.2.1 _ hfin.1, hV.2.2.1 _ hfin.2.1, hV.2.2.1 _ hfin.2.2.1⟩
      · exact Or.inl hinf.2.2.1
    have hid := canonTriRep_idemp R.size hsp.1 hsp.2.1 hsp.2.2.1 hinf_or
    have hbnd : (canonTriRep R.size st.faces[f]!).1 < R.size + 1 ∧
        (canonTriRep R.size st.faces[f]!).2.1 < R.size + 1 ∧
        (canonTriRep R.size st.faces[f]!).2.2 < R.size + 1 := by
      rcases hval.2.2.2 with hfin | hinf
      · have h1 := hV.2.2.1 _ hfin.1; have h2 := hV.2.2.1 _ hfin.2.1
        have h3 := hV.2.2.1 _ hfin.2.2.1; omega
      · have h1 := hV.2.2.1 _ hinf.1; have h2 := hV.2.2.1 _ hinf.2.1; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hval, hid⟩,
      (triHasVert_canonTriRep R.size v _).mpr hv⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hbnd.1, hbnd.2.1, hbnd.2.2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    by_contra hne
    have hfa1 := (Finset.mem_filter.mp hf₁).1
    have hfa2 := (Finset.mem_filter.mp hf₂).1
    exact hV.2.2.2.2.2.2.2.1 f₁ (Finset.mem_range.mp (Finset.mem_filter.mp hfa1).1)
      f₂ (Finset.mem_range.mp (Finset.mem_filter.mp hfa2).1)
      (Finset.mem_filter.mp hfa1).2 (Finset.mem_filter.mp hfa2).2 hne
      (canonTriRep_eq_imp_cycEq R.size heq)

/-- **Total canonical degree bound (`∑_{v ∈ S} canonVertDeg R S v ≤ 9 * S.card`)**:
Proved cleanly via `|F_inf| ≤ |S|` (unique outgoing hull edge per site) and `|F_fin| ≤ 2 * |S|`
(summing `ccwAngle_tri_sum = π` over finite faces vs. `star_angle_sum_le_two_pi ≤ 2π` at each
vertex `v ∈ S`). -/
theorem sum_canonVertDeg_le {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    {S : Finset ℕ} (hS_lt : ∀ m ∈ S, m < R.size) :
    ∑ v ∈ S, canonVertDeg R S v ≤ 9 * S.card := by
  classical
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ := exists_eps_realizing_lex R
    (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  set F := canonFaceSet R S
  set F_fin := F.filter (fun t ↦ t.2.2 < R.size)
  set F_inf := F.filter (fun t ↦ t.2.2 = R.size)
  have hF_part : F.card ≤ F_fin.card + F_inf.card := by
    have hsub : F ⊆ F_fin ∪ F_inf := by
      intro t ht
      have hsp := (Finset.mem_filter.mp ht).2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hS_lt _ hfin.2.2.1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hinf.2.2.1⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Step 1: `F_inf.card ≤ S.card` because `t ↦ t.1` is injective from `F_inf` into `S`:
  have hFinf_le : F_inf.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t.1) ?_ ?_
    · intro t ht
      have hsp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      rcases hsp.2.2.2 with hfin | hinf
      · exact hfin.1
      · exact hinf.1
    · intro t₁ ht₁ t₂ ht₂ heq1
      have hsp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2.1
      have hsp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2.1
      have hk1 := (Finset.mem_filter.mp ht₁).2
      have hk2 := (Finset.mem_filter.mp ht₂).2
      have hinf1 := hsp1.2.2.2.resolve_left (fun h ↦ by have := hS_lt _ h.2.2.1; omega)
      have hinf2 := hsp2.2.2.2.resolve_left (fun h ↦ by have := hS_lt _ h.2.2.1; omega)
      have heq2 : t₁.2.1 = t₂.2.1 := by
        dsimp only at heq1
        by_contra hne
        have hp1 := (h2D _ _ _ (hS_lt _ hinf1.2.1) (hS_lt _ hinf1.1) (hS_lt _ hinf2.2.1)
          hsp1.1.symm (by rw [heq1]; exact hsp2.1) (Ne.symm hne)).2.mpr
          (hinf1.2.2.2 t₂.2.1 hinf2.2.1 (by rw [heq1]; exact hsp2.1.symm) (Ne.symm hne))
        have hp2 := (h2D _ _ _ (hS_lt _ hinf2.2.1) (hS_lt _ hinf2.1) (hS_lt _ hinf1.2.1)
          hsp2.1.symm (by rw [← heq1]; exact hsp1.1) hne).2.mpr
          (hinf2.2.2.2 t₁.2.1 hinf1.2.1 (by rw [← heq1]; exact hsp1.1.symm) hne)
        rw [← heq1] at hp2
        have hanti : cross2D (dual2DEps ε₁ R[t₂.2.1]!) (dual2DEps ε₁ R[t₁.1]!)
            (dual2DEps ε₁ R[t₁.2.1]!) =
            -cross2D (dual2DEps ε₁ R[t₁.2.1]!) (dual2DEps ε₁ R[t₁.1]!)
              (dual2DEps ε₁ R[t₂.2.1]!) := by
          simp only [cross2D_eq]; ring
        linarith
      exact Prod.ext heq1 (Prod.ext heq2 (hk1.trans hk2.symm))
  -- Step 2: `F_fin.card ≤ 2 * S.card` by summing interior triangle angles (`= π`) vs. star angles
  -- (`≤ 2π`) at each `v ∈ S`:
  have hFin_props : ∀ t ∈ F_fin,
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D (P t.1) (P t.2.1) (P t.2.2) ∧
      ∀ m ∈ S, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        0 < det4Pt (L3 t.1) (L3 t.2.1) (L3 t.2.2) (L3 m) := by
    intro t ht
    have hsp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
    have hlt := (Finset.mem_filter.mp ht).2
    have hfin := hsp.2.2.2.resolve_right (fun h ↦ by omega)
    refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hsp.1, hsp.2.1, hsp.2.2.1,
      (h2D _ _ _ (hS_lt _ hfin.1) (hS_lt _ hfin.2.1) (hS_lt _ hfin.2.2.1)
        hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1, fun m hm h1 h2 h3 ↦ ?_⟩
    exact (h3D _ _ _ _ (hS_lt _ hfin.1) (hS_lt _ hfin.2.1) (hS_lt _ hfin.2.2.1) (hS_lt m hm)
      hsp.1 hsp.2.2.1.symm h1.symm hsp.2.1 h2.symm h3.symm).2.mpr (hfin.2.2.2.2 m hm h1 h2 h3)
  have hFin_disj : ∀ t₁ ∈ F_fin, ∀ t₂ ∈ F_fin, t₁ ≠ t₂ →
      OpenTri (P t₁.1) (P t₁.2.1) (P t₁.2.2) ∩ OpenTri (P t₂.1) (P t₂.2.1) (P t₂.2.2) = ∅ := by
    intro t₁ ht₁ t₂ ht₂ hne
    have hp1 := hFin_props t₁ ht₁
    have hp2 := hFin_props t₂ ht₂
    have hncyc : ¬triCycEq t₁ t₂ := fun hcyc ↦ by
      have hid1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2.2
      have hid2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2.2
      have hlt1 := (Finset.mem_filter.mp ht₁).2
      have hlt2 := (Finset.mem_filter.mp ht₂).2
      have hmin1 : t₁.1 < t₁.2.1 ∧ t₁.1 < t₁.2.2 := by
        simp only [canonTriRep, show t₁.2.2 ≠ R.size by omega, ↓reduceIte] at hid1
        split_ifs at hid1 with c1 c2
        · exact ⟨lt_of_le_of_ne c1.1 hp1.2.2.2.1, lt_of_le_of_ne c1.2 hp1.2.2.2.2.2.1.symm⟩
        · have := congrArg Prod.fst hid1; omega
        · have := congrArg Prod.fst hid1; omega
      have hmin2 : t₂.1 < t₂.2.1 ∧ t₂.1 < t₂.2.2 := by
        simp only [canonTriRep, show t₂.2.2 ≠ R.size by omega, ↓reduceIte] at hid2
        split_ifs at hid2 with c1 c2
        · exact ⟨lt_of_le_of_ne c1.1 hp2.2.2.2.1, lt_of_le_of_ne c1.2 hp2.2.2.2.2.2.1.symm⟩
        · have := congrArg Prod.fst hid2; omega
        · have := congrArg Prod.fst hid2; omega
      rcases hcyc with h | h | h
      · exact hne h
      · have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x ↦ x.2.1) h
        have h3 := congrArg (fun x ↦ x.2.2) h; dsimp only at h1 h2 h3; omega
      · have h1 := congrArg Prod.fst h; have h2 := congrArg (fun x ↦ x.2.1) h
        have h3 := congrArg (fun x ↦ x.2.2) h; dsimp only at h1 h2 h3; omega
    have hge1 : ∀ x ∈ S, 0 ≤ det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 x) := fun x hx ↦ by
      by_cases hmem : x = t₁.1 ∨ x = t₁.2.1 ∨ x = t₁.2.2
      · rcases hmem with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
      · push Not at hmem
        exact (hp1.2.2.2.2.2.2.2 x hx hmem.1 hmem.2.1 hmem.2.2).le
    have hge2 : ∀ x ∈ S, 0 ≤ det4Pt (L3 t₂.1) (L3 t₂.2.1) (L3 t₂.2.2) (L3 x) := fun x hx ↦ by
      by_cases hmem : x = t₂.1 ∨ x = t₂.2.1 ∨ x = t₂.2.2
      · rcases hmem with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
      · push Not at hmem
        exact (hp2.2.2.2.2.2.2.2 x hx hmem.1 hmem.2.1 hmem.2.2).le
    have hstrict : 0 < det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.1) ∨
        0 < det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.1) ∨
        0 < det4Pt (L3 t₁.1) (L3 t₁.2.1) (L3 t₁.2.2) (L3 t₂.2.2) := by
      by_contra hall; push Not at hall
      have hm1 : t₂.1 = t₁.1 ∨ t₂.1 = t₁.2.1 ∨ t₂.1 = t₁.2.2 := by
        by_contra hno; push Not at hno
        linarith [hp1.2.2.2.2.2.2.2 t₂.1 hp2.1 hno.1 hno.2.1 hno.2.2]
      have hm2 : t₂.2.1 = t₁.1 ∨ t₂.2.1 = t₁.2.1 ∨ t₂.2.1 = t₁.2.2 := by
        by_contra hno; push Not at hno
        linarith [hp1.2.2.2.2.2.2.2 t₂.2.1 hp2.2.1 hno.1 hno.2.1 hno.2.2]
      have hm3 : t₂.2.2 = t₁.1 ∨ t₂.2.2 = t₁.2.1 ∨ t₂.2.2 = t₁.2.2 := by
        by_contra hno; push Not at hno
        linarith [hp1.2.2.2.2.2.2.2 t₂.2.2 hp2.2.2.1 hno.1 hno.2.1 hno.2.2]
      -- Same 3-element vertex set and both CCW ⇒ cyclic rotation!
      have hanti1 : ∀ a b c : Point2D, cross2D a c b = -cross2D a b c := fun a b c ↦ by
        simp only [cross2D_eq]; ring
      have hd21 : t₂.1 ≠ t₂.2.1 := hp2.2.2.2.1
      have hd22 : t₂.2.1 ≠ t₂.2.2 := hp2.2.2.2.2.1
      have hd23 : t₂.2.2 ≠ t₂.1 := hp2.2.2.2.2.2.1
      have hc1_pos : 0 < cross2D (P t₁.1) (P t₁.2.1) (P t₁.2.2) := hp1.2.2.2.2.2.2.1
      have hc2_pos : 0 < cross2D (P t₂.1) (P t₂.2.1) (P t₂.2.2) := hp2.2.2.2.2.2.2.1
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
      rcases hm3 with h3 | h3 | h3
      all_goals try (exfalso; omega)
      · exact hncyc (Or.inl (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)))
      · rw [h1, h2, h3, hanti1] at hc2_pos
        linarith
      · rw [h1, h2, h3] at hc2_pos
        have hanti2 : cross2D (P t₁.2.1) (P t₁.1) (P t₁.2.2) =
            -cross2D (P t₁.1) (P t₁.2.1) (P t₁.2.2) := by simp only [cross2D_eq]; ring
        linarith
      · exact hncyc (Or.inr (Or.inr (Prod.ext h3.symm (Prod.ext h1.symm h2.symm))))
      · exact hncyc (Or.inr (Or.inl (Prod.ext h2.symm (Prod.ext h3.symm h1.symm))))
      · rw [h1, h2, h3] at hc2_pos
        have hanti3 : cross2D (P t₁.2.2) (P t₁.2.1) (P t₁.1) =
            -cross2D (P t₁.1) (P t₁.2.1) (P t₁.2.2) := by simp only [cross2D_eq]; ring
        linarith
    exact openTri_disjoint_of_globalMax hp1.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.1
      ⟨hge1 _ hp2.1, hge1 _ hp2.2.1, hge1 _ hp2.2.2.1⟩
      ⟨hge2 _ hp1.1, hge2 _ hp1.2.1, hge2 _ hp1.2.2.1⟩ hstrict
  -- Angle of finite face `t` at vertex `v` (`0` if `v ∉ t`):
  let angAt : ℕ → (ℕ × ℕ × ℕ) → ℝ := fun v t ↦
    if v = t.1 then ccwAngle (P t.1) (P t.2.1) (P t.2.2)
    else if v = t.2.1 then ccwAngle (P t.2.1) (P t.2.2) (P t.1)
    else if v = t.2.2 then ccwAngle (P t.2.2) (P t.1) (P t.2.1)
    else 0
  have hsum_tri : ∀ t ∈ F_fin, ∑ v ∈ S, angAt v t = Real.pi := by
    intro t ht
    have hp := hFin_props t ht
    have hsplit : ∑ v ∈ S, angAt v t =
        angAt t.1 t + angAt t.2.1 t + angAt t.2.2 t := by
      have hsub : ({t.1, t.2.1, t.2.2} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hp.1; exact hp.2.1; exact hp.2.2.1]
      rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp only [angAt, hx.1, hx.2.1, hx.2.2, ↓reduceIte])]
      rw [Finset.sum_insert (by simp [hp.2.2.2.1, hp.2.2.2.2.2.1.symm]),
        Finset.sum_insert (by simp [hp.2.2.2.2.1]), Finset.sum_singleton]
      ring
    rw [hsplit]
    simp only [angAt, ↓reduceIte, hp.2.2.2.1.symm, hp.2.2.2.2.2.1, hp.2.2.2.2.1.symm]
    exact ccwAngle_tri_sum hp.2.2.2.2.2.2.1
  have hsum_vert : ∀ v ∈ S, ∑ t ∈ F_fin, angAt v t ≤ 2 * Real.pi := by
    intro v hv
    set Fv := F_fin.filter (fun t ↦ triHasVert v t)
    have hfilt : ∑ t ∈ F_fin, angAt v t = ∑ t ∈ Fv, angAt v t := by
      rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun t _ hnt ↦ by
        have hnot : ¬triHasVert v t := fun h ↦ hnt (Finset.mem_filter.mpr ⟨‹t ∈ F_fin›, h⟩)
        simp only [triHasVert_iff, not_or] at hnot
        simp only [angAt, Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2, ↓reduceIte])]
    rw [hfilt]
    -- Convert `Fv` to a `List` of opposite edges `(P u, P w)` around `P v`:
    let oppPair : (ℕ × ℕ × ℕ) → Point2D × Point2D := fun t ↦
      if v = t.1 then (P t.2.1, P t.2.2)
      else if v = t.2.1 then (P t.2.2, P t.1)
      else (P t.1, P t.2.1)
    let L := Fv.toList
    have hL_nd : L.Nodup := Finset.nodup_toList Fv
    have hL_eq : ∑ t ∈ Fv, angAt v t =
      (L.map (fun t ↦ ccwAngle (P v) (oppPair t).1 (oppPair t).2)).sum := by
      have hsumL : ∑ t ∈ Fv, angAt v t = (L.map (angAt v)).sum := by
        change (Fv.val.map (angAt v)).sum = _
        rw [← Finset.coe_toList Fv, Multiset.map_coe, Multiset.sum_coe]
      rw [hsumL]
      congr 1; refine List.map_congr_left fun t ht ↦ ?_
      have hmem := Finset.mem_toList.mp ht
      have htf := (Finset.mem_filter.mp hmem).1
      have hhv := (Finset.mem_filter.mp hmem).2
      have hp := hFin_props t htf
      rcases hhv with rfl | rfl | rfl
      · simp only [angAt, oppPair, ↓reduceIte]
      · simp only [angAt, oppPair, hp.2.2.2.1.symm, ↓reduceIte]
      · simp only [angAt, oppPair, hp.2.2.2.2.2.1, hp.2.2.2.2.1.symm, ↓reduceIte]
    have hmap : L.map (fun t ↦ ccwAngle (P v) (oppPair t).1 (oppPair t).2) =
        (L.map oppPair).map (fun q ↦ ccwAngle (P v) q.1 q.2) := by
      rw [List.map_map]; rfl
    rw [hL_eq, hmap]
    refine star_angle_sum_le_two_pi (O := P v) (L.map oppPair) ?_ ?_
    · intro q hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      have hmem := Finset.mem_toList.mp ht
      have hp := hFin_props t (Finset.mem_filter.mp hmem).1
      rcases (Finset.mem_filter.mp hmem).2 with rfl | rfl | rfl
      · simp only [oppPair, ↓reduceIte]; exact hp.2.2.2.2.2.2.1
      · simp only [oppPair, hp.2.2.2.1.symm, ↓reduceIte]
        rw [← cross2D_cyc]; exact hp.2.2.2.2.2.2.1
      · simp only [oppPair, hp.2.2.2.2.2.1, hp.2.2.2.2.1.symm, ↓reduceIte]
        rw [cross2D_cyc]; exact hp.2.2.2.2.2.2.1
    · intro i j hi hj hij
      have hi' : i < L.length := by simpa using hi
      have hj' : j < L.length := by simpa using hj
      simp only [List.getElem_map]
      have hne_t : L[i] ≠ L[j] := fun h ↦ hij ((List.Nodup.getElem_inj_iff hL_nd).mp h)
      have hmem_i := Finset.mem_toList.mp (List.getElem_mem hi')
      have hmem_j := Finset.mem_toList.mp (List.getElem_mem hj')
      have hOT_eq : ∀ t ∈ Fv, OpenTri (P v) (oppPair t).1 (oppPair t).2 =
          OpenTri (P t.1) (P t.2.1) (P t.2.2) := fun t ht ↦ by
        have hp := hFin_props t (Finset.mem_filter.mp ht).1
        rcases (Finset.mem_filter.mp ht).2 with rfl | rfl | rfl
        · simp only [oppPair, ↓reduceIte]
        · simp only [oppPair, hp.2.2.2.1.symm, ↓reduceIte]
          ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
        · simp only [oppPair, hp.2.2.2.2.2.1, hp.2.2.2.2.1.symm, ↓reduceIte]
          ext X; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto
      rw [hOT_eq L[i] hmem_i, hOT_eq L[j] hmem_j]
      exact hFin_disj L[i] (Finset.mem_filter.mp hmem_i).1 L[j]
        (Finset.mem_filter.mp hmem_j).1 hne_t
  have hFfin_le : F_fin.card ≤ 2 * S.card := by
    have hmul : (F_fin.card : ℝ) * Real.pi ≤ (2 * S.card : ℝ) * Real.pi := by
      calc (F_fin.card : ℝ) * Real.pi
          = ∑ _t ∈ F_fin, Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ t ∈ F_fin, ∑ v ∈ S, angAt v t := Finset.sum_congr rfl fun t ht ↦ (hsum_tri t ht).symm
        _ = ∑ v ∈ S, ∑ t ∈ F_fin, angAt v t := Finset.sum_comm
        _ ≤ ∑ _v ∈ S, (2 * Real.pi) := Finset.sum_le_sum hsum_vert
        _ = (2 * S.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hleR : (F_fin.card : ℝ) ≤ (2 * S.card : ℝ) := le_of_mul_le_mul_right hmul Real.pi_pos
    exact_mod_cast hleR
  -- Step 3: Double-count `∑_{v ∈ S} canonVertDeg R S v ≤ 3 * F.card ≤ 9 * S.card`:
  have hdouble : ∑ v ∈ S, canonVertDeg R S v ≤ 3 * F.card := by
    calc ∑ v ∈ S, canonVertDeg R S v
        = ∑ v ∈ S, ∑ t ∈ F, (if triHasVert v t then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [canonVertDeg, F, Finset.sum_boole, Nat.cast_id]
      _ = ∑ t ∈ F, ∑ v ∈ S, (if triHasVert v t then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ _t ∈ F, 3 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : S.filter (fun v ↦ triHasVert v t) ⊆ {t.1, t.2.1, t.2.2} := by
            intro v hv
            have hhv : triHasVert v t := (Finset.mem_filter.mp hv).2
            simp only [triHasVert_iff] at hhv
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hhv with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
          exact le_trans (Finset.card_le_card hsub) (by
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))
      _ = 3 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### Section 3: Chew's incremental loop & exact backward analysis -/

/-- Build a clean `Option (ℕ × ℕ)` scratch array of length `n` in `n` ticks. -/
def mkCleanAuxLoopM : ℕ → Array (Option (ℕ × ℕ)) → TimeM ℕ (Array (Option (ℕ × ℕ)))
  | 0, acc => pure acc
  | n + 1, acc => do
    TimeM.tick 1
    mkCleanAuxLoopM n (acc.push none)

private theorem mkCleanAuxLoopM_spec :
    ∀ n acc, (∀ x < acc.size, acc[x]! = none) →
      (mkCleanAuxLoopM n acc).time = n ∧
      (mkCleanAuxLoopM n acc).ret.size = acc.size + n ∧
      ∀ x < acc.size + n, (mkCleanAuxLoopM n acc).ret[x]! = none := by
  intro n; induction n with
  | zero =>
    intro acc hacc
    simp only [mkCleanAuxLoopM, TimeM.time_pure, TimeM.ret_pure, add_zero]
    exact ⟨trivial, trivial, hacc⟩
  | succ m ih =>
    intro acc hacc
    have hrec := ih (acc.push none) (fun x hx ↦ by
      simp only [Array.size_push] at hx
      by_cases hlt : x < acc.size
      · rw [getElem!_pos _ x (by simp; omega), Array.getElem_push_lt hlt,
          ← getElem!_pos acc x hlt, hacc x hlt]
      · have heq : x = acc.size := by omega
        subst heq
        rw [getElem!_pos _ acc.size (by simp), Array.getElem_push_eq])
    simp only [mkCleanAuxLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    have hsz : (acc.push none).size + m = acc.size + (m + 1) := by simp; omega
    exact ⟨by rw [hrec.1]; omega, by rw [hrec.2.1, hsz], fun x hx ↦ hrec.2.2 x (by omega)⟩

/-- Insert sites `π t, π (t + 1), ..., π (k - 1)` sequentially using neighbor array `nbrs`. -/
noncomputable def chewInsertLoopM (R : Array Point2D) (π : Equiv.Perm (Fin R.size))
    (nbrs : Array ℕ) :
    ∀ (t rem : ℕ), t + rem = R.size → SphereTri → Array (Option (ℕ × ℕ)) → TimeM ℕ SphereTri
  | _, 0, _, st, _ => pure st
  | t, m + 1, hsum, st, aux => do
    let r := (π ⟨t, by omega⟩).val
    let w := nbrs[t]!
    let (st1, aux1) ← insertSiteM R st aux r w
    chewInsertLoopM R π nbrs (t + 1) m (by omega) st1 aux1

/-- **Chew's randomized incremental 3D lower convex hull (`chewMaxDualTriM`)**:
Given a maximal chain `R` (`3 ≤ R.size`) and a permutation `π : Equiv.Perm (Fin R.size)`:
1. builds the reverse doubly-linked-list neighbor schedule in `≤ 2 * R.size` ticks,
2. initializes the 4-face tetrahedron sphere on `{π 0, π 1, π 2}`,
3. inserts `π 3, ..., π (R.size - 1)` one by one via `insertSiteM`, and
4. extracts all alive finite faces as an `Array (ℕ × ℕ × ℕ)` satisfying `IsPerturbedLowerHull`. -/
noncomputable def chewMaxDualTriM (R : Array Point2D) (π : Equiv.Perm (Fin R.size)) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ)) :=
  if h3 : 3 ≤ R.size then do
    let nbrs ← buildChewScheduleM h3 π
    let st0 ← initSphereTriM R (π ⟨0, by omega⟩).val (π ⟨1, by omega⟩).val (π ⟨2, by omega⟩).val
    let aux0 ← mkCleanAuxLoopM (R.size + 1) #[]
    let stFinal ← chewInsertLoopM R π nbrs 3 (R.size - 3) (by omega) st0 aux0
    extractFinFacesM R.size stFinal
  else
    pure #[]

private theorem chewInsertLoopM_spec {R : Array Point2D} (π : Equiv.Perm (Fin R.size))
    {nbrs : Array ℕ}
    (hnbrs : ∀ s (hs : s < R.size), 3 ≤ s →
      nbrs[s]! = canonNbr (prefixSet π s) (π ⟨s, hs⟩).val) :
    ∀ (rem t : ℕ) (hsum : t + rem = R.size) (_ht3 : 3 ≤ t)
      (st : SphereTri) (aux : Array (Option (ℕ × ℕ))),
      SphereTriValid R (prefixSet π t) st →
      aux.size = R.size + 1 →
      (∀ x < R.size + 1, aux[x]! = none) →
      let res := chewInsertLoopM R π nbrs t rem hsum st aux
      let sumR := ∑ j ∈ Finset.range rem,
        if h : t + j < R.size then
          canonVertDeg R (prefixSet π (t + j + 1)) (π ⟨t + j, h⟩).val
        else 0
      let sumW := ∑ j ∈ Finset.range rem,
        if h : t + j < R.size then
          canonVertDeg R (prefixSet π (t + j + 1))
            (canonNbr (prefixSet π (t + j)) (π ⟨t + j, h⟩).val)
        else 0
      SphereTriValid R (Finset.range R.size) res.ret ∧
      res.ret.faces.size ≤ st.faces.size + sumR ∧
      res.time + 5 * (aliveFaceSet res.ret).card ≤
        5 * (aliveFaceSet st).card + 2 * rem + sumW + 8 * sumR := by
  intro rem; induction rem with
  | zero =>
    intro t hsum _ st aux hV _ _
    have htk : t = R.size := by omega
    subst htk
    simp only [chewInsertLoopM, TimeM.ret_pure, TimeM.time_pure, Finset.range_zero,
      Finset.sum_empty, add_zero, zero_add, mul_zero]
    rw [prefixSet_full π] at hV
    exact ⟨hV, le_rfl, le_rfl⟩
  | succ m ih =>
    intro t hsum ht3 st aux hV haux_sz haux_none
    have ht_lt : t < R.size := by omega
    set r := (π ⟨t, ht_lt⟩).val
    set w := nbrs[t]!
    have hr_lt : r < R.size := (π ⟨t, ht_lt⟩).isLt
    have hr_not : r ∉ prefixSet π t := notMem_prefixSet π ht_lt
    have hw_eq : w = canonNbr (prefixSet π t) r := hnbrs t ht_lt ht3
    have hSt_ne : (prefixSet π t).Nonempty := Finset.card_pos.mp (by
      rw [prefixSet_card π (by omega)]; omega)
    have hw_adj := canonNbr_mem_and_adj hSt_ne hr_not
    rw [← hw_eq] at hw_adj
    have hins := insertSiteM_spec hV haux_sz haux_none hr_lt hr_not hw_adj.1 hw_adj.2
    dsimp only at hins
    obtain ⟨st1, aux1, hst1_eq⟩ : ∃ a b, (insertSiteM R st aux r w).ret = (a, b) := ⟨_, _, rfl⟩
    rw [hst1_eq] at hins
    dsimp only at hins
    have hV1 : SphereTriValid R (prefixSet π (t + 1)) st1 := by
      rw [prefixSet_succ π ht_lt]; exact hins.1
    have hrec := ih (t + 1) (by omega) (by omega) st1 aux1 hV1 hins.2.1 hins.2.2.1
    dsimp only at hrec
    have hdeg_r : vertDeg st1 r ≤ canonVertDeg R (prefixSet π (t + 1)) r :=
      vertDeg_le_canonVertDeg hV1 r
    have hdeg_w : vertDeg st1 w ≤ canonVertDeg R (prefixSet π (t + 1)) w :=
      vertDeg_le_canonVertDeg hV1 w
    -- Split `Finset.range (m + 1)` into `0` + `1 + j` (`j ∈ Finset.range m`):
    have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range (m + 1), f j =
        f 0 + ∑ j ∈ Finset.range m, f (j + 1) := fun f ↦
      (Finset.sum_range_succ' f m).trans (add_comm _ _)
    have hsumR_eq : (∑ j ∈ Finset.range (m + 1),
        if h : t + j < R.size then
          canonVertDeg R (prefixSet π (t + j + 1)) (π ⟨t + j, h⟩).val
        else 0) =
        canonVertDeg R (prefixSet π (t + 1)) r +
        ∑ j ∈ Finset.range m,
          if h : t + 1 + j < R.size then
            canonVertDeg R (prefixSet π (t + 1 + j + 1)) (π ⟨t + 1 + j, h⟩).val
          else 0 := by
      rw [hsplit]
      simp only [add_zero, ht_lt, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : t + (j + 1) = t + 1 + j := by omega
      simp only [heq]
    have hsumW_eq : (∑ j ∈ Finset.range (m + 1),
        if h : t + j < R.size then
          canonVertDeg R (prefixSet π (t + j + 1))
            (canonNbr (prefixSet π (t + j)) (π ⟨t + j, h⟩).val)
        else 0) =
        canonVertDeg R (prefixSet π (t + 1)) w +
        ∑ j ∈ Finset.range m,
          if h : t + 1 + j < R.size then
            canonVertDeg R (prefixSet π (t + 1 + j + 1))
              (canonNbr (prefixSet π (t + 1 + j)) (π ⟨t + 1 + j, h⟩).val)
          else 0 := by
      rw [hsplit]
      simp only [add_zero, ht_lt, ↓reduceDIte]
      rw [← hw_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : t + (j + 1) = t + 1 + j := by omega
      simp only [heq]
    unfold chewInsertLoopM
    dsimp only
    rw [TimeM.time_bind, TimeM.ret_bind, hst1_eq]
    dsimp only
    refine ⟨hrec.1, ?_, ?_⟩
    · rw [hsumR_eq]
      have h1 := hrec.2.1; have h2 := hins.2.2.2.1; omega
    · rw [hsumR_eq, hsumW_eq]
      have h1 := hrec.2.2
      have h2 := hins.2.2.2.2.1
      have h3 := hins.2.2.2.2.2.1
      have h4 := hins.2.2.2.2.2.2
      have hz : (insertSiteM R st aux (π ⟨t, ht_lt⟩).val nbrs[t]!).time =
          (insertSiteM R st aux r w).time := rfl
      rw [hz]
      omega

/-- **Complete specification of Chew's randomized incremental hull (`chewMaxDualTriM_spec`)**:
For every maximal chain `R` with `3 ≤ R.size`:
1. For EVERY permutation `π : Equiv.Perm (Fin R.size)`, `(chewMaxDualTriM R π).ret` is a valid
   perturbed lower hull triangulation `IsPerturbedLowerHull R (chewMaxDualTriM R π).ret`.
2. Over a uniformly random permutation `π : Equiv.Perm (Fin R.size)`, the exact sum of execution
   ticks satisfies:
   `∑ π, (chewMaxDualTriM R π).time ≤
     (120 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size))`. -/
theorem chewMaxDualTriM_spec {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    (h3 : 3 ≤ R.size) :
    (∀ π : Equiv.Perm (Fin R.size), IsPerturbedLowerHull R (chewMaxDualTriM R π).ret) ∧
    (∑ π : Equiv.Perm (Fin R.size), (chewMaxDualTriM R π).time) ≤
      (120 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) := by
  classical
  -- Step 1: Per-permutation correctness and deterministic upper bound in terms of `canonVertDeg`:
  have hper : ∀ π : Equiv.Perm (Fin R.size),
      IsPerturbedLowerHull R (chewMaxDualTriM R π).ret ∧
      (chewMaxDualTriM R π).time ≤
        6 * R.size + 30 +
        (∑ j ∈ Finset.range (R.size - 3),
          if h : 3 + j < R.size then
            canonVertDeg R (prefixSet π (3 + j + 1))
              (canonNbr (prefixSet π (3 + j)) (π ⟨3 + j, h⟩).val)
          else 0) +
        9 * (∑ j ∈ Finset.range (R.size - 3),
          if h : 3 + j < R.size then
            canonVertDeg R (prefixSet π (3 + j + 1)) (π ⟨3 + j, h⟩).val
          else 0) := by
    intro π
    have hsch := buildChewScheduleM_spec h3 π
    have hne_pi : ∀ i j (hi : i < R.size) (hj : j < R.size), i ≠ j →
        (π ⟨i, hi⟩).val ≠ (π ⟨j, hj⟩).val := fun i j hi hj h heq ↦
      h (congrArg Fin.val (π.injective (Fin.ext heq)))
    have hinit := initSphereTriM_spec hchain (π ⟨0, by omega⟩).isLt (π ⟨1, by omega⟩).isLt
      (π ⟨2, by omega⟩).isLt (hne_pi 0 1 _ _ (by omega)) (hne_pi 1 2 _ _ (by omega))
      (hne_pi 2 0 _ _ (by omega))
    obtain ⟨nbrs, hnbrs_eq⟩ : ∃ x, (buildChewScheduleM h3 π).ret = x := ⟨_, rfl⟩
    rw [hnbrs_eq] at hsch
    obtain ⟨st0, hst0_eq⟩ : ∃ x, (initSphereTriM R (π ⟨0, by omega⟩).val (π ⟨1, by omega⟩).val
      (π ⟨2, by omega⟩).val).ret = x := ⟨_, rfl⟩
    rw [hst0_eq] at hinit
    have haux := mkCleanAuxLoopM_spec (R.size + 1) #[] (by simp)
    simp only [Array.size_empty, zero_add] at haux
    obtain ⟨aux0, haux0_eq⟩ : ∃ x, (mkCleanAuxLoopM (R.size + 1) #[]).ret = x := ⟨_, rfl⟩
    rw [haux0_eq] at haux
    have hloop := chewInsertLoopM_spec π hsch.2.2 (R.size - 3) 3 (by omega) le_rfl st0
      aux0 (by rw [prefixSet_three π h3]; exact hinit.2) haux.2.1 haux.2.2
    dsimp only at hloop
    obtain ⟨stF, hstF_eq⟩ : ∃ x, (chewInsertLoopM R π nbrs 3 (R.size - 3) (by omega)
      st0 aux0).ret = x := ⟨_, rfl⟩
    rw [hstF_eq] at hloop
    have hext := extractFinFacesM_spec hloop.1
    have hst0_sz : st0.faces.size = 4 := by rw [← hst0_eq]; exact initSphereTriM_faces_size R _ _ _
    have hst0_alive : (aliveFaceSet st0).card ≤ 4 :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (by rw [Finset.card_range, hst0_sz])
    unfold chewMaxDualTriM
    simp only [h3, ↓reduceDIte]
    rw [TimeM.time_bind, TimeM.ret_bind, hnbrs_eq]
    rw [TimeM.time_bind, TimeM.ret_bind, hst0_eq]
    rw [TimeM.time_bind, TimeM.ret_bind, haux0_eq]
    rw [TimeM.time_bind, TimeM.ret_bind, hstF_eq]
    refine ⟨hext.2, ?_⟩
    have t1 : (buildChewScheduleM h3 π).time ≤ 2 * R.size := hsch.1
    have t2 : (initSphereTriM R (π ⟨0, by omega⟩).val (π ⟨1, by omega⟩).val
      (π ⟨2, by omega⟩).val).time = R.size + 4 := hinit.1
    have t3 : (mkCleanAuxLoopM (R.size + 1) #[]).time = R.size + 1 := haux.1
    have t4 := hloop.2.2
    have t5 : (extractFinFacesM R.size stF).time = stF.faces.size := hext.1
    have t6 := hloop.2.1
    omega
  refine ⟨fun π ↦ (hper π).1, ?_⟩
  -- Step 2: Exact backward analysis for each fixed step `t = 3 + j` (`3 ≤ t < R.size`):
  have hstep_avg : ∀ j ∈ Finset.range (R.size - 3),
      (∑ π : Equiv.Perm (Fin R.size),
        if h : 3 + j < R.size then
          canonVertDeg R (prefixSet π (3 + j + 1)) (π ⟨3 + j, h⟩).val
        else 0) ≤ 9 * Fintype.card (Equiv.Perm (Fin R.size)) ∧
      (∑ π : Equiv.Perm (Fin R.size),
        if h : 3 + j < R.size then
          canonVertDeg R (prefixSet π (3 + j + 1))
            (canonNbr (prefixSet π (3 + j)) (π ⟨3 + j, h⟩).val)
        else 0) ≤ 18 * Fintype.card (Equiv.Perm (Fin R.size)) := by
    intro j hj
    have hj_lt : j < R.size - 3 := Finset.mem_range.mp hj
    set t := 3 + j
    have ht_lt : t < R.size := by omega
    simp only [ht_lt, ↓reduceDIte]
    -- Swapping index `i` with `t` (`i ≤ t`) preserves `prefixSet π (t + 1)` and maps `π t ↦ π i`:
    have hswap_A : ∀ (i : Fin (t + 1)) (π : Equiv.Perm (Fin R.size)),
        prefixSet (π * Equiv.swap ⟨i.val, by omega⟩ ⟨t, ht_lt⟩) (t + 1) =
        prefixSet π (t + 1) := by
      intro i π
      ext x
      simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩ a, ?_, rfl⟩
        by_cases h1 : a = ⟨i.val, by omega⟩
        · rw [h1, Equiv.swap_apply_left]; exact Nat.lt_succ_self t
        · by_cases h2 : a = ⟨t, ht_lt⟩
          · rw [h2, Equiv.swap_apply_right]; exact i.isLt
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha
      · rintro ⟨b, hb, rfl⟩
        refine ⟨Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩ b, ?_, by simp⟩
        by_cases h1 : b = ⟨i.val, by omega⟩
        · rw [h1, Equiv.swap_apply_left]; exact Nat.lt_succ_self t
        · by_cases h2 : b = ⟨t, ht_lt⟩
          · rw [h2, Equiv.swap_apply_right]; exact i.isLt
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hb
    have hswap_t : ∀ (i : Fin (t + 1)) (π : Equiv.Perm (Fin R.size)),
        ((π * Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩) ⟨t, ht_lt⟩).val =
        (π ⟨i.val, by omega⟩).val := by
      intro i π
      simp
    have hswap_S : ∀ (i : Fin (t + 1)) (π : Equiv.Perm (Fin R.size)),
        prefixSet (π * Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩) t =
        (prefixSet π (t + 1)).erase (π ⟨i.val, by omega⟩).val := by
      intro i π
      have h1 := prefixSet_succ (π * Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩) ht_lt
      have h2 := notMem_prefixSet
        (π * Equiv.swap (⟨i.val, by omega⟩ : Fin R.size) ⟨t, ht_lt⟩) ht_lt
      rw [hswap_A i π, hswap_t i π] at h1
      rw [hswap_t i π] at h2
      rw [h1, Finset.erase_insert h2]
    -- Helper: for any `g : Finset ℕ → ℕ → ℕ`, `(t + 1) * ∑_π g (A π) (π t) = ∑_π ∑_{r ∈ A π} g (A
    -- π) r`:
    have hsym_sum : ∀ (g : Finset ℕ → ℕ → ℕ),
        (t + 1) * (∑ π : Equiv.Perm (Fin R.size), g (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val) =
        ∑ π : Equiv.Perm (Fin R.size), ∑ r ∈ prefixSet π (t + 1), g (prefixSet π (t + 1)) r := by
      intro g
      calc (t + 1) * (∑ π : Equiv.Perm (Fin R.size), g (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val)
          = ∑ _i : Fin (t + 1), ∑ π : Equiv.Perm (Fin R.size),
              g (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = ∑ i : Fin (t + 1), ∑ π : Equiv.Perm (Fin R.size),
              g (prefixSet π (t + 1)) (π ⟨i.val, by omega⟩).val := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap (⟨i.val, by omega⟩ : Fin R.size)
              ⟨t, ht_lt⟩))
              (fun π ↦ g (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val)).symm.trans ?_
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            simp only [Equiv.coe_mulRight, hswap_A i π, hswap_t i π]
        _ = ∑ π : Equiv.Perm (Fin R.size), ∑ i : Fin (t + 1),
              g (prefixSet π (t + 1)) (π ⟨i.val, by omega⟩).val := Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin R.size),
              ∑ r ∈ prefixSet π (t + 1), g (prefixSet π (t + 1)) r := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            refine Finset.sum_bij (fun (i : Fin (t + 1)) _ ↦ (π ⟨i.val, by omega⟩).val)
              ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro i _
              exact Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
            · intro i₁ _ i₂ _ heq
              have hfin := congrArg Fin.val (π.injective (Fin.ext heq))
              exact Fin.ext hfin
            · intro r hr
              simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and] at hr
              obtain ⟨a, ha, rfl⟩ := hr
              exact ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩
    -- Bound 1: `deg'(r_t)`:
    have hbd_r : (∑ π : Equiv.Perm (Fin R.size),
        canonVertDeg R (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val) ≤
        9 * Fintype.card (Equiv.Perm (Fin R.size)) := by
      have hmul : (t + 1) * (∑ π : Equiv.Perm (Fin R.size),
          canonVertDeg R (prefixSet π (t + 1)) (π ⟨t, ht_lt⟩).val) ≤
          (t + 1) * (9 * Fintype.card (Equiv.Perm (Fin R.size))) := by
        rw [hsym_sum (fun A r ↦ canonVertDeg R A r)]
        calc ∑ π : Equiv.Perm (Fin R.size),
              ∑ r ∈ prefixSet π (t + 1), canonVertDeg R (prefixSet π (t + 1)) r
            ≤ ∑ _π : Equiv.Perm (Fin R.size), 9 * (t + 1) := by
              refine Finset.sum_le_sum fun π _ ↦ ?_
              have h1 := sum_canonVertDeg_le hchain (S := prefixSet π (t + 1)) (fun m hm ↦
                Finset.mem_range.mp (prefixSet_subset_range π (t + 1) hm))
              rwa [prefixSet_card π (by omega)] at h1
          _ = (t + 1) * (9 * Fintype.card (Equiv.Perm (Fin R.size))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    -- Bound 2: `deg'(w_t)`:
    have hbd_w : (∑ π : Equiv.Perm (Fin R.size),
        canonVertDeg R (prefixSet π (t + 1)) (canonNbr (prefixSet π t) (π ⟨t, ht_lt⟩).val)) ≤
        18 * Fintype.card (Equiv.Perm (Fin R.size)) := by
      have hrew : ∀ π : Equiv.Perm (Fin R.size),
          prefixSet π t = (prefixSet π (t + 1)).erase (π ⟨t, ht_lt⟩).val := fun π ↦ by
        rw [prefixSet_succ π ht_lt, Finset.erase_insert (notMem_prefixSet π ht_lt)]
      have hmul : (t + 1) * (∑ π : Equiv.Perm (Fin R.size),
          canonVertDeg R (prefixSet π (t + 1))
            (canonNbr (prefixSet π t) (π ⟨t, ht_lt⟩).val)) ≤
          (t + 1) * (18 * Fintype.card (Equiv.Perm (Fin R.size))) := by
        have hstep1 : (t + 1) * (∑ π : Equiv.Perm (Fin R.size),
            canonVertDeg R (prefixSet π (t + 1))
              (canonNbr (prefixSet π t) (π ⟨t, ht_lt⟩).val)) =
            ∑ π : Equiv.Perm (Fin R.size), ∑ r ∈ prefixSet π (t + 1),
              canonVertDeg R (prefixSet π (t + 1))
                (canonNbr ((prefixSet π (t + 1)).erase r) r) := by
          have h0 : (∑ π : Equiv.Perm (Fin R.size),
              canonVertDeg R (prefixSet π (t + 1))
                (canonNbr (prefixSet π t) (π ⟨t, ht_lt⟩).val)) =
              ∑ π : Equiv.Perm (Fin R.size),
                canonVertDeg R (prefixSet π (t + 1))
                  (canonNbr ((prefixSet π (t + 1)).erase (π ⟨t, ht_lt⟩).val)
                    (π ⟨t, ht_lt⟩).val) :=
            Finset.sum_congr rfl fun π _ ↦ by rw [hrew π]
          rw [h0]
          exact hsym_sum (fun A r ↦ canonVertDeg R A (canonNbr (A.erase r) r))
        rw [hstep1]
        calc ∑ π : Equiv.Perm (Fin R.size), ∑ r ∈ prefixSet π (t + 1),
              canonVertDeg R (prefixSet π (t + 1)) (canonNbr ((prefixSet π (t + 1)).erase r) r)
            ≤ ∑ _π : Equiv.Perm (Fin R.size), 18 * (t + 1) := by
              refine Finset.sum_le_sum fun π _ ↦ ?_
              set A := prefixSet π (t + 1)
              have hA_card : A.card = t + 1 := prefixSet_card π (by omega)
              have hA2 : 2 ≤ A.card := by omega
              have hfiber : ∑ r ∈ A, canonVertDeg R A (canonNbr (A.erase r) r) =
                  ∑ w ∈ A, (A.filter (fun r ↦ canonNbr (A.erase r) r = w)).card *
                    canonVertDeg R A w := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun r ↦ canonNbr (A.erase r) r)
                  (s := A) (t := A) (fun r hr ↦ by
                    have hne : (A.erase r).Nonempty := Finset.card_pos.mp (by
                      rw [Finset.card_erase_of_mem hr]; omega)
                    exact Finset.erase_subset r A
                      (canonNbr_mem_and_adj hne (Finset.notMem_erase r A)).1)]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                have hcon : ∑ r ∈ A.filter (fun r ↦ canonNbr (A.erase r) r = w),
                    canonVertDeg R A (canonNbr (A.erase r) r) =
                    ∑ _r ∈ A.filter (fun r ↦ canonNbr (A.erase r) r = w), canonVertDeg R A w :=
                  Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
                rw [hcon, Finset.sum_const, smul_eq_mul]
              rw [hfiber]
              calc ∑ w ∈ A, (A.filter (fun r ↦ canonNbr (A.erase r) r = w)).card *
                    canonVertDeg R A w
                  ≤ ∑ w ∈ A, 2 * canonVertDeg R A w :=
                    Finset.sum_le_sum fun w hw ↦
                      Nat.mul_le_mul_right _ (canonNbr_preimage_card_le_two hA2 hw)
                _ = 2 * ∑ w ∈ A, canonVertDeg R A w := (Finset.mul_sum ..).symm
                _ ≤ 2 * (9 * A.card) := Nat.mul_le_mul_left 2
                    (sum_canonVertDeg_le hchain (fun m hm ↦
                      Finset.mem_range.mp (prefixSet_subset_range π _ hm)))
                _ = 18 * (t + 1) := by rw [hA_card]; ring
          _ = (t + 1) * (18 * Fintype.card (Equiv.Perm (Fin R.size))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact ⟨hbd_r, hbd_w⟩
  -- Step 3: Sum `(hper π).2` over all `π : Equiv.Perm (Fin R.size)` and swap the finite sums:
  calc ∑ π : Equiv.Perm (Fin R.size), (chewMaxDualTriM R π).time
      ≤ ∑ π : Equiv.Perm (Fin R.size),
          (6 * R.size + 30 +
            (∑ j ∈ Finset.range (R.size - 3),
              if h : 3 + j < R.size then
                canonVertDeg R (prefixSet π (3 + j + 1))
                  (canonNbr (prefixSet π (3 + j)) (π ⟨3 + j, h⟩).val)
              else 0) +
            9 * (∑ j ∈ Finset.range (R.size - 3),
              if h : 3 + j < R.size then
                canonVertDeg R (prefixSet π (3 + j + 1)) (π ⟨3 + j, h⟩).val
              else 0)) := Finset.sum_le_sum fun π _ ↦ (hper π).2
    _ = (6 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) +
        (∑ j ∈ Finset.range (R.size - 3), ∑ π : Equiv.Perm (Fin R.size),
          if h : 3 + j < R.size then
            canonVertDeg R (prefixSet π (3 + j + 1))
              (canonNbr (prefixSet π (3 + j)) (π ⟨3 + j, h⟩).val)
          else 0) +
        9 * (∑ j ∈ Finset.range (R.size - 3), ∑ π : Equiv.Perm (Fin R.size),
          if h : 3 + j < R.size then
            canonVertDeg R (prefixSet π (3 + j + 1)) (π ⟨3 + j, h⟩).val
          else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.mul_sum]
        rw [mul_comm (Fintype.card (Equiv.Perm (Fin R.size))),
          Finset.sum_comm (s := Finset.univ) (t := Finset.range (R.size - 3)),
          Finset.sum_comm (s := Finset.univ) (t := Finset.range (R.size - 3))]
        ring
    _ ≤ (6 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) +
        (R.size - 3) * (18 * Fintype.card (Equiv.Perm (Fin R.size))) +
        9 * ((R.size - 3) * (9 * Fintype.card (Equiv.Perm (Fin R.size)))) := by
        have h1 := le_trans (Finset.sum_le_sum fun j hj ↦ (hstep_avg j hj).2)
          (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
        have h2 := le_trans (Finset.sum_le_sum fun j hj ↦ (hstep_avg j hj).1)
          (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
        omega
    _ ≤ (120 * R.size + 30) * Fintype.card (Equiv.Perm (Fin R.size)) := by
        have hle : R.size - 3 ≤ R.size := Nat.sub_le _ _; nlinarith

/-- Membership characterization for `canonFaceSet R S`. -/
theorem mem_canonFaceSet_iff {R : Array Point2D} {S : Finset ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ canonFaceSet R S ↔
      (t.1 < R.size + 1 ∧ t.2.1 < R.size + 1 ∧ t.2.2 < R.size + 1) ∧
      ValidSphereFace R S t ∧ canonTriRep R.size t = t := by
  classical
  simp [canonFaceSet]

/-- Any subset `F ⊆ canonFaceSet R S` has filtered vertex degree `≤ canonVertDeg R S v`. -/
theorem card_filter_le_canonVertDeg {R : Array Point2D} {S : Finset ℕ} {F : Finset (ℕ × ℕ × ℕ)}
    (hsub : F ⊆ canonFaceSet R S) (v : ℕ) [DecidablePred (triHasVert v)] :
    (F.filter (triHasVert v)).card ≤ canonVertDeg R S v := by
  classical
  unfold canonVertDeg
  convert Finset.card_le_card (Finset.filter_subset_filter (triHasVert v) hsub) using 2
  exact Finset.filter_congr_decidable ..

/-- For every maximal chain `R` with `3 ≤ R.size` and every permutation `π`, the triangulation
returned by `chewMaxDualTriM R π` is the finite-face extraction of a valid full-site sphere
triangulation `stF`. -/
theorem chewMaxDualTriM_exists_valid {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    (h3 : 3 ≤ R.size) (π : Equiv.Perm (Fin R.size)) :
    ∃ stF : SphereTri,
      SphereTriValid R (Finset.range R.size) stF ∧
      (chewMaxDualTriM R π).ret = (extractFinFacesM R.size stF).ret := by
  have hne : ∀ i j (hi : i < R.size) (hj : j < R.size), i ≠ j →
      (π ⟨i, hi⟩).val ≠ (π ⟨j, hj⟩).val := fun i j hi hj h heq ↦
    h (congrArg Fin.val (π.injective (Fin.ext heq)))
  have hinit := initSphereTriM_spec hchain (π ⟨0, by omega⟩).isLt (π ⟨1, by omega⟩).isLt
    (π ⟨2, by omega⟩).isLt (hne 0 1 _ _ (by omega)) (hne 1 2 _ _ (by omega))
    (hne 2 0 _ _ (by omega))
  have haux := mkCleanAuxLoopM_spec (R.size + 1) #[] (by simp)
  simp only [Array.size_empty, zero_add] at haux
  have hloop := chewInsertLoopM_spec π (buildChewScheduleM_spec h3 π).2.2 (R.size - 3) 3 (by omega)
    le_rfl _ _ (by rw [prefixSet_three π h3]; exact hinit.2) haux.2.1 haux.2.2
  exact ⟨_, hloop.1, by simp only [chewMaxDualTriM, h3, ↓reduceDIte, TimeM.ret_bind]⟩

/-- When `R.size < 3`, `chewMaxDualTriM R π` terminates immediately in `0` ticks. -/
theorem chewMaxDualTriM_time_of_lt {R : Array Point2D} (h : ¬3 ≤ R.size)
    (π : Equiv.Perm (Fin R.size)) : (chewMaxDualTriM R π).time = 0 := by
  simp [chewMaxDualTriM, h, TimeM.time_pure]

/-- On a finite triple `(a, b, c)` with `c ≠ k`, `a ≤ b`, and `a ≤ c`, `canonTriRep` is the
identity. -/
theorem canonTriRep_of_min_first {k a b c : ℕ} (hc : c ≠ k) (hab : a ≤ b) (hac : a ≤ c) :
    canonTriRep k (a, b, c) = (a, b, c) := by
  simp [canonTriRep, hc, hab, hac]

end

end Papers.arxiv_2007_08123
