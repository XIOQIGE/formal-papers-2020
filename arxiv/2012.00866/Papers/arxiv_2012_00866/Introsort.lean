module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Hillyard, Yunlu Liaozheng, Sai
   Vineeth K. R, "Huskysort", arXiv:2012.00866, https://arxiv.org/abs/2012.00866. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00866.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.List.MergeSort
import CslibFrontier.Foundations.Data.List.Swap
import Mathlib.Logic.Relation

/-!
# Huskysort: Coupled Introsort, Algorithm 1, and Stability

Formalization of Liaozheng's coupled object/code swap (`main.tex:320, 353-355`), coupled Introsort
with depth bound `2 * floor_lg(N)` and coupled heapsort fallback (`main.tex:353-355, 459, 593`),
Algorithm 1 (`Huskysort.sort`, `main.tex:455-464, 586-598`), and the stability vs. instability
analysis (`main.tex:379, 666, 922`) from *Huskysort* (`arXiv:2012.00866`).

## Main definitions

* `Papers.arxiv_2012_00866.coupledListSwap`, `Papers.arxiv_2012_00866.coupledArraySwap`:
  Simultaneous swap of elements and 64-bit Husky codes at indices `i, j`.
* `Papers.arxiv_2012_00866.coupledIntrosort`: Coupled Introsort on `(xs, longs)` with depth
  limit `2 * Nat.log 2 xs.size` and coupled heapsort fallback.
* `Papers.arxiv_2012_00866.huskySort`, `Papers.arxiv_2012_00866.huskySortWith`,
  `Papers.arxiv_2012_00866.huskySortSeq`: Algorithm 1 (`Huskysort.sort`).
* `Papers.arxiv_2012_00866.mergeHuskysortKey`: Stable merge-sort variation of Huskysort
  (`main.tex:666, 922`).

## Main results

* `Papers.arxiv_2012_00866.coupledListSwap_map`: Liaozheng's coupled-swap invariant via
  `CslibFrontier`'s `List.map_swap`.
* `Papers.arxiv_2012_00866.coupledIntrosort_perm`,
  `Papers.arxiv_2012_00866.coupledIntrosort_coupled`,
  `Papers.arxiv_2012_00866.coupledIntrosort_sorted`: Full functional correctness of coupled
  Introsort.
* `Papers.arxiv_2012_00866.huskySort_perm`, `Papers.arxiv_2012_00866.huskySort_sorted`,
  `Papers.arxiv_2012_00866.huskySortSeq_sorted`: End-to-end soundness of Algorithm 1 (both
  perfect fast path skipping Pass 2 and imperfect fallback).
* `Papers.arxiv_2012_00866.mergeHuskysortKey_isStableBy` and
  `Papers.arxiv_2012_00866.huskySortKey_not_stable`: Formal proof that the merge-sort variation
  is stable while Introsort-based Huskysort is not (`main.tex:666`).
-/

public section

namespace Papers.arxiv_2012_00866

/-! ### Coupled Swaps (Liaozheng's Key Innovation, §2 L320, §3.1 L353–355) -/

/-- Simultaneous swap of indices `i` and `j` in a coupled list pair `(xs, longs)`. -/
def coupledListSwap {α : Type*} (p : List α × List Int64) (i j : Nat) :
    List α × List Int64 :=
  (p.1.swap i j, p.2.swap i j)

/-- Liaozheng's coupled-swap coupling invariant on lists, directly via `CslibFrontier`'s
`List.map_swap` (`main.tex:320, 353-355`). -/
theorem coupledListSwap_map {α : Type*} (f : α → Int64) (xs : List α) (i j : Nat) :
    (coupledListSwap (xs, xs.map f) i j).2 =
      (coupledListSwap (xs, xs.map f) i j).1.map f := by
  unfold coupledListSwap
  exact (List.map_swap f xs i j).symm

/-- Swapping indices in a list yields a permutation of the original list. -/
theorem coupledListSwap_perm {α : Type*} (p : List α × List Int64) (i j : Nat) :
    List.Perm (coupledListSwap p i j).1 p.1 := by
  unfold coupledListSwap
  exact List.swap_perm p.1 i j

/-- Simultaneous in-place swap of indices `i` and `j` in a coupled array pair `(xs, longs)`
(`main.tex:320, 354-355`). -/
def coupledArraySwap {α : Type*} (xs : Array α) (longs : Array Int64) (i j : Nat) :
    Array α × Array Int64 :=
  (xs.swapIfInBounds i j, longs.swapIfInBounds i j)

private theorem getElem_swapIfInBounds_left {β : Type*} (a : Array β) {i j : Nat}
    (hi : i < (a.swapIfInBounds i j).size) (hj : j < a.size) :
    (a.swapIfInBounds i j)[i]'hi = a[j] := by
  simp [hj]

private theorem getElem_swapIfInBounds_right {β : Type*} (a : Array β) {i j : Nat}
    (hi : i < a.size) (hj : j < (a.swapIfInBounds i j).size) :
    (a.swapIfInBounds i j)[j]'hj = a[i] := by
  simp only [Array.getElem_swapIfInBounds]
  split_ifs with h1 h2
  · rcases h1 with ⟨rfl, _⟩; rfl
  · rfl
  · exact absurd ⟨trivial, hi⟩ h2

private theorem getElem_swapIfInBounds_ne {β : Type*} (a : Array β) {i j k : Nat}
    (hk : k < (a.swapIfInBounds i j).size) (hki : k ≠ i) (hkj : k ≠ j) :
    (a.swapIfInBounds i j)[k]'hk = a[k]'(by simpa using hk) := by
  simp [hki, hkj]

private theorem coupledSwap_snd_left {α : Type*} (xs : Array α) (longs : Array Int64)
    {i j : Nat} (hi : i < (coupledArraySwap xs longs i j).2.size) (hj : j < longs.size) :
    (coupledArraySwap xs longs i j).2[i]'hi = longs[j] :=
  getElem_swapIfInBounds_left longs hi hj

private theorem coupledSwap_snd_right {α : Type*} (xs : Array α) (longs : Array Int64)
    {i j : Nat} (hi : i < longs.size) (hj : j < (coupledArraySwap xs longs i j).2.size) :
    (coupledArraySwap xs longs i j).2[j]'hj = longs[i] :=
  getElem_swapIfInBounds_right longs hi hj

private theorem coupledSwap_snd_ne {α : Type*} (xs : Array α) (longs : Array Int64)
    {i j k : Nat} (hk : k < (coupledArraySwap xs longs i j).2.size)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (coupledArraySwap xs longs i j).2[k]'hk = longs[k]'(by simpa [coupledArraySwap] using hk) :=
  getElem_swapIfInBounds_ne longs hk hki hkj

/-- Single coupled swap relation restricted to indices inside `[lo, hi)`. -/
private def CoupledSwapStep {α : Type*} (lo hi : Nat) :
    Array α × Array Int64 → Array α × Array Int64 → Prop :=
  fun s₁ s₂ ↦ ∃ i j, lo ≤ i ∧ i < hi ∧ lo ≤ j ∧ j < hi ∧
    s₂ = coupledArraySwap s₁.1 s₁.2 i j

/-- Reflexive-transitive closure of coupled swaps inside `[lo, hi)`. -/
private abbrev SwapsInRange {α : Type*} (lo hi : Nat) :
    Array α × Array Int64 → Array α × Array Int64 → Prop :=
  Relation.ReflTransGen (CoupledSwapStep lo hi)

private theorem array_swapIfInBounds_toList {β : Type*} (a : Array β) (i j : Nat) :
    (a.swapIfInBounds i j).toList = a.toList.swap i j := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [Array.getElem_toList, Array.getElem_swapIfInBounds, List.getElem_swap,
      Array.length_toList]

private theorem list_zip_swap {α β : Type*} (xs : List α) (ys : List β) (i j : Nat)
    (hlen : xs.length = ys.length) :
    (xs.swap i j).zip (ys.swap i j) = (xs.zip ys).swap i j := by
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk₁ hk₂
    simp only [List.getElem_zip, List.getElem_swap, List.length_zip, hlen, Nat.min_self]
    split_ifs <;> rfl

private theorem swapsInRange_mono {α : Type*} {lo lo' hi hi' : Nat}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) {s₁ s₂ : Array α × Array Int64}
    (h : SwapsInRange lo' hi' s₁ s₂) : SwapsInRange lo hi s₁ s₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩
      exact ih.tail ⟨i, j, by omega, by omega, by omega, by omega, rfl⟩

private theorem swapsInRange_single {α : Type*} {lo hi i j : Nat}
    (hi1 : lo ≤ i) (hi2 : i < hi) (hj1 : lo ≤ j) (hj2 : j < hi)
    (xs : Array α) (longs : Array Int64) :
    SwapsInRange lo hi (xs, longs) (coupledArraySwap xs longs i j) :=
  Relation.ReflTransGen.single ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩

private theorem swapsInRange_size {α : Type*} {lo hi : Nat}
    {s₁ s₂ : Array α × Array Int64} (h : SwapsInRange lo hi s₁ s₂) :
    s₂.1.size = s₁.1.size ∧ s₂.2.size = s₁.2.size := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih =>
      rcases hstep with ⟨i, j, _, _, _, _, rfl⟩
      simp [coupledArraySwap, ih.1, ih.2]

private theorem swapsInRange_zip_perm {α : Type*} {lo hi : Nat}
    {s₁ s₂ : Array α × Array Int64} (h : SwapsInRange lo hi s₁ s₂)
    (hsz : s₁.1.size = s₁.2.size) :
    List.Perm (s₂.1.toList.zip s₂.2.toList) (s₁.1.toList.zip s₁.2.toList) := by
  induction h with
  | refl => exact List.Perm.refl _
  | @tail b c hbc hstep ih =>
      rcases hstep with ⟨i, j, _, _, _, _, rfl⟩
      have hszb := swapsInRange_size hbc
      have hlen : b.1.toList.length = b.2.toList.length := by
        simp [hszb.1, hszb.2, hsz]
      have hzip : (coupledArraySwap b.1 b.2 i j).1.toList.zip
            (coupledArraySwap b.1 b.2 i j).2.toList =
          (b.1.toList.zip b.2.toList).swap i j := by
        simp only [coupledArraySwap, array_swapIfInBounds_toList]
        exact list_zip_swap b.1.toList b.2.toList i j hlen
      rw [hzip]
      exact (List.swap_perm _ i j).trans ih

private theorem swapsInRange_frame_snd {α : Type*} {lo hi : Nat}
    {s₁ s₂ : Array α × Array Int64} (h : SwapsInRange lo hi s₁ s₂)
    {k : Nat} (hk : k < s₁.2.size) (hout : k < lo ∨ hi ≤ k) :
    s₂.2[k]'(by rw [(swapsInRange_size h).2]; exact hk) = s₁.2[k] := by
  induction h with
  | refl => rfl
  | @tail b c hbc hstep ih =>
      rcases hstep with ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩
      have hki : k ≠ i := by omega
      have hkj : k ≠ j := by omega
      have h1 := coupledSwap_snd_ne b.1 b.2
        (by rw [(swapsInRange_size (hbc.tail ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩)).2]; exact hk)
        hki hkj
      exact h1.trans ih

private theorem swapsInRange_range_all {α : Type*} {lo hi : Nat}
    {s₁ s₂ : Array α × Array Int64} (h : SwapsInRange lo hi s₁ s₂)
    (P : Int64 → Prop)
    (hP : ∀ k (hk : k < s₁.2.size), lo ≤ k → k < hi → P s₁.2[k]) :
    ∀ k (hk : k < s₂.2.size), lo ≤ k → k < hi → P s₂.2[k] := by
  induction h with
  | refl => exact hP
  | @tail b c hbc hstep ih =>
      rcases hstep with ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩
      intro k hk hlo hhi
      simp only [coupledArraySwap, Array.getElem_swapIfInBounds]
      split_ifs with h1 h2
      · exact ih j h1.2 hj1 hj2
      · exact ih i h2.2 hi1 hi2
      · exact ih k (by simpa [coupledArraySwap] using hk) hlo hhi

private theorem zip_perm_to_fst_perm {α β : Type*} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (hzip : List.Perm (xs₂.zip ys₂) (xs₁.zip ys₁))
    (hlen₁ : xs₁.length = ys₁.length) (hlen₂ : xs₂.length = ys₂.length) :
    List.Perm xs₂ xs₁ := by
  have hmap := hzip.map Prod.fst
  rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at hmap
  exact hmap

private theorem zip_perm_to_coupled {α β : Type*} (f : α → β)
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (hzip : List.Perm (xs₂.zip ys₂) (xs₁.zip ys₁))
    (hlen₂ : xs₂.length = ys₂.length)
    (hcoup : ys₁ = xs₁.map f) :
    ys₂ = xs₂.map f := by
  have hall₁ : ∀ p ∈ xs₁.zip ys₁, p.2 = f p.1 := by
    intro p hp
    rw [hcoup] at hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    simp
  have hall₂ : ∀ p ∈ xs₂.zip ys₂, p.2 = f p.1 := fun p hp ↦
    hall₁ p (hzip.subset hp)
  apply List.ext_getElem
  · simp [hlen₂]
  · intro k hk₁ hk₂
    have hmem : (xs₂[k]'(by omega), ys₂[k]) ∈ xs₂.zip ys₂ := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [hlen₂]; omega, by simp⟩
    simpa using hall₂ _ hmem

/-! ### Coupled Heapsort Fallback (Musser Introsort Depth-0 Branch) -/

/-- Max-heap invariant on relative offsets `[0, m)` inside `[lo, lo + m)` for all parent indices
at least `start`. -/
private def IsMaxHeapFrom (longs : Array Int64) (lo m start : Nat) : Prop :=
  ∀ c (hc0 : 0 < c) (hcm : c < m) (hcb : lo + c < longs.size),
    start ≤ (c - 1) / 2 → longs[lo + c] ≤ longs[lo + (c - 1) / 2]'(by omega)

/-- Sift-down invariant: max-heap from `start` except possibly at node `r`, whose children
nevertheless remain dominated by `r`'s parent when `start ≤ (r - 1) / 2`. -/
private def IsMaxHeapFromExcept (longs : Array Int64) (lo m start r : Nat) : Prop :=
  (∀ c (hc0 : 0 < c) (hcm : c < m) (hcb : lo + c < longs.size),
    start ≤ (c - 1) / 2 → (c - 1) / 2 ≠ r →
      longs[lo + c] ≤ longs[lo + (c - 1) / 2]'(by omega)) ∧
  (∀ (hr0 : 0 < r) (hrm : r < m) (_ : start ≤ (r - 1) / 2)
    c (hcm : c < m) (hcb : lo + c < longs.size) (_ : 0 < c) (hcp : (c - 1) / 2 = r),
      longs[lo + c] ≤ longs[lo + (r - 1) / 2]'(by omega))

/-- Pick the largest index among `{r, 2*r+1, 2*r+2}` within `[0, m)` under `longs[lo + ·]`. -/
private def siftBest (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) : Nat :=
  let left := 2 * r + 1
  let right := 2 * r + 2
  let best₁ := if longs[lo + r]'(by omega) < longs[lo + left]'(by omega) then left else r
  if hR : right < m then
    have hb₁ : lo + best₁ < longs.size := by dsimp [best₁]; split_ifs <;> omega
    if longs[lo + best₁]'hb₁ < longs[lo + right]'(by omega) then right else best₁
  else best₁

private theorem int64_le_of_not_lt {a b : Int64} (h : ¬ a < b) : b ≤ a := by
  rw [Int64.lt_iff_toInt_lt] at h
  rw [Int64.le_iff_toInt_le]
  omega

private theorem int64_le_of_lt {a b : Int64} (h : a < b) : a ≤ b := by
  rw [Int64.lt_iff_toInt_lt] at h
  rw [Int64.le_iff_toInt_le]
  omega

private theorem int64_le_trans {a b c : Int64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [Int64.le_iff_toInt_le] at h1 h2 ⊢
  omega

private theorem int64_le_refl (a : Int64) : a ≤ a := by
  rw [Int64.le_iff_toInt_le]

private theorem int64_le_total (a b : Int64) : a ≤ b ∨ b ≤ a := by
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le]
  omega

private theorem siftBest_cases (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) :
    siftBest longs lo m r h = r ∨
    siftBest longs lo m r h = 2 * r + 1 ∨
    (siftBest longs lo m r h = 2 * r + 2 ∧ 2 * r + 2 < m) := by
  unfold siftBest
  dsimp only
  by_cases h1 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 1)]'(by omega)
  · simp only [h1, ↓reduceIte]
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte]
      by_cases h2 : longs[lo + (2 * r + 1)]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp [h2]
      · simp [h2]
    · simp [hR]
  · simp only [h1, ↓reduceIte]
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte]
      by_cases h2 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp [h2]
      · simp [h2]
    · simp [hR]

private theorem siftBest_lt (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) :
    siftBest longs lo m r h < m := by
  rcases siftBest_cases longs lo m r h with h1 | h1 | ⟨h1, h2⟩ <;> omega

private theorem siftBest_le_left (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) :
    longs[lo + (2 * r + 1)]'(by omega) ≤
      longs[lo + siftBest longs lo m r h]'(by have := siftBest_lt longs lo m r h; omega) := by
  unfold siftBest
  dsimp only
  by_cases h1 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 1)]'(by omega)
  · simp only [h1, ↓reduceIte]
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte]
      by_cases h2 : longs[lo + (2 * r + 1)]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp only [h2, ↓reduceIte]; exact int64_le_of_lt h2
      · simp only [h2, ↓reduceIte]; exact int64_le_refl _
    · simp only [hR, ↓reduceDIte]; exact int64_le_refl _
  · simp only [h1, ↓reduceIte]
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte]
      by_cases h2 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp only [h2, ↓reduceIte]
        exact int64_le_trans (int64_le_of_not_lt h1) (int64_le_of_lt h2)
      · simp only [h2, ↓reduceIte]; exact int64_le_of_not_lt h1
    · simp only [hR, ↓reduceDIte]; exact int64_le_of_not_lt h1

private theorem siftBest_le_right (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) (hR : 2 * r + 2 < m) :
    longs[lo + (2 * r + 2)]'(by omega) ≤
      longs[lo + siftBest longs lo m r h]'(by have := siftBest_lt longs lo m r h; omega) := by
  unfold siftBest
  dsimp only
  simp only [hR, ↓reduceDIte]
  by_cases h1 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 1)]'(by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : longs[lo + (2 * r + 1)]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
    · simp only [h2, ↓reduceIte]; exact int64_le_refl _
    · simp only [h2, ↓reduceIte]; exact int64_le_of_not_lt h2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
    · simp only [h2, ↓reduceIte]; exact int64_le_refl _
    · simp only [h2, ↓reduceIte]; exact int64_le_of_not_lt h2

private theorem siftBest_lt_of_ne (longs : Array Int64) (lo m r : Nat)
    (h : 2 * r + 1 < m ∧ lo + m ≤ longs.size) (hne : siftBest longs lo m r h ≠ r) :
    longs[lo + r]'(by omega) <
      longs[lo + siftBest longs lo m r h]'(by have := siftBest_lt longs lo m r h; omega) := by
  unfold siftBest at hne ⊢
  dsimp only at hne ⊢
  by_cases h1 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 1)]'(by omega)
  · simp only [h1, ↓reduceIte] at hne ⊢
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte] at hne ⊢
      by_cases h2 : longs[lo + (2 * r + 1)]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp only [h2, ↓reduceIte]
        rw [Int64.lt_iff_toInt_lt] at h1 h2 ⊢; omega
      · simp only [h2, ↓reduceIte]; exact h1
    · simp only [hR, ↓reduceDIte]; exact h1
  · simp only [h1, ↓reduceIte] at hne ⊢
    by_cases hR : 2 * r + 2 < m
    · simp only [hR, ↓reduceDIte] at hne ⊢
      by_cases h2 : longs[lo + r]'(by omega) < longs[lo + (2 * r + 2)]'(by omega)
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hR, ↓reduceDIte] at hne; exact absurd rfl hne

/-- In-place coupled `siftDown` on heap slice `[lo, lo + m)` starting at offset `r`. -/
private def coupledSiftDown {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m r : Nat) : Array α × Array Int64 :=
  if h : 2 * r + 1 < m ∧ lo + m ≤ longs.size then
    let best := siftBest longs lo m r h
    if best = r then
      (xs, longs)
    else
      let (xs', longs') := coupledArraySwap xs longs (lo + r) (lo + best)
      coupledSiftDown xs' longs' lo m best
  else
    (xs, longs)
termination_by m - r
decreasing_by
  have hc := siftBest_cases longs lo m r h
  have hlt := siftBest_lt longs lo m r h
  rcases hc with h1 | h1 | ⟨h1, _⟩ <;> omega

private theorem coupledSiftDown_swaps {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m r : Nat) :
    SwapsInRange lo (lo + m) (xs, longs) (coupledSiftDown xs longs lo m r) := by
  rw [coupledSiftDown]
  by_cases h : 2 * r + 1 < m ∧ lo + m ≤ longs.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    set best := siftBest longs lo m r h
    by_cases hbest : best = r
    · simp only [hbest, ↓reduceIte]
      exact Relation.ReflTransGen.refl
    · simp only [hbest, ↓reduceIte]
      have hbest_lt : best < m := siftBest_lt longs lo m r h
      have hswap : SwapsInRange lo (lo + m) (xs, longs)
          (coupledArraySwap xs longs (lo + r) (lo + best)) :=
        swapsInRange_single (by omega) (by omega) (by omega) (by omega) xs longs
      have hrec := coupledSiftDown_swaps
        (coupledArraySwap xs longs (lo + r) (lo + best)).1
        (coupledArraySwap xs longs (lo + r) (lo + best)).2 lo m best
      exact hswap.trans hrec
  · rw [dite_eq_right_of_eq_false (eq_false h)]
termination_by m - r
decreasing_by
  have hc := siftBest_cases longs lo m r h
  rcases hc with h1 | h1 | ⟨h1, _⟩ <;> omega

private theorem coupledSiftDown_heap {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m start r : Nat) (hlo_m : lo + m ≤ longs.size)
    (hstart : start ≤ r) (hr : r < m)
    (hinv : IsMaxHeapFromExcept longs lo m start r) :
    IsMaxHeapFrom (coupledSiftDown xs longs lo m r).2 lo m start := by
  rw [coupledSiftDown]
  by_cases h : 2 * r + 1 < m ∧ lo + m ≤ longs.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    set best := siftBest longs lo m r h
    have hbest_cases := siftBest_cases longs lo m r h
    have hbest_lt : best < m := siftBest_lt longs lo m r h
    by_cases hbest : best = r
    · simp only [hbest, ↓reduceIte]
      intro c hc0 hcm hcb hpc
      by_cases hcr : (c - 1) / 2 = r
      · have hcase : c = 2 * r + 1 ∨ c = 2 * r + 2 := by omega
        rcases hcase with rfl | rfl
        · have hle := siftBest_le_left longs lo m r h
          simpa [best, hbest, hcr] using hle
        · have hle := siftBest_le_right longs lo m r h hcm
          have hpar : (2 * r + 1) / 2 = r := by omega
          simpa [best, hbest, hpar] using hle
      · exact hinv.1 c hc0 hcm hcb hpc hcr
    · simp only [hbest, ↓reduceIte]
      have hbest_par : (best - 1) / 2 = r := by
        rcases hbest_cases with h1 | h1 | ⟨h1, _⟩ <;> omega
      have hbest_gt : r < best := by
        rcases hbest_cases with h1 | h1 | ⟨h1, _⟩ <;> omega
      have hr_lt_best : longs[lo + r]'(by omega) < longs[lo + best]'(by omega) :=
        siftBest_lt_of_ne longs lo m r h hbest
      have hleft_le_best : longs[lo + (2 * r + 1)]'(by omega) ≤ longs[lo + best]'(by omega) :=
        siftBest_le_left longs lo m r h
      have hright_le_best : ∀ hR : 2 * r + 2 < m,
          longs[lo + (2 * r + 2)]'(by omega) ≤ longs[lo + best]'(by omega) :=
        siftBest_le_right longs lo m r h
      set p' := coupledArraySwap xs longs (lo + r) (lo + best)
      have hsz' : p'.2.size = longs.size := Array.size_swapIfInBounds
      have hlo_m' : lo + m ≤ p'.2.size := by omega
      have hget_r : ∀ hr' : lo + r < p'.2.size,
          p'.2[lo + r]'hr' = longs[lo + best]'(by omega) := fun hr' ↦
        coupledSwap_snd_left xs longs hr' (by omega)
      have hget_best : ∀ hb' : lo + best < p'.2.size,
          p'.2[lo + best]'hb' = longs[lo + r]'(by omega) := fun hb' ↦
        coupledSwap_snd_right xs longs (by omega) hb'
      have hget_other : ∀ k (hk : k < p'.2.size), k ≠ lo + r → k ≠ lo + best →
          p'.2[k]'hk = longs[k]'(by omega) := fun k hk h1 h2 ↦
        coupledSwap_snd_ne xs longs hk h1 h2
      have hinv' : IsMaxHeapFromExcept p'.2 lo m start best := by
        refine ⟨?_, ?_⟩
        · intro c hc0 hcm hcb hpc hnotbest
          by_cases hcr : (c - 1) / 2 = r
          · have hpar_eq : p'.2[lo + (c - 1) / 2]'(by omega) =
                longs[lo + best]'(by omega) := by
              have hidx : lo + (c - 1) / 2 = lo + r := by omega
              simp only [hidx, hget_r]
            rw [hpar_eq]
            by_cases hcbest : c = best
            · subst hcbest
              rw [hget_best]
              exact int64_le_of_lt hr_lt_best
            · rw [hget_other (lo + c) hcb (by omega) (by omega)]
              have hcase : c = 2 * r + 1 ∨ c = 2 * r + 2 := by omega
              rcases hcase with rfl | rfl
              · exact hleft_le_best
              · exact hright_le_best hcm
          · rw [hget_other (lo + (c - 1) / 2) (by omega) (by omega) (by omega)]
            by_cases hceq_r : c = r
            · subst hceq_r
              rw [hget_r]
              exact hinv.2 hc0 hr hpc best hbest_lt (by omega) (by omega) hbest_par
            · rw [hget_other (lo + c) hcb (by omega) (by omega)]
              exact hinv.1 c hc0 hcm (by omega) hpc hcr
        · intro _ _ _ c hcm hcb hc0 hcp
          have hpar_eq : p'.2[lo + (best - 1) / 2]'(by omega) =
              longs[lo + best]'(by omega) := by
            have hidx : lo + (best - 1) / 2 = lo + r := by omega
            simp only [hidx, hget_r]
          rw [hpar_eq]
          rw [hget_other (lo + c) hcb (by omega) (by omega)]
          have hle := hinv.1 c hc0 hcm (by omega) (by omega) (by omega)
          simpa [hcp] using hle
      exact coupledSiftDown_heap p'.1 p'.2 lo m start best hlo_m' (by omega) hbest_lt hinv'
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    intro c hc0 hcm hcb hpc
    exact hinv.1 c hc0 hcm hcb hpc (by omega)
termination_by m - r
decreasing_by
  have hc := siftBest_cases longs lo m r h
  rcases hc with h1 | h1 | ⟨h1, _⟩ <;> omega

/-- Build a max-heap on `[lo, lo + m)` by sifting down from `start` to `0`. -/
private def coupledBuildHeap {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m : Nat) : Nat → Array α × Array Int64
  | 0 => (xs, longs)
  | k + 1 =>
      let (xs', longs') := coupledSiftDown xs longs lo m k
      coupledBuildHeap xs' longs' lo m k

private theorem coupledBuildHeap_swaps {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m : Nat) : ∀ k, k ≤ m →
      SwapsInRange lo (lo + m) (xs, longs) (coupledBuildHeap xs longs lo m k)
  | 0, _ => Relation.ReflTransGen.refl
  | k + 1, hk => by
      simp only [coupledBuildHeap]
      have h1 := coupledSiftDown_swaps xs longs lo m k
      have h2 := coupledBuildHeap_swaps (coupledSiftDown xs longs lo m k).1
        (coupledSiftDown xs longs lo m k).2 lo m k (by omega)
      exact h1.trans h2

private theorem coupledBuildHeap_heap {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo m : Nat) : ∀ k, k ≤ m → lo + m ≤ longs.size →
      IsMaxHeapFrom longs lo m k →
      IsMaxHeapFrom (coupledBuildHeap xs longs lo m k).2 lo m 0
  | 0, _, _, hheap => hheap
  | k + 1, hk, hsz, hheap => by
      simp only [coupledBuildHeap]
      have hinv : IsMaxHeapFromExcept longs lo m k k := by
        refine ⟨?_, ?_⟩
        · intro c hc0 hcm hcb hpc hne
          exact hheap c hc0 hcm hcb (by omega)
        · intro _ _ hle; omega
      have hstep := coupledSiftDown_heap xs longs lo m k k hsz (Nat.le_refl k) (by omega) hinv
      have hsw := coupledSiftDown_swaps xs longs lo m k
      have hsz' : lo + m ≤ (coupledSiftDown xs longs lo m k).2.size := by
        rw [(swapsInRange_size hsw).2]; exact hsz
      exact coupledBuildHeap_heap _ _ lo m k (by omega) hsz' hstep

/-- In a max-heap on `[lo, lo + m)`, the root `lo` dominates every element in `[lo, lo + m)`. -/
private theorem isMaxHeap_root_ge {longs : Array Int64} {lo m : Nat}
    (hheap : IsMaxHeapFrom longs lo m 0) (hsz : lo + m ≤ longs.size) :
    ∀ k (hk : k < m), longs[lo + k]'(by omega) ≤ longs[lo]'(by omega) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hkm
      by_cases hk0 : k = 0
      · subst hk0; exact int64_le_refl _
      · have hpar_lt : (k - 1) / 2 < k := by omega
        have hstep := hheap k (by omega) hkm (by omega) (Nat.zero_le _)
        exact int64_le_trans hstep (ih ((k - 1) / 2) hpar_lt (by omega))

/-- Sortedness of `longs` on the half-open subrange `[lo, hi)`. -/
private def RangeSorted (longs : Array Int64) (lo hi : Nat) : Prop :=
  ∀ a b (ha : a < longs.size) (hb : b < longs.size),
    lo ≤ a → a ≤ b → b < hi → longs[a] ≤ longs[b]

/-- Extraction loop of coupled heapsort on `[lo, lo + m)`. -/
private def coupledHeapExtract {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo : Nat) : Nat → Array α × Array Int64
  | 0 => (xs, longs)
  | 1 => (xs, longs)
  | m + 2 =>
      let (xs₁, longs₁) := coupledArraySwap xs longs lo (lo + m + 1)
      let (xs₂, longs₂) := coupledSiftDown xs₁ longs₁ lo (m + 1) 0
      coupledHeapExtract xs₂ longs₂ lo (m + 1)

private theorem coupledHeapExtract_swaps {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo : Nat) : ∀ m,
      SwapsInRange lo (lo + m) (xs, longs) (coupledHeapExtract xs longs lo m)
  | 0 => Relation.ReflTransGen.refl
  | 1 => Relation.ReflTransGen.refl
  | m + 2 => by
      simp only [coupledHeapExtract]
      have h1 : SwapsInRange lo (lo + (m + 2)) (xs, longs)
          (coupledArraySwap xs longs lo (lo + m + 1)) :=
        swapsInRange_single (by omega) (by omega) (by omega) (by omega) xs longs
      set p₁ := coupledArraySwap xs longs lo (lo + m + 1)
      have h2 : SwapsInRange lo (lo + (m + 1)) p₁ (coupledSiftDown p₁.1 p₁.2 lo (m + 1) 0) :=
        coupledSiftDown_swaps p₁.1 p₁.2 lo (m + 1) 0
      set p₂ := coupledSiftDown p₁.1 p₁.2 lo (m + 1) 0
      have h3 := coupledHeapExtract_swaps p₂.1 p₂.2 lo (m + 1)
      exact h1.trans (swapsInRange_mono (Nat.le_refl _) (by omega) (h2.trans h3))

private theorem coupledHeapExtract_sorted {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo : Nat) : ∀ m, lo + m ≤ longs.size →
      IsMaxHeapFrom longs lo m 0 →
      RangeSorted (coupledHeapExtract xs longs lo m).2 lo (lo + m)
  | 0, _, _ => by intro a b _ _ h1 h2 h3; omega
  | 1, _, _ => by
      intro a b ha hb h1 h2 h3
      have hab : a = b := by omega
      subst hab; exact int64_le_refl _
  | m + 2, hsz, hheap => by
      simp only [coupledHeapExtract]
      have hmax : ∀ k (hk : k < m + 2), longs[lo + k]'(by omega) ≤ longs[lo]'(by omega) :=
        isMaxHeap_root_ge hheap hsz
      set p₁ := coupledArraySwap xs longs lo (lo + m + 1)
      have hsz₁ : p₁.2.size = longs.size := Array.size_swapIfInBounds
      have hp₁_end : p₁.2[lo + m + 1]'(by omega) = longs[lo]'(by omega) :=
        coupledSwap_snd_right xs longs (by omega) (by change lo + m + 1 < p₁.2.size; omega)
      have hp₁_le : ∀ k (hk : k < p₁.2.size), lo ≤ k → k < lo + (m + 1) →
          p₁.2[k] ≤ longs[lo]'(by omega) := by
        intro k hk hlo hhi
        by_cases hkl : k = lo
        · subst hkl
          rw [coupledSwap_snd_left xs longs hk (by omega)]
          have := hmax (m + 1) (by omega)
          simpa [Nat.add_assoc] using this
        · rw [coupledSwap_snd_ne xs longs hk hkl (by omega)]
          have := hmax (k - lo) (by omega)
          have hk' : lo + (k - lo) = k := by omega
          simpa [hk'] using this
      have hinv₁ : IsMaxHeapFromExcept p₁.2 lo (m + 1) 0 0 := by
        refine ⟨?_, ?_⟩
        · intro c hc0 hcm hcb _ hne0
          rw [coupledSwap_snd_ne xs longs hcb (by omega) (by omega)]
          rw [coupledSwap_snd_ne xs longs (by change lo + (c - 1) / 2 < p₁.2.size; omega)
            (by omega) (by omega)]
          exact hheap c hc0 (by omega) (by omega) (Nat.zero_le _)
        · intro hr0; omega
      set p₂ := coupledSiftDown p₁.1 p₁.2 lo (m + 1) 0
      have hsw₂ : SwapsInRange lo (lo + (m + 1)) p₁ p₂ :=
        coupledSiftDown_swaps p₁.1 p₁.2 lo (m + 1) 0
      have hheap₂ : IsMaxHeapFrom p₂.2 lo (m + 1) 0 :=
        coupledSiftDown_heap p₁.1 p₁.2 lo (m + 1) 0 0 (by omega) (Nat.le_refl 0) (by omega) hinv₁
      have hsz₂ : p₂.2.size = longs.size := by rw [(swapsInRange_size hsw₂).2, hsz₁]
      set p₃ := coupledHeapExtract p₂.1 p₂.2 lo (m + 1)
      have hsw₃ : SwapsInRange lo (lo + (m + 1)) p₂ p₃ :=
        coupledHeapExtract_swaps p₂.1 p₂.2 lo (m + 1)
      have hsw₂₃ : SwapsInRange lo (lo + (m + 1)) p₁ p₃ := hsw₂.trans hsw₃
      have hsorted₃ : RangeSorted p₃.2 lo (lo + (m + 1)) :=
        coupledHeapExtract_sorted p₂.1 p₂.2 lo (m + 1) (by omega) hheap₂
      have hp₃_end : p₃.2[lo + m + 1]'(by rw [(swapsInRange_size hsw₂₃).2, hsz₁]; omega) =
          longs[lo]'(by omega) := by
        have hf := swapsInRange_frame_snd hsw₂₃ (k := lo + m + 1) (by omega) (by omega)
        rw [hf, hp₁_end]
      have hp₃_le : ∀ k (hk : k < p₃.2.size), lo ≤ k → k < lo + (m + 1) →
          p₃.2[k] ≤ longs[lo]'(by omega) :=
        swapsInRange_range_all hsw₂₃ (fun v ↦ v ≤ longs[lo]'(by omega)) hp₁_le
      intro a b ha hb hlo hab hhi
      by_cases hb_end : b = lo + m + 1
      · subst hb_end
        by_cases ha_end : a = lo + m + 1
        · subst ha_end; exact int64_le_refl _
        · rw [hp₃_end]
          exact hp₃_le a ha hlo (by omega)
      · exact hsorted₃ a b ha hb hlo hab (by omega)

/-- Coupled heapsort on subrange `[lo, hi)` (Musser Introsort depth-0 fallback). -/
def coupledHeapsortRange {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi : Nat) : Array α × Array Int64 :=
  let m := hi - lo
  let (xs₁, longs₁) := coupledBuildHeap xs longs lo m m
  coupledHeapExtract xs₁ longs₁ lo m

private theorem coupledHeapsortRange_swaps {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi : Nat) (hlo : lo ≤ hi) :
    SwapsInRange lo hi (xs, longs) (coupledHeapsortRange xs longs lo hi) := by
  unfold coupledHeapsortRange
  have h1 := coupledBuildHeap_swaps xs longs lo (hi - lo) (hi - lo) (Nat.le_refl _)
  set p₁ := coupledBuildHeap xs longs lo (hi - lo) (hi - lo)
  have h2 := coupledHeapExtract_swaps p₁.1 p₁.2 lo (hi - lo)
  have heq : lo + (hi - lo) = hi := by omega
  simpa [heq] using h1.trans h2

private theorem coupledHeapsortRange_sorted {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ longs.size) :
    RangeSorted (coupledHeapsortRange xs longs lo hi).2 lo hi := by
  unfold coupledHeapsortRange
  have hinit : IsMaxHeapFrom longs lo (hi - lo) (hi - lo) := by
    intro c _ hcm _ hle; omega
  have hheap := coupledBuildHeap_heap xs longs lo (hi - lo) (hi - lo) (Nat.le_refl _)
    (by omega) hinit
  set p₁ := coupledBuildHeap xs longs lo (hi - lo) (hi - lo)
  have hsw₁ := coupledBuildHeap_swaps xs longs lo (hi - lo) (hi - lo) (Nat.le_refl _)
  have hsz₁_eq : p₁.2.size = longs.size := (swapsInRange_size hsw₁).2
  have hsz₁ : lo + (hi - lo) ≤ p₁.2.size := by omega
  have hs := coupledHeapExtract_sorted p₁.1 p₁.2 lo (hi - lo) hsz₁ hheap
  have heq : lo + (hi - lo) = hi := by omega
  simpa [heq] using hs

/-! ### Coupled Lomuto Partition & Coupled Introsort (Algorithm 1, `main.tex:353-355, 459`) -/

/-- Lomuto partition loop on `[lo, hi)` using pivot `pv = longs[hi - 1]`, swapping `xs` and
`longs` simultaneously. -/
private def coupledPartitionLoop {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi i j : Nat) (pv : Int64) : Array α × Array Int64 × Nat :=
  if h : j + 1 < hi ∧ j < longs.size then
    if longs[j] ≤ pv then
      let (xs', longs') := coupledArraySwap xs longs i j
      coupledPartitionLoop xs' longs' lo hi (i + 1) (j + 1) pv
    else
      coupledPartitionLoop xs longs lo hi i (j + 1) pv
  else
    let (xs', longs') := coupledArraySwap xs longs i (hi - 1)
    (xs', longs', i)
termination_by hi - j

private theorem coupledPartitionLoop_spec {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi i j : Nat) (pv : Int64)
    (hlo : lo ≤ i) (hij : i ≤ j) (hj : j < hi) (hhi : hi ≤ longs.size)
    (hpv : longs[hi - 1]'(by omega) = pv)
    (hleft : ∀ k (hk : k < longs.size), lo ≤ k → k < i → longs[k] ≤ pv)
    (hright : ∀ k (hk : k < longs.size), i ≤ k → k < j → pv ≤ longs[k]) :
    let res := coupledPartitionLoop xs longs lo hi i j pv
    let xs' := res.1
    let longs' := res.2.1
    let p := res.2.2
    SwapsInRange lo hi (xs, longs) (xs', longs') ∧
    lo ≤ p ∧ p < hi ∧
    (∀ k (hk : k < longs'.size), lo ≤ k → k < p → longs'[k] ≤ pv) ∧
    (∀ hk : p < longs'.size, longs'[p] = pv) ∧
    (∀ k (hk : k < longs'.size), p < k → k < hi → pv ≤ longs'[k]) := by
  rw [coupledPartitionLoop]
  by_cases h : j + 1 < hi ∧ j < longs.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    by_cases hle : longs[j]'h.2 ≤ pv
    · simp only [hle, ↓reduceIte]
      set p₁ := coupledArraySwap xs longs i j
      have hsw₁ : SwapsInRange lo hi (xs, longs) p₁ :=
        swapsInRange_single (by omega) (by omega) (by omega) (by omega) xs longs
      have hsz₁ : p₁.2.size = longs.size := Array.size_swapIfInBounds
      have hpv₁ : p₁.2[hi - 1]'(by omega) = pv := by
        rw [coupledSwap_snd_ne xs longs (by change hi - 1 < p₁.2.size; omega)
          (by omega) (by omega)]
        exact hpv
      have hleft₁ : ∀ k (hk : k < p₁.2.size), lo ≤ k → k < i + 1 → p₁.2[k] ≤ pv := by
        intro k hk hlk hki
        by_cases hki' : k = i
        · subst hki'
          rw [coupledSwap_snd_left xs longs hk (by omega)]
          exact hle
        · rw [coupledSwap_snd_ne xs longs hk hki' (by omega)]
          exact hleft k (by omega) hlk (by omega)
      have hright₁ : ∀ k (hk : k < p₁.2.size), i + 1 ≤ k → k < j + 1 → pv ≤ p₁.2[k] := by
        intro k hk hik hkj
        by_cases hkj' : k = j
        · subst hkj'
          rw [coupledSwap_snd_right xs longs (by omega) hk]
          exact hright i (by omega) (Nat.le_refl _) (by omega)
        · rw [coupledSwap_snd_ne xs longs hk (by omega) hkj']
          exact hright k (by omega) (by omega) (by omega)
      have hrec := coupledPartitionLoop_spec p₁.1 p₁.2 lo hi (i + 1) (j + 1) pv
        (by omega) (by omega) (by omega) (by omega) hpv₁ hleft₁ hright₁
      exact ⟨hsw₁.trans hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
        hrec.2.2.2.2.2⟩
    · simp only [hle, ↓reduceIte]
      have hge : pv ≤ longs[j]'h.2 := int64_le_of_lt (by
        rw [Int64.le_iff_toInt_le] at hle; rw [Int64.lt_iff_toInt_lt]; omega)
      have hright₁ : ∀ k (hk : k < longs.size), i ≤ k → k < j + 1 → pv ≤ longs[k] := by
        intro k hk hik hkj
        by_cases hjk : k = j
        · subst hjk; exact hge
        · exact hright k hk hik (by omega)
      exact coupledPartitionLoop_spec xs longs lo hi i (j + 1) pv
        hlo (by omega) (by omega) hhi hpv hleft hright₁
  · simp only [h, ↓reduceDIte]
    have hj_eq : j = hi - 1 := by omega
    refine ⟨swapsInRange_single (by omega) (by omega) (by omega) (by omega) xs longs,
      hlo, by omega, ?_, ?_, ?_⟩
    · intro k hk hlk hki
      rw [coupledSwap_snd_ne xs longs hk (by omega) (by omega)]
      exact hleft k (by simpa [coupledArraySwap] using hk) hlk hki
    · intro hk
      rw [coupledSwap_snd_left xs longs hk (by omega)]
      exact hpv
    · intro k hk hik hkh
      by_cases hk_end : k = hi - 1
      · subst hk_end
        rw [coupledSwap_snd_right xs longs (by omega) hk]
        exact hright i (by omega) (Nat.le_refl _) (by omega)
      · rw [coupledSwap_snd_ne xs longs hk (by omega) hk_end]
        exact hright k (by simpa [coupledArraySwap] using hk) (by omega) (by omega)
termination_by hi - j

/-- Recursive coupled Introsort on subrange `[lo, hi)` with recursion depth budget `depth`
(`main.tex:353-355, 459, 593`). Falls back to `coupledHeapsortRange` when `depth = 0`. -/
def coupledIntrosortAux {α : Type*} (xs : Array α) (longs : Array Int64)
    (lo hi depth : Nat) : Array α × Array Int64 :=
  if h : hi - lo ≤ 1 ∨ hi > longs.size then
    (xs, longs)
  else
    match depth with
    | 0 => coupledHeapsortRange xs longs lo hi
    | d + 1 =>
        let pv := longs[hi - 1]'(by omega)
        let (xs₁, longs₁, p) := coupledPartitionLoop xs longs lo hi lo lo pv
        let (xs₂, longs₂) := coupledIntrosortAux xs₁ longs₁ lo p d
        coupledIntrosortAux xs₂ longs₂ (p + 1) hi d

private theorem coupledIntrosortAux_spec {α : Type*} (depth : Nat) :
    ∀ (xs : Array α) (longs : Array Int64) (lo hi : Nat),
      lo ≤ hi → hi ≤ longs.size →
      SwapsInRange lo hi (xs, longs) (coupledIntrosortAux xs longs lo hi depth) ∧
      RangeSorted (coupledIntrosortAux xs longs lo hi depth).2 lo hi := by
  induction depth with
  | zero =>
      intro xs longs lo hi hlo hhi
      unfold coupledIntrosortAux
      split_ifs with h
      · refine ⟨Relation.ReflTransGen.refl, ?_⟩
        intro a b _ _ h1 h2 h3
        have hab : a = b := by omega
        subst hab; exact int64_le_refl _
      · exact ⟨coupledHeapsortRange_swaps xs longs lo hi hlo,
          coupledHeapsortRange_sorted xs longs lo hi hlo hhi⟩
  | succ d ih =>
      intro xs longs lo hi hlo hhi
      unfold coupledIntrosortAux
      split_ifs with h
      · refine ⟨Relation.ReflTransGen.refl, ?_⟩
        intro a b _ _ h1 h2 h3
        have hab : a = b := by omega
        subst hab; exact int64_le_refl _
      · dsimp only
        set pv := longs[hi - 1]'(by omega)
        have hpart := coupledPartitionLoop_spec xs longs lo hi lo lo pv
          (Nat.le_refl _) (Nat.le_refl _) (by omega) hhi rfl
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
        set res := coupledPartitionLoop xs longs lo hi lo lo pv
        set xs₁ := res.1
        set longs₁ := res.2.1
        set p := res.2.2
        have hsw₁ : SwapsInRange lo hi (xs, longs) (xs₁, longs₁) := hpart.1
        have hlo_p : lo ≤ p := hpart.2.1
        have hp_hi : p < hi := hpart.2.2.1
        have hleft₁ : ∀ k (hk : k < longs₁.size), lo ≤ k → k < p → longs₁[k] ≤ pv :=
          hpart.2.2.2.1
        have hp_eq₁ : ∀ hk : p < longs₁.size, longs₁[p] = pv := hpart.2.2.2.2.1
        have hright₁ : ∀ k (hk : k < longs₁.size), p < k → k < hi → pv ≤ longs₁[k] :=
          hpart.2.2.2.2.2
        have hsz₁ : longs₁.size = longs.size := (swapsInRange_size hsw₁).2
        have hrecL := ih xs₁ longs₁ lo p hlo_p (by omega)
        set xs₂ := (coupledIntrosortAux xs₁ longs₁ lo p d).1
        set longs₂ := (coupledIntrosortAux xs₁ longs₁ lo p d).2
        have hsw₂ : SwapsInRange lo p (xs₁, longs₁) (xs₂, longs₂) := hrecL.1
        have hsortL₂ : RangeSorted longs₂ lo p := hrecL.2
        have hsz₂ : longs₂.size = longs.size := by
          have := (swapsInRange_size hsw₂).2; dsimp only at this; omega
        have hrecR := ih xs₂ longs₂ (p + 1) hi (by omega) (by omega)
        set xs₃ := (coupledIntrosortAux xs₂ longs₂ (p + 1) hi d).1
        set longs₃ := (coupledIntrosortAux xs₂ longs₂ (p + 1) hi d).2
        have hsw₃ : SwapsInRange (p + 1) hi (xs₂, longs₂) (xs₃, longs₃) := hrecR.1
        have hsortR₃ : RangeSorted longs₃ (p + 1) hi := hrecR.2
        have hsz₃ : longs₃.size = longs.size := by
          have := (swapsInRange_size hsw₃).2; dsimp only at this; omega
        have hsw_all : SwapsInRange lo hi (xs, longs) (xs₃, longs₃) :=
          hsw₁.trans ((swapsInRange_mono (Nat.le_refl _) (by omega) hsw₂).trans
            (swapsInRange_mono (by omega) (Nat.le_refl _) hsw₃))
        refine ⟨hsw_all, ?_⟩
        have hleft₂ : ∀ k (hk : k < longs₂.size), lo ≤ k → k < p → longs₂[k] ≤ pv :=
          swapsInRange_range_all hsw₂ (fun v ↦ v ≤ pv) hleft₁
        have hleft₃_eq : ∀ k (hk : k < longs₃.size), k < p →
            longs₃[k] = longs₂[k]'(by omega) := fun k hk hkp ↦
          swapsInRange_frame_snd hsw₃ (k := k) (by dsimp only; omega) (by omega)
        have hp_eq₂ : longs₂[p]'(by omega) = pv := by
          have hf := swapsInRange_frame_snd hsw₂ (k := p) (by dsimp only; omega) (by omega)
          rw [hf, hp_eq₁ (by omega)]
        have hp_eq₃ : longs₃[p]'(by omega) = pv := by
          have hf := swapsInRange_frame_snd hsw₃ (k := p) (by dsimp only; omega) (by omega)
          rw [hf, hp_eq₂]
        have hright₂ : ∀ k (hk : k < longs₂.size), p + 1 ≤ k → k < hi → pv ≤ longs₂[k] := by
          intro k hk hpk hkh
          have hf := swapsInRange_frame_snd hsw₂ (k := k) (by dsimp only; omega) (by omega)
          rw [hf]
          exact hright₁ k (by omega) (by omega) hkh
        have hright₃ : ∀ k (hk : k < longs₃.size), p + 1 ≤ k → k < hi → pv ≤ longs₃[k] :=
          swapsInRange_range_all hsw₃ (fun v ↦ pv ≤ v) hright₂
        intro a b ha hb hloa hab hbh
        by_cases hbp : b < p
        · rw [hleft₃_eq a ha (by omega), hleft₃_eq b hb hbp]
          exact hsortL₂ a b (by omega) (by omega) hloa hab hbp
        · by_cases hap : a < p
          · have ha_le : longs₃[a] ≤ pv := by
              rw [hleft₃_eq a ha hap]
              exact hleft₂ a (by omega) hloa hap
            by_cases hbe : b = p
            · subst hbe; rw [hp_eq₃]; exact ha_le
            · exact int64_le_trans ha_le (hright₃ b hb (by omega) hbh)
          · by_cases hae : a = p
            · subst hae
              rw [hp_eq₃]
              by_cases hbe : b = p
              · subst hbe; rw [hp_eq₃]; exact int64_le_refl _
              · exact hright₃ b hb (by omega) hbh
            · exact hsortR₃ a b ha hb (by omega) hab hbh

/-- Top-level coupled Introsort matching Algorithm 1 (`main.tex:459`) and Java listing
(`main.tex:593`): `Introsort(xs, longs, 0, longs.length, 2 * floor_lg(xs.length))`. -/
def coupledIntrosort {α : Type*} (xs : Array α) (longs : Array Int64) :
    Array α × Array Int64 :=
  coupledIntrosortAux xs longs 0 longs.size (2 * Nat.log 2 xs.size)

/-- Coupled Introsort preserves array sizes. -/
theorem coupledIntrosort_size {α : Type*} (xs : Array α) (longs : Array Int64) :
    (coupledIntrosort xs longs).1.size = xs.size ∧
    (coupledIntrosort xs longs).2.size = longs.size := by
  unfold coupledIntrosort
  have h := (coupledIntrosortAux_spec (2 * Nat.log 2 xs.size) xs longs 0 longs.size
    (Nat.zero_le _) (Nat.le_refl _)).1
  exact swapsInRange_size h

/-- Coupled Introsort permutes `xs` (`List.Perm (coupledIntrosort xs longs).1.toList xs.toList`). -/
theorem coupledIntrosort_perm {α : Type*} (xs : Array α) (longs : Array Int64)
    (hsz : xs.size = longs.size) :
    List.Perm (coupledIntrosort xs longs).1.toList xs.toList := by
  unfold coupledIntrosort
  have hspec := coupledIntrosortAux_spec (2 * Nat.log 2 xs.size) xs longs 0 longs.size
    (Nat.zero_le _) (Nat.le_refl _)
  have hzip := swapsInRange_zip_perm hspec.1 hsz
  have hsz' := swapsInRange_size hspec.1
  dsimp only at hsz'
  exact zip_perm_to_fst_perm hzip (by simp [hsz])
    (by rw [Array.length_toList, Array.length_toList, hsz'.1, hsz'.2, hsz])

/-- Coupled Introsort preserves Liaozheng's coupling invariant `longs' = xs'.map encode`
(`main.tex:320, 353-355`). -/
theorem coupledIntrosort_coupled {α : Type*} (encode : α → Int64) (xs : Array α) :
    (coupledIntrosort xs (xs.map encode)).2.toList =
      (coupledIntrosort xs (xs.map encode)).1.toList.map encode := by
  unfold coupledIntrosort
  have hsz : xs.size = (xs.map encode).size := by simp
  have hspec := coupledIntrosortAux_spec (2 * Nat.log 2 xs.size) xs (xs.map encode)
    0 (xs.map encode).size (Nat.zero_le _) (Nat.le_refl _)
  have hzip := swapsInRange_zip_perm hspec.1 hsz
  have hsz' := swapsInRange_size hspec.1
  dsimp only at hsz'
  exact zip_perm_to_coupled encode hzip
    (by rw [Array.length_toList, Array.length_toList, hsz'.1, hsz'.2, Array.size_map]) (by simp)

/-- Coupled Introsort sorts the `longs` array in non-decreasing signed 64-bit order
(`main.tex:353-355, 459`). -/
theorem coupledIntrosort_sorted {α : Type*} (xs : Array α) (longs : Array Int64) :
    (coupledIntrosort xs longs).2.toList.Pairwise (· ≤ ·) := by
  unfold coupledIntrosort
  have hspec := coupledIntrosortAux_spec (2 * Nat.log 2 xs.size) xs longs 0 longs.size
    (Nat.zero_le _) (Nat.le_refl _)
  have hsz' := (swapsInRange_size hspec.1).2
  dsimp only at hsz'
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < (coupledIntrosortAux xs longs 0 longs.size (2 * Nat.log 2 xs.size)).2.size :=
    by simpa using hi
  have hj' : j < (coupledIntrosortAux xs longs 0 longs.size (2 * Nat.log 2 xs.size)).2.size :=
    by simpa using hj
  exact hspec.2 i j hi' hj' (Nat.zero_le _) (Nat.le_of_lt hij) (by omega)

/-! ### Algorithm 1 (`Huskysort.sort`, `main.tex:455-464, 586-598`) -/

/-- Parameterized Algorithm 1 (`Huskysort.sort`) allowing any Pass-2 post-sorter `postSort`
(e.g., Timsort / merge sort or insertion sort, `main.tex:356, 388, 455-464`). -/
def huskySortWith {α : Type*} (c : HuskyCoder α) (postSort : List α → List α)
    (xs : Array α) : Array α :=
  let coding := c.huskyEncode xs
  let (xs', _) := coupledIntrosort xs coding.longs
  if coding.perfect then xs' else (postSort xs'.toList).toArray

/-- Algorithm 1 (`Huskysort.sort`, `main.tex:455-464`): encodes `xs`, runs coupled Introsort on
`(xs, coding.longs)`, returns immediately if `coding.perfect`, and otherwise runs a stable
comparison sort (`List.mergeSort`) on `xs'`. -/
def huskySort {α : Type*} [LinearOrder α] (c : HuskyCoder α) (xs : Array α) : Array α :=
  huskySortWith c (fun l ↦ l.mergeSort (fun a b ↦ decide (a ≤ b))) xs

/-- Variant of Algorithm 1 using insertion sort for Pass 2 (`main.tex:388, 762-789`). -/
def huskySortInsertion {α : Type*} [LinearOrder α] (c : HuskyCoder α) (xs : Array α) : Array α :=
  huskySortWith c (List.insertionSort (· ≤ ·)) xs

/-- If `l.map encode` is sorted in `Int64` and `encode` is strictly order-preserving on elements
of `l`, then `l` is already sorted (`main.tex:382-385`: zero inversions remain when `p = 0`). -/
theorem sortedLE_of_map_encode_sorted {α : Type*} [LinearOrder α] (encode : α → Int64)
    {l : List α} (hmap : (l.map encode).Pairwise (· ≤ ·))
    (hstrict : ∀ x ∈ l, ∀ y ∈ l, x < y → encode x < encode y) :
    l.SortedLE := by
  rw [List.sortedLE_iff_getElem_le_getElem_of_le]
  intro i j hi hj hij
  by_cases hlt : i < j
  · rw [List.pairwise_iff_getElem] at hmap
    have hle : encode l[i] ≤ encode l[j] := by
      have h := hmap i j (by simpa using hi) (by simpa using hj) hlt
      simpa only [List.getElem_map] using h
    by_contra hnot
    have hgt : l[j] < l[i] := lt_of_not_ge hnot
    have henc := hstrict l[j] (List.getElem_mem hj) l[i] (List.getElem_mem hi) hgt
    rw [Int64.le_iff_toInt_le] at hle
    rw [Int64.lt_iff_toInt_lt] at henc
    omega
  · have heq : i = j := by omega
    subst heq; exact le_rfl

/-- Parameterized Algorithm 1 produces a permutation of `xs` for any permutation-preserving
Pass-2 sorter (unconditionally, even for imperfect or arbitrary encoders). -/
theorem huskySortWith_perm {α : Type*} (c : HuskyCoder α) (postSort : List α → List α)
    (hpost : ∀ l, List.Perm (postSort l) l) (xs : Array α) :
    List.Perm (huskySortWith c postSort xs).toList xs.toList := by
  unfold huskySortWith
  dsimp only
  have hperm₁ := coupledIntrosort_perm xs (c.huskyEncode xs).longs (by simp)
  split_ifs with hperf
  · exact hperm₁
  · exact (hpost _).trans hperm₁

/-- Algorithm 1 (`huskySort`) always returns a permutation of its input array. -/
theorem huskySort_perm {α : Type*} [LinearOrder α] (c : HuskyCoder α) (xs : Array α) :
    List.Perm (huskySort c xs).toList xs.toList :=
  huskySortWith_perm c _ (fun l ↦ List.mergeSort_perm l _) xs

/-- Algorithm 1 (`huskySort`) always returns a sorted array whenever `c` is sound (`main.tex:356,
382-385, 455-464`), skipping Pass 2 on the perfect branch. -/
theorem huskySort_sorted {α : Type*} [LinearOrder α] {c : HuskyCoder α}
    (hsound : c.IsSound) (xs : Array α) :
    (huskySort c xs).toList.SortedLE := by
  unfold huskySort huskySortWith
  dsimp only
  rw [HuskyCoder.huskyEncode_longs, HuskyCoder.huskyEncode_perfect]
  split_ifs with hperf
  · have hmap := coupledIntrosort_sorted xs (xs.map c.encode)
    rw [coupledIntrosort_coupled c.encode xs] at hmap
    exact sortedLE_of_map_encode_sorted c.encode hmap
      (fun x _ y _ hxy ↦ HuskyCoder.encode_lt_of_lt hsound hperf hxy)
  · simpa using List.sortedLE_mergeSort
      (l := (coupledIntrosort xs (xs.map c.encode)).1.toList)

/-- Insertion-sort Pass-2 variant of Algorithm 1 is also sound (`main.tex:388, 762-789`). -/
theorem huskySortInsertion_correct {α : Type*} [LinearOrder α] {c : HuskyCoder α}
    (hsound : c.IsSound) (xs : Array α) :
    List.Perm (huskySortInsertion c xs).toList xs.toList ∧
    (huskySortInsertion c xs).toList.SortedLE := by
  refine ⟨huskySortWith_perm c _ (List.perm_insertionSort _) xs, ?_⟩
  unfold huskySortInsertion huskySortWith
  dsimp only
  rw [HuskyCoder.huskyEncode_longs, HuskyCoder.huskyEncode_perfect]
  split_ifs with hperf
  · have hmap := coupledIntrosort_sorted xs (xs.map c.encode)
    rw [coupledIntrosort_coupled c.encode xs] at hmap
    exact sortedLE_of_map_encode_sorted c.encode hmap
      (fun x _ y _ hxy ↦ HuskyCoder.encode_lt_of_lt hsound hperf hxy)
  · exact List.sortedLE_insertionSort

/-! ### Algorithm 1 + Algorithm 3 for Character Sequences (`main.tex:455-464, 478-491`) -/

/-- Decidable lexicographic `≤` comparator on code-unit sequences (`List Nat`). -/
def seqLeBool : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then seqLeBool as bs else false

private theorem seqLeBool_eq_true_iff : ∀ s t : List Nat, seqLeBool s t = true ↔ seqLe s t
  | [], [] => by simp [seqLeBool, seqLe]
  | [], b :: bs => by
      simp only [seqLeBool, seqLe, seqLt, true_iff]
      right; exact List.Lex.nil
  | a :: as, [] => by
      simp only [seqLeBool, seqLe, seqLt, Bool.false_eq_true, false_iff, not_or]
      exact ⟨List.cons_ne_nil a as, fun h ↦ by cases h⟩
  | a :: as, b :: bs => by
      simp only [seqLeBool]
      split_ifs with hlt heq
      · simp only [true_iff, seqLe, seqLt]
        right; exact List.Lex.rel hlt
      · subst heq
        rw [seqLeBool_eq_true_iff as bs]
        constructor
        · rintro (rfl | h)
          · left; rfl
          · right; exact List.Lex.cons h
        · rintro (h | h)
          · injection h with _ htl; left; exact htl
          · cases h with
            | rel hlt' => exact absurd hlt' (Nat.lt_irrefl _)
            | cons htl => right; exact htl
      · simp only [false_iff, seqLe, seqLt, not_or]
        refine ⟨fun h ↦ by injection h with ha; exact heq ha, fun h ↦ ?_⟩
        cases h with
        | rel hlt' => exact hlt hlt'
        | cons _ => exact heq rfl

private theorem seqLt_trans : ∀ {a b c : List Nat}, seqLt a b → seqLt b c → seqLt a c := by
  intro a b c hab
  induction hab generalizing c with
  | nil =>
      intro hbc
      cases hbc with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
  | rel hlt =>
      intro hbc
      cases hbc with
      | rel hlt' => exact List.Lex.rel (Nat.lt_trans hlt hlt')
      | cons _ => exact List.Lex.rel hlt
  | cons _ ih =>
      intro hbc
      cases hbc with
      | rel hlt' => exact List.Lex.rel hlt'
      | cons hbc' => exact List.Lex.cons (ih hbc')

private theorem seqLe_trans {a b c : List Nat} (hab : seqLe a b) (hbc : seqLe b c) :
    seqLe a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (seqLt_trans hab hbc)

private theorem seqLe_total : ∀ a b : List Nat, seqLe a b ∨ seqLe b a
  | [], _ => Or.inl ((seqLeBool_eq_true_iff [] _).mp (by simp [seqLeBool]))
  | _ :: _, [] => Or.inr ((seqLeBool_eq_true_iff [] _).mp (by simp [seqLeBool]))
  | a :: as, b :: bs => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl (Or.inr (List.Lex.rel hlt))
      · rcases seqLe_total as bs with h | h
        · rcases h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (List.Lex.cons h))
        · rcases h with rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

private theorem seqLt_of_not_seqLe {s t : List Nat} (h : ¬ seqLe s t) : seqLt t s := by
  rcases seqLe_total s t with hst | hts
  · exact absurd hst h
  · rcases hts with rfl | hlt
    · exact absurd (Or.inl rfl) h
    · exact hlt

/-- Algorithm 1 coupled with Algorithm 3 (`CharSeqCoder.huskyEncodeSeq`) for arrays of
character sequences (`main.tex:455-464, 478-491`). -/
def huskySortSeq (c : CharSeqCoder) (xs : Array (List Nat)) : Array (List Nat) :=
  let coding := c.huskyEncodeSeq xs
  let (xs', _) := coupledIntrosort xs coding.longs
  if coding.perfect then xs' else (xs'.toList.mergeSort seqLeBool).toArray

/-- `huskySortSeq` always returns a permutation of `xs`. -/
theorem huskySortSeq_perm (c : CharSeqCoder) (xs : Array (List Nat)) :
    List.Perm (huskySortSeq c xs).toList xs.toList := by
  unfold huskySortSeq
  dsimp only
  have hperm₁ := coupledIntrosort_perm xs (c.huskyEncodeSeq xs).longs (by simp)
  split_ifs with hperf
  · exact hperm₁
  · exact (List.mergeSort_perm _ _).trans hperm₁

/-- Soundness of Algorithm 1 + Algorithm 3 (`main.tex:455-464, 478-491`): if `c` is sound on
domain `P` and every sequence in `xs` satisfies `P`, then `huskySortSeq c xs` is lexicographically
sorted (`Pairwise seqLe`), even when `coding.perfect = true` skips Pass 2. -/
theorem huskySortSeq_sorted {c : CharSeqCoder} {P : List Nat → Prop}
    (hsound : c.IsSoundOn P) {xs : Array (List Nat)} (hP : ∀ s ∈ xs.toList, P s) :
    (huskySortSeq c xs).toList.Pairwise seqLe := by
  unfold huskySortSeq
  dsimp only
  rw [CharSeqCoder.huskyEncodeSeq_longs]
  split_ifs with hperf
  · have hperm₁ := coupledIntrosort_perm xs (xs.map c.encode) (by simp)
    have hmap := coupledIntrosort_sorted xs (xs.map c.encode)
    rw [coupledIntrosort_coupled c.encode xs] at hmap
    rw [List.pairwise_iff_getElem] at hmap ⊢
    intro i j hi hj hij
    by_contra hnot
    have hgt : seqLt _ _ := seqLt_of_not_seqLe hnot
    have hmem_i : (coupledIntrosort xs (xs.map c.encode)).1.toList[i] ∈ xs.toList :=
      hperm₁.subset (List.getElem_mem hi)
    have hmem_j : (coupledIntrosort xs (xs.map c.encode)).1.toList[j] ∈ xs.toList :=
      hperm₁.subset (List.getElem_mem hj)
    have henc := c.encode_lt_of_perfect hsound hP hperf hmem_j hmem_i hgt
    have hle := hmap i j (by simpa using hi) (by simpa using hj) hij
    simp only [List.getElem_map] at hle
    rw [Int64.le_iff_toInt_le] at hle
    rw [Int64.lt_iff_toInt_lt] at henc
    omega
  · have hp := List.pairwise_mergeSort (le := seqLeBool)
      (l := (coupledIntrosort xs (xs.map c.encode)).1.toList)
      (by
        intro a b c hab hbc
        rw [seqLeBool_eq_true_iff] at hab hbc ⊢
        exact seqLe_trans hab hbc)
      (by
        intro a b
        rw [Bool.or_eq_true]
        rcases seqLe_total a b with h | h
        · exact Or.inl ((seqLeBool_eq_true_iff a b).mpr h)
        · exact Or.inr ((seqLeBool_eq_true_iff b a).mpr h))
    exact hp.imp (fun {a b} h ↦ (seqLeBool_eq_true_iff a b).mp h)

/-! ### Stability Analysis: Merge-Sort Variation vs. Introsort (`main.tex:379, 666, 922`) -/

private theorem filter_orderedInsert_eq {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (p : α → Bool) (hconst : ∀ x y, p x = true → p y = true → r x y)
    (a : α) : ∀ xs : List α, xs.Pairwise r →
      (xs.orderedInsert r a).filter p = (a :: xs).filter p
  | [], _ => by simp
  | b :: bs, hxs => by
      have hxs' := List.pairwise_cons.mp hxs
      rw [List.orderedInsert_cons]
      by_cases hab : r a b
      · simp [hab]
      · simp only [hab, ↓reduceIte, List.filter_cons]
        rw [filter_orderedInsert_eq r htrans p hconst a bs hxs'.2]
        simp only [List.filter_cons]
        by_cases hpa : p a = true
        · have hpb : p b = false := by
            cases hpb' : p b
            · rfl
            · exact absurd (hconst a b hpa hpb') hab
          simp [hpa, hpb]
        · by_cases hpb : p b = true
          · simp [hpa, hpb]
          · simp [hpa, hpb]

private theorem filter_insertionSort_eq {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a)
    (p : α → Bool) (hconst : ∀ x y, p x = true → p y = true → r x y) :
    ∀ xs : List α, (xs.insertionSort r).filter p = xs.filter p
  | [] => by simp
  | a :: xs => by
      rw [List.insertionSort_cons]
      have : IsTrans α r := ⟨htrans⟩
      have : Std.Total r := ⟨htotal⟩
      have hp : (xs.insertionSort r).Pairwise r := List.pairwise_insertionSort r xs
      rw [filter_orderedInsert_eq r htrans p hconst a (xs.insertionSort r) hp]
      simp only [List.filter_cons]
      rw [filter_insertionSort_eq r htrans htotal p hconst xs]

/-- `List.mergeSort` is stable on any equivalence class where `r` treats all members as
equivalent (using `CslibFrontier`'s `List.mergeSort_decide_eq_insertionSort`). -/
theorem filter_mergeSort_decide_eq {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a)
    (p : α → Bool) (hconst : ∀ x y, p x = true → p y = true → r x y)
    (xs : List α) :
    (xs.mergeSort (fun a b ↦ decide (r a b))).filter p = xs.filter p := by
  rw [List.mergeSort_decide_eq_insertionSort r htrans htotal xs]
  exact filter_insertionSort_eq r htrans htotal p hconst xs

private theorem orderedInsert_map {α β : Type*} (f : α → β) (r : β → β → Prop) [DecidableRel r]
    (a : α) : ∀ xs : List α,
      (xs.map f).orderedInsert r (f a) =
        (xs.orderedInsert (fun x y ↦ r (f x) (f y)) a).map f
  | [] => by simp
  | b :: bs => by
      simp only [List.map_cons, List.orderedInsert_cons]
      split_ifs <;> simp [orderedInsert_map f r a bs]

private theorem insertionSort_map {α β : Type*} (f : α → β) (r : β → β → Prop) [DecidableRel r] :
    ∀ xs : List α,
      (xs.map f).insertionSort r = (xs.insertionSort (fun x y ↦ r (f x) (f y))).map f
  | [] => by simp
  | a :: xs => by
      simp only [List.map_cons, List.insertionSort_cons]
      rw [insertionSort_map f r xs, orderedInsert_map]

/-- Merge-sort variation of Huskysort (`main.tex:666, 922`) sorting elements by a key projection
`key : α → β`: Pass 1 stably merge-sorts `(xs, xs.map c.encode)` by `Int64` code, and Pass 2
(if `¬ c.perfect`) stably merge-sorts by `key`. -/
def mergeHuskysortKey {α β : Type*} [LinearOrder β] (key : α → β)
    (c : HuskyCoder α) (xs : List α) : List α :=
  let longs := xs.map c.encode
  let pairs := xs.zip longs
  let sortedPairs := pairs.mergeSort (fun p q ↦ decide (p.2 ≤ q.2))
  let xs' := sortedPairs.map Prod.fst
  if c.perfect then xs' else xs'.mergeSort (fun x y ↦ decide (key x ≤ key y))

/-- Pass 1 of `mergeHuskysortKey` equals `xs.mergeSort (fun x y ↦ decide (encode x ≤ encode y))`,
proved cleanly via `CslibFrontier`'s `List.mergeSort_decide_eq_insertionSort`. -/
private theorem mergeHuskysortKey_pass1_eq {α : Type*} (encode : α → Int64) (xs : List α) :
    ((xs.zip (xs.map encode)).mergeSort (fun p q ↦ decide (p.2 ≤ q.2))).map Prod.fst =
      xs.mergeSort (fun x y ↦ decide (encode x ≤ encode y)) := by
  have hzip : xs.zip (xs.map encode) = xs.map (fun x ↦ (x, encode x)) := by
    induction xs with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hzip]
  rw [List.mergeSort_decide_eq_insertionSort (fun p q : α × Int64 ↦ p.2 ≤ q.2)
    (fun _ _ _ ↦ int64_le_trans) (fun _ _ ↦ int64_le_total _ _)]
  rw [List.mergeSort_decide_eq_insertionSort (fun x y : α ↦ encode x ≤ encode y)
    (fun _ _ _ ↦ int64_le_trans) (fun _ _ ↦ int64_le_total _ _)]
  rw [insertionSort_map (fun x ↦ (x, encode x)) (fun p q : α × Int64 ↦ p.2 ≤ q.2) xs]
  rw [List.map_map]
  simp [Function.comp_def]

/-- The merge-sort variation of Huskysort always returns a permutation of `xs`. -/
theorem mergeHuskysortKey_perm {α β : Type*} [LinearOrder β] (key : α → β)
    (c : HuskyCoder α) (xs : List α) :
    List.Perm (mergeHuskysortKey key c xs) xs := by
  unfold mergeHuskysortKey
  dsimp only
  rw [mergeHuskysortKey_pass1_eq]
  split_ifs with hperf
  · exact List.mergeSort_perm xs _
  · exact (List.mergeSort_perm _ _).trans (List.mergeSort_perm xs _)

/-- The merge-sort variation of Huskysort sorts by `key` whenever `c.perfect = true` certifies
strict key monotonicity (`key x < key y → c.encode x < c.encode y`). -/
theorem mergeHuskysortKey_sorted {α β : Type*} [LinearOrder β] (key : α → β)
    {c : HuskyCoder α}
    (hsound : c.perfect = true → ∀ x y, key x < key y → c.encode x < c.encode y)
    (xs : List α) :
    (mergeHuskysortKey key c xs).Pairwise (fun x y ↦ key x ≤ key y) := by
  unfold mergeHuskysortKey
  dsimp only
  rw [mergeHuskysortKey_pass1_eq]
  split_ifs with hperf
  · have hp := List.pairwise_mergeSort (le := fun x y : α ↦ decide (c.encode x ≤ c.encode y))
      (l := xs)
      (fun a b d h1 h2 ↦ by
        simp only [decide_eq_true_eq] at h1 h2 ⊢; exact int64_le_trans h1 h2)
      (fun a b ↦ by
        rw [Bool.or_eq_true]; simp only [decide_eq_true_eq]; exact int64_le_total _ _)
    refine hp.imp fun {x y} hxy ↦ ?_
    simp only [decide_eq_true_eq] at hxy
    by_contra hnot
    have hlt := hsound hperf y x (lt_of_not_ge hnot)
    rw [Int64.le_iff_toInt_le] at hxy
    rw [Int64.lt_iff_toInt_lt] at hlt
    omega
  · have hp := List.pairwise_mergeSort (le := fun x y : α ↦ decide (key x ≤ key y))
      (l := xs.mergeSort (fun x y ↦ decide (c.encode x ≤ c.encode y)))
      (fun a b d h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (fun a b ↦ by
        rw [Bool.or_eq_true]; simp only [decide_eq_true_eq]; exact le_total _ _)
    exact hp.imp fun {x y} h ↦ of_decide_eq_true h

/-- Stability theorem (`main.tex:666, 922`): the merge-sort variation of Huskysort is stable
with respect to `key` whenever equal keys map to equal Husky codes (`main.tex:365`). -/
theorem mergeHuskysortKey_isStableBy {α β : Type*} [LinearOrder β] (key : α → β)
    (c : HuskyCoder α) (hcompat : ∀ x y, key x = key y → c.encode x = c.encode y) :
    IsStableBy key (mergeHuskysortKey key c) := by
  rw [isStableBy_iff]
  intro xs k
  unfold mergeHuskysortKey
  dsimp only
  rw [mergeHuskysortKey_pass1_eq]
  have hpass1 :
      (xs.mergeSort (fun x y ↦ decide (c.encode x ≤ c.encode y))).filter
        (fun x ↦ decide (key x = k)) =
      xs.filter (fun x ↦ decide (key x = k)) := by
    apply filter_mergeSort_decide_eq (fun x y ↦ c.encode x ≤ c.encode y)
      (fun _ _ _ ↦ int64_le_trans) (fun _ _ ↦ int64_le_total _ _)
    intro x y hx hy
    simp only [decide_eq_true_eq] at hx hy
    rw [hcompat x y (hx.trans hy.symm)]
    exact int64_le_refl _
  split_ifs with hperf
  · exact hpass1
  · rw [← hpass1]
    apply filter_mergeSort_decide_eq (fun x y ↦ key x ≤ key y)
      (fun _ _ _ ↦ le_trans) (fun _ _ ↦ le_total _ _)
    intro x y hx hy
    simp only [decide_eq_true_eq] at hx hy
    rw [hx, hy]

/-- Key-based Algorithm 1 using `coupledIntrosort` for Pass 1 (matching `main.tex:455-464, 666`). -/
def huskySortKey {α β : Type*} [LinearOrder β] (key : α → β)
    (c : HuskyCoder α) (xs : List α) : List α :=
  let arr := xs.toArray
  let coding := c.huskyEncode arr
  let (xs', _) := coupledIntrosort arr coding.longs
  if coding.perfect then xs'.toList
  else xs'.toList.mergeSort (fun x y ↦ decide (key x ≤ key y))

/-- Instability witness (`main.tex:379, 666`): Introsort-based Huskysort is NOT stable even with
a perfect key-compatible encoder on `Int × Nat` pairs: on `[(2, 0), (2, 1), (1, 2)]`, Lomuto
partition swaps index 0 with pivot index 2, reversing `(2, 0)` and `(2, 1)`. -/
theorem huskySortKey_not_stable :
    let c : HuskyCoder (Int × Nat) := ⟨fun p ↦ Int64.ofInt p.1, true⟩
    ¬ IsStableBy Prod.fst (huskySortKey Prod.fst c) := by
  intro c hstab
  rw [isStableBy_iff] at hstab
  have h := hstab [(2, 0), (2, 1), (1, 2)] (2 : Int)
  unfold huskySortKey at h
  dsimp only at h
  rw [HuskyCoder.huskyEncode_longs, HuskyCoder.huskyEncode_perfect] at h
  have hlog : Nat.log 2 3 = 1 := by decide
  have hmap :
      Array.map c.encode (#[(2, 0), (2, 1), (1, 2)] : Array (Int × Nat)) =
        (#[2, 2, 1] : Array Int64) := by
    rw [← Array.toList_inj]
    simp only [Array.toList_map, List.map_cons, List.map_nil, c]
    decide
  have hstep :
      coupledIntrosort (#[(2, 0), (2, 1), (1, 2)] : Array (Int × Nat))
        (#[2, 2, 1] : Array Int64) =
        ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64)) := by
    unfold coupledIntrosort
    have hsz1 : (#[(2, 0), (2, 1), (1, 2)] : Array (Int × Nat)).size = 3 := rfl
    have hsz2 : (#[2, 2, 1] : Array Int64).size = 3 := rfl
    rw [hsz1, hsz2, hlog]
    change coupledIntrosortAux (#[(2, 0), (2, 1), (1, 2)] : Array (Int × Nat))
      (#[2, 2, 1] : Array Int64) 0 3 2 = _
    rw [coupledIntrosortAux]
    rw [dite_eq_right_of_eq_false (eq_false (by decide))]
    dsimp only
    have hpart :
        coupledPartitionLoop (#[(2, 0), (2, 1), (1, 2)] : Array (Int × Nat))
          (#[2, 2, 1] : Array Int64) 0 3 0 0 1 =
          ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64), 0) := by
      have h0 : ¬ ((#[2, 2, 1] : Array Int64)[0]'(by decide) ≤ 1) := by decide
      have h1 : ¬ ((#[2, 2, 1] : Array Int64)[1]'(by decide) ≤ 1) := by decide
      rw [coupledPartitionLoop]
      rw [dite_eq_left_of_eq_true (eq_true (by decide))]
      simp only [h0, ↓reduceIte]
      rw [coupledPartitionLoop]
      rw [dite_eq_left_of_eq_true (eq_true (by decide))]
      simp only [h1, ↓reduceIte]
      rw [coupledPartitionLoop]
      rw [dite_eq_right_of_eq_false (eq_false (by decide))]
      rfl
    have hpv : (#[2, 2, 1] : Array Int64)[3 - 1] = 1 := rfl
    rw [hpv, hpart]
    dsimp only
    have hbase0 :
        coupledIntrosortAux (#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat))
          (#[1, 2, 2] : Array Int64) 0 0 1 =
          ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64)) := by
      rw [coupledIntrosortAux]
      rw [dite_eq_left_of_eq_true (eq_true (by decide))]
    rw [hbase0]
    dsimp only
    rw [coupledIntrosortAux]
    rw [dite_eq_right_of_eq_false (eq_false (by decide))]
    dsimp only
    have hpart2 :
        coupledPartitionLoop (#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat))
          (#[1, 2, 2] : Array Int64) 1 3 1 1 2 =
          ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64), 2) := by
      have h2 : (#[1, 2, 2] : Array Int64)[1]'(by decide) ≤ 2 := by decide
      rw [coupledPartitionLoop]
      rw [dite_eq_left_of_eq_true (eq_true (by decide))]
      simp only [h2, ↓reduceIte]
      have hsw1 : coupledArraySwap (#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat))
          (#[1, 2, 2] : Array Int64) 1 1 =
          ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64)) := rfl
      rw [hsw1]
      rw [coupledPartitionLoop]
      rw [dite_eq_right_of_eq_false (eq_false (by decide))]
      rfl
    have hpv2 : (#[1, 2, 2] : Array Int64)[3 - 1] = 2 := rfl
    rw [hpv2, hpart2]
    dsimp only
    have hbase1 :
        coupledIntrosortAux (#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat))
          (#[1, 2, 2] : Array Int64) 1 2 0 =
          ((#[(1, 2), (2, 1), (2, 0)] : Array (Int × Nat)), (#[1, 2, 2] : Array Int64)) := by
      rw [coupledIntrosortAux]
      rw [dite_eq_left_of_eq_true (eq_true (by decide))]
    rw [hbase1]
    dsimp only
    rw [coupledIntrosortAux]
    rw [dite_eq_left_of_eq_true (eq_true (by decide))]
  rw [hmap, hstep] at h
  simp only [c, ↓reduceIte] at h
  have hne :
      List.filter (fun x : Int × Nat ↦ decide (x.1 = 2)) [(1, 2), (2, 1), (2, 0)] ≠
      List.filter (fun x : Int × Nat ↦ decide (x.1 = 2)) [(2, 0), (2, 1), (1, 2)] := by
    decide
  exact hne h

end Papers.arxiv_2012_00866
