module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BinPacking.NextFit
public import Papers.arxiv_2012_15056.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Bin Packing Subroutines: NEXT-FIT and HARMONIC₁₂

This module formalizes the online bin packing algorithms and analysis used throughout
Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted Edge Coloring of Graphs"*
(`arXiv:2012.15056`), Sections 2.1, 2.2, and 3.2:

- **Lemma 1** (`\label{proof next fit}`, `main.tex:146-152`): standard real-valued NEXT-FIT uses
  at most `2m - 1` bins (with an integer-weight bridge to
  `Cslib.Algorithms.Lean.BinPacking.length_nextFit_lt`).
- **Lemma 2** (`\label{proof harmonic}`, `main.tex:158-161`): HARMONIC₁₂ (Lee & Lee 1985) is
  proved unconditionally under standard Lean axioms via the exact weighting bound
  `T₁₂ = 391 / 231 < 1.693`: at most `(391 / 231) * m ≤ 1.693 * m` closed bins and at most
  `(391 / 231) * m + 12 ≤ 1.693 * m + 12` total bins. We also formalize an explicit `m = 1`
  witness (`8` total bins `> 1.693 * 1`) clarifying the closed-vs-total bin distinction.
- **Lemma 3** (`\label{nf1}`, `main.tex:229-237`): typed NEXT-FIT with `t` item types uses at most
  `2m - 1` closed bins, at most `t` open bins (exact when all `t` types are nonempty), and at most
  `2m - 1 + t` total bins.
- **Corollary 1** (`\label{h1}`, `main.tex:239-241`): typed HARMONIC₁₂ with `t` item types uses at
  most `(391 / 231) * m ≤ 1.693 * m` closed bins, at most `12t` open bins, and at most
  `(391 / 231) * m + 12t ≤ 1.693 * m + 12t` total bins.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

/-! ### Real-valued NEXT-FIT algorithm (Section 2.1, Lemma 1) -/

/-- One step of real-valued NEXT-FIT on bins stored in reverse order (current open bin at head):
append `x` to the open bin if `b.sum + x ≤ 1`, otherwise close `b` and open `[x]`. -/
noncomputable def nextFitStep : List (List ℝ) → ℝ → List (List ℝ)
  | [], x => [[x]]
  | b :: bs, x => by
    classical
    exact if b.sum + x ≤ 1 then (b ++ [x]) :: bs else [x] :: b :: bs

/-- Real-valued unit-capacity NEXT-FIT packing of an item list `l : List ℝ`. -/
noncomputable def nextFit (l : List ℝ) : List (List ℝ) :=
  (l.foldl nextFitStep []).reverse

/-- Number of closed bins produced by NEXT-FIT on `l` (all bins except the last open bin). -/
noncomputable def nextFitClosedCount (l : List ℝ) : ℕ :=
  (nextFit l).length - 1

/-- Number of open bins produced by NEXT-FIT on `l` (`0` if `l` is empty, `1` otherwise). -/
noncomputable def nextFitOpenCount (l : List ℝ) : ℕ :=
  if l = [] then 0 else 1

/-- Current load of the open bin of NEXT-FIT after processing `l` (`none` if `l = []`). -/
noncomputable def nextFitHeadSum (l : List ℝ) : Option ℝ :=
  (l.foldl nextFitStep []).head?.map List.sum

/-- Empty list has `0` closed NEXT-FIT bins. -/
@[simp] theorem nextFitClosedCount_nil : nextFitClosedCount [] = 0 := by
  simp [nextFitClosedCount, nextFit]

/-- Singleton list has `0` closed NEXT-FIT bins. -/
@[simp] theorem nextFitClosedCount_singleton (x : ℝ) : nextFitClosedCount [x] = 0 := by
  simp [nextFitClosedCount, nextFit, nextFitStep]

/-- Empty list has `0` open NEXT-FIT bins. -/
@[simp] theorem nextFitOpenCount_nil : nextFitOpenCount [] = 0 := by
  simp [nextFitOpenCount]

/-- Nonempty list has `1` open NEXT-FIT bin. -/
@[simp] theorem nextFitOpenCount_cons (x : ℝ) (xs : List ℝ) :
    nextFitOpenCount (x :: xs) = 1 := by
  simp [nextFitOpenCount]

/-- `nextFitOpenCount l = 1` whenever `l ≠ []`. -/
theorem nextFitOpenCount_of_ne_nil {l : List ℝ} (hl : l ≠ []) : nextFitOpenCount l = 1 := by
  simp [nextFitOpenCount, hl]

/-- `nextFitOpenCount l ≤ 1` for every item list `l`. -/
theorem nextFitOpenCount_le_one (l : List ℝ) : nextFitOpenCount l ≤ 1 := by
  simp only [nextFitOpenCount]
  split_ifs <;> omega

/-- Empty list has `nextFitHeadSum [] = none`. -/
@[simp] theorem nextFitHeadSum_nil : nextFitHeadSum [] = none := by
  simp [nextFitHeadSum]

/-- Singleton list has `nextFitHeadSum [x] = some x`. -/
@[simp] theorem nextFitHeadSum_singleton (x : ℝ) : nextFitHeadSum [x] = some x := by
  simp [nextFitHeadSum, nextFitStep]

private theorem flatten_reverse_nextFitStep (acc : List (List ℝ)) (x : ℝ) :
    (nextFitStep acc x).reverse.flatten = acc.reverse.flatten ++ [x] := by
  classical
  cases acc with
  | nil => simp [nextFitStep]
  | cons b bs =>
    simp only [nextFitStep]
    split_ifs <;> simp

private theorem flatten_reverse_foldl_nextFitStep :
    ∀ (l : List ℝ) (acc : List (List ℝ)),
      (l.foldl nextFitStep acc).reverse.flatten = acc.reverse.flatten ++ l
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, flatten_reverse_foldl_nextFitStep l, flatten_reverse_nextFitStep]
    simp

/-- NEXT-FIT preserves the input items in order. -/
theorem flatten_nextFit (l : List ℝ) : (nextFit l).flatten = l := by
  simpa [nextFit] using flatten_reverse_foldl_nextFitStep l []

/-- `nextFitHeadSum` is `none` if and only if `l = []`. -/
theorem nextFitHeadSum_isSome_iff (l : List ℝ) : (nextFitHeadSum l).isSome ↔ l ≠ [] := by
  have hflat := flatten_nextFit l
  cases h : l.foldl nextFitStep [] with
  | nil =>
    have hnil : l = [] := by
      rw [nextFit, h] at hflat
      simpa using hflat.symm
    simp [nextFitHeadSum, hnil]
  | cons b bs =>
    have hne : l ≠ [] := by
      intro hl
      subst hl
      simp at h
    simp [nextFitHeadSum, h, hne]

/-- Step update of `nextFitHeadSum` on appending one item `x`. -/
theorem nextFitHeadSum_append_singleton (l : List ℝ) (x : ℝ) :
    nextFitHeadSum (l ++ [x]) =
      match nextFitHeadSum l with
      | none => some x
      | some s => by
        classical
        exact if s + x ≤ 1 then some (s + x) else some x := by
  classical
  simp only [nextFitHeadSum, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : l.foldl nextFitStep [] with
  | nil => simp [nextFitStep]
  | cons b bs =>
    simp only [nextFitStep, List.head?_cons, Option.map_some]
    split_ifs <;> simp

/-- Step update of `nextFitClosedCount` on appending one item `x`. -/
theorem nextFitClosedCount_append_singleton (l : List ℝ) (x : ℝ) :
    nextFitClosedCount (l ++ [x]) =
      match nextFitHeadSum l with
      | none => 0
      | some s => by
        classical
        exact if s + x ≤ 1 then nextFitClosedCount l else nextFitClosedCount l + 1 := by
  classical
  simp only [nextFitClosedCount, nextFit, nextFitHeadSum, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.length_reverse]
  cases h : l.foldl nextFitStep [] with
  | nil => simp [nextFitStep]
  | cons b bs =>
    simp only [nextFitStep, List.head?_cons, Option.map_some]
    split_ifs <;> simp

/-- Step update of `nextFitOpenCount` on appending one item `x`. -/
theorem nextFitOpenCount_append_singleton (l : List ℝ) (x : ℝ) :
    nextFitOpenCount (l ++ [x]) = 1 := by
  simp [nextFitOpenCount]

private theorem sum_le_of_mem_nextFitStep {acc : List (List ℝ)} {x : ℝ}
    (hacc : ∀ b ∈ acc, b.sum ≤ 1) (hx : x ≤ 1) :
    ∀ b ∈ nextFitStep acc x, b.sum ≤ 1 := by
  classical
  cases acc with
  | nil => simpa [nextFitStep] using hx
  | cons b bs =>
    simp only [nextFitStep]
    split_ifs with h <;> intro c hc <;> rcases List.mem_cons.1 hc with rfl | hc
    · simpa using h
    · exact hacc c (List.mem_cons_of_mem _ hc)
    · simpa using hx
    · exact hacc c hc

private theorem sum_le_of_mem_foldl_nextFitStep :
    ∀ (l : List ℝ) (acc : List (List ℝ)),
      (∀ x ∈ l, x ≤ 1) → (∀ b ∈ acc, b.sum ≤ 1) →
      ∀ b ∈ l.foldl nextFitStep acc, b.sum ≤ 1
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    sum_le_of_mem_foldl_nextFitStep l _
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (sum_le_of_mem_nextFitStep h (hl x List.mem_cons_self))

/-- NEXT-FIT produces a valid unit-capacity real packing whenever all items have weight `≤ 1`. -/
theorem isRealPacking_nextFit {l : List ℝ} (hl : ∀ x ∈ l, x ≤ 1) :
    IsRealPacking l (nextFit l) :=
  ⟨by rw [flatten_nextFit], fun b hb ↦
    sum_le_of_mem_foldl_nextFitStep l [] hl (by simp) b (List.mem_reverse.1 hb)⟩

private theorem nonneg_of_mem_nextFitStep {acc : List (List ℝ)} {x : ℝ}
    (hacc : ∀ b ∈ acc, ∀ y ∈ b, 0 ≤ y) (hx : 0 ≤ x) :
    ∀ b ∈ nextFitStep acc x, ∀ y ∈ b, 0 ≤ y := by
  classical
  cases acc with
  | nil =>
    intro b hb y hy
    simp only [nextFitStep, List.mem_singleton] at hb
    subst hb
    rcases List.mem_singleton.1 hy with rfl
    exact hx
  | cons b bs =>
    simp only [nextFitStep]
    split_ifs <;> intro c hc y hy <;> rcases List.mem_cons.1 hc with rfl | hc
    · rcases List.mem_append.1 hy with hy | hy
      · exact hacc b List.mem_cons_self y hy
      · simpa using (List.mem_singleton.1 hy ▸ hx)
    · exact hacc c (List.mem_cons_of_mem _ hc) y hy
    · simpa using (List.mem_singleton.1 hy ▸ hx)
    · exact hacc c hc y hy

private theorem nonneg_of_mem_foldl_nextFitStep :
    ∀ (l : List ℝ) (acc : List (List ℝ)),
      (∀ x ∈ l, 0 ≤ x) → (∀ b ∈ acc, ∀ y ∈ b, 0 ≤ y) →
      ∀ b ∈ l.foldl nextFitStep acc, ∀ y ∈ b, 0 ≤ y
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    nonneg_of_mem_foldl_nextFitStep l _
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (nonneg_of_mem_nextFitStep h (hl x List.mem_cons_self))

private theorem isChain_nextFitStep {acc : List (List ℝ)} {x : ℝ}
    (hacc : acc.IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum)) (hx : 0 ≤ x) :
    (nextFitStep acc x).IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum) := by
  classical
  cases acc with
  | nil => simp [nextFitStep]
  | cons b bs =>
    simp only [nextFitStep]
    split_ifs with h
    · cases bs with
      | nil => simp
      | cons c cs =>
        rw [List.isChain_cons_cons] at hacc ⊢
        refine ⟨?_, hacc.2⟩
        simp only [List.sum_append, List.sum_singleton]
        linarith [hacc.1]
    · rw [List.isChain_cons_cons]
      refine ⟨?_, hacc⟩
      simp only [List.sum_singleton]
      linarith

private theorem isChain_foldl_nextFitStep :
    ∀ (l : List ℝ) (acc : List (List ℝ)),
      (∀ x ∈ l, 0 ≤ x) →
      acc.IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum) →
      (l.foldl nextFitStep acc).IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum)
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    isChain_foldl_nextFitStep l _
      (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (isChain_nextFitStep h (hl x List.mem_cons_self))

/-- Consecutive bins produced by real-valued NEXT-FIT have combined weight strictly exceeding `1`
(used in the proof of Lemma 1, `main.tex:150-152`). -/
theorem isChain_nextFit {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    (nextFit l).IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum) :=
  (List.isChain_reverse.2 (isChain_foldl_nextFitStep l [] hl .nil)).imp fun _ _ h ↦ by linarith

/-- Every closed bin in NEXT-FIT is followed by a bin whose head item fails to fit into it. -/
private theorem isChain_head_nextFitStep {acc : List (List ℝ)} {x : ℝ}
    (hacc : acc.IsChain (fun b₁ b₂ ↦ ∃ a ∈ b₁, 1 < b₂.sum + a)) :
    (nextFitStep acc x).IsChain (fun b₁ b₂ ↦ ∃ a ∈ b₁, 1 < b₂.sum + a) := by
  classical
  cases acc with
  | nil => simp [nextFitStep]
  | cons b bs =>
    simp only [nextFitStep]
    split_ifs with h
    · cases bs with
      | nil => simp
      | cons c cs =>
        rw [List.isChain_cons_cons] at hacc ⊢
        rcases hacc.1 with ⟨a, ha, hgt⟩
        exact ⟨⟨a, List.mem_append_left _ ha, hgt⟩, hacc.2⟩
    · rw [List.isChain_cons_cons]
      exact ⟨⟨x, List.mem_singleton_self x, by linarith⟩, hacc⟩

private theorem isChain_head_foldl_nextFitStep :
    ∀ (l : List ℝ) (acc : List (List ℝ)),
      acc.IsChain (fun b₁ b₂ ↦ ∃ a ∈ b₁, 1 < b₂.sum + a) →
      (l.foldl nextFitStep acc).IsChain (fun b₁ b₂ ↦ ∃ a ∈ b₁, 1 < b₂.sum + a)
  | [], _, h => h
  | _ :: l, _, h => isChain_head_foldl_nextFitStep l _ (isChain_head_nextFitStep h)

/-- Every closed bin of NEXT-FIT could not accommodate some item of the immediately
following bin. -/
theorem isChain_overflow_nextFit (l : List ℝ) :
    (nextFit l).IsChain (fun b₁ b₂ ↦ ∃ a ∈ b₂, 1 < b₁.sum + a) :=
  List.isChain_reverse.2 (isChain_head_foldl_nextFitStep l [] .nil)

/-- Non-strict pairing inequality for a chain of bins with consecutive sums `> 1`. -/
theorem div_two_le_sum_of_isChain :
    ∀ {bins : List (List ℝ)},
      bins.IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum) →
      (∀ b ∈ bins, 0 ≤ b.sum) →
      ((bins.length / 2 : ℕ) : ℝ) ≤ (bins.map List.sum).sum
  | [], _, _ => by simp
  | [b], _, hnn => by
    simp only [List.length_singleton, Nat.reduceDiv, Nat.cast_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact hnn b List.mem_cons_self
  | b₁ :: b₂ :: rest, hchain, hnn => by
    rw [List.isChain_cons_cons] at hchain
    have ih := div_two_le_sum_of_isChain hchain.2.tail
      (fun c hc ↦ hnn c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
    simp only [List.tail_cons] at ih
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hdiv : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
    rw [hdiv, Nat.cast_add, Nat.cast_one]
    linarith [hchain.1]

/-- Strict pairing inequality: whenever a consecutive-overfull chain has at least `2` bins,
the total load is strictly greater than `⌊bins.length / 2⌋`. -/
theorem div_two_lt_sum_of_isChain {bins : List (List ℝ)}
    (hchain : bins.IsChain (fun b₁ b₂ ↦ 1 < b₁.sum + b₂.sum))
    (hnn : ∀ b ∈ bins, 0 ≤ b.sum) (hlen : 2 ≤ bins.length) :
    ((bins.length / 2 : ℕ) : ℝ) < (bins.map List.sum).sum := by
  cases bins with
  | nil => simp at hlen
  | cons b₁ rest =>
    cases rest with
    | nil => simp at hlen
    | cons b₂ tl =>
      rw [List.isChain_cons_cons] at hchain
      have ih := div_two_le_sum_of_isChain hchain.2.tail
        (fun c hc ↦ hnn c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
      simp only [List.tail_cons] at ih
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hdiv : (tl.length + 1 + 1) / 2 = tl.length / 2 + 1 := by omega
      rw [hdiv, Nat.cast_add, Nat.cast_one]
      linarith [hchain.1]

private theorem sum_nonneg_of_mem_nextFit {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x)
    {b : List ℝ} (hb : b ∈ nextFit l) : 0 ≤ b.sum := by
  have hall := nonneg_of_mem_foldl_nextFitStep l [] hl (by simp) b (List.mem_reverse.1 hb)
  exact List.sum_nonneg hall

/-- Every closed bin count `k = (nextFit l).length - 1` satisfies `k / 2 < l.sum` whenever
`1 ≤ k`. -/
theorem nextFitClosedCount_half_lt_sum {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x)
    (hk : 1 ≤ nextFitClosedCount l) :
    ((nextFitClosedCount l : ℕ) : ℝ) / 2 < l.sum := by
  have hlen : 2 ≤ (nextFit l).length := by
    simp only [nextFitClosedCount] at hk
    omega
  have hlt := div_two_lt_sum_of_isChain (isChain_nextFit hl)
    (fun b hb ↦ sum_nonneg_of_mem_nextFit hl hb) hlen
  have hsum : ((nextFit l).map List.sum).sum = l.sum := by
    rw [← List.sum_flatten, flatten_nextFit]
  rw [hsum] at hlt
  have hnat : nextFitClosedCount l ≤ 2 * ((nextFit l).length / 2) := by
    simp only [nextFitClosedCount]
    omega
  have hreal : ((nextFitClosedCount l : ℕ) : ℝ) / 2 ≤ (((nextFit l).length / 2 : ℕ) : ℝ) := by
    have : ((nextFitClosedCount l : ℕ) : ℝ) ≤ (2 * ((nextFit l).length / 2) : ℕ) :=
      Nat.cast_le.2 hnat
    push_cast at this
    linarith
  linarith

/-- **Lemma 1** (`\label{proof next fit}`, `main.tex:146-152`): for any unit-weighted item list
packable into `m` unit-sized bins, NEXT-FIT uses at most `2m - 1` bins (and strictly fewer than
`2m` bins whenever `l` is nonempty). -/
theorem lemma_nextFit_bound {l : List ℝ} {Q : List (List ℝ)} {m : ℕ}
    (hl : IsUnitWeightList l) (hQ : IsRealPacking l Q) (hm : Q.length ≤ m) :
    (nextFit l).length ≤ 2 * m - 1 := by
  by_cases hlen : (nextFit l).length < 2
  · cases l with
    | nil => simp [nextFit]
    | cons x xs =>
      have hpos : 0 < Q.length := hQ.length_pos (List.cons_ne_nil x xs)
      omega
  · push Not at hlen
    have hnn : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ (hl.mem hx).nonneg
    have hlt := div_two_lt_sum_of_isChain (isChain_nextFit hnn)
      (fun b hb ↦ sum_nonneg_of_mem_nextFit hnn hb) hlen
    have hsum : ((nextFit l).map List.sum).sum = l.sum := by
      rw [← List.sum_flatten, flatten_nextFit]
    rw [hsum] at hlt
    have hvol : l.sum ≤ (m : ℝ) :=
      hQ.sum_le_length.trans (Nat.cast_le.2 hm)
    have hdivlt : ((nextFit l).length / 2 : ℕ) < m := by
      exact_mod_cast (lt_of_lt_of_le hlt hvol)
    omega

/-- Strict `< 2 * m` formulation of Lemma 1 on nonempty item lists. -/
theorem lemma_nextFit_lt {l : List ℝ} {Q : List (List ℝ)} {m : ℕ}
    (hl : IsUnitWeightList l) (hQ : IsRealPacking l Q) (hm : Q.length ≤ m) (hne : l ≠ []) :
    (nextFit l).length < 2 * m := by
  have hle := lemma_nextFit_bound hl hQ hm
  have hpos : 0 < m := lt_of_lt_of_le (hQ.length_pos hne) hm
  omega

/-- Direct recall of Lemma 1 for integer-weighted bin packing via
`Cslib.Algorithms.Lean.BinPacking.length_nextFit_lt`. -/
theorem lemma_nextFit_cslib_int {C : ℕ} {l : List ℕ} {Q : List (List ℕ)}
    (hQ : Cslib.Algorithms.Lean.BinPacking.IsPacking C l Q) (hl : l ≠ []) :
    (Cslib.Algorithms.Lean.BinPacking.nextFit C l).length < 2 * Q.length :=
  Cslib.Algorithms.Lean.BinPacking.length_nextFit_lt hQ hl

/-! ### Typed NEXT-FIT analysis (Section 3.2, Lemma 3 / `\label{nf1}`) -/

/-- Total closed bins used by typed NEXT-FIT across item types in `S` on typed arrival list `l`. -/
noncomputable def typedNextFitClosedCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)

/-- Sum expansion of `typedNextFitClosedCount`. -/
theorem typedNextFitClosedCount_eq_sum {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) :
    typedNextFitClosedCount S l =
      ∑ i ∈ S, nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) := by
  simp [typedNextFitClosedCount]

/-- Total open bins used by typed NEXT-FIT across item types in `S` on typed arrival list `l`. -/
noncomputable def typedNextFitOpenCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, nextFitOpenCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)

/-- Total bins (closed + open) used by typed NEXT-FIT across item types in `S`. -/
noncomputable def typedNextFitTotalCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, (nextFit ((l.filter fun p ↦ p.1 = i).map Prod.snd)).length

private theorem sum_filter_snd_eq_sum {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} (hS : ∀ p ∈ l, p.1 ∈ S) :
    (∑ i ∈ S, ((l.filter fun p ↦ p.1 = i).map Prod.snd).sum) = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    have hp : p.1 ∈ S := hS p List.mem_cons_self
    have htl := ih fun q hq ↦ hS q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, ← htl]
    have hsplit : ∀ i ∈ S,
        (((p :: tl).filter fun q ↦ q.1 = i).map Prod.snd).sum =
          (if p.1 = i then p.2 else 0) + ((tl.filter fun q ↦ q.1 = i).map Prod.snd).sum := by
      intro i _
      by_cases hpi : p.1 = i
      · simp [hpi]
      · simp [hpi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [hp]

/-- For a typed NEXT-FIT run with `t` types, the total number of closed bins is at most `2m - 1`
(**Lemma 3**, `main.tex:229-237`). -/
theorem lemma_typedNextFit_closed_bound {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} {Q : List (List ℝ)} {m : ℕ}
    (hS : ∀ p ∈ l, p.1 ∈ S)
    (hl : IsUnitWeightList (l.map Prod.snd))
    (hQ : IsRealPacking (l.map Prod.snd) Q) (hm : Q.length ≤ m) :
    typedNextFitClosedCount S l ≤ 2 * m - 1 := by
  by_cases hK : typedNextFitClosedCount S l = 0
  · omega
  · have hex : ∃ i ∈ S, 1 ≤ nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) := by
      by_contra hall
      push Not at hall
      have hzero : typedNextFitClosedCount S l = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := hall i hi
        omega
      exact hK hzero
    rcases hex with ⟨i₀, hi₀, hk₀⟩
    have hnonneg : ∀ i ∈ S, ∀ x ∈ (l.filter fun p ↦ p.1 = i).map Prod.snd, 0 ≤ x := by
      intro i _ x hx
      rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
      exact (hl.mem (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)).nonneg
    have hstrict :
        ∑ i ∈ S, ((nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) : ℕ) : ℝ) / 2 <
        ∑ i ∈ S, ((l.filter fun p ↦ p.1 = i).map Prod.snd).sum := by
      apply Finset.sum_lt_sum
      · intro i hi
        by_cases hki : 1 ≤ nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)
        · exact le_of_lt (nextFitClosedCount_half_lt_sum (hnonneg i hi) hki)
        · have h0 : nextFitClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) = 0 := by omega
          rw [h0]
          simp only [Nat.cast_zero, zero_div]
          exact List.sum_nonneg (hnonneg i hi)
      · exact ⟨i₀, hi₀, nextFitClosedCount_half_lt_sum (hnonneg i₀ hi₀) hk₀⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_filter_snd_eq_sum hS] at hstrict
    have hvol : (l.map Prod.snd).sum ≤ (m : ℝ) :=
      hQ.sum_le_length.trans (Nat.cast_le.2 hm)
    have hlt2m : ((typedNextFitClosedCount S l : ℕ) : ℝ) < (2 * m : ℕ) := by
      simp only [typedNextFitClosedCount]
      push_cast at hstrict ⊢
      linarith [hstrict, hvol]
    have hnat : typedNextFitClosedCount S l < 2 * m := Nat.cast_lt.1 hlt2m
    omega

/-- Open-bin count in typed NEXT-FIT is at most `S.card`. -/
theorem lemma_typedNextFit_open_bound {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) :
    typedNextFitOpenCount S l ≤ S.card := by
  calc
    typedNextFitOpenCount S l
      = ∑ i ∈ S, nextFitOpenCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) := rfl
    _ ≤ ∑ _i ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [nextFitOpenCount]
        split_ifs <;> omega
    _ = S.card := by simp

/-- Exact open-bin count when every type in `S` is nonempty (Lemma 3, `main.tex:230`). -/
theorem lemma_typedNextFit_open_eq_of_nonempty {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)}
    (hne : ∀ i ∈ S, ∃ p ∈ l, p.1 = i) :
    typedNextFitOpenCount S l = S.card := by
  calc
    typedNextFitOpenCount S l
      = ∑ _i ∈ S, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases hne i hi with ⟨p, hp, rfl⟩
        have hfl : (l.filter fun q ↦ q.1 = p.1).map Prod.snd ≠ [] := by
          intro hemp
          have : p.2 ∈ (l.filter fun q ↦ q.1 = p.1).map Prod.snd :=
            List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp⟩, rfl⟩
          rw [hemp] at this
          simp at this
        simp [nextFitOpenCount, hfl]
    _ = S.card := by simp

/-- Decomposition `total = closed + open` for NEXT-FIT on any list `l`. -/
theorem nextFit_length_eq_closed_add_open (l : List ℝ) :
    (nextFit l).length = nextFitClosedCount l + nextFitOpenCount l := by
  cases l with
  | nil => simp [nextFit, nextFitClosedCount, nextFitOpenCount]
  | cons x xs =>
    have hpos : 0 < (nextFit (x :: xs)).length := by
      have hflat : (nextFit (x :: xs)).flatten = x :: xs := flatten_nextFit _
      cases h : nextFit (x :: xs) with
      | nil => simp [h] at hflat
      | cons _ _ => simp
    simp only [nextFitClosedCount, nextFitOpenCount, List.cons_ne_nil, ↓reduceIte]
    omega

/-- **Lemma 3** (`\label{nf1}`, `main.tex:229-237`): full combined bound on typed NEXT-FIT:
at most `2m - 1` closed bins, at most `t` open bins, and at most `2m - 1 + t` total bins. -/
theorem lemma_typedNextFit_bound {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} {Q : List (List ℝ)} {m t : ℕ}
    (hS : ∀ p ∈ l, p.1 ∈ S) (hSt : S.card ≤ t)
    (hl : IsUnitWeightList (l.map Prod.snd))
    (hQ : IsRealPacking (l.map Prod.snd) Q) (hm : Q.length ≤ m) :
    typedNextFitClosedCount S l ≤ 2 * m - 1 ∧
      typedNextFitOpenCount S l ≤ t ∧
      typedNextFitTotalCount S l ≤ 2 * m - 1 + t := by
  have hcl := lemma_typedNextFit_closed_bound hS hl hQ hm
  have hop := (lemma_typedNextFit_open_bound S l).trans hSt
  have htot : typedNextFitTotalCount S l =
      typedNextFitClosedCount S l + typedNextFitOpenCount S l := by
    simp only [typedNextFitTotalCount, typedNextFitClosedCount, typedNextFitOpenCount,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ nextFit_length_eq_closed_add_open _
  exact ⟨hcl, hop, by omega⟩

/-! ### HARMONIC₁₂ algorithm and Lee–Lee exact weighting bound (Section 2.2, Lemma 2) -/

/-- Recursive scan computing the HARMONIC₁₂ class of `x`: tests thresholds
`1 / (12 - n)` from `n = 11` down to `1` (`k = 0, …, 10`), defaulting to class `11`. -/
private noncomputable def harmonicClassFrom (x : ℝ) : ℕ → Fin 12
  | 0 => 11
  | n + 1 => by
    classical
    exact if (1 : ℝ) / ((12 - n : ℕ) : ℝ) < x then ⟨10 - n, by omega⟩
      else harmonicClassFrom x n

/-- The 12 size classes of HARMONIC₁₂ (Lee & Lee 1985): class `k : Fin 12` with `k.1 < 11`
represents the interval `(1 / (k + 2), 1 / (k + 1)]`, and class `11` represents `[0, 1 / 12]`. -/
noncomputable def harmonicClass (x : ℝ) : Fin 12 :=
  harmonicClassFrom x 11

/-- The Lee–Lee weighting function `f₁₂ : ℝ → ℝ` for HARMONIC₁₂: `1 / k` on `(1/(k+1), 1/k]` for
`1 ≤ k ≤ 11`, and `(12 / 11) * x` on `[0, 1 / 12]`. -/
noncomputable def harmonicWeight (x : ℝ) : ℝ :=
  let c := harmonicClass x
  if c.1 < 11 then (1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ) else (12 : ℝ) / 11 * x

private theorem harmonicClassFrom_spec (x : ℝ) :
    ∀ n ≤ 11,
      (11 - n ≤ (harmonicClassFrom x n).1) ∧
      ((harmonicClassFrom x n).1 < 11 →
        (1 : ℝ) / (((harmonicClassFrom x n).1 + 2 : ℕ) : ℝ) < x) ∧
      (∀ j : ℕ, 11 - n ≤ j → j < (harmonicClassFrom x n).1 →
        x ≤ (1 : ℝ) / ((j + 2 : ℕ) : ℝ))
  | 0, _ => by
    refine ⟨by simp [harmonicClassFrom], fun h ↦ by simp [harmonicClassFrom] at h,
      fun j hj hlt ↦ ?_⟩
    simp [harmonicClassFrom] at hlt
    omega
  | n + 1, hn => by
    classical
    simp only [harmonicClassFrom]
    split_ifs with hgt
    · refine ⟨by dsimp only; omega, fun _ ↦ ?_, fun j hj hlt ↦ by dsimp only at hlt; omega⟩
      have heq : 10 - n + 2 = 12 - n := by omega
      simpa [heq] using hgt
    · push Not at hgt
      rcases harmonicClassFrom_spec x n (by omega) with ⟨hlo, hlt_spec, hub⟩
      refine ⟨by omega, hlt_spec, fun j hj hlt ↦ ?_⟩
      by_cases hjeq : j = 10 - n
      · subst hjeq
        have heq : 10 - n + 2 = 12 - n := by omega
        simpa [heq] using hgt
      · exact hub j (by omega) hlt

/-- Lower bound on `x` from its `harmonicClass`: if `harmonicClass x = k` with `k.1 < 11`, then
`1 / (k.1 + 2) < x`. -/
theorem inv_lt_of_harmonicClass {x : ℝ} {k : Fin 12} (hk : k.1 < 11)
    (hc : harmonicClass x = k) :
    (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) < x := by
  have h := (harmonicClassFrom_spec x 11 (le_refl 11)).2.1
  rw [← harmonicClass, hc] at h
  exact h hk

/-- Upper bound on `x` from its `harmonicClass`: if `x ≤ 1` and `harmonicClass x = k` with
`k.1 < 11`, then `x ≤ 1 / (k.1 + 1)`. -/
theorem le_inv_of_harmonicClass {x : ℝ} (hx : x ≤ 1) {k : Fin 12} (hk : k.1 < 11)
    (hc : harmonicClass x = k) :
    x ≤ (1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ) := by
  by_cases hk0 : k.1 = 0
  · simp [hk0, hx]
  · have hub := (harmonicClassFrom_spec x 11 (le_refl 11)).2.2
    rw [← harmonicClass, hc] at hub
    have h := hub (k.1 - 1) (by omega) (by omega)
    have heq : k.1 - 1 + 2 = k.1 + 1 := by omega
    simpa [heq] using h

/-- Class `11` corresponds precisely to `x ≤ 1 / 12`. -/
theorem harmonicClass_eq_eleven_iff {x : ℝ} :
    harmonicClass x = 11 ↔ x ≤ (1 : ℝ) / 12 := by
  constructor
  · intro hc
    have hub := (harmonicClassFrom_spec x 11 (le_refl 11)).2.2
    rw [← harmonicClass, hc] at hub
    have h := hub 10 (by omega) (by decide)
    norm_num at h
    exact h
  · intro hle
    by_contra hne
    have hk : (harmonicClass x).1 < 11 := by
      have hlt := (harmonicClass x).2
      have : (harmonicClass x).1 ≠ 11 := fun heq ↦ hne (Fin.ext heq)
      omega
    have hinv := inv_lt_of_harmonicClass hk rfl
    have hpos : (0 : ℝ) < ((harmonicClass x).1 + 2 : ℕ) := by positivity
    have h12 : (((harmonicClass x).1 + 2 : ℕ) : ℝ) ≤ 12 := by
      exact_mod_cast (show (harmonicClass x).1 + 2 ≤ 12 by omega)
    have hcmp : (1 : ℝ) / 12 ≤ (1 : ℝ) / (((harmonicClass x).1 + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos h12
    linarith

/-- Characterization of `harmonicClass` on each interval `(1 / (k + 2), 1 / (k + 1)]`. -/
theorem harmonicClass_eq_of_bounds {x : ℝ} {k : Fin 12} (hk : k.1 < 11)
    (hlo : (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) < x)
    (hhi : x ≤ (1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) :
    harmonicClass x = k := by
  rcases lt_trichotomy (harmonicClass x).1 k.1 with hlt | heq | hgt
  · have hinv := inv_lt_of_harmonicClass (x := x) (by omega) rfl
    have hpos : (0 : ℝ) < ((harmonicClass x).1 + 2 : ℕ) := by positivity
    have hle : (((harmonicClass x).1 + 2 : ℕ) : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (harmonicClass x).1 + 2 ≤ k.1 + 1 by omega)
    have hcmp : (1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / (((harmonicClass x).1 + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos hle
    linarith
  · exact Fin.ext heq
  · have hub := (harmonicClassFrom_spec x 11 (le_refl 11)).2.2 k.1 (by omega) hgt
    linarith

/-- Nonnegativity of `harmonicWeight` on nonnegative items. -/
theorem harmonicWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ harmonicWeight x := by
  simp only [harmonicWeight]
  split_ifs
  · positivity
  · linarith

/-- `harmonicWeight x = 1` when `1 / 2 < x`. -/
theorem harmonicWeight_of_half_lt {x : ℝ} (hx : (1 : ℝ) / 2 < x) :
    harmonicWeight x = 1 := by
  have hc : harmonicClass x = 0 := by
    by_contra hne
    have hpos : 0 < (harmonicClass x).1 := by
      have : (harmonicClass x).1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    have hub := (harmonicClassFrom_spec x 11 (le_refl 11)).2.2 0 (by omega) hpos
    norm_num at hub
    linarith
  simp [harmonicWeight, hc]

/-- `harmonicWeight x = 1 / 2` when `1 / 3 < x ≤ 1 / 2`. -/
theorem harmonicWeight_of_third_lt {x : ℝ} (h1 : (1 : ℝ) / 3 < x) (h2 : x ≤ (1 : ℝ) / 2) :
    harmonicWeight x = (1 : ℝ) / 2 := by
  have hc : harmonicClass x = 1 :=
    harmonicClass_eq_of_bounds (k := 1) (by decide) (by norm_num; linarith) (by norm_num; linarith)
  simp [harmonicWeight, hc]

/-- `harmonicWeight x = 1 / 6` when `1 / 7 < x ≤ 1 / 6`. -/
theorem harmonicWeight_of_seventh_lt {x : ℝ} (h1 : (1 : ℝ) / 7 < x) (h2 : x ≤ (1 : ℝ) / 6) :
    harmonicWeight x = (1 : ℝ) / 6 := by
  have hc : harmonicClass x = 5 :=
    harmonicClass_eq_of_bounds (k := 5) (by decide) (by norm_num; linarith) (by norm_num; linarith)
  simp [harmonicWeight, hc]

/-- General density bound: for `1 ≤ d ≤ 11`, every `x ∈ [0, 1 / d]` satisfies
`harmonicWeight x ≤ ((d + 1) / d) * x`. -/
theorem harmonicWeight_le_ratio_mul {d : ℕ} (hd1 : 1 ≤ d) (hd11 : d ≤ 11) {x : ℝ}
    (h0 : 0 ≤ x) (hx : x ≤ (1 : ℝ) / (d : ℝ)) :
    harmonicWeight x ≤ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * x := by
  simp only [harmonicWeight]
  split_ifs with hc
  · have hinv := inv_lt_of_harmonicClass (x := x) hc rfl
    have hpos_d : (0 : ℝ) < (d : ℝ) := by positivity
    have hpos_k1 : (0 : ℝ) < ((harmonicClass x).1 + 1 : ℕ) := by positivity
    have hpos_k2 : (0 : ℝ) < ((harmonicClass x).1 + 2 : ℕ) := by positivity
    have hlt_real : (d : ℝ) < ((harmonicClass x).1 + 2 : ℕ) := by
      have h1 : (1 : ℝ) / (((harmonicClass x).1 + 2 : ℕ) : ℝ) < (1 : ℝ) / (d : ℝ) :=
        lt_of_lt_of_le hinv hx
      exact (one_div_lt_one_div hpos_k2 hpos_d).1 h1
    have hlt_nat : d < (harmonicClass x).1 + 2 := Nat.cast_lt.1 hlt_real
    have hle_nat : d ≤ (harmonicClass x).1 + 1 := by omega
    have hle_real : (d : ℝ) ≤ ((harmonicClass x).1 + 1 : ℕ) := Nat.cast_le.2 hle_nat
    have hratio : (((harmonicClass x).1 + 2 : ℕ) : ℝ) / (((harmonicClass x).1 + 1 : ℕ) : ℝ) ≤
        ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ hpos_k1 hpos_d]
      push_cast at hle_real ⊢
      nlinarith
    have hstep1 : (1 : ℝ) / (((harmonicClass x).1 + 1 : ℕ) : ℝ) ≤
        ((((harmonicClass x).1 + 2 : ℕ) : ℝ) / (((harmonicClass x).1 + 1 : ℕ) : ℝ)) * x := by
      rw [div_mul_eq_mul_div, one_div, div_eq_mul_inv,
        mul_comm _ (((harmonicClass x).1 + 1 : ℕ) : ℝ)⁻¹]
      have hmul : 1 ≤ (((harmonicClass x).1 + 2 : ℕ) : ℝ) * x := by
        rw [div_lt_iff₀ hpos_k2] at hinv
        linarith
      have hinv_nn : (0 : ℝ) ≤ (((harmonicClass x).1 + 1 : ℕ) : ℝ)⁻¹ := by positivity
      calc
        (((harmonicClass x).1 + 1 : ℕ) : ℝ)⁻¹
          = (((harmonicClass x).1 + 1 : ℕ) : ℝ)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (((harmonicClass x).1 + 1 : ℕ) : ℝ)⁻¹ * ((((harmonicClass x).1 + 2 : ℕ) : ℝ) * x) :=
            mul_le_mul_of_nonneg_left hmul hinv_nn
    exact hstep1.trans (mul_le_mul_of_nonneg_right hratio h0)
  · have hpos_d : (0 : ℝ) < (d : ℝ) := by positivity
    have hle_real : (d : ℝ) ≤ 11 := Nat.cast_le.2 hd11
    have hratio : (12 : ℝ) / 11 ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hpos_d]
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hratio h0

/-- Exact formula for `x ≤ 1 / 12`: `harmonicWeight x = (12 / 11) * x`. -/
theorem harmonicWeight_of_le_twelfth {x : ℝ} (h12 : x ≤ (1 : ℝ) / 12) :
    harmonicWeight x = (12 : ℝ) / 11 * x := by
  have hc : harmonicClass x = 11 := harmonicClass_eq_eleven_iff.2 h12
  simp [harmonicWeight, hc]

private theorem sum_map_le_mul_sum {b : List ℝ} {c : ℝ}
    (hle : ∀ x ∈ b, harmonicWeight x ≤ c * x) :
    (b.map harmonicWeight).sum ≤ c * b.sum := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hle x List.mem_cons_self
    have hxs := ih fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    linarith

private theorem exists_perm_cons_of_mem {α : Type*} {a : α} {l : List α} (ha : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hmem
    · exact ⟨xs, List.Perm.refl _⟩
    · rcases ih hmem with ⟨l', hl'⟩
      exact ⟨x :: l', (hl'.cons x).trans (List.Perm.swap a x l')⟩

/-- **Lee & Lee (1985) exact unit-bin weighting bound for `M = 12`**: every unit-capacity bin `b`
of items in `[0, 1]` has total `harmonicWeight` at most `391 / 231` (`≈ 1.69264 < 1.693`). -/
theorem sum_harmonicWeight_le_of_unitBin {b : List ℝ}
    (hb : ∀ x ∈ b, IsUnitWeight x) (hsum : b.sum ≤ 1) :
    (b.map harmonicWeight).sum ≤ (391 : ℝ) / 231 := by
  by_cases h1 : ∃ x ∈ b, (1 : ℝ) / 2 < x
  · rcases h1 with ⟨x₁, hx₁mem, hx₁⟩
    rcases exists_perm_cons_of_mem hx₁mem with ⟨b₁, hperm₁⟩
    have hb₁_unit : ∀ y ∈ b₁, IsUnitWeight y := fun y hy ↦
      hb y (hperm₁.mem_iff.2 (List.mem_cons_of_mem _ hy))
    have hb₁_sum : b₁.sum < (1 : ℝ) / 2 := by
      have h := hperm₁.sum_eq
      simp only [List.sum_cons] at h
      linarith
    have hb₁_le_half : ∀ y ∈ b₁, y ≤ (1 : ℝ) / 2 := fun y hy ↦ by
      have hy_le : y ≤ b₁.sum := List.single_le_sum (fun z hz ↦ (hb₁_unit z hz).nonneg) y hy
      linarith
    have hfw₁ : (b.map harmonicWeight).sum = 1 + (b₁.map harmonicWeight).sum := by
      rw [(hperm₁.map harmonicWeight).sum_eq, List.map_cons, List.sum_cons,
        harmonicWeight_of_half_lt hx₁]
    rw [hfw₁]
    by_cases h2 : ∃ x ∈ b₁, (1 : ℝ) / 3 < x
    · rcases h2 with ⟨x₂, hx₂mem, hx₂⟩
      rcases exists_perm_cons_of_mem hx₂mem with ⟨b₂, hperm₂⟩
      have hb₂_unit : ∀ y ∈ b₂, IsUnitWeight y := fun y hy ↦
        hb₁_unit y (hperm₂.mem_iff.2 (List.mem_cons_of_mem _ hy))
      have hb₂_sum : b₂.sum < (1 : ℝ) / 6 := by
        have h := hperm₂.sum_eq
        simp only [List.sum_cons] at h
        linarith
      have hb₂_le_sixth : ∀ y ∈ b₂, y ≤ (1 : ℝ) / 6 := fun y hy ↦ by
        have hy_le : y ≤ b₂.sum := List.single_le_sum (fun z hz ↦ (hb₂_unit z hz).nonneg) y hy
        linarith
      have hfw₂ : (b₁.map harmonicWeight).sum = (1 : ℝ) / 2 + (b₂.map harmonicWeight).sum := by
        rw [(hperm₂.map harmonicWeight).sum_eq, List.map_cons, List.sum_cons,
          harmonicWeight_of_third_lt hx₂ (hb₁_le_half x₂ hx₂mem)]
      rw [hfw₂]
      by_cases h6 : ∃ x ∈ b₂, (1 : ℝ) / 7 < x
      · rcases h6 with ⟨x₃, hx₃mem, hx₃⟩
        rcases exists_perm_cons_of_mem hx₃mem with ⟨b₃, hperm₃⟩
        have hb₃_unit : ∀ y ∈ b₃, IsUnitWeight y := fun y hy ↦
          hb₂_unit y (hperm₃.mem_iff.2 (List.mem_cons_of_mem _ hy))
        have hb₃_sum : b₃.sum < (1 : ℝ) / 42 := by
          have h := hperm₃.sum_eq
          simp only [List.sum_cons] at h
          linarith
        have hfw₃ : (b₂.map harmonicWeight).sum = (1 : ℝ) / 6 + (b₃.map harmonicWeight).sum := by
          rw [(hperm₃.map harmonicWeight).sum_eq, List.map_cons, List.sum_cons,
            harmonicWeight_of_seventh_lt hx₃ (hb₂_le_sixth x₃ hx₃mem)]
        rw [hfw₃]
        have hb₃_hw : (b₃.map harmonicWeight).sum ≤ (12 : ℝ) / 11 * b₃.sum := by
          apply sum_map_le_mul_sum
          intro y hy
          have hy_le : y ≤ b₃.sum := List.single_le_sum (fun z hz ↦ (hb₃_unit z hz).nonneg) y hy
          rw [harmonicWeight_of_le_twelfth (by linarith)]
        linarith
      · push Not at h6
        have hb₂_hw : (b₂.map harmonicWeight).sum ≤ (8 : ℝ) / 7 * b₂.sum :=
          sum_map_le_mul_sum fun y hy ↦ by
            have := harmonicWeight_le_ratio_mul (d := 7) (by omega) (by omega)
              (hb₂_unit y hy).nonneg (by norm_num; exact h6 y hy)
            norm_num at this
            exact this
        linarith
    · push Not at h2
      have hb₁_hw : (b₁.map harmonicWeight).sum ≤ (4 : ℝ) / 3 * b₁.sum :=
        sum_map_le_mul_sum fun y hy ↦ by
          have := harmonicWeight_le_ratio_mul (d := 3) (by omega) (by omega)
            (hb₁_unit y hy).nonneg (by norm_num; exact h2 y hy)
          norm_num at this
          exact this
      linarith
  · push Not at h1
    have hb_hw : (b.map harmonicWeight).sum ≤ (3 : ℝ) / 2 * b.sum :=
      sum_map_le_mul_sum fun y hy ↦ by
        have := harmonicWeight_le_ratio_mul (d := 2) (by omega) (by omega)
          (hb y hy).nonneg (by norm_num; exact h1 y hy)
        norm_num at this
        exact this
    linarith

/-- Every closed bin of NEXT-FIT restricted to items of a single `harmonicClass` has
`harmonicWeight` sum at least `1`. -/
theorem one_le_sum_harmonicWeight_of_closed_same_class {c : Fin 12} {b₁ b₂ : List ℝ}
    (hb₁_unit : ∀ x ∈ b₁, IsUnitWeight x)
    (hb₁_cls : ∀ x ∈ b₁, harmonicClass x = c)
    (hb₂_unit : ∀ x ∈ b₂, IsUnitWeight x)
    (hb₂_cls : ∀ x ∈ b₂, harmonicClass x = c)
    (hover : ∃ a ∈ b₂, 1 < b₁.sum + a) :
    1 ≤ (b₁.map harmonicWeight).sum := by
  rcases hover with ⟨a, ha₂, hgt⟩
  by_cases hc : c.1 < 11
  · have ha_le : a ≤ (1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ) :=
      le_inv_of_harmonicClass (hb₂_unit a ha₂).le_one hc (hb₂_cls a ha₂)
    have hb₁_sum_le : b₁.sum ≤ (b₁.length : ℝ) * ((1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ)) := by
      have hle : ∀ x ∈ b₁, x ≤ (1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ) := fun x hx ↦
        le_inv_of_harmonicClass (hb₁_unit x hx).le_one hc (hb₁_cls x hx)
      clear ha_le hgt
      induction b₁ with
      | nil => simp
      | cons x xs ih =>
        simp only [List.sum_cons, List.length_cons]
        have hx := hle x List.mem_cons_self
        have hxs := ih (fun y hy ↦ hb₁_unit y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hb₁_cls y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hle y (List.mem_cons_of_mem _ hy))
        have hr : ((xs.length + 1 : ℕ) : ℝ) * (1 / ((c.1 + 1 : ℕ) : ℝ)) =
            (xs.length : ℝ) * (1 / ((c.1 + 1 : ℕ) : ℝ)) + 1 / ((c.1 + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        linarith
    have hpos : (0 : ℝ) < ((c.1 + 1 : ℕ) : ℝ) := by positivity
    have hlt_nat : c.1 + 1 < b₁.length + 1 := by
      have h1 : (1 : ℝ) < ((b₁.length + 1 : ℕ) : ℝ) / ((c.1 + 1 : ℕ) : ℝ) := by
        have hcomb : (1 : ℝ) < (b₁.length : ℝ) * (1 / ((c.1 + 1 : ℕ) : ℝ)) +
            1 / ((c.1 + 1 : ℕ) : ℝ) := by linarith
        have hr : (b₁.length : ℝ) * (1 / ((c.1 + 1 : ℕ) : ℝ)) + 1 / ((c.1 + 1 : ℕ) : ℝ) =
            ((b₁.length + 1 : ℕ) : ℝ) / ((c.1 + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        linarith
      have h2 : ((c.1 + 1 : ℕ) : ℝ) < ((b₁.length + 1 : ℕ) : ℝ) := (one_lt_div hpos).1 h1
      exact Nat.cast_lt.1 h2
    have hge_nat : c.1 + 1 ≤ b₁.length := by omega
    have hmap : (b₁.map harmonicWeight).sum =
        (b₁.length : ℝ) * ((1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ)) := by
      have hconst : ∀ x ∈ b₁, harmonicWeight x = (1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ) := fun x hx ↦ by
        simp [harmonicWeight, hb₁_cls x hx, hc]
      clear ha_le hgt hb₁_sum_le hlt_nat hge_nat
      induction b₁ with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hconst x List.mem_cons_self, ih (fun y hy ↦ hb₁_unit y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hb₁_cls y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hconst y (List.mem_cons_of_mem _ hy))]
        push_cast
        ring
    rw [hmap, mul_one_div, le_div_iff₀ hpos, one_mul]
    exact Nat.cast_le.2 hge_nat
  · have hc11 : c = 11 := by
      ext
      have := c.2
      omega
    have ha_le : a ≤ (1 : ℝ) / 12 := harmonicClass_eq_eleven_iff.1 (hc11 ▸ hb₂_cls a ha₂)
    have hmap : (b₁.map harmonicWeight).sum = (12 : ℝ) / 11 * b₁.sum := by
      have hconst : ∀ x ∈ b₁, harmonicWeight x = (12 : ℝ) / 11 * x := fun x hx ↦ by
        simp [harmonicWeight, hb₁_cls x hx, hc11]
      clear ha_le hgt
      induction b₁ with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hconst x List.mem_cons_self, ih (fun y hy ↦ hb₁_unit y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hb₁_cls y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hconst y (List.mem_cons_of_mem _ hy))]
        ring
    rw [hmap]
    linarith

/-- For any same-class item list `l`, the number of closed bins of NEXT-FIT is at most
`(l.map harmonicWeight).sum`. -/
theorem nextFitClosedCount_le_sum_harmonicWeight {c : Fin 12} {l : List ℝ}
    (hl : IsUnitWeightList l) (hcls : ∀ x ∈ l, harmonicClass x = c) :
    ((nextFitClosedCount l : ℕ) : ℝ) ≤ (l.map harmonicWeight).sum := by
  have hchain := isChain_overflow_nextFit l
  have hflat : (nextFit l).flatten = l := flatten_nextFit l
  have hmem_unit : ∀ b ∈ nextFit l, ∀ x ∈ b, IsUnitWeight x := fun b hb x hx ↦
    hl.mem (hflat ▸ List.mem_flatten.2 ⟨b, hb, hx⟩)
  have hmem_cls : ∀ b ∈ nextFit l, ∀ x ∈ b, harmonicClass x = c := fun b hb x hx ↦
    hcls x (hflat ▸ List.mem_flatten.2 ⟨b, hb, hx⟩)
  have hsum_eq : (l.map harmonicWeight).sum =
      ((nextFit l).map fun b ↦ (b.map harmonicWeight).sum).sum := by
    conv_lhs => rw [← hflat]
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [nextFitClosedCount, hsum_eq]
  generalize hbins : nextFit l = bins at hchain hmem_unit hmem_cls ⊢
  clear hbins hsum_eq hflat hl hcls l
  induction bins with
  | nil => simp
  | cons b₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.cast_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact List.sum_nonneg fun y hy ↦ by
        rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
        exact harmonicWeight_nonneg (hmem_unit b₁ List.mem_cons_self x hx).nonneg
    | cons b₂ tl =>
      rw [List.isChain_cons_cons] at hchain
      have hb₁_ge : 1 ≤ (b₁.map harmonicWeight).sum :=
        one_le_sum_harmonicWeight_of_closed_same_class
          (hmem_unit b₁ List.mem_cons_self)
          (hmem_cls b₁ List.mem_cons_self)
          (hmem_unit b₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          (hmem_cls b₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          hchain.1
      have htl := ih hchain.2
        (fun b hb ↦ hmem_unit b (List.mem_cons_of_mem _ hb))
        (fun b hb ↦ hmem_cls b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, List.map_cons, List.sum_cons] at htl ⊢
      have hsub : (tl.length + 1 + 1) - 1 = ((tl.length + 1) - 1) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      linarith

/-- Number of closed bins produced by HARMONIC₁₂ on item list `l`. -/
noncomputable def harmonic12ClosedCount (l : List ℝ) : ℕ :=
  ∑ c : Fin 12, nextFitClosedCount (l.filter fun x ↦ harmonicClass x = c)

/-- Number of open bins produced by HARMONIC₁₂ on item list `l`. -/
noncomputable def harmonic12OpenCount (l : List ℝ) : ℕ :=
  ∑ c : Fin 12, nextFitOpenCount (l.filter fun x ↦ harmonicClass x = c)

/-- Total number of bins produced by HARMONIC₁₂ on item list `l`. -/
noncomputable def harmonic12TotalCount (l : List ℝ) : ℕ :=
  ∑ c : Fin 12, (nextFit (l.filter fun x ↦ harmonicClass x = c)).length

private theorem sum_filter_harmonicWeight (l : List ℝ) :
    (∑ c : Fin 12, ((l.filter fun x ↦ harmonicClass x = c).map harmonicWeight).sum) =
      (l.map harmonicWeight).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    have hsplit : ∀ c ∈ (Finset.univ : Finset (Fin 12)),
        (((x :: xs).filter fun y ↦ harmonicClass y = c).map harmonicWeight).sum =
          (if harmonicClass x = c then harmonicWeight x else 0) +
            ((xs.filter fun y ↦ harmonicClass y = c).map harmonicWeight).sum := by
      intro c _
      by_cases hxc : harmonicClass x = c
      · simp [hxc]
      · simp [hxc]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp

/-- **Lemma 2 (Closed-bin form)** (`\label{proof harmonic}`, `main.tex:158-161`, Lee & Lee 1985):
HARMONIC₁₂ produces at most `(391 / 231) * m` closed bins (hence at most `1.693 * m`). -/
theorem lemma_harmonic12_closed_bound {l : List ℝ} {Q : List (List ℝ)} {m : ℕ}
    (hl : IsUnitWeightList l) (hQ : IsRealPacking l Q) (hm : Q.length ≤ m) :
    (harmonic12ClosedCount l : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) := by
  calc
    (harmonic12ClosedCount l : ℝ)
      = ∑ c : Fin 12,
          ((nextFitClosedCount (l.filter fun x ↦ harmonicClass x = c) : ℕ) : ℝ) := by
        simp [harmonic12ClosedCount]
    _ ≤ ∑ c : Fin 12, ((l.filter fun x ↦ harmonicClass x = c).map harmonicWeight).sum := by
        apply Finset.sum_le_sum
        intro c _
        exact nextFitClosedCount_le_sum_harmonicWeight
          (IsUnitWeightList.of_forall fun x hx ↦ hl.mem (List.mem_filter.1 hx).1)
          (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    _ = (l.map harmonicWeight).sum := sum_filter_harmonicWeight l
    _ ≤ (391 : ℝ) / 231 * (Q.length : ℝ) :=
        hQ.sum_map_le_mul_length harmonicWeight
          (fun b hb hsum ↦ sum_harmonicWeight_le_of_unitBin hb hsum) hl
    _ ≤ (391 : ℝ) / 231 * (m : ℝ) := by
        have hm' : (Q.length : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
        linarith

/-- Decimal `1.693 * m` corollary of Lemma 2 for closed bins of HARMONIC₁₂. -/
theorem lemma_harmonic12_closed_bound_decimal {l : List ℝ} {Q : List (List ℝ)} {m : ℕ}
    (hl : IsUnitWeightList l) (hQ : IsRealPacking l Q) (hm : Q.length ≤ m) :
    (harmonic12ClosedCount l : ℝ) ≤ (1693 : ℝ) / 1000 * (m : ℝ) := by
  have h1 := lemma_harmonic12_closed_bound hl hQ hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- **Lemma 2 (Total-bin form, repaired with `+ 12` open bins)** (`\label{proof harmonic}`,
`main.tex:158-161`, Lee & Lee 1985): HARMONIC₁₂ uses at most `(391 / 231) * m + 12` total bins
(and hence at most `1.693 * m + 12` total bins). -/
theorem lemma_harmonic12_total_bound {l : List ℝ} {Q : List (List ℝ)} {m : ℕ}
    (hl : IsUnitWeightList l) (hQ : IsRealPacking l Q) (hm : Q.length ≤ m) :
    (harmonic12TotalCount l : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) + 12 := by
  have hopen : harmonic12OpenCount l ≤ 12 := by
    calc
      harmonic12OpenCount l
        ≤ ∑ _c : Fin 12, 1 := by
          apply Finset.sum_le_sum
          intro c _
          simp only [nextFitOpenCount]
          split_ifs <;> omega
      _ = 12 := by simp
  have htot : harmonic12TotalCount l = harmonic12ClosedCount l + harmonic12OpenCount l := by
    simp only [harmonic12TotalCount, harmonic12ClosedCount, harmonic12OpenCount,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ nextFit_length_eq_closed_add_open _
  have hcl := lemma_harmonic12_closed_bound hl hQ hm
  have hopen' : (harmonic12OpenCount l : ℝ) ≤ 12 := Nat.cast_le.2 hopen
  rw [htot, Nat.cast_add]
  linarith

/-- Counterexample clarifying `main.tex:158-161` (Lemma 2): for *total* (closed + open) bins,
`1.693 * m` bins do not suffice without the `+ 12` open-bin term. Here `8` items of harmonic
classes `5, …, 12` pack into a single optimal bin (`m = 1`), yet HARMONIC₁₂ opens `8 > 1.693`
total bins. -/
theorem harmonic12_total_exceeds_mul_counterexample :
    ∃ l : List ℝ, IsUnitWeightList l ∧ IsRealPacking l [l] ∧
      (1693 : ℝ) / 1000 * 1 < (harmonic12TotalCount l : ℝ) := by
  let l : List ℝ :=
    [(1 : ℝ) / 6 + (1 : ℝ) / 1000,
     (1 : ℝ) / 7 + (1 : ℝ) / 1000,
     (1 : ℝ) / 8 + (1 : ℝ) / 1000,
     (1 : ℝ) / 9 + (1 : ℝ) / 1000,
     (1 : ℝ) / 10 + (1 : ℝ) / 1000,
     (1 : ℝ) / 11 + (1 : ℝ) / 1000,
     (1 : ℝ) / 12 + (1 : ℝ) / 1000,
     (1 : ℝ) / 100]
  refine ⟨l, ?_, ?_, ?_⟩
  · refine IsUnitWeightList.of_forall fun x hx ↦ ?_
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact IsUnitWeight.of_bounds (by norm_num) (by norm_num)
  · refine ⟨by simp, fun b hb ↦ ?_⟩
    rw [List.mem_singleton.1 hb]
    simp only [l, List.sum_cons, List.sum_nil]
    norm_num
  · have hcls : ∀ c ∈ ({4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
        1 ≤ (nextFit (l.filter fun x ↦ harmonicClass x = c)).length := by
      intro c hc
      have hex : ∃ x ∈ l, harmonicClass x = c := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(1 : ℝ) / 6 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 7 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 8 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 9 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 10 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 11 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 12 + 1 / 1000, by simp [l],
            harmonicClass_eq_of_bounds (by decide) (by norm_num) (by norm_num)⟩
        · exact ⟨(1 : ℝ) / 100, by simp [l], harmonicClass_eq_eleven_iff.2 (by norm_num)⟩
      rcases hex with ⟨x, hxl, hxc⟩
      have hne : (l.filter fun y ↦ harmonicClass y = c) ≠ [] := by
        intro hemp
        have : x ∈ l.filter (fun y ↦ harmonicClass y = c) :=
          List.mem_filter.2 ⟨hxl, by simp [hxc]⟩
        rw [hemp] at this
        simp at this
      have hflat := flatten_nextFit (l.filter fun y ↦ harmonicClass y = c)
      cases hnf : nextFit (l.filter fun y ↦ harmonicClass y = c) with
      | nil =>
        simp only [hnf, List.flatten_nil] at hflat
        exact (hne hflat.symm).elim
      | cons _ _ => simp
    have hge8 : 8 ≤ harmonic12TotalCount l := by
      calc
        8 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)).card := by decide
        _ = ∑ _c ∈ ({4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)), 1 := by simp
        _ ≤ ∑ c ∈ ({4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
              (nextFit (l.filter fun x ↦ harmonicClass x = c)).length :=
            Finset.sum_le_sum hcls
        _ ≤ harmonic12TotalCount l :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hge8' : (8 : ℝ) ≤ (harmonic12TotalCount l : ℝ) := Nat.cast_le.2 hge8
    linarith

/-! ### Typed HARMONIC₁₂ analysis (Section 3.2, Corollary 1 / `\label{h1}`) -/

/-- Total closed bins used by typed HARMONIC₁₂ across item types in `S`. -/
noncomputable def typedHarmonic12ClosedCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, harmonic12ClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)

/-- Double-sum expansion of `typedHarmonic12ClosedCount`. -/
theorem typedHarmonic12ClosedCount_eq_sum {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) :
    typedHarmonic12ClosedCount S l =
      ∑ i ∈ S, ∑ c : Fin 12,
        nextFitClosedCount
          (((l.filter fun p ↦ p.1 = i).map Prod.snd).filter fun x ↦ harmonicClass x = c) := by
  simp [typedHarmonic12ClosedCount, harmonic12ClosedCount]

/-- Total open bins used by typed HARMONIC₁₂ across item types in `S`. -/
noncomputable def typedHarmonic12OpenCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, harmonic12OpenCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)

/-- Total bins used by typed HARMONIC₁₂ across item types in `S`. -/
noncomputable def typedHarmonic12TotalCount {τ : Type*} [DecidableEq τ]
    (S : Finset τ) (l : List (τ × ℝ)) : ℕ :=
  ∑ i ∈ S, harmonic12TotalCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)

private theorem sum_filter_snd_harmonicWeight {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} (hS : ∀ p ∈ l, p.1 ∈ S) :
    (∑ i ∈ S, (((l.filter fun p ↦ p.1 = i).map Prod.snd).map harmonicWeight).sum) =
      ((l.map Prod.snd).map harmonicWeight).sum := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    have hp : p.1 ∈ S := hS p List.mem_cons_self
    have htl := ih fun q hq ↦ hS q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, ← htl]
    have hsplit : ∀ i ∈ S,
        ((((p :: tl).filter fun q ↦ q.1 = i).map Prod.snd).map harmonicWeight).sum =
          (if p.1 = i then harmonicWeight p.2 else 0) +
            (((tl.filter fun q ↦ q.1 = i).map Prod.snd).map harmonicWeight).sum := by
      intro i _
      by_cases hpi : p.1 = i
      · simp [hpi]
      · simp [hpi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [hp]

/-- **Corollary 1** (`\label{h1}`, `main.tex:239-241`): using HARMONIC₁₂ on a typed online bin
packing instance with at most `t` types, at most `(391 / 231) * m ≤ 1.693 * m` closed bins and at
most `12t` open bins are used, giving at most `(391 / 231) * m + 12t ≤ 1.693 * m + 12t` total
bins. -/
theorem corollary_typedHarmonic12_bound {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} {Q : List (List ℝ)} {m t : ℕ}
    (hS : ∀ p ∈ l, p.1 ∈ S) (hSt : S.card ≤ t)
    (hl : IsUnitWeightList (l.map Prod.snd))
    (hQ : IsRealPacking (l.map Prod.snd) Q) (hm : Q.length ≤ m) :
    (typedHarmonic12ClosedCount S l : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) ∧
      typedHarmonic12OpenCount S l ≤ 12 * t ∧
      (typedHarmonic12TotalCount S l : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) + 12 * (t : ℝ) := by
  have hcl : (typedHarmonic12ClosedCount S l : ℝ) ≤ (391 : ℝ) / 231 * (m : ℝ) := by
    calc
      (typedHarmonic12ClosedCount S l : ℝ)
        = ∑ i ∈ S, (harmonic12ClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) : ℝ) := by
          simp [typedHarmonic12ClosedCount]
      _ ≤ ∑ i ∈ S, (((l.filter fun p ↦ p.1 = i).map Prod.snd).map harmonicWeight).sum := by
          apply Finset.sum_le_sum
          intro i _
          have hli : IsUnitWeightList ((l.filter fun p ↦ p.1 = i).map Prod.snd) :=
            IsUnitWeightList.of_forall fun x hx ↦ by
              rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
              exact hl.mem (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
          calc
            (harmonic12ClosedCount ((l.filter fun p ↦ p.1 = i).map Prod.snd) : ℝ)
              = ∑ c : Fin 12,
                  ((nextFitClosedCount
                    (((l.filter fun p ↦ p.1 = i).map Prod.snd).filter
                      fun x ↦ harmonicClass x = c) : ℕ) : ℝ) := by
                simp [harmonic12ClosedCount]
            _ ≤ ∑ c : Fin 12,
                  ((((l.filter fun p ↦ p.1 = i).map Prod.snd).filter
                    fun x ↦ harmonicClass x = c).map harmonicWeight).sum := by
                apply Finset.sum_le_sum
                intro c _
                exact nextFitClosedCount_le_sum_harmonicWeight
                  (IsUnitWeightList.of_forall fun x hx ↦ hli.mem (List.mem_filter.1 hx).1)
                  (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
            _ = (((l.filter fun p ↦ p.1 = i).map Prod.snd).map harmonicWeight).sum :=
                sum_filter_harmonicWeight _
      _ = ((l.map Prod.snd).map harmonicWeight).sum := sum_filter_snd_harmonicWeight hS
      _ ≤ (391 : ℝ) / 231 * (Q.length : ℝ) :=
          hQ.sum_map_le_mul_length harmonicWeight
            (fun b hb hsum ↦ sum_harmonicWeight_le_of_unitBin hb hsum) hl
      _ ≤ (391 : ℝ) / 231 * (m : ℝ) := by
          have hm' : (Q.length : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
          linarith
  have hop : typedHarmonic12OpenCount S l ≤ 12 * t := by
    calc
      typedHarmonic12OpenCount S l
        ≤ ∑ _i ∈ S, 12 := by
          apply Finset.sum_le_sum
          intro i _
          calc
            harmonic12OpenCount ((l.filter fun p ↦ p.1 = i).map Prod.snd)
              ≤ ∑ _c : Fin 12, 1 := by
                apply Finset.sum_le_sum
                intro c _
                simp only [nextFitOpenCount]
                split_ifs <;> omega
            _ = 12 := by simp
      _ = S.card * 12 := by simp
      _ ≤ 12 * t := by omega
  have htot : typedHarmonic12TotalCount S l =
      typedHarmonic12ClosedCount S l + typedHarmonic12OpenCount S l := by
    simp only [typedHarmonic12TotalCount, typedHarmonic12ClosedCount, typedHarmonic12OpenCount,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [harmonic12TotalCount, harmonic12ClosedCount, harmonic12OpenCount,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ nextFit_length_eq_closed_add_open _
  have hop' : (typedHarmonic12OpenCount S l : ℝ) ≤ 12 * (t : ℝ) := by
    exact_mod_cast hop
  refine ⟨hcl, hop, ?_⟩
  rw [htot, Nat.cast_add]
  linarith

/-- Decimal `1.693 * m + 12 * t` form of Corollary 1 (`\label{h1}`, `main.tex:239-241`). -/
theorem corollary_typedHarmonic12_bound_decimal {τ : Type*} [DecidableEq τ]
    {S : Finset τ} {l : List (τ × ℝ)} {Q : List (List ℝ)} {m t : ℕ}
    (hS : ∀ p ∈ l, p.1 ∈ S) (hSt : S.card ≤ t)
    (hl : IsUnitWeightList (l.map Prod.snd))
    (hQ : IsRealPacking (l.map Prod.snd) Q) (hm : Q.length ≤ m) :
    (typedHarmonic12ClosedCount S l : ℝ) ≤ (1693 : ℝ) / 1000 * (m : ℝ) ∧
      typedHarmonic12OpenCount S l ≤ 12 * t ∧
      (typedHarmonic12TotalCount S l : ℝ) ≤ (1693 : ℝ) / 1000 * (m : ℝ) + 12 * (t : ℝ) := by
  have h := corollary_typedHarmonic12_bound hS hSt hl hQ hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨by linarith [h.1], h.2.1, by linarith [h.2.2]⟩

end Papers.arxiv_2012_15056
