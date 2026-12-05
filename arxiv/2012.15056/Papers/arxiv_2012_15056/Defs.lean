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

public import CslibFrontier.Algorithms.Lean.BinPacking.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Weighted Edge Coloring of Graphs

This module establishes the core mathematical definitions for our Lean 4 formalization of
Debarsho Sannyasi, *"Improved Approximation Algorithms for Weighted Edge Coloring of Graphs"*
(`arXiv:2012.15056`), building directly on `Mathlib.Combinatorics.SimpleGraph`,
`PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`, and
`CslibFrontier.Algorithms.Lean.BinPacking.Basic`.

## Main definitions

- `Papers.arxiv_2012_15056.IsUnitWeight`, `Papers.arxiv_2012_15056.IsUnitEdgeWeight`:
  unit-interval `[0, 1]` item and edge weight predicates.
- `Papers.arxiv_2012_15056.CanPackInBins`, `Papers.arxiv_2012_15056.IsRealPacking`,
  `Papers.arxiv_2012_15056.minBins`: real-valued unit-capacity bin packing and optimal bin count,
  with a scaling bridge to `Cslib.Algorithms.Lean.BinPacking.IsPacking`.
- `Papers.arxiv_2012_15056.incidentEdges`, `Papers.arxiv_2012_15056.IsProperWeightedColoring`,
  `Papers.arxiv_2012_15056.HasVertexBinBound`, `Papers.arxiv_2012_15056.HasMaxSimpleDegree`:
  weighted edge coloring on undirected multigraphs (`Combinatorics.Multigraph`, Definition 1).
- `Papers.arxiv_2012_15056.ColorStatus`: open, closed, and empty color statuses (Definition 2).
- `Papers.arxiv_2012_15056.IsProperSimpleWeightedColoring`,
  `Papers.arxiv_2012_15056.HasSimpleVertexBinBound`,
  `Papers.arxiv_2012_15056.simpleCycleEdgeSets`, `Papers.arxiv_2012_15056.cyclesContaining`,
  `Papers.arxiv_2012_15056.HasMaxCyclesPerEdge`,
  `Papers.arxiv_2012_15056.HasEdgeDisjointCycles`: weighted edge coloring and cycle-overlap
  bounds on simple graphs (`SimpleGraph`).
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u v

/-! ### Unit-interval weights and real-valued bin packing -/

/-- A weight `x : ℝ` is a valid bin-packing / edge weight if `0 ≤ x ≤ 1`. -/
def IsUnitWeight (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1

/-- Lower bound `0 ≤ x` from `IsUnitWeight x`. -/
theorem IsUnitWeight.nonneg {x : ℝ} (h : IsUnitWeight x) : 0 ≤ x := h.1

/-- Upper bound `x ≤ 1` from `IsUnitWeight x`. -/
theorem IsUnitWeight.le_one {x : ℝ} (h : IsUnitWeight x) : x ≤ 1 := h.2

/-- Construct `IsUnitWeight x` from `0 ≤ x` and `x ≤ 1`. -/
theorem IsUnitWeight.of_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : IsUnitWeight x := ⟨h0, h1⟩

/-- Every item in a list has weight in `[0, 1]`. -/
def IsUnitWeightList (l : List ℝ) : Prop :=
  ∀ x ∈ l, IsUnitWeight x

/-- Extract `IsUnitWeight x` for any member `x ∈ l` of a unit-weight list. -/
theorem IsUnitWeightList.mem {l : List ℝ} (h : IsUnitWeightList l) {x : ℝ} (hx : x ∈ l) :
    IsUnitWeight x := h x hx

/-- Construct `IsUnitWeightList l` pointwise. -/
theorem IsUnitWeightList.of_forall {l : List ℝ} (h : ∀ x ∈ l, IsUnitWeight x) :
    IsUnitWeightList l := h

/-- Every edge of a graph has weight in `[0, 1]`. -/
def IsUnitEdgeWeight {E : Type*} (w : E → ℝ) : Prop :=
  ∀ e : E, IsUnitWeight (w e)

/-- Extract `IsUnitWeight (w e)` from `IsUnitEdgeWeight w`. -/
theorem IsUnitEdgeWeight.apply {E : Type*} {w : E → ℝ} (h : IsUnitEdgeWeight w) (e : E) :
    IsUnitWeight (w e) := h e

/-- Construct `IsUnitEdgeWeight w` pointwise. -/
theorem IsUnitEdgeWeight.of_forall {E : Type*} {w : E → ℝ} (h : ∀ e, IsUnitWeight (w e)) :
    IsUnitEdgeWeight w := h

/-- A finite set of items `s` with weights `w` can be packed into at most `k` unit-sized bins
if there is an assignment `b : ι → ℕ` sending every `x ∈ s` into `{0, …, k - 1}` such that each
bin has total weight at most `1`. -/
def CanPackInBins {ι : Type*} (s : Finset ι) (w : ι → ℝ) (k : ℕ) : Prop := by
  classical
  exact ∃ b : ι → ℕ, (∀ x ∈ s, b x < k) ∧
    ∀ c < k, ∑ x ∈ s.filter (fun x ↦ b x = c), w x ≤ 1

/-- Unpacking characterization of `CanPackInBins`. -/
theorem canPackInBins_iff {ι : Type*} {s : Finset ι} {w : ι → ℝ} {k : ℕ} :
    CanPackInBins s w k ↔
      ∃ b : ι → ℕ, (∀ x ∈ s, b x < k) ∧
        ∀ c < k, ∑ x ∈ s.filter (fun x ↦ b x = c), w x ≤ 1 := by
  classical
  simp only [CanPackInBins]

/-- A real-valued bin packing of an item list `l : List ℝ` into unit-capacity bins: the flattened
bins are a permutation of `l`, and every bin has sum at most `1`. -/
structure IsRealPacking (l : List ℝ) (bins : List (List ℝ)) : Prop where
  /-- The bins hold the exact multiset of items of `l`. -/
  perm : bins.flatten.Perm l
  /-- Every bin has total weight at most `1`. -/
  sum_le : ∀ b ∈ bins, b.sum ≤ 1

/-- Any `Cslib.Algorithms.Lean.BinPacking.IsPacking` of integer items of capacity `C > 0` scales
to a unit-capacity `IsRealPacking`. -/
theorem isRealPacking_of_cslibIsPacking {C : ℕ} (hC : 0 < C) {l : List ℕ} {bins : List (List ℕ)}
    (h : Cslib.Algorithms.Lean.BinPacking.IsPacking C l bins) :
    IsRealPacking (l.map fun a : ℕ ↦ (a : ℝ) / (C : ℝ))
      (bins.map fun b : List ℕ ↦ b.map fun a : ℕ ↦ (a : ℝ) / (C : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [← List.map_flatten]
    exact h.perm.map _
  · intro b hb
    rcases List.mem_map.1 hb with ⟨b₀, hb₀, rfl⟩
    have hsum : (b₀.map fun a : ℕ ↦ (a : ℝ) / (C : ℝ)).sum = (b₀.sum : ℝ) / (C : ℝ) := by
      clear hb hb₀
      induction b₀ with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]
    rw [hsum]
    have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.2 hC
    rw [div_le_one hCpos]
    exact Nat.cast_le.2 (h.sum_le b₀ hb₀)

/-- Volume bound for `IsRealPacking`: the total weight of `l` is at most the number of bins. -/
theorem IsRealPacking.sum_le_length {l : List ℝ} {bins : List (List ℝ)}
    (h : IsRealPacking l bins) : l.sum ≤ (bins.length : ℝ) := by
  have h1 : l.sum = (bins.map List.sum).sum := by
    rw [← h.perm.sum_eq, List.sum_flatten]
  rw [h1]
  have hle : ∀ b ∈ bins, b.sum ≤ 1 := h.sum_le
  clear h h1
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hb : b.sum ≤ 1 := hle b List.mem_cons_self
    have hbs : (bs.map List.sum).sum ≤ (bs.length : ℝ) :=
      ih fun c hc ↦ hle c (List.mem_cons_of_mem _ hc)
    linarith

/-- Weighted volume bound for `IsRealPacking`: if every unit bin has `f`-weight at most `K`, then
the total `f`-weight of `l` is at most `K * bins.length`. -/
theorem IsRealPacking.sum_map_le_mul_length {l : List ℝ} {bins : List (List ℝ)}
    (h : IsRealPacking l bins) (f : ℝ → ℝ) {K : ℝ}
    (hK : ∀ b : List ℝ, (∀ x ∈ b, IsUnitWeight x) → b.sum ≤ 1 → (b.map f).sum ≤ K)
    (hl : IsUnitWeightList l) :
    (l.map f).sum ≤ K * (bins.length : ℝ) := by
  have h1 : (l.map f).sum = (bins.map fun b ↦ (b.map f).sum).sum := by
    rw [← (h.perm.map f).sum_eq, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [h1]
  have hmem : ∀ b ∈ bins, (∀ x ∈ b, IsUnitWeight x) ∧ b.sum ≤ 1 := by
    intro b hb
    refine ⟨fun x hx ↦ hl x (h.perm.mem_iff.1 (List.mem_flatten.2 ⟨b, hb, hx⟩)), h.sum_le b hb⟩
  clear h h1 hl
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hb : (b.map f).sum ≤ K := by
      have hm := hmem b List.mem_cons_self
      exact hK b hm.1 hm.2
    have hbs : (bs.map fun c ↦ (c.map f).sum).sum ≤ K * (bs.length : ℝ) :=
      ih fun c hc ↦ hmem c (List.mem_cons_of_mem _ hc)
    linarith

/-- Any packing of a nonempty list has at least one bin. -/
theorem IsRealPacking.length_pos {l : List ℝ} {bins : List (List ℝ)}
    (h : IsRealPacking l bins) (hl : l ≠ []) : 0 < bins.length := by
  cases bins with
  | nil =>
    have := h.perm.nil_eq
    exact (hl this.symm).elim
  | cons _ _ => simp

private theorem sum_map_toList_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : (s.toList : Multiset ι) = s.val := Finset.coe_toList s
  rw [Finset.sum_eq_multiset_sum, ← h, Multiset.map_coe, Multiset.sum_coe]

/-- Monotonicity of `CanPackInBins` in the bin count. -/
theorem CanPackInBins.mono_bins {ι : Type*} {s : Finset ι} {w : ι → ℝ} {k₁ k₂ : ℕ}
    (h : CanPackInBins s w k₁) (hk : k₁ ≤ k₂) : CanPackInBins s w k₂ := by
  classical
  rcases h with ⟨b, hb, hsum⟩
  refine ⟨b, fun x hx ↦ lt_of_lt_of_le (hb x hx) hk, fun c hc ↦ ?_⟩
  by_cases hc₁ : c < k₁
  · exact hsum c hc₁
  · have hemp : s.filter (fun x ↦ b x = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hbc
      have := hb x hx
      omega
    rw [hemp, Finset.sum_empty]
    norm_num

/-- Monotonicity of `CanPackInBins` under shrinking the item set (when weights are nonnegative). -/
theorem CanPackInBins.mono_subset {ι : Type*} {s₁ s₂ : Finset ι} {w : ι → ℝ} {k : ℕ}
    (h : CanPackInBins s₂ w k) (hsub : s₁ ⊆ s₂) (hw : ∀ x ∈ s₂, 0 ≤ w x) :
    CanPackInBins s₁ w k := by
  classical
  rcases h with ⟨b, hb, hsum⟩
  refine ⟨b, fun x hx ↦ hb x (hsub hx), fun c hc ↦ ?_⟩
  calc
    ∑ x ∈ s₁.filter (fun x ↦ b x = c), w x
      ≤ ∑ x ∈ s₂.filter (fun x ↦ b x = c), w x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset_filter _ hsub
        · intro x hx _
          exact hw x (Finset.mem_of_mem_filter x hx)
    _ ≤ 1 := hsum c hc

/-- Volume bound for `CanPackInBins`: total weight is at most `k`. -/
theorem CanPackInBins.sum_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} {k : ℕ}
    (h : CanPackInBins s w k) : ∑ x ∈ s, w x ≤ (k : ℝ) := by
  classical
  rcases h with ⟨b, hb, hsum⟩
  have hpart : ∑ x ∈ s, w x = ∑ c ∈ Finset.range k, ∑ x ∈ s.filter (fun x ↦ b x = c), w x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.range k)]
    intro x hx
    exact Finset.mem_range.2 (hb x hx)
  rw [hpart]
  calc
    ∑ c ∈ Finset.range k, ∑ x ∈ s.filter (fun x ↦ b x = c), w x
      ≤ ∑ _c ∈ Finset.range k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro c hc
        exact hsum c (Finset.mem_range.1 hc)
    _ = (k : ℝ) := by simp

/-- Weighted volume bound for `CanPackInBins`: if every unit bin has `f`-weight at most `K`, then
the total `f`-weight over `s` is at most `K * k`. -/
theorem CanPackInBins.sum_comp_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} {k : ℕ}
    (h : CanPackInBins s w k) (f : ℝ → ℝ) {K : ℝ}
    (hK : ∀ b : List ℝ, (∀ x ∈ b, IsUnitWeight x) → b.sum ≤ 1 → (b.map f).sum ≤ K)
    (hw : ∀ x ∈ s, IsUnitWeight (w x)) :
    ∑ x ∈ s, f (w x) ≤ K * (k : ℝ) := by
  classical
  rcases h with ⟨b, hb, hsum⟩
  have hpart :
      ∑ x ∈ s, f (w x) = ∑ c ∈ Finset.range k, ∑ x ∈ s.filter (fun x ↦ b x = c), f (w x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.range k)]
    intro x hx
    exact Finset.mem_range.2 (hb x hx)
  rw [hpart]
  calc
    ∑ c ∈ Finset.range k, ∑ x ∈ s.filter (fun x ↦ b x = c), f (w x)
      ≤ ∑ _c ∈ Finset.range k, K := by
        apply Finset.sum_le_sum
        intro c hc
        set sc := s.filter (fun x ↦ b x = c)
        have hsc_sum : (sc.toList.map w).sum ≤ 1 := by
          rw [sum_map_toList_eq]
          exact hsum c (Finset.mem_range.1 hc)
        have hsc_unit : ∀ y ∈ sc.toList.map w, IsUnitWeight y := by
          intro y hy
          rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
          exact hw x (Finset.mem_of_mem_filter x (Finset.mem_toList.1 hx))
        have hbin := hK (sc.toList.map w) hsc_unit hsc_sum
        rw [List.map_map] at hbin
        simpa [sum_map_toList_eq, Function.comp_def] using hbin
    _ = K * (k : ℝ) := by simp [mul_comm]

/-- A `CanPackInBins` certificate on `s` yields a real list packing `IsRealPacking` of length `k`
for any list `l` whose elements form a permutation of `s.toList`. -/
theorem CanPackInBins.exists_isRealPacking {ι : Type*} {s : Finset ι} {w : ι → ℝ} {k : ℕ}
    (h : CanPackInBins s w k) :
    ∃ bins : List (List ℝ), IsRealPacking (s.toList.map w) bins ∧ bins.length = k := by
  classical
  rcases h with ⟨b, hb, hsum⟩
  let bins : List (List ℝ) :=
    (List.range k).map fun c ↦ (s.filter (fun x ↦ b x = c)).toList.map w
  refine ⟨bins, ⟨?_, ?_⟩, by simp [bins]⟩
  · have hflat : bins.flatten =
        ((List.range k).flatMap fun c ↦ (s.filter (fun x ↦ b x = c)).toList).map w := by
      simp only [bins, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]
    rw [hflat]
    apply List.Perm.map
    rw [List.perm_iff_count]
    intro x
    have hflat_cnt : ∀ l : List ℕ, l.Nodup →
        (l.flatMap fun c ↦ (s.filter (fun y ↦ b y = c)).toList).count x =
          ∑ c ∈ l.toFinset, ((s.filter (fun y ↦ b y = c)).toList).count x := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        have ha : a ∉ tl.toFinset := by simpa using hl.1
        simp only [List.flatMap_cons, List.count_append, List.toFinset_cons,
          Finset.sum_insert ha, ih hl.2]
    rw [hflat_cnt (List.range k) List.nodup_range, List.toFinset_range]
    have hcnt_elem : ∀ c : ℕ, ((s.filter (fun y ↦ b y = c)).toList).count x =
        if x ∈ s ∧ b x = c then 1 else 0 := by
      intro c
      rw [List.Nodup.count (Finset.nodup_toList _)]
      simp only [Finset.mem_toList, Finset.mem_filter]
    simp_rw [hcnt_elem]
    rw [List.Nodup.count (Finset.nodup_toList s)]
    by_cases hx : x ∈ s
    · simp only [hx, true_and, Finset.mem_toList, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range.2 (hb x hx)]
    · simp [hx]
  · intro bin hbin
    rcases List.mem_map.1 hbin with ⟨c, hc, rfl⟩
    rw [sum_map_toList_eq]
    exact hsum c (List.mem_range.1 hc)

/-- A finite set of unit-weighted items can always be packed into `s.card` bins (one per item). -/
theorem canPackInBins_card {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ x ∈ s, w x ≤ 1) : CanPackInBins s w s.card := by
  classical
  let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let b : ι → ℕ := fun x ↦ if hx : x ∈ s then (e ⟨x, hx⟩).1 else 0
  refine ⟨b, fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · simp [b, hx]
  · let x₀ : ↥s := e.symm ⟨c, hc⟩
    have hsub : s.filter (fun x ↦ b x = c) ⊆ {x₀.1} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_singleton]
      have hval : (e ⟨x, hx.1⟩).1 = c := by simpa [b, hx.1] using hx.2
      have heq : e ⟨x, hx.1⟩ = ⟨c, hc⟩ := Fin.ext hval
      have : (⟨x, hx.1⟩ : ↥s) = x₀ := by
        simpa [x₀] using congrArg e.symm heq
      exact congrArg Subtype.val this
    have hfilt : s.filter (fun x ↦ b x = c) = {x₀.1} := by
      refine Finset.Subset.antisymm hsub ?_
      intro x hx
      rw [Finset.mem_singleton.1 hx, Finset.mem_filter]
      refine ⟨x₀.2, ?_⟩
      simp [b, x₀]
    rw [hfilt, Finset.sum_singleton]
    exact hw x₀.1 x₀.2

private theorem exists_perm_cons_of_mem_list {α : Type*} {a : α} {l : List α} (ha : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hmem
    · exact ⟨xs, List.Perm.refl _⟩
    · rcases ih hmem with ⟨l', hl'⟩
      exact ⟨x :: l', (hl'.cons x).trans (List.Perm.swap a x l')⟩

private theorem exists_split_of_perm_map_append {α β : Type*} (w : α → β) :
    ∀ {a b : List β} {l : List α}, (a ++ b).Perm (l.map w) →
      ∃ l₁ l₂ : List α, l.Perm (l₁ ++ l₂) ∧ (l₁.map w).Perm a ∧ (l₂.map w).Perm b
  | [], b, l, h => ⟨[], l, by simp, by simp, h.symm⟩
  | y :: ys, b, l, h => by
    have hymem : y ∈ l.map w := h.mem_iff.1 (by simp)
    rcases List.mem_map.1 hymem with ⟨x, hxl, rfl⟩
    rcases exists_perm_cons_of_mem_list hxl with ⟨l', hl'⟩
    have hsub : (ys ++ b).Perm (l'.map w) := by
      have h1 : (w x :: (ys ++ b)).Perm (w x :: l'.map w) :=
        h.trans (by simpa using hl'.map w)
      exact h1.cons_inv
    rcases exists_split_of_perm_map_append w hsub with ⟨l₁, l₂, hpl', hm₁, hm₂⟩
    refine ⟨x :: l₁, l₂, ?_, ?_, hm₂⟩
    · exact hl'.trans (by simpa using hpl'.cons x)
    · exact hm₁.cons (w x)

private theorem canPackInBins_of_perm_flatten {ι : Type*} [DecidableEq ι] (w : ι → ℝ) :
    ∀ {bins : List (List ℝ)} {l : List ι},
      l.Nodup → bins.flatten.Perm (l.map w) → (∀ bin ∈ bins, bin.sum ≤ 1) →
      CanPackInBins l.toFinset w bins.length
  | [], l, _, hperm, _ => by
    have hnil : l = [] := List.map_eq_nil_iff.1 hperm.nil_eq.symm
    subst hnil
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | hd :: tl, l, hnodup, hperm, hsum => by
    rcases exists_split_of_perm_map_append w hperm with ⟨l₁, l₂, hlperm, hm₁, hm₂⟩
    have hnodup' : (l₁ ++ l₂).Nodup := (hlperm.nodup_iff).1 hnodup
    have hnodup₁ : l₁.Nodup := (List.nodup_append.1 hnodup').1
    have hnodup₂ : l₂.Nodup := (List.nodup_append.1 hnodup').2.1
    have hdisj : ∀ x ∈ l₁, x ∉ l₂ := fun x hx₁ hx₂ ↦
      (List.nodup_append.1 hnodup').2.2 x hx₁ x hx₂ rfl
    have ih := canPackInBins_of_perm_flatten w hnodup₂ hm₂.symm
      (fun b hb ↦ hsum b (List.mem_cons_of_mem _ hb))
    rcases ih with ⟨b₂, hb₂, hsum₂⟩
    let b : ι → ℕ := fun x ↦ if x ∈ l₁ then 0 else b₂ x + 1
    refine ⟨b, fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · have hmem : x ∈ l₁ ∨ x ∈ l₂ := by
        simpa [List.mem_append] using hlperm.mem_iff.1 (List.mem_toFinset.1 hx)
      rcases hmem with hx₁ | hx₂
      · simp [b, hx₁]
      · have hnot₁ : x ∉ l₁ := fun h₁ ↦ hdisj x h₁ hx₂
        have hlt := hb₂ x (List.mem_toFinset.2 hx₂)
        simp only [b, hnot₁, ↓reduceIte, List.length_cons]
        omega
    · cases c with
      | zero =>
        have hfilt : l.toFinset.filter (fun x ↦ b x = 0) = l₁.toFinset := by
          ext x
          simp only [Finset.mem_filter, List.mem_toFinset, b]
          constructor
          · intro ⟨_, hbx⟩
            by_contra hx₁
            simp [hx₁] at hbx
          · intro hx₁
            exact ⟨hlperm.mem_iff.2 (List.mem_append_left _ hx₁), by simp [hx₁]⟩
        rw [hfilt, List.sum_toFinset _ hnodup₁, hm₁.sum_eq]
        exact hsum hd List.mem_cons_self
      | succ c' =>
        have hc' : c' < tl.length := by
          simp only [List.length_cons] at hc
          omega
        have hfilt : l.toFinset.filter (fun x ↦ b x = c' + 1) =
            l₂.toFinset.filter (fun x ↦ b₂ x = c') := by
          ext x
          simp only [Finset.mem_filter, List.mem_toFinset, b]
          constructor
          · intro ⟨hxl, hbx⟩
            have hx₁ : x ∉ l₁ := by
              intro h1
              simp [h1] at hbx
            have hmem : x ∈ l₁ ∨ x ∈ l₂ := by
              simpa [List.mem_append] using hlperm.mem_iff.1 hxl
            refine ⟨hmem.resolve_left hx₁, ?_⟩
            simp only [hx₁, ↓reduceIte] at hbx
            omega
          · intro ⟨hx₂, hbc⟩
            have hx₁ : x ∉ l₁ := fun h1 ↦ hdisj x h1 hx₂
            exact ⟨hlperm.mem_iff.2 (List.mem_append_right _ hx₂), by simp [hx₁, hbc]⟩
        rw [hfilt]
        exact hsum₂ c' hc'

/-- A real list packing of `s.toList.map w` of length `k` yields a `CanPackInBins` certificate. -/
theorem canPackInBins_of_isRealPacking {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {bins : List (List ℝ)} (hpack : IsRealPacking (s.toList.map w) bins) :
    CanPackInBins s w bins.length := by
  classical
  have h := canPackInBins_of_perm_flatten w (Finset.nodup_toList s) hpack.perm hpack.sum_le
  simpa [Finset.toList_toFinset] using h

/-- The minimum number of unit-sized bins needed to pack a finite set of unit-weighted items. -/
noncomputable def minBins {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ x ∈ s, w x ≤ 1) : ℕ := by
  classical
  exact Nat.find (⟨s.card, canPackInBins_card s hw⟩ : ∃ k, CanPackInBins s w k)

/-- `minBins s hw` achieves a valid packing of `s`. -/
theorem canPackInBins_minBins {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ x ∈ s, w x ≤ 1) : CanPackInBins s w (minBins s hw) := by
  classical
  exact Nat.find_spec (⟨s.card, canPackInBins_card s hw⟩ : ∃ k, CanPackInBins s w k)

/-- `minBins s hw` is at most any valid bin count `k`. -/
theorem minBins_le {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ x ∈ s, w x ≤ 1) {k : ℕ} (hk : CanPackInBins s w k) :
    minBins s hw ≤ k := by
  classical
  exact Nat.find_min' (⟨s.card, canPackInBins_card s hw⟩ : ∃ k, CanPackInBins s w k) hk

/-! ### Undirected multigraphs and weighted edge coloring (Definitions 1 & 2) -/

/-- Definition 1 (`main.tex:168-170`): an undirected multigraph is represented by
`Combinatorics.Multigraph V E`, and simplicity is `Combinatorics.Multigraph.IsSimpleMultigraph`
(loopless with at most one edge between any pair of vertices). -/
abbrev UndirectedMultigraph (V : Type u) (E : Type v) :=
  Combinatorics.Multigraph V E

/-- The finite set of edges incident to vertex `v` in a finite-edge multigraph `G`. -/
noncomputable def incidentEdges {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (v : V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e ↦ G.Inc e v)

/-- Membership characterization of `incidentEdges`. -/
theorem mem_incidentEdges {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) {v : V} {e : E} :
    e ∈ incidentEdges G v ↔ G.Inc e v := by
  classical
  simp [incidentEdges]

/-- An edge coloring `col : E → C` of a finite-edge multigraph `G` with edge weights `w` is a
*proper weighted coloring* if for every vertex `v` and every color `c`, the sum of weights of
edges incident to `v` with color `c` is at most `1`. -/
def IsProperWeightedColoring {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) {C : Type*} (col : E → C) : Prop := by
  classical
  exact ∀ (v : V) (c : C),
    ∑ e ∈ (incidentEdges G v).filter (fun e ↦ col e = c), w e ≤ 1

/-- Pointwise characterization of `IsProperWeightedColoring`. -/
theorem isProperWeightedColoring_iff {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) {C : Type*} [DecidableEq C] (col : E → C) :
    IsProperWeightedColoring G w col ↔
      ∀ (v : V) (c : C), ∑ e ∈ (incidentEdges G v).filter (fun e ↦ col e = c), w e ≤ 1 := by
  classical
  simp only [IsProperWeightedColoring]
  constructor <;> intro h v c <;> convert h v c

/-- Every vertex's incident edges in `G` can be packed into at most `m` unit-sized bins
(corresponding to `m := max_{v ∈ V} minBins(v)` in Section 1). -/
def HasVertexBinBound {V : Type u} {E : Type v} [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (m : ℕ) : Prop :=
  ∀ v : V, CanPackInBins (incidentEdges G v) w m

/-- Extract the bin-packing bound at vertex `v` from `HasVertexBinBound`. -/
theorem HasVertexBinBound.at_vertex {V : Type u} {E : Type v} [Fintype E]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {m : ℕ}
    (h : HasVertexBinBound G w m) (v : V) :
    CanPackInBins (incidentEdges G v) w m := h v

/-- Construct `HasVertexBinBound` vertexwise. -/
theorem HasVertexBinBound.of_forall {V : Type u} {E : Type v} [Fintype E]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {m : ℕ}
    (h : ∀ v : V, CanPackInBins (incidentEdges G v) w m) :
    HasVertexBinBound G w m := h

/-- The maximum number of distinct neighbors of any vertex in `G` is at most `t`
(parameter `t` in Section 3). -/
def HasMaxSimpleDegree {V : Type u} {E : Type v} [Fintype V]
    (G : Combinatorics.Multigraph V E) (t : ℕ) : Prop := by
  classical
  exact ∀ v : V, (Finset.univ.filter (fun u ↦ G.Adj v u)).card ≤ t

/-- Pointwise characterization of `HasMaxSimpleDegree`. -/
theorem hasMaxSimpleDegree_iff {V : Type u} {E : Type v} [Fintype V]
    (G : Combinatorics.Multigraph V E) [DecidableRel G.Adj] {t : ℕ} :
    HasMaxSimpleDegree G t ↔ ∀ v : V, (Finset.univ.filter (fun u ↦ G.Adj v u)).card ≤ t := by
  classical
  simp only [HasMaxSimpleDegree]
  constructor <;> intro h v <;> convert h v

/-- Definition 2 (`main.tex:172-177`): status of a palette color at a vertex during online
weighted edge coloring (empty, open, or closed). -/
inductive ColorStatus : Type
  /-- Neither open nor closed: available to become a new open color. -/
  | empty : ColorStatus
  /-- Currently active open color for some neighbor (and harmonic type). -/
  | openColor : ColorStatus
  /-- Previously open and now permanently closed; never reused at this vertex. -/
  | closed : ColorStatus
  deriving DecidableEq, Repr

/-! ### Simple graphs, cycle multiplicity, and offline weighted edge coloring (Section 4.1) -/

/-- A proper weighted edge coloring of a finite simple graph `G : SimpleGraph V` with edge
weights `w : Sym2 V → ℝ` and color assignment `col : Sym2 V → C`. -/
def IsProperSimpleWeightedColoring {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {C : Type*} (col : Sym2 V → C) : Prop := by
  classical
  exact ∀ (v : V) (c : C),
    ∑ e ∈ (G.incidenceFinset v).filter (fun e ↦ col e = c), w e ≤ 1

/-- Pointwise characterization of `IsProperSimpleWeightedColoring`. -/
theorem isProperSimpleWeightedColoring_iff {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {C : Type*} [DecidableEq C]
    (col : Sym2 V → C) :
    IsProperSimpleWeightedColoring G w col ↔
      ∀ (v : V) (c : C), ∑ e ∈ (G.incidenceFinset v).filter (fun e ↦ col e = c), w e ≤ 1 := by
  classical
  simp only [IsProperSimpleWeightedColoring]
  constructor <;> intro h v c <;> convert h v c

/-- Every vertex's incident edges in a finite simple graph `G` can be packed into at most `m`
unit-sized bins. -/
def HasSimpleVertexBinBound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (m : ℕ) : Prop := by
  classical
  exact ∀ v : V, CanPackInBins (G.incidenceFinset v) w m

/-- Pointwise characterization of `HasSimpleVertexBinBound`. -/
theorem hasSimpleVertexBinBound_iff {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {m : ℕ} :
    HasSimpleVertexBinBound G w m ↔ ∀ v : V, CanPackInBins (G.incidenceFinset v) w m := by
  classical
  simp only [HasSimpleVertexBinBound]
  constructor <;> intro h v <;> convert h v

/-- The set of edge-sets of undirected simple cycles in `G`. Two cycle walks determine the same
undirected simple cycle if and only if they have the same edge finset. -/
def simpleCycleEdgeSets {V : Type u} (G : SimpleGraph V) : Set (Finset (Sym2 V)) := by
  classical
  exact { s | ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edges.toFinset = s }

/-- Membership characterization of `simpleCycleEdgeSets`. -/
theorem mem_simpleCycleEdgeSets_iff {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset (Sym2 V)} :
    s ∈ simpleCycleEdgeSets G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edges.toFinset = s := by
  classical
  simp only [simpleCycleEdgeSets, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨v, c, hc, rfl⟩ <;> exact ⟨v, c, hc, by convert rfl⟩

/-- The set of undirected simple cycles of `G` containing edge `e`. -/
def cyclesContaining {V : Type u} (G : SimpleGraph V) (e : Sym2 V) : Set (Finset (Sym2 V)) :=
  { s ∈ simpleCycleEdgeSets G | e ∈ s }

/-- Membership characterization of `cyclesContaining`. -/
theorem mem_cyclesContaining_iff {V : Type u} {G : SimpleGraph V} {e : Sym2 V}
    {s : Finset (Sym2 V)} :
    s ∈ cyclesContaining G e ↔ s ∈ simpleCycleEdgeSets G ∧ e ∈ s :=
  Iff.rfl

/-- Every edge of `G` belongs to at most `y` distinct undirected simple cycles
(parameter `y` in Section 4.1, `main.tex:332`). -/
def HasMaxCyclesPerEdge {V : Type u} (G : SimpleGraph V) (y : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, (cyclesContaining G e).ncard ≤ y

/-- Extract the cycle-count bound on edge `e ∈ G.edgeSet`. -/
theorem HasMaxCyclesPerEdge.le_of_mem {V : Type u} {G : SimpleGraph V} {y : ℕ}
    (h : HasMaxCyclesPerEdge G y) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (cyclesContaining G e).ncard ≤ y := h e he

/-- Construct `HasMaxCyclesPerEdge` edgewise. -/
theorem HasMaxCyclesPerEdge.of_forall {V : Type u} {G : SimpleGraph V} {y : ℕ}
    (h : ∀ e ∈ G.edgeSet, (cyclesContaining G e).ncard ≤ y) :
    HasMaxCyclesPerEdge G y := h

/-- A simple graph has *edge-disjoint cycles* if every edge belongs to at most one simple cycle
(Theorem 2, `main.tex:320-322`). -/
def HasEdgeDisjointCycles {V : Type u} (G : SimpleGraph V) : Prop :=
  HasMaxCyclesPerEdge G 1

/-- `HasEdgeDisjointCycles G` is `HasMaxCyclesPerEdge G 1`. -/
theorem HasEdgeDisjointCycles.hasMaxCyclesPerEdge {V : Type u} {G : SimpleGraph V}
    (h : HasEdgeDisjointCycles G) : HasMaxCyclesPerEdge G 1 := h

/-- Edge-disjoint cycles are equivalent to pairwise disjointness of distinct simple cycle edge
sets (on a finite simple graph). -/
theorem hasEdgeDisjointCycles_iff_pairwise_disjoint {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    HasEdgeDisjointCycles G ↔
      ∀ s₁ ∈ simpleCycleEdgeSets G, ∀ s₂ ∈ simpleCycleEdgeSets G,
        s₁ ≠ s₂ → Disjoint s₁ s₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heG : e ∈ G.edgeSet := by
      rcases hs₁ with ⟨v, c, -, rfl⟩
      exact c.edges_subset_edgeSet (List.mem_toFinset.1 he₁)
    have hcard := h e heG
    have hpair : ({s₁, s₂} : Set (Finset (Sym2 V))) ⊆ cyclesContaining G e := by
      intro s hs
      rcases hs with rfl | rfl
      · exact ⟨hs₁, he₁⟩
      · exact ⟨hs₂, he₂⟩
    have hle : ({s₁, s₂} : Set (Finset (Sym2 V))).ncard ≤ (cyclesContaining G e).ncard :=
      Set.ncard_le_ncard hpair (Set.toFinite _)
    rw [Set.ncard_pair hne] at hle
    omega
  · intro h e _he
    by_contra hgt
    push Not at hgt
    have htwo : 1 < (cyclesContaining G e).ncard := hgt
    rcases (Set.one_lt_ncard (hs := Set.toFinite _)).1 htwo with ⟨s₁, hs₁, s₂, hs₂, hne⟩
    exact Finset.disjoint_left.1 (h s₁ hs₁.1 s₂ hs₂.1 hne) hs₁.2 hs₂.2

/-- A finite simple graph has `HasMaxCyclesPerEdge G 0` if and only if it is acyclic. -/
theorem hasMaxCyclesPerEdge_zero_iff_isAcyclic {V : Type u} [Finite V]
    (G : SimpleGraph V) : HasMaxCyclesPerEdge G 0 ↔ G.IsAcyclic := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro h v c hc
    have hne : c.edges ≠ [] := by
      intro hemp
      have hlen : c.length = 0 := by
        simpa [SimpleGraph.Walk.length_edges] using congrArg List.length hemp
      have := hc.three_le_length
      omega
    rcases List.exists_mem_of_ne_nil c.edges hne with ⟨e, he⟩
    have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet he
    have hmem : c.edges.toFinset ∈ cyclesContaining G e :=
      ⟨⟨v, c, hc, rfl⟩, List.mem_toFinset.2 he⟩
    have hpos : 0 < (cyclesContaining G e).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hmem⟩
    have hle := h e heG
    omega
  · intro h e _he
    have hemp : cyclesContaining G e = ∅ := by
      ext s
      simp only [cyclesContaining, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨v, c, hc, -⟩
      exact (h c hc).elim
    simp [hemp]

end Papers.arxiv_2012_15056
