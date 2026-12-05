module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Multiset

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Partition Families, Conjugation Bijections, and Power-Series Extraction

This module establishes the shared partition statistics, restricted partition families,
Ferrers-diagram conjugation bijections, multiplicity-tuple parametrizations, and analytic
power-series coefficient extraction used across the formalization of `arXiv:2011.07767` under
standard Lean axioms:

- **Partition statistics and subcollections**:
  Defines Dyson's rank `partitionRank`, part multiplicity `partMult`, the second smallest part
  `secondSmallestPart`, consecutive-part families `compactPartitions` ($\mathcal{P}^*(n)$) and
  `intervalPartitions` ($\mathcal{P}_1^*(n)$), largest-part-repeat families
  `largestRepeatPartitions` ($\mathcal{D}_1(n)$) and `doubleLargestPartitions`
  ($\mathcal{D}^*(n)$), the product weight `omegaWeight` ($\omega(\pi)$), the restricted divisor
  count `divisorTwoModFour` ($d_{2,4}(n)$), and the Fokkink--Fokkink--Wang weight `ffwWeight`
  ($\mathrm{FFW}(c, n)$).
- **Conjugation API and bijections**:
  Expresses `p.conjugate.parts` via column-length tail counts over `Multiset.Icc 1 p.largestPart`,
  identifies `p.conjugate.smallestPart = partMult p p.largestPart`, proves the duality between
  `IsIntervalPartition` and `IsLargestRepeatOnly` under conjugation, and deduces both the
  bijection $\mathcal{P}^*(n) \leftrightarrow \mathcal{D}(n)$ (`0 < n`) and the bijection between
  $\{\pi \in \mathcal{P}_1^*(n) : s(\pi) = 2,\, \ell(\pi) \ge 3\}$ and $\mathcal{D}^*(n)$ sending
  $\nu(\ell(\pi) - 1)$ to $s_2(\pi') - s(\pi')$.
- **Multiplicity-tuple parametrization**:
  Constructs `partitionOfTuple` and the equivalence `equivLargestPartEq` between partitions of
  arbitrary positive weight with largest part $L + 1$ and multiplicity tuples
  `{k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}`, together with characterizations of membership in
  `compactPartitions`, `2 ≤ smallestPart`, and `intervalPartitions` with smallest part $2$.
- **Analytic power-series coefficient extraction**:
  Proves `eq_of_tsum_pow_eq_on_Ioo`, extracting termwise coefficient equality `A n = B n` from
  equality of convergent complex power series on a real open interval $(0, r)$.

## Main declarations

- `Papers.«arxiv-2011.07767».partitionRank`, `Papers.«arxiv-2011.07767».partMult`,
  `Papers.«arxiv-2011.07767».secondSmallestPart`, `Papers.«arxiv-2011.07767».omegaWeight`,
  `Papers.«arxiv-2011.07767».divisorTwoModFour`, `Papers.«arxiv-2011.07767».ffwWeight`.
- `Papers.«arxiv-2011.07767».compactPartitions`, `Papers.«arxiv-2011.07767».intervalPartitions`,
  `Papers.«arxiv-2011.07767».largestRepeatPartitions`,
  `Papers.«arxiv-2011.07767».doubleLargestPartitions`.
- `Papers.«arxiv-2011.07767».conjugate_conjugate`,
  `Papers.«arxiv-2011.07767».conjugate_parts_eq`,
  `Papers.«arxiv-2011.07767».smallestPart_conjugate`,
  `Papers.«arxiv-2011.07767».mem_distincts_conjugate_iff`,
  `Papers.«arxiv-2011.07767».sum_compactPartitions_eq_sum_distincts`,
  `Papers.«arxiv-2011.07767».mem_doubleLargestPartitions_iff_conjugate`,
  `Papers.«arxiv-2011.07767».secondSmallestPart_conjugate_sub_smallestPart`,
  `Papers.«arxiv-2011.07767».sum_intervalPartitions_two_eq_sum_doubleLargestPartitions`.
- `Papers.«arxiv-2011.07767».ext_partMult`, `Papers.«arxiv-2011.07767».partitionOfTuple`,
  `Papers.«arxiv-2011.07767».equivLargestPartEq`.
- `Papers.«arxiv-2011.07767».eq_of_tsum_pow_eq_on_Ioo`.

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L188–216`, `L242`): partition notations `s(\pi)`, `\ell(\pi)`, `\#(\pi)`,
  `\mathrm{rank}(\pi)`, `\nu_d(\pi)`, `\nu(j)`, `\overline{p}(n)`, `\mathcal{D}(n)`,
  `\mathcal{P}^*(n)`, and `\mathrm{FFW}(c, n)`.
- Section 2 (`L450–458`, eq. `(2.8)`, `L505–507`): `d_{2,4}(n)`, `\omega(\pi)`,
  `\mathcal{D}_1(n)`, `\mathcal{D}^*(n)`, and `s_2(\pi)`.
- Section 6.1 (`L1520`, `L1688–1694`): `\mathcal{P}_1^*(n)` and the conjugation bijection with
  `\mathcal{D}^*(n)`.
-/

public section

namespace Papers.arxiv_2011_07767

open scoped Topology

/-! ### Section 1: Partition Statistics and Restricted Partition Families -/

/-- Dyson's rank `\mathrm{rank}(\pi) = \ell(\pi) - \#(\pi)` of an integer partition `p`. -/
def partitionRank {n : ℕ} (p : n.Partition) : ℤ :=
  (p.largestPart : ℤ) - (p.parts.card : ℤ)

theorem partitionRank_def {n : ℕ} :
    @partitionRank n = fun p ↦ (p.largestPart : ℤ) - (p.parts.card : ℤ) := by
  rfl

@[simp]
theorem partitionRank_apply {n : ℕ} (p : n.Partition) :
    partitionRank p = (p.largestPart : ℤ) - (p.parts.card : ℤ) := by
  rfl

/-- Conjugation negates Dyson's rank of an integer partition. -/
theorem partitionRank_conjugate {n : ℕ} (p : n.Partition) :
    partitionRank p.conjugate = -partitionRank p := by
  rw [partitionRank_apply, partitionRank_apply, Nat.Partition.largestPart_conjugate,
    Nat.Partition.card_conjugate_parts]
  omega

/-- Multiplicity `\nu(j)` of an integer `j` as a part of a partition `p`. -/
def partMult {n : ℕ} (p : n.Partition) (j : ℕ) : ℕ :=
  p.parts.count j

theorem partMult_def {n : ℕ} : @partMult n = fun p j ↦ p.parts.count j := by
  rfl

@[simp]
theorem partMult_apply {n : ℕ} (p : n.Partition) (j : ℕ) :
    partMult p j = p.parts.count j := by
  rfl

theorem partMult_zero {n : ℕ} (p : n.Partition) : partMult p 0 = 0 := by
  simp [Nat.Partition.count_parts_zero]

theorem partMult_pos_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    0 < partMult p j ↔ j ∈ p.parts := by
  simp [Multiset.count_pos]

theorem partMult_eq_zero_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    partMult p j = 0 ↔ j ∉ p.parts := by
  simp [Multiset.count_eq_zero]

theorem partMult_eq_zero_of_gt_largestPart {n : ℕ} {p : n.Partition} {j : ℕ}
    (hj : p.largestPart < j) : partMult p j = 0 := by
  rw [partMult_eq_zero_iff]
  intro hmem
  exact hj.not_ge (Nat.Partition.le_largestPart_of_mem hmem)

/-- Weighted multiplicity sum `\sum_{i=1}^m i \nu(i) = n` whenever `\ell(\pi) \le m`. -/
theorem sum_mul_partMult_Icc {n m : ℕ} (p : n.Partition) (hm : p.largestPart ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, i * partMult p i = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 m := by
    intro a ha
    have hamem := Multiset.mem_toFinset.mp ha
    exact Finset.mem_Icc.mpr
      ⟨p.parts_pos hamem, (Nat.Partition.le_largestPart_of_mem hamem).trans hm⟩
  have hsum : ∑ i ∈ p.parts.toFinset, i * p.parts.count i = n := by
    calc ∑ i ∈ p.parts.toFinset, i * p.parts.count i
        = ∑ i ∈ p.parts.toFinset, p.parts.count i • i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Nat.mul_comm]
      _ = (p.parts.map id).sum := (Finset.sum_multiset_map_count p.parts id).symm
      _ = n := by simp [p.parts_sum]
  simp only [partMult_apply]
  refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm.trans hsum
  rw [Multiset.mem_toFinset] at hi
  simp [Multiset.count_eq_zero.mpr hi]

/-- Total multiplicity sum `\sum_{i=1}^m \nu(i) = \#(\pi)` whenever `\ell(\pi) \le m`. -/
theorem sum_partMult_Icc {n m : ℕ} (p : n.Partition) (hm : p.largestPart ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, partMult p i = p.parts.card := by
  simp only [partMult_apply]
  refine Multiset.sum_count_eq_card fun a ha ↦ ?_
  exact Finset.mem_Icc.mpr ⟨p.parts_pos ha, (Nat.Partition.le_largestPart_of_mem ha).trans hm⟩

/-- The second smallest part `s_2(\pi)` of a partition `p`, defined as the smallest part remaining
after erasing one copy of `p.smallestPart` (and `0` if fewer than two parts exist). -/
def secondSmallestPart {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.erase p.smallestPart).toFinset.min.getD 0

theorem secondSmallestPart_def {n : ℕ} (p : n.Partition) :
    secondSmallestPart p = (p.parts.erase p.smallestPart).toFinset.min.getD 0 := by
  rfl

@[simp]
theorem secondSmallestPart_zero (p : Nat.Partition 0) : secondSmallestPart p = 0 := by
  simp [secondSmallestPart_def]
  rfl

private theorem secondSmallestPart_eq_min' {n : ℕ} {p : n.Partition}
    (hne : (p.parts.erase p.smallestPart).toFinset.Nonempty) :
    secondSmallestPart p = (p.parts.erase p.smallestPart).toFinset.min' hne := by
  rw [secondSmallestPart_def, ← Finset.coe_min' hne]
  rfl

/-- Characterization of `secondSmallestPart p = m` for positive `m`. -/
theorem secondSmallestPart_eq_iff {n m : ℕ} (hm : 0 < m) {p : n.Partition} :
    secondSmallestPart p = m ↔
      m ∈ p.parts.erase p.smallestPart ∧ ∀ a ∈ p.parts.erase p.smallestPart, m ≤ a := by
  constructor
  · intro h
    have hne : (p.parts.erase p.smallestPart).toFinset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [secondSmallestPart_def, hempty, Finset.min_empty] at h
      exact hm.ne' h.symm
    rw [secondSmallestPart_eq_min' hne] at h
    subst h
    refine ⟨Multiset.mem_toFinset.mp (Finset.min'_mem _ hne), fun a ha ↦ ?_⟩
    exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr ha)
  · rintro ⟨hmem, hle⟩
    have hne : (p.parts.erase p.smallestPart).toFinset.Nonempty :=
      ⟨m, Multiset.mem_toFinset.mpr hmem⟩
    rw [secondSmallestPart_eq_min' hne]
    exact le_antisymm
      (Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hmem))
      (hle _ (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)))

/-- When the smallest part occurs with multiplicity `1`, erasing it from the multiset of parts
commutes with passing to the underlying `Finset` of distinct part sizes. -/
theorem secondSmallestPart_eq_of_partMult_smallestPart_eq_one {n : ℕ} {p : n.Partition}
    (h1 : partMult p p.smallestPart = 1) :
    secondSmallestPart p = (p.parts.toFinset.erase p.smallestPart).min.getD 0 := by
  rw [secondSmallestPart_def]
  congr 2
  ext a
  simp only [Multiset.mem_toFinset, Finset.mem_erase]
  by_cases ha : a = p.smallestPart
  · subst ha
    rw [partMult_apply] at h1
    simp [← Multiset.count_pos, Multiset.count_erase_self, h1]
  · simp [Multiset.mem_erase_of_ne ha, ha]

/-- When `partMult p p.smallestPart = 1` and `2 ≤ p.parts.card`, `p.smallestPart` is strictly less
than `secondSmallestPart p`. -/
theorem smallestPart_lt_secondSmallestPart {n : ℕ} {p : n.Partition}
    (h1 : partMult p p.smallestPart = 1) (hcard : 2 ≤ p.parts.card) :
    p.smallestPart < secondSmallestPart p := by
  have hn : 0 < n := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
    exact (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  have hsmem : p.smallestPart ∈ p.parts := Nat.Partition.smallestPart_mem_parts hn p
  have herase_card : 0 < (p.parts.erase p.smallestPart).card := by
    simp only [Multiset.card_erase_of_mem hsmem, Nat.pred_eq_sub_one]
    omega
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp herase_card
  have hne : (p.parts.erase p.smallestPart).toFinset.Nonempty :=
    ⟨b, Multiset.mem_toFinset.mpr hb⟩
  rw [secondSmallestPart_eq_min' hne]
  set m := (p.parts.erase p.smallestPart).toFinset.min' hne
  have hm_erase : m ∈ p.parts.erase p.smallestPart :=
    Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_mem : m ∈ p.parts := Multiset.mem_of_mem_erase hm_erase
  have hle : p.smallestPart ≤ m := Nat.Partition.smallestPart_le_of_mem hm_mem
  have hne_sm : m ≠ p.smallestPart := by
    intro heq
    rw [heq, ← Multiset.count_pos, Multiset.count_erase_self] at hm_erase
    rw [partMult_apply] at h1
    omega
  omega

/-- Predicate for compact partitions `\mathcal{P}^*(n)`: partitions into consecutive integers with
smallest part `1`. -/
def IsCompactPartition {n : ℕ} (p : n.Partition) : Prop :=
  1 ∈ p.parts ∧ ∀ i, 1 ≤ i → i ≤ p.largestPart → i ∈ p.parts

theorem isCompactPartition_def {n : ℕ} :
    @IsCompactPartition n =
      fun p ↦ 1 ∈ p.parts ∧ ∀ i, 1 ≤ i → i ≤ p.largestPart → i ∈ p.parts := by
  rfl

@[simp]
theorem isCompactPartition_iff {n : ℕ} {p : n.Partition} :
    IsCompactPartition p ↔ 1 ∈ p.parts ∧ ∀ i, 1 ≤ i → i ≤ p.largestPart → i ∈ p.parts := by
  rfl

/-- Decidability of `IsCompactPartition`. -/
instance instDecidableIsCompactPartition {n : ℕ} (p : n.Partition) :
    Decidable (IsCompactPartition p) :=
  decidable_of_iff (0 < n ∧ p.parts.toFinset = Finset.Icc 1 p.largestPart) <| by
    rw [isCompactPartition_iff]
    constructor
    · rintro ⟨hn, heq⟩
      have hL : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos hn p
      refine ⟨?_, fun i hi1 hi2 ↦ ?_⟩
      · rw [← Multiset.mem_toFinset, heq, Finset.mem_Icc]
        exact ⟨le_rfl, hL⟩
      · rw [← Multiset.mem_toFinset, heq, Finset.mem_Icc]
        exact ⟨hi1, hi2⟩
    · rintro ⟨h1, hall⟩
      refine ⟨(p.parts_pos h1).trans_le (p.le_of_mem_parts h1), ?_⟩
      ext a
      simp only [Multiset.mem_toFinset, Finset.mem_Icc]
      exact ⟨fun ha ↦ ⟨p.parts_pos ha, Nat.Partition.le_largestPart_of_mem ha⟩,
        fun ⟨ha1, ha2⟩ ↦ hall a ha1 ha2⟩

/-- The finite set `\mathcal{P}^*(n)` of partitions of `n` into consecutive integers with smallest
part `1`. -/
def compactPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsCompactPartition

theorem compactPartitions_def (n : ℕ) :
    compactPartitions n = Finset.univ.filter IsCompactPartition := by
  rfl

@[simp]
theorem mem_compactPartitions {n : ℕ} {p : n.Partition} :
    p ∈ compactPartitions n ↔ IsCompactPartition p := by
  simp [compactPartitions_def]

@[simp]
theorem compactPartitions_zero : compactPartitions 0 = ∅ := by
  ext p
  simp only [mem_compactPartitions, isCompactPartition_iff, Finset.notMem_empty, iff_false,
    not_and]
  intro h1
  have := p.le_of_mem_parts h1
  omega

theorem pos_of_mem_compactPartitions {n : ℕ} {p : n.Partition} (hp : p ∈ compactPartitions n) :
    0 < n := by
  rw [mem_compactPartitions, isCompactPartition_iff] at hp
  exact (p.parts_pos hp.1).trans_le (p.le_of_mem_parts hp.1)

theorem smallestPart_eq_one_of_mem_compactPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ compactPartitions n) : p.smallestPart = 1 := by
  rw [mem_compactPartitions, isCompactPartition_iff] at hp
  rw [Nat.Partition.smallestPart_eq_iff Nat.one_pos]
  exact ⟨hp.1, fun a ha ↦ p.parts_pos ha⟩

theorem parts_toFinset_eq_Icc_of_mem_compactPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ compactPartitions n) : p.parts.toFinset = Finset.Icc 1 p.largestPart := by
  rw [mem_compactPartitions, isCompactPartition_iff] at hp
  ext a
  simp only [Multiset.mem_toFinset, Finset.mem_Icc]
  exact ⟨fun ha ↦ ⟨p.parts_pos ha, Nat.Partition.le_largestPart_of_mem ha⟩,
    fun ⟨h1, h2⟩ ↦ hp.2 a h1 h2⟩

theorem mem_compactPartitions_iff_parts_toFinset_eq_Icc {n : ℕ} (hn : 0 < n) {p : n.Partition} :
    p ∈ compactPartitions n ↔ p.parts.toFinset = Finset.Icc 1 p.largestPart := by
  constructor
  · exact parts_toFinset_eq_Icc_of_mem_compactPartitions
  · intro heq
    have hL : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos hn p
    rw [mem_compactPartitions, isCompactPartition_iff]
    refine ⟨?_, fun i h1 hi ↦ ?_⟩
    · rw [← Multiset.mem_toFinset, heq, Finset.mem_Icc]
      exact ⟨le_rfl, hL⟩
    · rw [← Multiset.mem_toFinset, heq, Finset.mem_Icc]
      exact ⟨h1, hi⟩

/-- Every compact partition `p ∈ compactPartitions n` has `numDistinctParts = largestPart`. -/
theorem numDistinctParts_eq_largestPart_of_mem_compactPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ compactPartitions n) : p.numDistinctParts = p.largestPart := by
  rw [Nat.Partition.numDistinctParts_def, parts_toFinset_eq_Icc_of_mem_compactPartitions hp,
    Nat.card_Icc]
  omega

/-- Predicate for interval partitions `\mathcal{P}_1^*(n)`: partitions in which every integer
between the smallest and largest parts also occurs as a part. -/
def IsIntervalPartition {n : ℕ} (p : n.Partition) : Prop :=
  ∀ i, p.smallestPart ≤ i → i ≤ p.largestPart → i ∈ p.parts

theorem isIntervalPartition_def {n : ℕ} :
    @IsIntervalPartition n =
      fun p ↦ ∀ i, p.smallestPart ≤ i → i ≤ p.largestPart → i ∈ p.parts := by
  rfl

@[simp]
theorem isIntervalPartition_iff {n : ℕ} {p : n.Partition} :
    IsIntervalPartition p ↔ ∀ i, p.smallestPart ≤ i → i ≤ p.largestPart → i ∈ p.parts := by
  rfl

/-- Decidability of `IsIntervalPartition`. -/
instance instDecidableIsIntervalPartition {n : ℕ} (p : n.Partition) :
    Decidable (IsIntervalPartition p) :=
  decidable_of_iff
    (∀ i ∈ Multiset.Icc p.smallestPart p.largestPart, 0 < p.parts.count i) <| by
    simp [isIntervalPartition_iff, Multiset.mem_Icc, Multiset.count_pos]

/-- The finite set `\mathcal{P}_1^*(n)` of interval partitions of `n`. -/
def intervalPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsIntervalPartition

theorem intervalPartitions_def (n : ℕ) :
    intervalPartitions n = Finset.univ.filter IsIntervalPartition := by
  rfl

@[simp]
theorem mem_intervalPartitions {n : ℕ} {p : n.Partition} :
    p ∈ intervalPartitions n ↔ IsIntervalPartition p := by
  simp [intervalPartitions_def]

@[simp]
theorem intervalPartitions_zero : intervalPartitions 0 = ∅ := by
  ext p
  simp only [mem_intervalPartitions, isIntervalPartition_iff, Nat.Partition.smallestPart_zero,
    Nat.Partition.largestPart_zero, Finset.notMem_empty, iff_false, not_forall]
  refine ⟨0, le_rfl, le_rfl, fun h0 ↦ ?_⟩
  exact (p.parts_pos h0).ne rfl

/-- Compact partitions are precisely the interval partitions with smallest part `1`. -/
theorem mem_compactPartitions_iff_mem_intervalPartitions {n : ℕ} {p : n.Partition} :
    p ∈ compactPartitions n ↔ p ∈ intervalPartitions n ∧ p.smallestPart = 1 := by
  constructor
  · intro hp
    have hs1 := smallestPart_eq_one_of_mem_compactPartitions hp
    rw [mem_compactPartitions, isCompactPartition_iff] at hp
    rw [mem_intervalPartitions, isIntervalPartition_iff, hs1]
    exact ⟨hp.2, rfl⟩
  · rintro ⟨hp, hs1⟩
    rw [mem_intervalPartitions, isIntervalPartition_iff, hs1] at hp
    have h1 : 1 ∈ p.parts := ((Nat.Partition.smallestPart_eq_iff Nat.one_pos).mp hs1).1
    rw [mem_compactPartitions, isCompactPartition_iff]
    exact ⟨h1, hp⟩

/-- Predicate for `\mathcal{D}_1(n)`: partitions where only the largest part may repeat. -/
def IsLargestRepeatOnly {n : ℕ} (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts, a < p.largestPart → p.parts.count a ≤ 1

theorem isLargestRepeatOnly_def {n : ℕ} :
    @IsLargestRepeatOnly n = fun p ↦ ∀ a ∈ p.parts, a < p.largestPart → p.parts.count a ≤ 1 := by
  rfl

@[simp]
theorem isLargestRepeatOnly_iff {n : ℕ} {p : n.Partition} :
    IsLargestRepeatOnly p ↔ ∀ a ∈ p.parts, a < p.largestPart → p.parts.count a ≤ 1 := by
  rfl

/-- Decidability of `IsLargestRepeatOnly`. -/
instance instDecidableIsLargestRepeatOnly {n : ℕ} (p : n.Partition) :
    Decidable (IsLargestRepeatOnly p) :=
  inferInstanceAs (Decidable (∀ a ∈ p.parts, a < p.largestPart → p.parts.count a ≤ 1))

/-- The finite set `\mathcal{D}_1(n)` of partitions of `n` in which only the largest part may
repeat. -/
def largestRepeatPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsLargestRepeatOnly

theorem largestRepeatPartitions_def (n : ℕ) :
    largestRepeatPartitions n = Finset.univ.filter IsLargestRepeatOnly := by
  rfl

@[simp]
theorem mem_largestRepeatPartitions {n : ℕ} {p : n.Partition} :
    p ∈ largestRepeatPartitions n ↔ IsLargestRepeatOnly p := by
  simp [largestRepeatPartitions_def]

/-- The finite set `\mathcal{D}^*(n)` of partitions in `\mathcal{D}_1(n)` whose largest part has
multiplicity `2` and which have at least `3` parts in total. -/
def doubleLargestPartitions (n : ℕ) : Finset n.Partition :=
  (largestRepeatPartitions n).filter fun p ↦ partMult p p.largestPart = 2 ∧ 3 ≤ p.parts.card

theorem doubleLargestPartitions_def (n : ℕ) :
    doubleLargestPartitions n =
      (largestRepeatPartitions n).filter
        fun p ↦ partMult p p.largestPart = 2 ∧ 3 ≤ p.parts.card := by
  rfl

@[simp]
theorem mem_doubleLargestPartitions {n : ℕ} {p : n.Partition} :
    p ∈ doubleLargestPartitions n ↔
      IsLargestRepeatOnly p ∧ partMult p p.largestPart = 2 ∧ 3 ≤ p.parts.card := by
  simp [doubleLargestPartitions_def]

/-- Every partition in `doubleLargestPartitions n` has `smallestPart < largestPart`. -/
theorem smallestPart_lt_largestPart_of_mem_doubleLargestPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ doubleLargestPartitions n) : p.smallestPart < p.largestPart := by
  rw [mem_doubleLargestPartitions] at hp
  rcases hp with ⟨_, hmult, hcard⟩
  have hle : p.smallestPart ≤ p.largestPart := Nat.Partition.smallestPart_le_largestPart p
  by_contra hnotlt
  have heq : p.smallestPart = p.largestPart := by omega
  have hcard_eq : p.parts.card = partMult p p.largestPart := by
    rw [partMult_apply, ← Multiset.toFinset_sum_count_eq p.parts]
    have hsub : p.parts.toFinset ⊆ {p.largestPart} := by
      intro a ha
      have hamem := Multiset.mem_toFinset.mp ha
      have h1 := Nat.Partition.smallestPart_le_of_mem hamem
      have h2 := Nat.Partition.le_largestPart_of_mem hamem
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.sum_subset hsub]
    · simp
    · intro x _ hx
      exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)
  omega

/-- Every partition in `doubleLargestPartitions n` has smallest-part multiplicity `1`. -/
theorem partMult_smallestPart_eq_one_of_mem_doubleLargestPartitions {n : ℕ} {p : n.Partition}
    (hp : p ∈ doubleLargestPartitions n) : partMult p p.smallestPart = 1 := by
  have hlt := smallestPart_lt_largestPart_of_mem_doubleLargestPartitions hp
  rw [mem_doubleLargestPartitions] at hp
  rcases hp with ⟨hrep, _, hcard⟩
  have hn : 0 < n := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
    exact (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  have hmem : p.smallestPart ∈ p.parts := Nat.Partition.smallestPart_mem_parts hn p
  have hle1 : p.parts.count p.smallestPart ≤ 1 := hrep p.smallestPart hmem hlt
  have hpos : 0 < p.parts.count p.smallestPart := Multiset.count_pos.mpr hmem
  rw [partMult_apply]
  omega

/-- The multiplicative partition weight `\omega(\pi) = \nu(\ell(\pi)) \prod_{i=1}^{\ell(\pi)-1}
(2\nu(i) - 1)`. -/
def omegaWeight {n : ℕ} (p : n.Partition) : ℤ :=
  (partMult p p.largestPart : ℤ) *
    ∏ i ∈ Finset.Icc 1 (p.largestPart - 1), (2 * (partMult p i : ℤ) - 1)

theorem omegaWeight_def {n : ℕ} :
    @omegaWeight n = fun p ↦
      (partMult p p.largestPart : ℤ) *
        ∏ i ∈ Finset.Icc 1 (p.largestPart - 1), (2 * (partMult p i : ℤ) - 1) := by
  rfl

@[simp]
theorem omegaWeight_apply {n : ℕ} (p : n.Partition) :
    omegaWeight p =
      (partMult p p.largestPart : ℤ) *
        ∏ i ∈ Finset.Icc 1 (p.largestPart - 1), (2 * (partMult p i : ℤ) - 1) := by
  rfl

/-- Number `d_{2,4}(n)` of positive divisors of `n` congruent to `2` modulo `4`. -/
def divisorTwoModFour (n : ℕ) : ℕ :=
  (n.divisors.filter fun d ↦ d % 4 = 2).card

theorem divisorTwoModFour_def (n : ℕ) :
    divisorTwoModFour n = (n.divisors.filter fun d ↦ d % 4 = 2).card := by
  rfl

@[simp]
theorem divisorTwoModFour_zero : divisorTwoModFour 0 = 0 := by
  simp [divisorTwoModFour_def]

/-- The Fokkink--Fokkink--Wang weighted distinct-partition sum
`\mathrm{FFW}(c, n) = \sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi)-1}
\sum_{j=0}^{s(\pi)-1} c^j`. -/
def ffwWeight (c : ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ Nat.Partition.distincts n,
    (-1 : ℂ) ^ (p.parts.card - 1) * ∑ j ∈ Finset.range p.smallestPart, c ^ j

theorem ffwWeight_def :
    ffwWeight = fun c n ↦
      ∑ p ∈ Nat.Partition.distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) * ∑ j ∈ Finset.range p.smallestPart, c ^ j := by
  rfl

theorem ffwWeight_apply (c : ℂ) (n : ℕ) :
    ffwWeight c n =
      ∑ p ∈ Nat.Partition.distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) * ∑ j ∈ Finset.range p.smallestPart, c ^ j := by
  rfl

@[simp]
theorem ffwWeight_zero (c : ℂ) : ffwWeight c 0 = 0 := by
  simp [ffwWeight_apply]

/-! ### Section 2: Conjugation API and Partition Bijections -/

/-- Conjugation of integer partitions is an involution. -/
theorem conjugate_conjugate {n : ℕ} (p : n.Partition) : p.conjugate.conjugate = p :=
  Nat.Partition.conjugate_conjugate p

private theorem card_filter_le_eq_count_add (s : Multiset ℕ) (j : ℕ) :
    (s.filter (j ≤ ·)).card = s.count j + (s.filter (j + 1 ≤ ·)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons]
    split_ifs <;> simp_all <;> omega

private theorem card_filter_le_anti (s : Multiset ℕ) {i j : ℕ} (hij : i ≤ j) :
    (s.filter (j ≤ ·)).card ≤ (s.filter (i ≤ ·)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.filter_cons]
    split_ifs <;> simp_all <;> omega

private theorem card_filter_parts_eq_zero_of_gt {n : ℕ} (p : n.Partition) {j : ℕ}
    (hj : p.largestPart < j) : (p.parts.filter (j ≤ ·)).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha hja
  exact hj.not_ge (hja.trans (Nat.Partition.le_largestPart_of_mem ha))

private theorem card_filter_parts_largestPart {n : ℕ} (p : n.Partition) :
    (p.parts.filter (p.largestPart ≤ ·)).card = partMult p p.largestPart := by
  rw [card_filter_le_eq_count_add,
    card_filter_parts_eq_zero_of_gt p (Nat.lt_succ_self _), add_zero, partMult_apply]

private theorem card_filter_parts_le_smallestPart {n : ℕ} (p : n.Partition) {j : ℕ}
    (hj : j ≤ p.smallestPart) : (p.parts.filter (j ≤ ·)).card = p.parts.card := by
  congr 1
  rw [Multiset.filter_eq_self]
  intro a ha
  exact hj.trans (Nat.Partition.smallestPart_le_of_mem ha)

/-- The parts of `p.conjugate` are the column lengths `(p.parts.filter (k < ·)).card` for
`0 ≤ k < p.largestPart`. -/
theorem conjugate_parts_eq_map_range {n : ℕ} (p : n.Partition) :
    p.conjugate.parts =
      (Multiset.range p.largestPart).map fun k ↦ (p.parts.filter (k < ·)).card := by
  let g : ℕ → Multiset ℕ := fun x ↦ if x = 0 then 0 else {x}
  have hg0 : g 0 = 0 := rfl
  have h := Nat.Partition.sum_map_conjugate_parts p g hg0
    (fun i hi ↦ Nat.Partition.le_largestPart_of_mem hi)
  have hlhs : (p.conjugate.parts.map g).sum = p.conjugate.parts := by
    have hmap : p.conjugate.parts.map g = p.conjugate.parts.map fun x ↦ ({x} : Multiset ℕ) := by
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (p.conjugate.parts_pos hx).ne'
    rw [hmap, Multiset.sum_map_singleton]
  rw [← hlhs, h, Finset.sum_eq_multiset_sum, Finset.range_val]
  have hrhs_map :
      ((Multiset.range p.largestPart).map fun k ↦ g (p.parts.filter (k < ·)).card) =
        ((Multiset.range p.largestPart).map fun k ↦ (p.parts.filter (k < ·)).card).map
          fun x ↦ ({x} : Multiset ℕ) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    rw [Multiset.mem_range] at hk
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      simp at hk
    have hmem : p.largestPart ∈ p.parts.filter (k < ·) :=
      Multiset.mem_filter.mpr ⟨Nat.Partition.largestPart_mem_parts hn p, hk⟩
    have hpos : (p.parts.filter (k < ·)).card ≠ 0 :=
      (Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, hmem⟩).ne'
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos
  rw [hrhs_map, Multiset.sum_map_singleton]

private theorem multiset_range_map_succ (L : ℕ) :
    (Multiset.range L).map (· + 1) = Multiset.Icc 1 L := by
  have hnodup₁ : ((Multiset.range L).map (· + 1)).Nodup :=
    (Multiset.nodup_range L).map fun _ _ h ↦ by omega
  have hnodup₂ : (Multiset.Icc 1 L).Nodup := Multiset.nodup_Icc
  refine (Multiset.Nodup.ext hnodup₁ hnodup₂).mpr fun x ↦ ?_
  simp only [Multiset.mem_map, Multiset.mem_range, Multiset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, hL⟩
    exact ⟨x - 1, by omega, by omega⟩

/-- The multiset of parts of `p.conjugate` equals the multiset of tail counts
`(p.parts.filter (j ≤ ·)).card` for `j ∈ Multiset.Icc 1 p.largestPart`. -/
theorem conjugate_parts_eq {n : ℕ} (p : n.Partition) :
    p.conjugate.parts =
      (Multiset.Icc 1 p.largestPart).map fun j ↦ (p.parts.filter (j ≤ ·)).card := by
  rw [conjugate_parts_eq_map_range, ← multiset_range_map_succ, Multiset.map_map]
  rfl

/-- The smallest part of `p.conjugate` equals the multiplicity of the largest part of `p`. -/
theorem smallestPart_conjugate {n : ℕ} (p : n.Partition) :
    p.conjugate.smallestPart = partMult p p.largestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hLpos : 0 < p.largestPart := Nat.Partition.largestPart_pos hn p
    have hLmem : p.largestPart ∈ p.parts := Nat.Partition.largestPart_mem_parts hn p
    have hmpos : 0 < partMult p p.largestPart := partMult_pos_iff.mpr hLmem
    rw [Nat.Partition.smallestPart_eq_iff hmpos, conjugate_parts_eq]
    refine ⟨?_, ?_⟩
    · rw [Multiset.mem_map]
      exact ⟨p.largestPart, Multiset.mem_Icc.mpr ⟨hLpos, le_rfl⟩, card_filter_parts_largestPart p⟩
    · intro a ha
      rw [Multiset.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [Multiset.mem_Icc] at hj
      rw [← card_filter_parts_largestPart p]
      exact card_filter_le_anti p.parts hj.2

/-- Dual conjugation identity: the multiplicity of the largest part of `p.conjugate` equals
`p.smallestPart`. -/
theorem partMult_conjugate_largestPart {n : ℕ} (p : n.Partition) :
    partMult p.conjugate p.conjugate.largestPart = p.smallestPart := by
  simpa [conjugate_conjugate] using (smallestPart_conjugate p.conjugate).symm

/-- Parity of the multiplicity of the largest part of `p` matches parity of the smallest part of
`p.conjugate`. -/
theorem odd_partMult_largestPart_iff_odd_conjugate_smallestPart {n : ℕ} (p : n.Partition) :
    Odd (partMult p p.largestPart) ↔ Odd p.conjugate.smallestPart := by
  rw [smallestPart_conjugate]

private theorem multiset_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Multiset.Icc a c = Multiset.Icc a b + Multiset.Icc (b + 1) c := by
  have hnodup₁ : (Multiset.Icc a c).Nodup := Multiset.nodup_Icc
  have hnodup₂ : (Multiset.Icc a b + Multiset.Icc (b + 1) c).Nodup := by
    rw [Multiset.nodup_add]
    refine ⟨Multiset.nodup_Icc, Multiset.nodup_Icc, ?_⟩
    rw [Multiset.disjoint_left]
    intro x hx1 hx2
    rw [Multiset.mem_Icc] at hx1 hx2
    omega
  refine (Multiset.Nodup.ext hnodup₁ hnodup₂).mpr fun x ↦ ?_
  simp only [Multiset.mem_add, Multiset.mem_Icc]
  omega

/-- Decomposition of `p.conjugate.parts` for `0 < n` into `p.smallestPart` copies of the largest
part `p.parts.card` plus the strictly smaller column lengths over
`Multiset.Icc (p.smallestPart + 1) p.largestPart`. -/
private theorem conjugate_parts_decomp {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.conjugate.parts =
      Multiset.replicate p.smallestPart p.parts.card +
        (Multiset.Icc (p.smallestPart + 1) p.largestPart).map
          fun j ↦ (p.parts.filter (j ≤ ·)).card := by
  have hspos : 1 ≤ p.smallestPart := Nat.Partition.smallestPart_pos hn p
  have hsle : p.smallestPart ≤ p.largestPart := Nat.Partition.smallestPart_le_largestPart p
  rw [conjugate_parts_eq, multiset_Icc_split hspos hsle, Multiset.map_add]
  congr 1
  have hconst :
      ((Multiset.Icc 1 p.smallestPart).map fun j ↦ (p.parts.filter (j ≤ ·)).card) =
        (Multiset.Icc 1 p.smallestPart).map fun _ ↦ p.parts.card := by
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    rw [Multiset.mem_Icc] at hj
    exact card_filter_parts_le_smallestPart p hj.2
  rw [hconst, Multiset.map_const']
  have hcard : (Multiset.Icc 1 p.smallestPart).card = p.smallestPart := by
    change (Finset.Icc 1 p.smallestPart).card = p.smallestPart
    simp
  rw [hcard]

private theorem card_filter_lt_card_of_gt_smallestPart {n : ℕ} (hn : 0 < n) (p : n.Partition)
    {j : ℕ} (hj : p.smallestPart + 1 ≤ j) :
    (p.parts.filter (j ≤ ·)).card < p.parts.card := by
  have hsmem : p.smallestPart ∈ p.parts := Nat.Partition.smallestPart_mem_parts hn p
  have hcount : 0 < p.parts.count p.smallestPart := Multiset.count_pos.mpr hsmem
  have hle : (p.parts.filter (j ≤ ·)).card ≤ (p.parts.filter (p.smallestPart + 1 ≤ ·)).card :=
    card_filter_le_anti p.parts hj
  have hstep := card_filter_le_eq_count_add p.parts p.smallestPart
  rw [card_filter_parts_le_smallestPart p le_rfl] at hstep
  omega

/-- For `0 < n`, `p.conjugate` has at most one copy of every non-largest part iff `p` is an
interval partition. -/
theorem isLargestRepeatOnly_conjugate_iff {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    IsLargestRepeatOnly p.conjugate ↔ IsIntervalPartition p := by
  let c : ℕ → ℕ := fun j ↦ (p.parts.filter (j ≤ ·)).card
  let tail : Multiset ℕ := (Multiset.Icc (p.smallestPart + 1) p.largestPart).map c
  have hdecomp : p.conjugate.parts = Multiset.replicate p.smallestPart p.parts.card + tail :=
    conjugate_parts_decomp hn p
  have htail_lt : ∀ a ∈ tail, a < p.parts.card := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [Multiset.mem_Icc] at hj
    exact card_filter_lt_card_of_gt_smallestPart hn p hj.1
  have hcount_tail : ∀ a < p.parts.card, p.conjugate.parts.count a = tail.count a := by
    intro a ha
    rw [hdecomp, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne', zero_add]
  have hlhs_iff : IsLargestRepeatOnly p.conjugate ↔ tail.Nodup := by
    rw [isLargestRepeatOnly_iff, Nat.Partition.largestPart_conjugate,
      Multiset.nodup_iff_count_le_one]
    constructor
    · intro h a
      by_cases hmem : a ∈ tail
      · have hlt := htail_lt a hmem
        have hmem_conj : a ∈ p.conjugate.parts := by
          rw [hdecomp]
          exact Multiset.mem_add.mpr (Or.inr hmem)
        rw [← hcount_tail a hlt]
        exact h a hmem_conj hlt
      · have hz := Multiset.count_eq_zero.mpr hmem
        omega
    · intro hnodup a _ hlt
      rw [hcount_tail a hlt]
      exact hnodup a
  rw [hlhs_iff, isIntervalPartition_iff]
  constructor
  · intro hnodup i hsi hiL
    rcases eq_or_lt_of_le hsi with rfl | hs_lt
    · exact Nat.Partition.smallestPart_mem_parts hn p
    · rcases eq_or_lt_of_le hiL with rfl | hi_lt
      · exact Nat.Partition.largestPart_mem_parts hn p
      · by_contra himem
        have hczero : p.parts.count i = 0 := Multiset.count_eq_zero.mpr himem
        have hceq : c i = c (i + 1) := by
          have := card_filter_le_eq_count_add p.parts i
          change c i = p.parts.count i + c (i + 1) at this
          omega
        have hinj := (Multiset.nodup_map_iff_inj_on Multiset.nodup_Icc).mp hnodup
        have hi1 : i ∈ Multiset.Icc (p.smallestPart + 1) p.largestPart :=
          Multiset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hi2 : i + 1 ∈ Multiset.Icc (p.smallestPart + 1) p.largestPart :=
          Multiset.mem_Icc.mpr ⟨by omega, by omega⟩
        have := hinj i hi1 (i + 1) hi2 hceq
        omega
  · intro hint
    refine (Multiset.nodup_map_iff_inj_on Multiset.nodup_Icc).mpr ?_
    intro j₁ hj₁ j₂ hj₂ hceq
    rw [Multiset.mem_Icc] at hj₁ hj₂
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₁ hceq.symm (Ne.symm hne) (by omega)
    have hstep1 : c (j₁ + 1) < c j₁ := by
      have hj₁_mem : j₁ ∈ p.parts := hint j₁ (by omega) (by omega)
      have hpos : 0 < p.parts.count j₁ := Multiset.count_pos.mpr hj₁_mem
      have hstep := card_filter_le_eq_count_add p.parts j₁
      change c j₁ = p.parts.count j₁ + c (j₁ + 1) at hstep
      omega
    have hstep2 : c j₂ ≤ c (j₁ + 1) := card_filter_le_anti p.parts (by omega)
    omega

/-- Dual conjugation equivalence between `IsIntervalPartition p.conjugate` and
`IsLargestRepeatOnly p` for `0 < n`. -/
theorem isIntervalPartition_conjugate_iff {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    IsIntervalPartition p.conjugate ↔ IsLargestRepeatOnly p := by
  simpa [conjugate_conjugate] using (isLargestRepeatOnly_conjugate_iff hn p.conjugate).symm

/-- For `0 < n`, `p.conjugate` has distinct parts if and only if `p` is a compact partition. -/
theorem mem_distincts_conjugate_iff {n : ℕ} (hn : 0 < n) {p : n.Partition} :
    p.conjugate ∈ Nat.Partition.distincts n ↔ p ∈ compactPartitions n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.nodup_iff_count_le_one]
  rw [mem_compactPartitions_iff_mem_intervalPartitions, mem_intervalPartitions,
    ← isLargestRepeatOnly_conjugate_iff hn p, ← partMult_conjugate_largestPart p,
    isLargestRepeatOnly_iff, partMult_apply]
  constructor
  · intro hnodup
    refine ⟨fun a _ _ ↦ hnodup a, ?_⟩
    have hLmem : p.conjugate.largestPart ∈ p.conjugate.parts :=
      Nat.Partition.largestPart_mem_parts hn p.conjugate
    have hpos : 0 < p.conjugate.parts.count p.conjugate.largestPart :=
      Multiset.count_pos.mpr hLmem
    have hle1 := hnodup p.conjugate.largestPart
    omega
  · rintro ⟨hrep, hL1⟩ a
    by_cases hmem : a ∈ p.conjugate.parts
    · have ha_le : a ≤ p.conjugate.largestPart := Nat.Partition.le_largestPart_of_mem hmem
      rcases eq_or_lt_of_le ha_le with rfl | hlt
      · omega
      · exact hrep a hmem hlt
    · have hz := Multiset.count_eq_zero.mpr hmem
      omega

/-- Dual form: for `0 < n`, `p.conjugate` is a compact partition if and only if `p` has distinct
parts. -/
theorem mem_compactPartitions_conjugate_iff {n : ℕ} (hn : 0 < n) {p : n.Partition} :
    p.conjugate ∈ compactPartitions n ↔ p ∈ Nat.Partition.distincts n := by
  simpa [conjugate_conjugate] using (mem_distincts_conjugate_iff hn (p := p.conjugate)).symm

/-- Reindexing a sum over `compactPartitions n` (`0 < n`) along conjugation to a sum over
`Nat.Partition.distincts n`. -/
theorem sum_compactPartitions_eq_sum_distincts {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 0 < n) (f : n.Partition → M) :
    ∑ p ∈ compactPartitions n, f p = ∑ q ∈ Nat.Partition.distincts n, f q.conjugate := by
  refine Finset.sum_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_ ?_
  · intro p hp
    exact (mem_distincts_conjugate_iff hn).mpr hp
  · intro p₁ _ p₂ _ h
    have := congrArg Nat.Partition.conjugate h
    simpa [conjugate_conjugate] using this
  · intro q hq
    exact ⟨q.conjugate, (mem_compactPartitions_conjugate_iff hn).mpr hq, conjugate_conjugate q⟩
  · intro p _
    rw [conjugate_conjugate]

/-- Characterization of `doubleLargestPartitions n` via conjugation to interval partitions with
smallest part `2` and largest part at least `3`. -/
theorem mem_doubleLargestPartitions_iff_conjugate {n : ℕ} {p : n.Partition} :
    p ∈ doubleLargestPartitions n ↔
      p.conjugate ∈ intervalPartitions n ∧
        p.conjugate.smallestPart = 2 ∧ 3 ≤ p.conjugate.largestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mem_doubleLargestPartitions, mem_intervalPartitions,
      ← isLargestRepeatOnly_conjugate_iff hn p.conjugate, conjugate_conjugate,
      smallestPart_conjugate, Nat.Partition.largestPart_conjugate]

/-- Dual characterization: `p.conjugate ∈ doubleLargestPartitions n` iff `p` is an interval
partition with `p.smallestPart = 2` and `3 ≤ p.largestPart`. -/
theorem conjugate_mem_doubleLargestPartitions_iff {n : ℕ} {p : n.Partition} :
    p.conjugate ∈ doubleLargestPartitions n ↔
      p ∈ intervalPartitions n ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart := by
  simpa [conjugate_conjugate] using mem_doubleLargestPartitions_iff_conjugate (p := p.conjugate)

/-- Under conjugation of a partition `p` with `p.smallestPart = 2` and `3 ≤ p.largestPart`,
the gap `secondSmallestPart p.conjugate - p.conjugate.smallestPart` equals
`partMult p (p.largestPart - 1)`. -/
theorem secondSmallestPart_conjugate_sub_smallestPart {n : ℕ} {p : n.Partition}
    (hs : p.smallestPart = 2) (hl : 3 ≤ p.largestPart) :
    secondSmallestPart p.conjugate - p.conjugate.smallestPart =
      partMult p (p.largestPart - 1) := by
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    simp at hl
  let c : ℕ → ℕ := fun j ↦ (p.parts.filter (j ≤ ·)).card
  have hdecomp : p.conjugate.parts =
      Multiset.replicate 2 p.parts.card + (Multiset.Icc 3 p.largestPart).map c := by
    simpa [hs] using conjugate_parts_decomp hn p
  have hsplit : Multiset.Icc 3 p.largestPart =
      Multiset.Icc 3 (p.largestPart - 1) + {p.largestPart} := by
    have hnodup₁ : (Multiset.Icc 3 p.largestPart).Nodup := Multiset.nodup_Icc
    have hnodup₂ : (Multiset.Icc 3 (p.largestPart - 1) + {p.largestPart}).Nodup := by
      rw [Multiset.nodup_add]
      refine ⟨Multiset.nodup_Icc, Multiset.nodup_singleton _, ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx1 hx2
      rw [Multiset.mem_Icc] at hx1
      rw [Multiset.mem_singleton] at hx2
      omega
    refine (Multiset.Nodup.ext hnodup₁ hnodup₂).mpr fun x ↦ ?_
    simp only [Multiset.mem_Icc, Multiset.mem_add, Multiset.mem_singleton]
    omega
  have hsmall : p.conjugate.smallestPart = c p.largestPart := by
    dsimp [c]
    rw [smallestPart_conjugate, card_filter_parts_largestPart]
  have herase : p.conjugate.parts.erase p.conjugate.smallestPart =
      Multiset.replicate 2 p.parts.card + (Multiset.Icc 3 (p.largestPart - 1)).map c := by
    let rest := Multiset.replicate 2 p.parts.card + (Multiset.Icc 3 (p.largestPart - 1)).map c
    have hcons : p.conjugate.parts = c p.largestPart ::ₘ rest := by
      calc p.conjugate.parts
          = Multiset.replicate 2 p.parts.card +
              ((Multiset.Icc 3 (p.largestPart - 1)).map c + {c p.largestPart}) := by
            rw [hdecomp, hsplit, Multiset.map_add, Multiset.map_singleton]
        _ = rest + {c p.largestPart} := by rw [← add_assoc]
        _ = {c p.largestPart} + rest := Multiset.add_comm _ _
        _ = c p.largestPart ::ₘ rest := Multiset.singleton_add _ _
    rw [hcons, hsmall, Multiset.erase_cons_head]
  have hc2 : c 2 = p.parts.card := card_filter_parts_le_smallestPart p (by omega)
  have hcL1_pos : 0 < c (p.largestPart - 1) := by
    have hle : c p.largestPart ≤ c (p.largestPart - 1) := card_filter_le_anti p.parts (by omega)
    have hLpos : 0 < c p.largestPart := by
      dsimp [c]
      rw [card_filter_parts_largestPart, partMult_pos_iff]
      exact Nat.Partition.largestPart_mem_parts hn p
    omega
  have hs2 : secondSmallestPart p.conjugate = c (p.largestPart - 1) := by
    rw [secondSmallestPart_eq_iff hcL1_pos, herase]
    refine ⟨?_, ?_⟩
    · rw [Multiset.mem_add]
      rcases eq_or_lt_of_le hl with hL3 | hL4
      · left
        have hsub2 : p.largestPart - 1 = 2 := by omega
        rw [hsub2, hc2]
        exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
      · right
        rw [Multiset.mem_map]
        exact ⟨p.largestPart - 1, Multiset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    · intro a ha
      rw [Multiset.mem_add] at ha
      rcases ha with ha_rep | ha_map
      · rw [(Multiset.mem_replicate.mp ha_rep).2, ← hc2]
        exact card_filter_le_anti p.parts (by omega)
      · rw [Multiset.mem_map] at ha_map
        obtain ⟨j, hj, rfl⟩ := ha_map
        rw [Multiset.mem_Icc] at hj
        exact card_filter_le_anti p.parts hj.2
  rw [hs2, hsmall]
  have hstep := card_filter_le_eq_count_add p.parts (p.largestPart - 1)
  rw [show p.largestPart - 1 + 1 = p.largestPart by omega] at hstep
  change c (p.largestPart - 1) = p.parts.count (p.largestPart - 1) + c p.largestPart at hstep
  rw [partMult_apply]
  omega

/-- Reindexing a sum over `{p ∈ intervalPartitions n | p.smallestPart = 2 ∧ 3 ≤ p.largestPart}`
along conjugation to a sum over `doubleLargestPartitions n`. -/
theorem sum_intervalPartitions_two_eq_sum_doubleLargestPartitions
    {M : Type*} [AddCommMonoid M] (n : ℕ) (f : n.Partition → M) :
    ∑ p ∈ (intervalPartitions n).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart), f p =
      ∑ q ∈ doubleLargestPartitions n, f q.conjugate := by
  refine Finset.sum_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact conjugate_mem_doubleLargestPartitions_iff.mpr ⟨hp.1, hp.2.1, hp.2.2⟩
  · intro p₁ _ p₂ _ h
    have := congrArg Nat.Partition.conjugate h
    simpa [conjugate_conjugate] using this
  · intro q hq
    refine ⟨q.conjugate, ?_, conjugate_conjugate q⟩
    rw [Finset.mem_filter]
    have h := mem_doubleLargestPartitions_iff_conjugate.mp hq
    exact ⟨h.1, h.2.1, h.2.2⟩
  · intro p _
    rw [conjugate_conjugate]

/-- Weighted conjugation identity equating `\sum (-1)^{\ell(\pi)} \nu(\ell(\pi) - 1)` on interval
partitions with smallest part `2` and largest part `\ge 3` to
`\sum (-1)^{\#(\pi)} (s_2(\pi) - s(\pi))` on `doubleLargestPartitions n`. -/
theorem sum_intervalPartitions_two_partMult_eq_sum_doubleLargestPartitions (n : ℕ) :
    ∑ p ∈ (intervalPartitions n).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
      (-1 : ℤ) ^ p.largestPart * (partMult p (p.largestPart - 1) : ℤ) =
    ∑ q ∈ doubleLargestPartitions n,
      (-1 : ℤ) ^ q.parts.card * ((secondSmallestPart q : ℤ) - (q.smallestPart : ℤ)) := by
  rw [sum_intervalPartitions_two_eq_sum_doubleLargestPartitions]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have h := mem_doubleLargestPartitions_iff_conjugate.mp hq
  have hgap := secondSmallestPart_conjugate_sub_smallestPart h.2.1 h.2.2
  rw [conjugate_conjugate] at hgap
  have hcard : q ∈ doubleLargestPartitions n := hq
  rw [mem_doubleLargestPartitions] at hcard
  have hlt := smallestPart_lt_secondSmallestPart
    (partMult_smallestPart_eq_one_of_mem_doubleLargestPartitions hq) (by omega)
  rw [← hgap, Nat.Partition.largestPart_conjugate]
  push_cast [hlt.le]
  rfl

/-! ### Section 3: Partition Multiplicity-Tuple Parametrization -/

/-- Partitions of `n` are uniquely determined by their part multiplicities on positive
integers. -/
theorem ext_partMult {n : ℕ} {p₁ p₂ : n.Partition}
    (h : ∀ k, 1 ≤ k → partMult p₁ k = partMult p₂ k) : p₁ = p₂ := by
  ext1
  refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
  simpa [partMult_apply] using h (k + 1) (by omega)

/-- Total weight `\sum_{i=0}^L (i + 1) k_i` of a multiplicity tuple `k : Fin (L + 1) → ℕ`. -/
def tupleWeight (L : ℕ) (k : Fin (L + 1) → ℕ) : ℕ :=
  ∑ i : Fin (L + 1), (i.1 + 1) * k i

theorem tupleWeight_def (L : ℕ) :
    tupleWeight L = fun k ↦ ∑ i : Fin (L + 1), (i.1 + 1) * k i := by
  rfl

@[simp]
theorem tupleWeight_apply (L : ℕ) (k : Fin (L + 1) → ℕ) :
    tupleWeight L k = ∑ i : Fin (L + 1), (i.1 + 1) * k i := by
  rfl

/-- Partition of `tupleWeight L k` having `k i` copies of part `i.1 + 1` for each
`i : Fin (L + 1)`. -/
def partitionOfTuple (L : ℕ) (k : Fin (L + 1) → ℕ) : (tupleWeight L k).Partition where
  parts := ∑ i : Fin (L + 1), Multiset.replicate (k i) (i.1 + 1)
  parts_pos := by
    intro a ha
    rw [Multiset.mem_sum] at ha
    obtain ⟨i, _, hi⟩ := ha
    rw [(Multiset.mem_replicate.mp hi).2]
    omega
  parts_sum := by
    rw [Multiset.sum_sum, tupleWeight_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.mul_comm]

theorem partitionOfTuple_parts (L : ℕ) (k : Fin (L + 1) → ℕ) :
    (partitionOfTuple L k).parts = ∑ i : Fin (L + 1), Multiset.replicate (k i) (i.1 + 1) := by
  rfl

@[simp]
theorem count_parts_partitionOfTuple (L : ℕ) (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    (partitionOfTuple L k).parts.count (i.1 + 1) = k i := by
  rw [partitionOfTuple_parts, Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Multiset.count_replicate]
    refine ite_eq_right_iff.mpr fun hval ↦ ?_
    exact absurd (Fin.ext (by omega)) hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem partMult_partitionOfTuple (L : ℕ) (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    partMult (partitionOfTuple L k) (i.1 + 1) = k i := by
  simp

private theorem mem_parts_partitionOfTuple_iff (L : ℕ) (k : Fin (L + 1) → ℕ) (a : ℕ) :
    a ∈ (partitionOfTuple L k).parts ↔ ∃ i : Fin (L + 1), k i ≠ 0 ∧ i.1 + 1 = a := by
  rw [partitionOfTuple_parts, Multiset.mem_sum]
  simp only [Finset.mem_univ, true_and, Multiset.mem_replicate]
  constructor
  · rintro ⟨i, hki, rfl⟩
    exact ⟨i, hki, rfl⟩
  · rintro ⟨i, hki, rfl⟩
    exact ⟨i, hki, rfl⟩

@[simp]
theorem card_parts_partitionOfTuple (L : ℕ) (k : Fin (L + 1) → ℕ) :
    (partitionOfTuple L k).parts.card = ∑ i : Fin (L + 1), k i := by
  simp [partitionOfTuple_parts, Multiset.card_sum]

@[simp]
theorem largestPart_partitionOfTuple {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : 1 ≤ k (Fin.last L)) : (partitionOfTuple L k).largestPart = L + 1 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega : 0 < L + 1)]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [mem_parts_partitionOfTuple_iff]
    exact ⟨Fin.last L, by omega, rfl⟩
  · rw [mem_parts_partitionOfTuple_iff] at ha
    obtain ⟨i, _, rfl⟩ := ha
    omega

@[simp]
theorem numDistinctParts_partitionOfTuple (L : ℕ) (k : Fin (L + 1) → ℕ) :
    (partitionOfTuple L k).numDistinctParts =
      (Finset.univ.filter fun i : Fin (L + 1) ↦ k i ≠ 0).card := by
  rw [Nat.Partition.numDistinctParts_def]
  symm
  refine Finset.card_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [Multiset.mem_toFinset, mem_parts_partitionOfTuple_iff]
    exact ⟨i, hi.2, rfl⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro a ha
    rw [Multiset.mem_toFinset, mem_parts_partitionOfTuple_iff] at ha
    obtain ⟨i, hki, rfl⟩ := ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩, rfl⟩

/-- When `1 ≤ k (Fin.last L)`, `partitionOfTuple L k` is a compact partition if and only if every
multiplicity `k i` is at least `1`. -/
theorem partitionOfTuple_mem_compactPartitions_iff {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : 1 ≤ k (Fin.last L)) :
    partitionOfTuple L k ∈ compactPartitions (tupleWeight L k) ↔ ∀ i : Fin (L + 1), 1 ≤ k i := by
  rw [mem_compactPartitions, isCompactPartition_iff, largestPart_partitionOfTuple hk]
  constructor
  · rintro ⟨_, hall⟩ i
    have hmem : i.1 + 1 ∈ (partitionOfTuple L k).parts := hall (i.1 + 1) (by omega) (by omega)
    rw [← Multiset.count_pos, count_parts_partitionOfTuple] at hmem
    omega
  · intro hall
    refine ⟨?_, fun j hj1 hjL ↦ ?_⟩
    · rw [mem_parts_partitionOfTuple_iff]
      exact ⟨0, by have := hall 0; omega, rfl⟩
    · rw [mem_parts_partitionOfTuple_iff]
      refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
      · have := hall ⟨j - 1, by omega⟩
        omega
      · dsimp
        omega

/-- When `1 ≤ k (Fin.last L)`, `2 ≤ (partitionOfTuple L k).smallestPart` iff `k 0 = 0`. -/
theorem two_le_smallestPart_partitionOfTuple_iff {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : 1 ≤ k (Fin.last L)) :
    2 ≤ (partitionOfTuple L k).smallestPart ↔ k 0 = 0 := by
  have hwpos : 0 < tupleWeight L k := by
    rw [tupleWeight_apply]
    have hterm : 0 < ((Fin.last L).1 + 1) * k (Fin.last L) := Nat.mul_pos (by omega) hk
    refine hterm.trans_le ?_
    exact Finset.single_le_sum (f := fun i : Fin (L + 1) ↦ (i.1 + 1) * k i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last L))
  constructor
  · intro h2
    by_contra hk0
    have h1mem : 1 ∈ (partitionOfTuple L k).parts :=
      (mem_parts_partitionOfTuple_iff L k 1).mpr ⟨0, hk0, rfl⟩
    have := Nat.Partition.smallestPart_le_of_mem h1mem
    omega
  · intro hk0
    have hs_mem := Nat.Partition.smallestPart_mem_parts hwpos (partitionOfTuple L k)
    rw [mem_parts_partitionOfTuple_iff] at hs_mem
    obtain ⟨i, hki, hi_eq⟩ := hs_mem
    have hi_ne : i ≠ 0 := fun h0 ↦ hki (h0 ▸ hk0)
    have hi_pos : 1 ≤ i.1 := by
      rcases i with ⟨v, hv⟩
      have : v ≠ 0 := fun hv0 ↦ hi_ne (Fin.ext hv0)
      dsimp
      omega
    omega

/-- When `1 ≤ k (Fin.last L)`, `partitionOfTuple L k` is an interval partition with smallest part
`2` if and only if `k 0 = 0` and `1 ≤ k i` for all `i` with `1 ≤ i.1`. -/
theorem partitionOfTuple_mem_intervalPartitions_two_iff {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : 1 ≤ k (Fin.last L)) :
    (partitionOfTuple L k ∈ intervalPartitions (tupleWeight L k) ∧
        (partitionOfTuple L k).smallestPart = 2) ↔
      (k 0 = 0 ∧ ∀ i : Fin (L + 1), 1 ≤ i.1 → 1 ≤ k i) := by
  constructor
  · rintro ⟨hint, hs2⟩
    have hk0 : k 0 = 0 := (two_le_smallestPart_partitionOfTuple_iff hk).mp (by omega)
    rw [mem_intervalPartitions, isIntervalPartition_iff, hs2,
      largestPart_partitionOfTuple hk] at hint
    refine ⟨hk0, fun i hi1 ↦ ?_⟩
    have hmem : i.1 + 1 ∈ (partitionOfTuple L k).parts := hint (i.1 + 1) (by omega) (by omega)
    rw [← Multiset.count_pos, count_parts_partitionOfTuple] at hmem
    omega
  · rintro ⟨hk0, hall⟩
    have hL1 : 1 ≤ L := by
      by_contra hL0
      have hL0' : L = 0 := by omega
      subst hL0'
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hlast, hk0] at hk
      omega
    have h2mem : 2 ∈ (partitionOfTuple L k).parts := by
      rw [mem_parts_partitionOfTuple_iff]
      refine ⟨⟨1, by omega⟩, ?_, rfl⟩
      have := hall ⟨1, by omega⟩ le_rfl
      omega
    have h2le : 2 ≤ (partitionOfTuple L k).smallestPart :=
      (two_le_smallestPart_partitionOfTuple_iff hk).mpr hk0
    have hs2 : (partitionOfTuple L k).smallestPart = 2 :=
      le_antisymm (Nat.Partition.smallestPart_le_of_mem h2mem) h2le
    refine ⟨?_, hs2⟩
    rw [mem_intervalPartitions, isIntervalPartition_iff, hs2, largestPart_partitionOfTuple hk]
    intro j hj2 hjL
    rw [mem_parts_partitionOfTuple_iff]
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · have := hall ⟨j - 1, by omega⟩ (by dsimp; omega)
      omega
    · dsimp
      omega

private theorem sigma_partition_ext {P : ∀ {m : ℕ}, m.Partition → Prop}
    {x y : (m : ℕ) × {p : m.Partition // P p}}
    (hparts : x.2.1.parts = y.2.1.parts) : x = y := by
  rcases x with ⟨m₁, ⟨p₁, hp₁⟩⟩
  rcases y with ⟨m₂, ⟨p₂, hp₂⟩⟩
  dsimp at hparts
  have hm : m₁ = m₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
  subst hm
  simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and]
  exact Nat.Partition.ext hparts

/-- Equivalence between pairs `(m, p)` where `p : m.Partition` has `p.largestPart = L + 1` and
multiplicity tuples `{k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}`. -/
def equivLargestPartEq (L : ℕ) :
    ((m : ℕ) × {p : m.Partition // p.largestPart = L + 1}) ≃
      {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)} where
  toFun x :=
    ⟨fun i ↦ partMult x.2.1 (i.1 + 1), by
      have hmpos : 0 < x.1 := by
        by_contra h0
        have h0' : x.1 = 0 := by omega
        rcases x with ⟨m, ⟨p, hp⟩⟩
        dsimp at h0'
        subst h0'
        simp at hp
      have hmem : x.2.1.largestPart ∈ x.2.1.parts :=
        Nat.Partition.largestPart_mem_parts hmpos x.2.1
      rw [x.2.2] at hmem
      exact partMult_pos_iff.mpr hmem⟩
  invFun k :=
    ⟨tupleWeight L k.1, ⟨partitionOfTuple L k.1, largestPart_partitionOfTuple k.2⟩⟩
  left_inv x := by
    refine sigma_partition_ext ?_
    refine Nat.Partition.parts_eq_of_count_succ fun j ↦ ?_
    by_cases hj : j < L + 1
    · exact count_parts_partitionOfTuple L _ ⟨j, hj⟩
    · have hgt₁ :
          (partitionOfTuple L (fun i ↦ partMult x.2.1 (i.1 + 1))).largestPart < j + 1 := by
        have hk_last : 1 ≤ partMult x.2.1 (L + 1) := by
          have hmpos : 0 < x.1 := by
            by_contra h0
            rcases x with ⟨m, ⟨p, hp⟩⟩
            dsimp at h0
            have hm0 : m = 0 := by omega
            subst hm0
            simp at hp
          have hmem := Nat.Partition.largestPart_mem_parts hmpos x.2.1
          rw [x.2.2] at hmem
          exact partMult_pos_iff.mpr hmem
        rw [largestPart_partitionOfTuple hk_last]
        omega
      have hgt₂ : x.2.1.largestPart < j + 1 := by
        rw [x.2.2]
        omega
      have hz₁ := partMult_eq_zero_of_gt_largestPart hgt₁
      have hz₂ := partMult_eq_zero_of_gt_largestPart hgt₂
      rw [← partMult_apply, hz₁, ← partMult_apply, hz₂]
  right_inv k := by
    ext i
    exact partMult_partitionOfTuple L k.1 i

@[simp]
theorem equivLargestPartEq_apply_val (L : ℕ)
    (x : (m : ℕ) × {p : m.Partition // p.largestPart = L + 1}) (i : Fin (L + 1)) :
    (equivLargestPartEq L x).1 i = partMult x.2.1 (i.1 + 1) := by
  rfl

@[simp]
theorem equivLargestPartEq_symm_fst (L : ℕ)
    (k : {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) :
    ((equivLargestPartEq L).symm k).1 = tupleWeight L k.1 := by
  rfl

@[simp]
theorem equivLargestPartEq_symm_snd_parts (L : ℕ)
    (k : {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) :
    ((equivLargestPartEq L).symm k).2.1.parts = (partitionOfTuple L k.1).parts := by
  rfl

theorem partMult_equivLargestPartEq_symm (L : ℕ)
    (k : {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) (i : Fin (L + 1)) :
    partMult ((equivLargestPartEq L).symm k).2.1 (i.1 + 1) = k.1 i := by
  simp

theorem card_parts_equivLargestPartEq_symm (L : ℕ)
    (k : {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) :
    ((equivLargestPartEq L).symm k).2.1.parts.card = ∑ i : Fin (L + 1), k.1 i := by
  simp

@[simp]
theorem numDistinctParts_equivLargestPartEq_symm (L : ℕ)
    (k : {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) :
    ((equivLargestPartEq L).symm k).2.1.numDistinctParts =
      (Finset.univ.filter fun i : Fin (L + 1) ↦ k.1 i ≠ 0).card := by
  rw [Nat.Partition.numDistinctParts_def, equivLargestPartEq_symm_snd_parts,
    ← Nat.Partition.numDistinctParts_def, numDistinctParts_partitionOfTuple]

theorem mem_compactPartitions_iff_equivLargestPartEq (L : ℕ)
    (x : (m : ℕ) × {p : m.Partition // p.largestPart = L + 1}) :
    x.2.1 ∈ compactPartitions x.1 ↔ ∀ i : Fin (L + 1), 1 ≤ (equivLargestPartEq L x).1 i := by
  obtain ⟨k, rfl⟩ := (equivLargestPartEq L).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact partitionOfTuple_mem_compactPartitions_iff k.2

theorem two_le_smallestPart_iff_equivLargestPartEq (L : ℕ)
    (x : (m : ℕ) × {p : m.Partition // p.largestPart = L + 1}) :
    2 ≤ x.2.1.smallestPart ↔ (equivLargestPartEq L x).1 0 = 0 := by
  obtain ⟨k, rfl⟩ := (equivLargestPartEq L).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact two_le_smallestPart_partitionOfTuple_iff k.2

theorem mem_intervalPartitions_two_iff_equivLargestPartEq (L : ℕ)
    (x : (m : ℕ) × {p : m.Partition // p.largestPart = L + 1}) :
    (x.2.1 ∈ intervalPartitions x.1 ∧ x.2.1.smallestPart = 2) ↔
      ((equivLargestPartEq L x).1 0 = 0 ∧
        ∀ i : Fin (L + 1), 1 ≤ i.1 → 1 ≤ (equivLargestPartEq L x).1 i) := by
  obtain ⟨k, rfl⟩ := (equivLargestPartEq L).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact partitionOfTuple_mem_intervalPartitions_two_iff k.2

/-! ### Section 4: Analytic Power-Series Coefficient Extraction -/

private theorem summable_pow_of_lt {C : ℕ → ℂ} {r q : ℝ} (hq0 : 0 ≤ q) (hqr : q ≤ r)
    (hC : Summable fun m : ℕ ↦ ‖C m‖ * r ^ m) :
    Summable fun m : ℕ ↦ C m * (q : ℂ) ^ m := by
  refine Summable.of_norm_bounded hC fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqr m) (norm_nonneg _)

private theorem summable_shift_norm_pow {C : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hC : Summable fun m : ℕ ↦ ‖C m‖ * r ^ m) (n : ℕ) :
    Summable fun m : ℕ ↦ ‖C (m + n)‖ * r ^ m := by
  have hshift : Summable fun m : ℕ ↦ ‖C (m + n)‖ * r ^ (m + n) :=
    (summable_nat_add_iff n).mpr hC
  have hmul : Summable fun m : ℕ ↦ (‖C (m + n)‖ * r ^ (m + n)) * (r ^ n)⁻¹ :=
    hshift.mul_right (r ^ n)⁻¹
  refine hmul.congr fun m ↦ ?_
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hrn, mul_one]

private theorem tendsto_tsum_pow_nhdsWithin_zero {C : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hC : Summable fun m : ℕ ↦ ‖C m‖ * r ^ m) :
    Filter.Tendsto (fun q : ℝ ↦ ∑' m : ℕ, C m * (q : ℂ) ^ m)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (C 0)) := by
  let g : ℕ → ℂ := fun m ↦ if m = 0 then C 0 else 0
  have hg_tsum : (∑' m : ℕ, g m) = C 0 := by
    simp [g]
  rw [← hg_tsum]
  refine tendsto_tsum_of_dominated_convergence hC (fun m ↦ ?_) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [g]
    · have hcont : Continuous fun q : ℝ ↦ C m * (q : ℂ) ^ m :=
        continuous_const.mul (Complex.continuous_ofReal.pow m)
      have hlim : Filter.Tendsto (fun q : ℝ ↦ C m * (q : ℂ) ^ m) (𝓝 0) (𝓝 (g m)) := by
        simpa [g, hm.ne', zero_pow hm.ne'] using hcont.tendsto 0
      exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  · have hmem : Set.Ioo (0 : ℝ) r ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio r, Iio_mem_nhds hr, fun q hq ↦ ⟨hq.2, hq.1⟩⟩
    filter_upwards [hmem] with q hq m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.1.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.le hq.2.le m) (norm_nonneg _)

/-- **Power-series coefficient extraction on `(0, r)`**: if two complex power series
`∑ A_m q^m` and `∑ B_m q^m` converge absolutely at `r > 0` and agree for all real `q ∈ (0, r)`,
then `A n = B n` for every `n : ℕ`. -/
theorem eq_of_tsum_pow_eq_on_Ioo {A B : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hA : Summable fun m : ℕ ↦ ‖A m‖ * r ^ m)
    (hB : Summable fun m : ℕ ↦ ‖B m‖ * r ^ m)
    (heq : ∀ q : ℝ, 0 < q → q < r →
      (∑' m : ℕ, A m * (q : ℂ) ^ m) = ∑' m : ℕ, B m * (q : ℂ) ^ m) (n : ℕ) :
    A n = B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htail_eq : ∀ q : ℝ, 0 < q → q < r →
        (∑' m : ℕ, A (m + n) * (q : ℂ) ^ m) = ∑' m : ℕ, B (m + n) * (q : ℂ) ^ m := by
      intro q hq0 hqr
      have hsA := summable_pow_of_lt hq0.le hqr.le hA
      have hsB := summable_pow_of_lt hq0.le hqr.le hB
      have hpre : (∑ k ∈ Finset.range n, A k * (q : ℂ) ^ k) =
          ∑ k ∈ Finset.range n, B k * (q : ℂ) ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ih k (Finset.mem_range.mp hk)]
      have hfull := heq q hq0 hqr
      rw [← hsA.sum_add_tsum_nat_add n, ← hsB.sum_add_tsum_nat_add n, hpre] at hfull
      have hcancel := add_left_cancel hfull
      have hfacA : (∑' m : ℕ, A (m + n) * (q : ℂ) ^ (m + n)) =
          (∑' m : ℕ, A (m + n) * (q : ℂ) ^ m) * (q : ℂ) ^ n := by
        rw [← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add, mul_assoc]
      have hfacB : (∑' m : ℕ, B (m + n) * (q : ℂ) ^ (m + n)) =
          (∑' m : ℕ, B (m + n) * (q : ℂ) ^ m) * (q : ℂ) ^ n := by
        rw [← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add, mul_assoc]
      rw [hfacA, hfacB] at hcancel
      have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hq0.ne')
      exact mul_right_cancel₀ hqn hcancel
    have hlimA := tendsto_tsum_pow_nhdsWithin_zero hr (summable_shift_norm_pow hr hA n)
    have hlimB := tendsto_tsum_pow_nhdsWithin_zero hr (summable_shift_norm_pow hr hB n)
    have hcongr : (fun q : ℝ ↦ ∑' m : ℕ, A (m + n) * (q : ℂ) ^ m) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun q : ℝ ↦ ∑' m : ℕ, B (m + n) * (q : ℂ) ^ m) := by
      have hmem : Set.Ioo (0 : ℝ) r ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio r, Iio_mem_nhds hr, fun q hq ↦ ⟨hq.2, hq.1⟩⟩
      filter_upwards [hmem] with q hq
      exact htail_eq q hq.1 hq.2
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have h0eq : A (0 + n) = B (0 + n) := tendsto_nhds_unique (hlimA.congr' hcongr) hlimB
    simpa using h0eq

end Papers.arxiv_2011_07767
