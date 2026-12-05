module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_06269.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.Perm.Centralizer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Types of Permutations and Restricted Partition Bijections

This module formalizes Section III.A ("Cycle-types of permutations") of `arXiv:2003.06269v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_06269.cycleTypeTuples`: the finite set $T_N$ of cycle-type multiplicity
  tuples $(a_1, \dots, a_N) \in \mathbb{N}^N$ satisfying $\sum_{i=1}^N i\, a_i = N$.
- `Papers.arxiv_2003_06269.permCycleTypeTuple`: the cycle-type multiplicity tuple of a
  permutation $\sigma \in S_N$, recording fixed points at $i = 0$ and $(i + 1)$-cycle counts at
  $i > 0$.
- `Papers.arxiv_2003_06269.card_perms_of_cycleTypeTuple`: exact count
  $N! / \prod_{i=1}^N i^{a_i} a_i!$ of permutations of cycle type $a \in T_N$.
- `Papers.arxiv_2003_06269.IsTwoCycleDerangementTuple`: the condition $a_1 = 0$ and $a_2 \ge 1$
  characterizing cycle types of permutations in $P_N$.
- `Papers.arxiv_2003_06269.card_twoCycleDerangements_eq_sum_cycleTypeTuples`: cycle-type sum
  formula (Eq. (6)) for $|P_N|$.
- `Papers.arxiv_2003_06269.partitionsExactPartsGeTwo` and
  `Papers.arxiv_2003_06269.partitionsAtMostParts`: partitions of $m$ into $r$ parts $\ge 2$ and
  into $\le r$ positive parts ($p_r(m)$).
- `Papers.arxiv_2003_06269.shiftTwoPartitionEquiv`: the $-2$ / $+2$ bijection between
  partitions of $N - 2$ into $k - 1$ parts $\ge 2$ and partitions of $N - 2k$ into $\le k - 1$
  parts.
- `Papers.arxiv_2003_06269.twoCycleDerangementTupleSigmaEquiv` and
  `Papers.arxiv_2003_06269.card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts`:
  bijection and exact summand count $\sum_{k=1}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$ for the
  cycle-type sum (Eq. (6)), simplifying to
  $\sum_{k=2}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$ for $N \ge 3$.

## Source correspondence

- `arXiv:2003.06269v1`, Section III.A ("Cycle-types of permutations"), Eq. (6)
  and the restricted-partition summand count.
-/

public section

namespace Papers.arxiv_2003_06269

open Equiv Equiv.Perm Finset
open scoped Nat

/-! ### Cycle-Type Multiplicity Tuples $T_N$ -/

/-- The finite set $T_N$ of cycle-type multiplicity tuples $(a_1, \dots, a_N) \in \mathbb{N}^N$
satisfying $\sum_{i=1}^N i\, a_i = N$, where index $i \in \mathrm{Fin}\ N$ corresponds to cycle
length $i + 1$. -/
def cycleTypeTuples (N : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.Iic N).filter fun a ↦
    ∑ i : Fin N, (i.val + 1) * a i = N

theorem cycleTypeTuples_def (N : ℕ) :
    cycleTypeTuples N =
      (Fintype.piFinset fun _ : Fin N ↦ Finset.Iic N).filter fun a ↦
        ∑ i : Fin N, (i.val + 1) * a i = N := by
  unfold cycleTypeTuples; rfl

@[simp]
theorem mem_cycleTypeTuples_iff {N : ℕ} {a : Fin N → ℕ} :
    a ∈ cycleTypeTuples N ↔ ∑ i : Fin N, (i.val + 1) * a i = N := by
  rw [cycleTypeTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [Finset.mem_Iic]
  have hle : (i.val + 1) * a i ≤ ∑ j : Fin N, (j.val + 1) * a j :=
    Finset.single_le_sum (f := fun j : Fin N ↦ (j.val + 1) * a j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hle
  exact le_trans (Nat.le_mul_of_pos_left (a i) (Nat.succ_pos i.val)) hle

/-- The cycle-type multiplicity tuple $a(\sigma) = (a_1, \dots, a_N) \in T_N$ of a permutation
$\sigma \in S_N$, with $a_1$ (`i = 0`) counting fixed points of $\sigma$ and $a_{i+1}$ (`i > 0`)
counting $(i + 1)$-cycles in `σ.cycleType`. -/
def permCycleTypeTuple {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) : ℕ :=
  if i.val = 0 then (Finset.univ.filter fun x : Fin N ↦ σ x = x).card
  else σ.cycleType.count (i.val + 1)

theorem permCycleTypeTuple_def {N : ℕ} (σ : Perm (Fin N)) :
    permCycleTypeTuple σ = fun i : Fin N ↦
      if i.val = 0 then (Finset.univ.filter fun x : Fin N ↦ σ x = x).card
      else σ.cycleType.count (i.val + 1) := by
  unfold permCycleTypeTuple; rfl

theorem permCycleTypeTuple_apply {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    permCycleTypeTuple σ i =
      if i.val = 0 then (Finset.univ.filter fun x : Fin N ↦ σ x = x).card
      else σ.cycleType.count (i.val + 1) := by
  rw [permCycleTypeTuple_def]

@[simp]
theorem permCycleTypeTuple_zero {N : ℕ} [NeZero N] (σ : Perm (Fin N)) :
    permCycleTypeTuple σ 0 = (Finset.univ.filter fun x : Fin N ↦ σ x = x).card := by
  rw [permCycleTypeTuple_apply]
  simp

@[simp]
theorem permCycleTypeTuple_succ {N : ℕ} (σ : Perm (Fin (N + 1))) (i : Fin N) :
    permCycleTypeTuple σ i.succ = σ.cycleType.count (i.val + 2) := by
  rw [permCycleTypeTuple_apply]
  simp

theorem permCycleTypeTuple_of_pos {N : ℕ} (σ : Perm (Fin N)) {i : Fin N} (hi : 0 < i.val) :
    permCycleTypeTuple σ i = σ.cycleType.count (i.val + 1) := by
  rw [permCycleTypeTuple_apply, ite_eq_right_iff]
  intro h0
  exact absurd h0 (Nat.ne_of_gt hi)

private lemma card_fixedPoints_add_sum_cycleType {N : ℕ} (σ : Perm (Fin N)) :
    (Finset.univ.filter fun x : Fin N ↦ σ x = x).card + σ.cycleType.sum = N := by
  have hcompl :
      (Finset.univ.filter fun x : Fin N ↦ σ x = x) = Finset.univ \ σ.support := by
    ext x
    simp [Perm.mem_support]
  rw [hcompl, σ.sum_cycleType, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ σ.support)

private lemma sum_Icc_two_mul_count_cycleType {N : ℕ} (σ : Perm (Fin N)) :
    ∑ c ∈ Finset.Icc 2 N, c * σ.cycleType.count c = σ.cycleType.sum := by
  have hsub : σ.cycleType.toFinset ⊆ Finset.Icc 2 N := by
    intro c hc
    rw [Multiset.mem_toFinset] at hc
    rw [Finset.mem_Icc]
    refine ⟨two_le_of_mem_cycleType hc, ?_⟩
    exact (Multiset.le_sum_of_mem hc).trans (by simpa using σ.sum_cycleType_le)
  have hzero : ∀ c ∈ Finset.Icc 2 N, c ∉ σ.cycleType.toFinset → c * σ.cycleType.count c = 0 := by
    intro c _ hc
    rw [Multiset.mem_toFinset] at hc
    simp [Multiset.count_eq_zero_of_notMem hc]
  rw [← Finset.sum_subset hsub hzero]
  conv_rhs => rw [Finset.sum_multiset_count]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

theorem permCycleTypeTuple_mem_cycleTypeTuples {N : ℕ} (σ : Perm (Fin N)) :
    permCycleTypeTuple σ ∈ cycleTypeTuples N := by
  rw [mem_cycleTypeTuples_iff]
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, one_mul, permCycleTypeTuple_zero, Fin.val_succ,
      permCycleTypeTuple_succ]
    have hreindex :
        ∑ j : Fin M, (j.val + 2) * σ.cycleType.count (j.val + 2) =
          ∑ c ∈ Finset.Icc 2 (M + 1), c * σ.cycleType.count c := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k + 2) * σ.cycleType.count (k + 2)) M]
      refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro c hc
        rw [Finset.mem_Icc] at hc
        exact ⟨c - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [hreindex, sum_Icc_two_mul_count_cycleType, card_fixedPoints_add_sum_cycleType]

/-! ### Counting Permutations with Given Cycle-Type Tuple -/

private def multisetOfCycleTypeTuple {N : ℕ} (a : Fin N → ℕ) : Multiset ℕ :=
  ∑ i : Fin N with 0 < i.val, Multiset.replicate (a i) (i.val + 1)

private lemma mem_multisetOfCycleTypeTuple_iff {N : ℕ} {a : Fin N → ℕ} {c : ℕ} :
    c ∈ multisetOfCycleTypeTuple a ↔
      ∃ (i : Fin N), 0 < i.val ∧ i.val + 1 = c ∧ a i ≠ 0 := by
  unfold multisetOfCycleTypeTuple
  rw [Multiset.mem_sum]
  constructor
  · rintro ⟨i, hi, hc⟩
    rw [Finset.mem_filter] at hi
    rw [Multiset.mem_replicate] at hc
    exact ⟨i, hi.2, hc.2.symm, hc.1⟩
  · rintro ⟨i, hi, rfl, hai⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
      Multiset.mem_replicate.mpr ⟨hai, rfl⟩⟩

private lemma two_le_of_mem_multisetOfCycleTypeTuple {N : ℕ} {a : Fin N → ℕ} {c : ℕ}
    (hc : c ∈ multisetOfCycleTypeTuple a) : 2 ≤ c := by
  obtain ⟨i, hi, rfl, _⟩ := mem_multisetOfCycleTypeTuple_iff.mp hc
  omega

private lemma count_multisetOfCycleTypeTuple_of_pos {N : ℕ} (a : Fin N → ℕ) {i : Fin N}
    (hi : 0 < i.val) :
    (multisetOfCycleTypeTuple a).count (i.val + 1) = a i := by
  unfold multisetOfCycleTypeTuple
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Multiset.count_replicate, ite_eq_right_iff]
    intro heq
    exfalso
    apply hji
    ext
    omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma count_multisetOfCycleTypeTuple_eq_zero_of_lt_two {N : ℕ} (a : Fin N → ℕ) {c : ℕ}
    (hc : c < 2) :
    (multisetOfCycleTypeTuple a).count c = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have := two_le_of_mem_multisetOfCycleTypeTuple hmem
  omega

private lemma count_multisetOfCycleTypeTuple_eq_zero_of_gt {N : ℕ} (a : Fin N → ℕ) {c : ℕ}
    (hc : N < c) :
    (multisetOfCycleTypeTuple a).count c = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  obtain ⟨i, _, rfl, _⟩ := mem_multisetOfCycleTypeTuple_iff.mp hmem
  omega

private lemma sum_multisetOfCycleTypeTuple_add_zero {N : ℕ} (a : Fin (N + 1) → ℕ) :
    (multisetOfCycleTypeTuple a).sum + a 0 = ∑ i : Fin (N + 1), (i.val + 1) * a i := by
  unfold multisetOfCycleTypeTuple
  rw [Multiset.sum_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, one_mul, Fin.val_succ]
  have hfilter :
      (Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < i.val) =
        Finset.univ.map ⟨Fin.succ, Fin.succ_injective N⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [hfilter, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Fin.val_succ, Multiset.sum_replicate, smul_eq_mul]
  rw [add_comm _ (a 0)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma permCycleTypeTuple_eq_iff_cycleType_eq {N : ℕ} {a : Fin N → ℕ}
    (ha : a ∈ cycleTypeTuples N) (σ : Perm (Fin N)) :
    permCycleTypeTuple σ = a ↔ σ.cycleType = multisetOfCycleTypeTuple a := by
  rw [mem_cycleTypeTuples_iff] at ha
  constructor
  · rintro rfl
    rw [Multiset.ext]
    intro c
    by_cases hc2 : c < 2
    · rw [count_multisetOfCycleTypeTuple_eq_zero_of_lt_two _ hc2, Multiset.count_eq_zero]
      intro hmem
      have := two_le_of_mem_cycleType hmem
      omega
    · by_cases hcN : c ≤ N
      · let i : Fin N := ⟨c - 1, by omega⟩
        have hi : 0 < i.val := by simp [i]; omega
        have hci : i.val + 1 = c := by simp [i]; omega
        rw [← hci, count_multisetOfCycleTypeTuple_of_pos _ hi, permCycleTypeTuple_of_pos σ hi]
      · rw [count_multisetOfCycleTypeTuple_eq_zero_of_gt _ (by omega), Multiset.count_eq_zero]
        intro hmem
        have hle : c ≤ N :=
          (Multiset.le_sum_of_mem hmem).trans (by simpa using σ.sum_cycleType_le)
        omega
  · intro hct
    ext i
    by_cases hi0 : i.val = 0
    · cases N with
      | zero => exact Fin.elim0 i
      | succ M =>
        have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        have hsum_σ := mem_cycleTypeTuples_iff.mp (permCycleTypeTuple_mem_cycleTypeTuples σ)
        have h0_σ :
            (multisetOfCycleTypeTuple (permCycleTypeTuple σ)).sum + permCycleTypeTuple σ 0 =
              M + 1 := by
          rw [sum_multisetOfCycleTypeTuple_add_zero, hsum_σ]
        have h0_a : (multisetOfCycleTypeTuple a).sum + a 0 = M + 1 := by
          rw [sum_multisetOfCycleTypeTuple_add_zero, ha]
        have hms_eq :
            multisetOfCycleTypeTuple (permCycleTypeTuple σ) = multisetOfCycleTypeTuple a := by
          rw [Multiset.ext]
          intro c
          by_cases hc2 : c < 2
          · rw [count_multisetOfCycleTypeTuple_eq_zero_of_lt_two _ hc2,
              count_multisetOfCycleTypeTuple_eq_zero_of_lt_two _ hc2]
          · by_cases hcN : c ≤ M + 1
            · let j : Fin (M + 1) := ⟨c - 1, by omega⟩
              have hj : 0 < j.val := by simp [j]; omega
              have hcj : j.val + 1 = c := by simp [j]; omega
              rw [← hcj, count_multisetOfCycleTypeTuple_of_pos (permCycleTypeTuple σ) hj,
                permCycleTypeTuple_of_pos σ hj, hct]
            · rw [count_multisetOfCycleTypeTuple_eq_zero_of_gt _ (by omega),
                count_multisetOfCycleTypeTuple_eq_zero_of_gt _ (by omega)]
        rw [hms_eq] at h0_σ
        omega
    · have hi : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [permCycleTypeTuple_of_pos σ hi, hct, count_multisetOfCycleTypeTuple_of_pos a hi]

private lemma denom_eq_prod_cycleTypeTuple {N : ℕ} {a : Fin N → ℕ}
    (ha : a ∈ cycleTypeTuples N) :
    (N - (multisetOfCycleTypeTuple a).sum)! * (multisetOfCycleTypeTuple a).prod *
        (∏ c ∈ (multisetOfCycleTypeTuple a).toFinset,
          ((multisetOfCycleTypeTuple a).count c)!) =
      ∏ i : Fin N, (i.val + 1) ^ a i * (a i).factorial := by
  rw [mem_cycleTypeTuples_iff] at ha
  cases N with
  | zero =>
    have hm : multisetOfCycleTypeTuple a = 0 := by
      unfold multisetOfCycleTypeTuple
      simp
    simp [hm]
  | succ M =>
    have hsum0 : (multisetOfCycleTypeTuple a).sum + a 0 = M + 1 := by
      rw [sum_multisetOfCycleTypeTuple_add_zero, ha]
    have hsub : M + 1 - (multisetOfCycleTypeTuple a).sum = a 0 := by omega
    have hfilter :
        (Finset.univ.filter fun i : Fin (M + 1) ↦ 0 < i.val) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective M⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    have hprod :
        (multisetOfCycleTypeTuple a).prod = ∏ j : Fin M, (j.val + 2) ^ a j.succ := by
      unfold multisetOfCycleTypeTuple
      rw [Multiset.prod_sum, hfilter, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Multiset.prod_replicate]
    have htoFinset_sub : (multisetOfCycleTypeTuple a).toFinset ⊆ Finset.Icc 2 (M + 1) := by
      intro c hc
      rw [Multiset.mem_toFinset] at hc
      obtain ⟨i, hi, rfl, _⟩ := mem_multisetOfCycleTypeTuple_iff.mp hc
      rw [Finset.mem_Icc]
      omega
    have hfact_prod :
        (∏ c ∈ (multisetOfCycleTypeTuple a).toFinset,
          ((multisetOfCycleTypeTuple a).count c)!) =
          ∏ j : Fin M, (a j.succ).factorial := by
      have h1 :
          (∏ c ∈ (multisetOfCycleTypeTuple a).toFinset,
            ((multisetOfCycleTypeTuple a).count c)!) =
            ∏ c ∈ Finset.Icc 2 (M + 1), ((multisetOfCycleTypeTuple a).count c)! := by
        refine Finset.prod_subset htoFinset_sub fun c _ hc ↦ ?_
        rw [Multiset.mem_toFinset] at hc
        simp [Multiset.count_eq_zero_of_notMem hc]
      rw [h1]
      refine Finset.prod_bij (fun c hc ↦ (⟨c - 2, by
        rw [Finset.mem_Icc] at hc; omega⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro c _
        exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ h
        rw [Finset.mem_Icc] at hc₁ hc₂
        have hv : c₁ - 2 = c₂ - 2 := congrArg Fin.val h
        omega
      · intro j _
        refine ⟨j.val + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext
        simp
      · intro c hc
        rw [Finset.mem_Icc] at hc
        let i : Fin (M + 1) := ⟨c - 1, by omega⟩
        have hi : 0 < i.val := by simp [i]; omega
        have hci : i.val + 1 = c := by simp [i]; omega
        have hi_succ : i = (⟨c - 2, by omega⟩ : Fin M).succ := by
          ext; simp [i]; omega
        have hc_eq : (multisetOfCycleTypeTuple a).count c = a i := by
          rw [← hci, count_multisetOfCycleTypeTuple_of_pos a hi]
        rw [hc_eq, hi_succ]
    rw [hsub, hprod, hfact_prod, Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_add, one_pow, one_mul, Fin.val_succ]
    rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- The number of permutations in $S_N$ of cycle type $a = (a_1, \dots, a_N) \in T_N$ equals
$N! / \prod_{i=1}^N i^{a_i} a_i!$. -/
theorem card_perms_of_cycleTypeTuple {N : ℕ} {a : Fin N → ℕ} (ha : a ∈ cycleTypeTuples N) :
    (Finset.univ.filter fun σ : Perm (Fin N) ↦ permCycleTypeTuple σ = a).card =
      N.factorial / ∏ i : Fin N, (i.val + 1) ^ a i * (a i).factorial := by
  have hfilter :
      (Finset.univ.filter fun σ : Perm (Fin N) ↦ permCycleTypeTuple σ = a) =
        Finset.univ.filter fun σ : Perm (Fin N) ↦ σ.cycleType = multisetOfCycleTypeTuple a := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact permCycleTypeTuple_eq_iff_cycleType_eq ha σ
  rw [hfilter, Perm.card_of_cycleType (Fin N) (multisetOfCycleTypeTuple a)]
  have hcond :
      (multisetOfCycleTypeTuple a).sum ≤ Fintype.card (Fin N) ∧
        ∀ c ∈ multisetOfCycleTypeTuple a, 2 ≤ c := by
    refine ⟨?_, fun c hc ↦ two_le_of_mem_multisetOfCycleTypeTuple hc⟩
    rw [Fintype.card_fin]
    cases N with
    | zero =>
      have hm : multisetOfCycleTypeTuple a = 0 := by
        unfold multisetOfCycleTypeTuple; simp
      simp [hm]
    | succ M =>
      have h0 := sum_multisetOfCycleTypeTuple_add_zero a
      rw [mem_cycleTypeTuples_iff.mp ha] at h0
      omega
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond)), Fintype.card_fin,
    denom_eq_prod_cycleTypeTuple ha]

/-! ### Cycle-Type Sum for $|P_N|$ (Eq. (6)) -/

/-- Predicate on a cycle-type multiplicity tuple $a = (a_1, \dots, a_N)$ asserting that $a_1 = 0$
(no fixed points) and $a_2 \ge 1$ (at least one $2$-cycle), which requires $N \ge 2$. -/
def IsTwoCycleDerangementTuple {N : ℕ} (a : Fin N → ℕ) : Prop :=
  ∃ (hN : 2 ≤ N), a ⟨0, by omega⟩ = 0 ∧ 1 ≤ a ⟨1, by omega⟩

theorem isTwoCycleDerangementTuple_def {N : ℕ} (a : Fin N → ℕ) :
    IsTwoCycleDerangementTuple a ↔
      ∃ (hN : 2 ≤ N), a ⟨0, by omega⟩ = 0 ∧ 1 ≤ a ⟨1, by omega⟩ := by
  unfold IsTwoCycleDerangementTuple; rfl

theorem isTwoCycleDerangementTuple_iff {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℕ) :
    IsTwoCycleDerangementTuple a ↔ a ⟨0, by omega⟩ = 0 ∧ 1 ≤ a ⟨1, by omega⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ (isTwoCycleDerangementTuple_def a).mpr ⟨hN, h⟩⟩

instance instDecidablePredIsTwoCycleDerangementTuple (N : ℕ) :
    DecidablePred (@IsTwoCycleDerangementTuple N) := fun a ↦
  if hN : 2 ≤ N then
    decidable_of_iff (a ⟨0, by omega⟩ = 0 ∧ 1 ≤ a ⟨1, by omega⟩)
      (isTwoCycleDerangementTuple_iff hN a).symm
  else
    isFalse fun h ↦ by
      rw [isTwoCycleDerangementTuple_def] at h
      exact hN h.1

@[simp]
theorem permCycleTypeTuple_satisfies_iff {N : ℕ} {σ : Perm (Fin N)} :
    IsTwoCycleDerangementTuple (permCycleTypeTuple σ) ↔ σ ∈ twoCycleDerangements N := by
  rw [isTwoCycleDerangementTuple_def, mem_twoCycleDerangements_iff]
  constructor
  · rintro ⟨hN, h0, h1⟩
    rw [permCycleTypeTuple_apply] at h0 h1
    simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
    refine ⟨?_, ?_⟩
    · intro x hx
      have hemp : (Finset.univ.filter fun y : Fin N ↦ σ y = y) = ∅ :=
        Finset.card_eq_zero.mp h0
      have hmem : x ∈ Finset.univ.filter fun y : Fin N ↦ σ y = y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem
    · exact Multiset.count_pos.mp (by have : 1 ≤ σ.cycleType.count 2 := h1; omega)
  · rintro ⟨hder, h2⟩
    have hN : 2 ≤ N :=
      (Multiset.le_sum_of_mem h2).trans (by simpa using σ.sum_cycleType_le)
    refine ⟨hN, ?_, ?_⟩
    · rw [permCycleTypeTuple_apply]
      simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      exact hder x
    · rw [permCycleTypeTuple_apply]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      exact Multiset.count_pos.mpr h2

/-- Cycle-type sum formula (Eq. (6)) for the number $|P_N|$ of fixed-point-free
permutations on `Fin N` with at least one $2$-cycle. -/
theorem card_twoCycleDerangements_eq_sum_cycleTypeTuples (N : ℕ) :
    (twoCycleDerangements N).card =
      ∑ a ∈ (cycleTypeTuples N).filter IsTwoCycleDerangementTuple,
        N.factorial / ∏ i : Fin N, (i.val + 1) ^ a i * (a i).factorial := by
  have hmaps :
      ∀ σ ∈ twoCycleDerangements N,
        permCycleTypeTuple σ ∈ (cycleTypeTuples N).filter IsTwoCycleDerangementTuple := by
    intro σ hσ
    exact Finset.mem_filter.mpr ⟨permCycleTypeTuple_mem_cycleTypeTuples σ,
      permCycleTypeTuple_satisfies_iff.mpr hσ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha
  have hfib :
      ((twoCycleDerangements N).filter fun σ ↦ permCycleTypeTuple σ = a) =
        Finset.univ.filter fun σ : Perm (Fin N) ↦ permCycleTypeTuple σ = a := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact permCycleTypeTuple_satisfies_iff.mp ha.2
  rw [hfib, card_perms_of_cycleTypeTuple ha.1]

/-! ### Restricted Partitions and Summand Count -/

/-- The finite set of partitions of $m$ into exactly $r$ parts, each at least $2$. -/
def partitionsExactPartsGeTwo (m r : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter fun p ↦ p.parts.card = r ∧ ∀ x ∈ p.parts, 2 ≤ x

theorem partitionsExactPartsGeTwo_def (m r : ℕ) :
    partitionsExactPartsGeTwo m r =
      Finset.univ.filter fun p ↦ p.parts.card = r ∧ ∀ x ∈ p.parts, 2 ≤ x := by
  unfold partitionsExactPartsGeTwo; rfl

@[simp]
theorem mem_partitionsExactPartsGeTwo_iff {m r : ℕ} {p : Nat.Partition m} :
    p ∈ partitionsExactPartsGeTwo m r ↔ p.parts.card = r ∧ ∀ x ∈ p.parts, 2 ≤ x := by
  rw [partitionsExactPartsGeTwo_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set of partitions of $m$ into at most $r$ positive parts; its cardinality is the
restricted partition function $p_r(m)$. -/
def partitionsAtMostParts (m r : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter fun p ↦ p.parts.card ≤ r

theorem partitionsAtMostParts_def (m r : ℕ) :
    partitionsAtMostParts m r = Finset.univ.filter fun p ↦ p.parts.card ≤ r := by
  unfold partitionsAtMostParts; rfl

@[simp]
theorem mem_partitionsAtMostParts_iff {m r : ℕ} {p : Nat.Partition m} :
    p ∈ partitionsAtMostParts m r ↔ p.parts.card ≤ r := by
  rw [partitionsAtMostParts_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sum_sub_two_of_ge_two {s : Multiset ℕ} (hs : ∀ x ∈ s, 2 ≤ x) :
    (s.map (· - 2)).sum + 2 * s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 2 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have := ih ht
    omega

private lemma sum_add_two (s : Multiset ℕ) :
    (s.map (· + 2)).sum = s.sum + 2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

/-- Subtracting $2$ from each part (and dropping zeros) gives a bijection between partitions of
$N - 2$ into exactly $k - 1$ parts $\ge 2$ and partitions of $N - 2k$ into at most $k - 1$
positive parts. -/
def shiftTwoPartitionEquiv {N k : ℕ} (hk : 1 ≤ k) (hNk : 2 * k ≤ N) :
    partitionsExactPartsGeTwo (N - 2) (k - 1) ≃ partitionsAtMostParts (N - 2 * k) (k - 1) where
  toFun p := by
    have hp := mem_partitionsExactPartsGeTwo_iff.mp p.2
    have hsum : (p.1.parts.map (· - 2)).sum = N - 2 * k := by
      have h1 := sum_sub_two_of_ge_two hp.2
      rw [p.1.parts_sum, hp.1] at h1
      omega
    refine ⟨Nat.Partition.ofSums (N - 2 * k) (p.1.parts.map (· - 2)) hsum, ?_⟩
    rw [mem_partitionsAtMostParts_iff, Nat.Partition.ofSums_parts]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [hp.1])
  invFun q := by
    have hq := mem_partitionsAtMostParts_iff.mp q.2
    let z := (k - 1) - q.1.parts.card
    let parts' := (q.1.parts + Multiset.replicate z 0).map (· + 2)
    have hpos : ∀ {i}, i ∈ parts' → 0 < i := by
      intro i hi
      rw [Multiset.mem_map] at hi
      obtain ⟨y, _, rfl⟩ := hi
      omega
    have hsum : parts'.sum = N - 2 := by
      dsimp [parts', z]
      rw [sum_add_two, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero,
        q.1.parts_sum, Multiset.card_add, Multiset.card_replicate]
      omega
    refine ⟨⟨parts', hpos, hsum⟩, ?_⟩
    rw [mem_partitionsExactPartsGeTwo_iff]
    refine ⟨?_, ?_⟩
    · dsimp [parts', z]
      rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega
    · intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      omega
  left_inv p := by
    ext : 1
    apply Nat.Partition.ext
    dsimp [Nat.Partition.ofSums]
    have hp := mem_partitionsExactPartsGeTwo_iff.mp p.2
    set l := p.1.parts.map (· - 2)
    have hsplit : l.filter (· ≠ 0) + l.filter (· = 0) = l := by
      simpa only [ne_eq, Decidable.not_not] using Multiset.filter_add_not (· ≠ 0) l
    have hzeros :
        l.filter (· = 0) = Multiset.replicate ((k - 1) - (l.filter (· ≠ 0)).card) 0 := by
      have hcard : (l.filter (· ≠ 0)).card + (l.filter (· = 0)).card = k - 1 := by
        have := congrArg Multiset.card hsplit
        rw [Multiset.card_add] at this
        simpa [l, hp.1] using this
      have hrep : l.filter (· = 0) = Multiset.replicate (l.filter (· = 0)).card 0 := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
      rw [hrep]
      congr 1
      omega
    rw [← hzeros, hsplit]
    dsimp [l]
    rw [Multiset.map_map]
    have hcongr : p.1.parts.map ((· + 2) ∘ (· - 2)) = p.1.parts.map id := by
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have hx2 := hp.2 x hx
      simp only [Function.comp_apply, id_eq]
      omega
    rw [hcongr, Multiset.map_id]
  right_inv q := by
    ext : 1
    apply Nat.Partition.ext
    dsimp [Nat.Partition.ofSums]
    rw [Multiset.map_map]
    set m0 := q.1.parts + Multiset.replicate ((k - 1) - q.1.parts.card) 0
    have hid : m0.map ((· - 2) ∘ (· + 2)) = m0.map id := by
      refine Multiset.map_congr rfl fun y _ ↦ ?_
      simp
    rw [hid, Multiset.map_id]
    dsimp [m0]
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun y hy ↦ (q.1.parts_pos hy).ne'),
      Multiset.filter_eq_nil.mpr (fun y hy ↦ by
        rw [Multiset.mem_replicate] at hy
        simp [hy.2]), add_zero]

private def multisetOfTuple {N : ℕ} (a : Fin N → ℕ) : Multiset ℕ :=
  ∑ i : Fin N, Multiset.replicate (a i) (i.val + 1)

private lemma card_multisetOfTuple {N : ℕ} (a : Fin N → ℕ) :
    (multisetOfTuple a).card = ∑ i : Fin N, a i := by
  unfold multisetOfTuple
  rw [Multiset.card_sum]
  simp

private lemma sum_multisetOfTuple {N : ℕ} (a : Fin N → ℕ) :
    (multisetOfTuple a).sum = ∑ i : Fin N, (i.val + 1) * a i := by
  unfold multisetOfTuple
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma count_multisetOfTuple {N : ℕ} (a : Fin N → ℕ) (i : Fin N) :
    (multisetOfTuple a).count (i.val + 1) = a i := by
  unfold multisetOfTuple
  rw [Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Multiset.count_replicate, ite_eq_right_iff]
    intro heq
    exfalso
    apply hji
    ext
    omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_univ i)

private lemma count_multisetOfTuple_eq_zero_of_zero {N : ℕ} (a : Fin N → ℕ) :
    (multisetOfTuple a).count 0 = 0 := by
  unfold multisetOfTuple
  rw [Multiset.count_sum']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Multiset.mem_replicate]

private lemma count_multisetOfTuple_eq_zero_of_gt {N : ℕ} (a : Fin N → ℕ) {c : ℕ} (hc : N < c) :
    (multisetOfTuple a).count c = 0 := by
  unfold multisetOfTuple
  rw [Multiset.count_sum']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Multiset.count_replicate, ite_eq_right_iff]
  omega

private lemma sigma_partition_ext {N : ℕ}
    {x y : Σ k : Finset.Icc 1 (N / 2), partitionsExactPartsGeTwo (N - 2) (k.1 - 1)}
    (hk : x.1.1 = y.1.1) (hp : x.2.1.parts = y.2.1.parts) : x = y := by
  rcases x with ⟨⟨kx, hkx⟩, ⟨px, hpx⟩⟩
  rcases y with ⟨⟨ky, hky⟩, ⟨py, hpy⟩⟩
  dsimp at hk hp
  subst hk
  have hp_eq : px = py := Nat.Partition.ext hp
  subst hp_eq
  rfl

/-- Bijection between cycle-type tuples $a \in T_N$ with $a_1 = 0$ and $a_2 \ge 1$ and pairs
$(k, p)$ where $1 \le k \le \lfloor N/2 \rfloor$ is the total number of cycles and $p$ is a
partition of $N - 2$ into $k - 1$ parts $\ge 2$ (obtained by removing one $2$-cycle). -/
def twoCycleDerangementTupleSigmaEquiv (N : ℕ) :
    {a // a ∈ (cycleTypeTuples N).filter IsTwoCycleDerangementTuple} ≃
      Σ k : Finset.Icc 1 (N / 2), partitionsExactPartsGeTwo (N - 2) (k.1 - 1) where
  toFun a := by
    obtain ⟨ha_mem, ha_two⟩ := Finset.mem_filter.mp a.2
    have ha_sum : ∑ i : Fin N, (i.val + 1) * a.1 i = N := mem_cycleTypeTuples_iff.mp ha_mem
    rw [isTwoCycleDerangementTuple_def] at ha_two
    have hN : 2 ≤ N := ha_two.1
    have ha0 : a.1 ⟨0, by omega⟩ = 0 := ha_two.2.1
    have ha1 : 1 ≤ a.1 ⟨1, by omega⟩ := ha_two.2.2
    let k := ∑ i : Fin N, a.1 i
    have hk1 : 1 ≤ k :=
      ha1.trans (Finset.single_le_sum (f := fun j : Fin N ↦ a.1 j)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨1, by omega⟩ : Fin N)))
    have h2k : 2 * k ≤ N := by
      have hmul : 2 * k = ∑ i : Fin N, 2 * a.1 i := by
        dsimp [k]
        rw [Finset.mul_sum]
      rw [hmul]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) ha_sum.le
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, ha0]
        simp
      · exact Nat.mul_le_mul_right (a.1 i) (by omega)
    have hkIcc : k ∈ Finset.Icc 1 (N / 2) :=
      Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by omega)⟩
    let M := multisetOfTuple a.1
    have h2M : 2 ∈ M := by
      rw [← Multiset.count_pos]
      have h2eq : (⟨1, by omega⟩ : Fin N).val + 1 = 2 := rfl
      rw [← h2eq, count_multisetOfTuple]
      omega
    have hM_ge2 : ∀ x ∈ M, 2 ≤ x := by
      intro x hx
      rw [← Multiset.count_pos] at hx
      by_contra hlt
      have hx01 : x = 0 ∨ x = 1 := by omega
      rcases hx01 with rfl | rfl
      · rw [count_multisetOfTuple_eq_zero_of_zero] at hx
        omega
      · have h1eq : (⟨0, by omega⟩ : Fin N).val + 1 = 1 := rfl
        rw [← h1eq, count_multisetOfTuple, ha0] at hx
        omega
    let P := M.erase 2
    have hcons : 2 ::ₘ P = M := Multiset.cons_erase h2M
    have hP_ge2 : ∀ x ∈ P, 2 ≤ x := fun x hx ↦ hM_ge2 x (Multiset.mem_of_mem_erase hx)
    have hP_pos : ∀ {x}, x ∈ P → 0 < x := fun hx ↦ lt_of_lt_of_le (by norm_num) (hP_ge2 _ hx)
    have hP_sum : P.sum = N - 2 := by
      have hs := congrArg Multiset.sum hcons
      rw [Multiset.sum_cons, sum_multisetOfTuple, ha_sum] at hs
      omega
    have hP_card : P.card = k - 1 := by
      have hc := congrArg Multiset.card hcons
      rw [Multiset.card_cons, card_multisetOfTuple] at hc
      dsimp [k]
      omega
    exact ⟨⟨k, hkIcc⟩, ⟨⟨P, hP_pos, hP_sum⟩,
      mem_partitionsExactPartsGeTwo_iff.mpr ⟨hP_card, hP_ge2⟩⟩⟩
  invFun s := by
    rcases s with ⟨⟨k, hkIcc⟩, ⟨p, hp⟩⟩
    rw [Finset.mem_Icc] at hkIcc
    rw [mem_partitionsExactPartsGeTwo_iff] at hp
    dsimp at hp
    have h2k : 2 * k ≤ N := by
      have := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp hkIcc.2
      omega
    have hN : 2 ≤ N := by omega
    let M : Multiset ℕ := 2 ::ₘ p.parts
    have hM_sum : M.sum = N := by
      dsimp [M]
      rw [Multiset.sum_cons, p.parts_sum]
      omega
    have hM_ge2 : ∀ x ∈ M, 2 ≤ x := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hp.2 x hx
    have hM_leN : ∀ x ∈ M, x ≤ N := fun x hx ↦ (Multiset.le_sum_of_mem hx).trans_eq hM_sum
    let a : Fin N → ℕ := fun i ↦ M.count (i.val + 1)
    have ha_sum : ∑ i : Fin N, (i.val + 1) * a i = N := by
      have hsub : M.toFinset ⊆ Finset.Icc 1 N := by
        intro x hx
        rw [Multiset.mem_toFinset] at hx
        rw [Finset.mem_Icc]
        exact ⟨le_trans (by norm_num) (hM_ge2 x hx), hM_leN x hx⟩
      have h1 :
          ∑ i : Fin N, (i.val + 1) * a i = ∑ x ∈ Finset.Icc 1 N, x * M.count x := by
        refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ ?_
        · intro i _
          rw [Finset.mem_Icc]
          omega
        · intro i₁ _ i₂ _ h
          ext; omega
        · intro x hx
          rw [Finset.mem_Icc] at hx
          exact ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro i _
          rfl
      rw [h1, ← Finset.sum_subset hsub (fun x _ hx ↦ by
        rw [Multiset.mem_toFinset] at hx
        simp [Multiset.count_eq_zero_of_notMem hx])]
      conv_rhs => rw [← hM_sum, Finset.sum_multiset_count]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    have ha0 : a ⟨0, by omega⟩ = 0 := by
      dsimp [a]
      rw [Multiset.count_eq_zero]
      intro hmem
      have := hM_ge2 1 hmem
      omega
    have ha1 : 1 ≤ a ⟨1, by omega⟩ := by
      dsimp [a, M]
      simp
    exact ⟨a, Finset.mem_filter.mpr
      ⟨mem_cycleTypeTuples_iff.mpr ha_sum,
        (isTwoCycleDerangementTuple_def a).mpr ⟨hN, ha0, ha1⟩⟩⟩
  left_inv a := by
    ext i
    obtain ⟨_, ha_two⟩ := Finset.mem_filter.mp a.2
    rw [isTwoCycleDerangementTuple_def] at ha_two
    obtain ⟨hN, _, ha1⟩ := ha_two
    have h2M : 2 ∈ multisetOfTuple a.1 := by
      rw [← Multiset.count_pos]
      have h2eq : (⟨1, by omega⟩ : Fin N).val + 1 = 2 := rfl
      rw [← h2eq, count_multisetOfTuple]
      omega
    change (2 ::ₘ (multisetOfTuple a.1).erase 2).count (i.val + 1) = a.1 i
    rw [Multiset.cons_erase h2M, count_multisetOfTuple]
  right_inv s := by
    rcases s with ⟨⟨k, hkIcc⟩, ⟨p, hp⟩⟩
    rw [Finset.mem_Icc] at hkIcc
    rw [mem_partitionsExactPartsGeTwo_iff] at hp
    dsimp at hp
    have h2k : 2 * k ≤ N := by
      have := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp hkIcc.2
      omega
    have hN : 2 ≤ N := by omega
    let M : Multiset ℕ := 2 ::ₘ p.parts
    have hM_sum : M.sum = N := by
      dsimp [M]; rw [Multiset.sum_cons, p.parts_sum]; omega
    have hM_ge2 : ∀ x ∈ M, 2 ≤ x := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hp.2 x hx
    have hM_leN : ∀ x ∈ M, x ≤ N := fun x hx ↦ (Multiset.le_sum_of_mem hx).trans_eq hM_sum
    let a : Fin N → ℕ := fun i ↦ M.count (i.val + 1)
    have hM_eq : multisetOfTuple a = M := by
      rw [Multiset.ext]
      intro c
      by_cases hc0 : c = 0
      · subst hc0
        rw [count_multisetOfTuple_eq_zero_of_zero]
        symm
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hM_ge2 0 hmem
        omega
      · by_cases hcN : c ≤ N
        · let i : Fin N := ⟨c - 1, by omega⟩
          have hci : i.val + 1 = c := by simp [i]; omega
          rw [← hci, count_multisetOfTuple]
        · rw [count_multisetOfTuple_eq_zero_of_gt _ (by omega)]
          symm
          rw [Multiset.count_eq_zero]
          intro hmem
          have := hM_leN c hmem
          omega
    have hk_eq : ∑ i : Fin N, a i = k := by
      have h1 := congrArg Multiset.card hM_eq
      rw [card_multisetOfTuple] at h1
      dsimp [M] at h1
      rw [Multiset.card_cons, hp.1] at h1
      omega
    refine sigma_partition_ext ?_ ?_
    · change ∑ i : Fin N, a i = k
      exact hk_eq
    · change (multisetOfTuple a).erase 2 = p.parts
      rw [hM_eq]
      exact Multiset.erase_cons_head 2 p.parts

/-- The number of cycle-type tuples $a \in T_N$ with $a_1 = 0$ and $a_2 \ge 1$ equals
$\sum_{k=1}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$. -/
theorem card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts (N : ℕ) :
    ((cycleTypeTuples N).filter IsTwoCycleDerangementTuple).card =
      ∑ k ∈ Finset.Icc 1 (N / 2), (partitionsAtMostParts (N - 2 * k) (k - 1)).card := by
  rw [← Fintype.card_coe ((cycleTypeTuples N).filter IsTwoCycleDerangementTuple),
    Fintype.card_congr (twoCycleDerangementTupleSigmaEquiv N), Fintype.card_sigma]
  have hsum :
      (∑ k : Finset.Icc 1 (N / 2),
        Fintype.card (partitionsExactPartsGeTwo (N - 2) (k.1 - 1))) =
      ∑ k ∈ Finset.Icc 1 (N / 2),
        Fintype.card (partitionsExactPartsGeTwo (N - 2) (k - 1)) :=
    Finset.sum_coe_sort (Finset.Icc 1 (N / 2))
      (fun k ↦ Fintype.card (partitionsExactPartsGeTwo (N - 2) (k - 1)))
  rw [hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have h2k : 2 * k ≤ N := by
    have := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp hk.2
    omega
  simpa only [Fintype.card_coe] using Fintype.card_congr (shiftTwoPartitionEquiv hk.1 h2k)

/-- For $N \ge 3$, the $k = 1$ summand $p_0(N - 2)$ vanishes, so the number of cycle-type tuples
contributing to $|P_N|$ equals $\sum_{k=2}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k)$. -/
theorem card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts_from_two {N : ℕ}
    (hN : 3 ≤ N) :
    ((cycleTypeTuples N).filter IsTwoCycleDerangementTuple).card =
      ∑ k ∈ Finset.Icc 2 (N / 2), (partitionsAtMostParts (N - 2 * k) (k - 1)).card := by
  rw [card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts]
  have hIcc : Finset.Icc 1 (N / 2) = insert 1 (Finset.Icc 2 (N / 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hzero : (partitionsAtMostParts (N - 2 * 1) (1 - 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_partitionsAtMostParts_iff, Nat.sub_self, Nat.le_zero, Multiset.card_eq_zero] at hp
    have hs := p.parts_sum
    rw [hp, Multiset.sum_zero] at hs
    omega
  rw [hzero, zero_add]

end Papers.arxiv_2003_06269
