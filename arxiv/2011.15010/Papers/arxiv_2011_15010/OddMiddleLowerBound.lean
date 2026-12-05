module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2011_15010.MinorDefs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Odd Middle Case: Exact Small-$k$ Lower Bounds and Super-Constant Remainder

This module establishes exact small-$k$ lower bounds, $(3, 7)$ extremal block structure, and
asymptotic lower bounds on the extremal zero-one matrix function $\alpha(k, 2k + 1)$ from Section
3.2 of Chengcheng Yang's *A Problem of Erd\"{o}s Concerning Lattice Cubes* (`arXiv:2011.15010`), in
standard Lean axioms. Every $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix avoiding $k \times k$
all-zero submatrices contains at least $3k + 4$ ones for $k \ge 1$; refining the weight-$2$ row
component decomposition without column-degree loss yields $16 \le \alpha(3, 7)$,
$20 \le \alpha(4, 9)$, $23 \le \alpha(5, 11)$, the canonical row/column block form for extremal
$(3, 7)$ matrices, and the general bound $k \le 4C^2 + 8C$ whenever a $(2k + 1) \times (2k + 1)$
matrix has at most $3k + C$ ones. Consequently, $\alpha(k, 2k + 1) - 3k \to +\infty$ as
$k \to \infty$.

## Main declarations

* `Papers.arxiv_2011_15010.four_add_three_mul_le_alpha_odd_mid`: uniform baseline lower bound
  $3k + 4 \le \alpha(k, 2k + 1)$ for all $k \ge 1$.
* `Papers.arxiv_2011_15010.sixteen_le_alpha_three_seven`,
  `Papers.arxiv_2011_15010.twenty_le_alpha_four_nine`,
  `Papers.arxiv_2011_15010.twenty_three_le_alpha_five_eleven`: exact small-$k$ lower bounds
  $16 \le \alpha(3, 7)$, $20 \le \alpha(4, 9)$, and $23 \le \alpha(5, 11)$.
* `Papers.arxiv_2011_15010.eq_canonical_blocks_of_onesCount_eq_sixteen`: canonical row/column
  block decomposition of any $7 \times 7$ $\{0, 1\}$-matrix avoiding $3 \times 3$ zero minors with
  $16$ ones.
* `Papers.arxiv_2011_15010.surplus_sq_lower_bound_of_hasNoZeroMinor`: any $(2k + 1) \times
  (2k + 1)$ $\{0, 1\}$-matrix with no $k \times k$ zero minor and at most $3k + C$ ones satisfies
  $k \le 4C^2 + 8C$.
* `Papers.arxiv_2011_15010.forall_exists_gt_three_mul_add`: for every $C \in \mathbb{N}$,
  $3k + C < \alpha(k, 2k + 1)$ for all sufficiently large $k$.
* `Papers.arxiv_2011_15010.tendsto_alpha_odd_mid_sub_three_mul_atTop`: divergence
  $\alpha(k, 2k + 1) - 3k \to +\infty$ as $k \to \infty$.
* `Papers.arxiv_2011_15010.not_exists_add_bound_alpha_odd_mid` and
  `Papers.arxiv_2011_15010.not_exists_tendsto_alpha_odd_mid_sub_three_mul`: refutations of
  boundedness $\alpha(k, 2k + 1) \le 3k + C$ and additive convergence $\alpha(k, 2k + 1) - 3k \to
  c$.

## Source correspondence

* `part2.tex` (lines 305--318, 497): small-$k$ values at $k = 3, 4,
  5$ and asymptotic discussion at the end of Section 3.2 concerning $\alpha(k, 2k + 1)$ relative to
  $3k$ as $k \to \infty$.

## Formalization Notes

* In the final sentence of Section 3.2's theorem (`part2.tex`, line
  497, `arXiv:2011.15010v1`), while the slope $(3a + 1) / a$ of the linear upper bounds for fixed
  $a \ge 1$ converges to $3$ as $a \to \infty$ (so $\alpha(k, 2k + 1) / k \to 3$), the literal
  additive statement that $\alpha(k, 2k + 1)$ converges to $3k$ plus a constant as $k \to \infty$
  does not hold: the remainder term $\alpha(k, 2k + 1) - 3k$ grows at least on the order of
  $\sqrt{k}$ (`surplus_sq_lower_bound_of_hasNoZeroMinor`) and diverges to $+\infty$
  (`tendsto_alpha_odd_mid_sub_three_mul_atTop`, `not_exists_tendsto_alpha_odd_mid_sub_three_mul`).
-/

public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Column-Support and Finite-Averaging Helpers -/

section ColumnSupportHelpers

private def nonnullCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (X : Finset (Fin m)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ X, A i j ≠ 0)

private lemma mem_nonnullCols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {X : Finset (Fin m)}
    {j : Fin n} : j ∈ nonnullCols A X ↔ ∃ i ∈ X, A i j ≠ 0 := by simp [nonnullCols]

private lemma nonnullCols_union {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (X Y : Finset (Fin m)) :
    nonnullCols A (X ∪ Y) = nonnullCols A X ∪ nonnullCols A Y := by
  ext j; simp only [Finset.mem_union, mem_nonnullCols]; aesop

private lemma nonnullCols_insert {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (X : Finset (Fin m)) :
    nonnullCols A (insert i X) = nonnullCols A {i} ∪ nonnullCols A X := by
  rw [← Finset.singleton_union, nonnullCols_union]

private lemma nonnullCols_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    {X Y : Finset (Fin m)} (hXY : X ⊆ Y) : nonnullCols A X ⊆ nonnullCols A Y := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := mem_nonnullCols.mp hj
  exact mem_nonnullCols.mpr ⟨i, hXY hi, hij⟩

private lemma nonnullCols_biUnion {α : Type*} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) (𝒮 : Finset α) (f : α → Finset (Fin m)) :
    nonnullCols A (𝒮.biUnion f) = 𝒮.biUnion (fun s ↦ nonnullCols A (f s)) := by
  ext j; simp only [Finset.mem_biUnion, mem_nonnullCols]; aesop

private lemma card_nonnullCols_singleton {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (i : Fin m) : #(nonnullCols A {i}) = rowSum A i := by
  rw [rowSum_eq_card_filter h01 i]
  congr 1; ext j; simp [nonnullCols, h01.ne_zero_iff_eq_one i j]

private lemma card_nonnullCols_le_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (X : Finset (Fin m)) :
    #(nonnullCols A X) ≤ ∑ i ∈ X, rowSum A i :=
  card_nonnull_cols_le_sum_rowSum h01 X

private lemma card_nonnullCols_insert_le_add_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) {i : Fin m} {B : Finset (Fin m)}
    (hrow : rowSum A i = 2) (hnd : ¬ Disjoint (nonnullCols A {i}) (nonnullCols A B)) :
    #(nonnullCols A (insert i B)) ≤ #(nonnullCols A B) + 1 := by
  rw [nonnullCols_insert]
  have hcard_i : #(nonnullCols A {i}) = 2 := by
    rw [card_nonnullCols_singleton h01, hrow]
  have hinter : 1 ≤ #(nonnullCols A {i} ∩ nonnullCols A B) :=
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
  have hunion := Finset.card_union_add_card_inter (nonnullCols A {i}) (nonnullCols A B)
  omega

private lemma card_nonnullCols_ge_of_hasNoZeroMinor {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ} (hA : HasNoZeroMinor k A)
    {X : Finset (Fin (2 * k + 1))} (hX : #X = k) :
    k + 2 ≤ #(nonnullCols A X) := by
  have h := (hasNoZeroMinor_iff_card_nonnull_cols hk (by omega) A).mp hA X hX
  change (2 * k + 1) - k + 1 ≤ #(nonnullCols A X) at h
  omega

private lemma exists_subset_card_eq_and_sum_ge {α : Type*} (U : Finset α)
    (w : α → ℕ) {s : ℕ} (hs : s ≤ #U) :
    ∃ S ⊆ U, #S = s ∧ s * (∑ x ∈ U, w x) ≤ #U * (∑ x ∈ S, w x) := by
  classical
  induction s generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset U, rfl, by simp⟩
  | succ s ih =>
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀U, hmax⟩ := Finset.exists_max_image U w hUne
    let U' := U.erase x₀
    have hcardU' : #U' + 1 = #U := by
      rw [Finset.card_erase_of_mem hx₀U]
      omega
    obtain ⟨S', hS'U', hcardS', hsumS'⟩ := ih U' (by omega)
    refine ⟨insert x₀ S', ?_, ?_, ?_⟩
    · exact Finset.insert_subset hx₀U (hS'U'.trans (Finset.erase_subset x₀ U))
    · rw [Finset.card_insert_of_notMem (fun hx ↦ (Finset.mem_erase.mp (hS'U' hx)).1 rfl), hcardS']
    · have hx₀nS' : x₀ ∉ S' := fun hx ↦ (Finset.mem_erase.mp (hS'U' hx)).1 rfl
      have hsumU_eq : ∑ x ∈ U, w x = w x₀ + ∑ x ∈ U', w x :=
        (Finset.add_sum_erase U w hx₀U).symm
      have hsumS_eq : ∑ x ∈ insert x₀ S', w x = w x₀ + ∑ x ∈ S', w x :=
        Finset.sum_insert hx₀nS'
      have hsdiff_card : #(U' \ S') + s = #U' := by
        have := Finset.card_sdiff_add_card_eq_card hS'U'
        omega
      have hsdiff_sum : ∑ x ∈ U' \ S', w x ≤ #(U' \ S') * w x₀ := by
        calc ∑ x ∈ U' \ S', w x
            ≤ ∑ _x ∈ U' \ S', w x₀ :=
              Finset.sum_le_sum fun y hy ↦
                hmax y ((Finset.erase_subset x₀ U) (Finset.sdiff_subset hy))
          _ = #(U' \ S') * w x₀ := by simp
      have hsplitU' : ∑ x ∈ U', w x = ∑ x ∈ U' \ S', w x + ∑ x ∈ S', w x :=
        (Finset.sum_sdiff hS'U').symm
      have hrest : (∑ x ∈ U', w x) + s * w x₀ ≤ (∑ x ∈ S', w x) + #U' * w x₀ := by
        calc (∑ x ∈ U', w x) + s * w x₀
            = (∑ x ∈ U' \ S', w x) + s * w x₀ + ∑ x ∈ S', w x := by rw [hsplitU']; ring
          _ ≤ #(U' \ S') * w x₀ + s * w x₀ + ∑ x ∈ S', w x := by omega
          _ = (#(U' \ S') + s) * w x₀ + ∑ x ∈ S', w x := by ring
          _ = (∑ x ∈ S', w x) + #U' * w x₀ := by rw [hsdiff_card]; ring
      rw [hsumU_eq, hsumS_eq, ← hcardU']
      nlinarith

end ColumnSupportHelpers

/-! ## Row-Weight Partition and Baseline `3 * k + 4` Lower Bound -/

section RowWeightPartition

private def rowsZero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ rowSum A i = 0)

private def rowsOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ rowSum A i = 1)

private def rowsTwo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ rowSum A i = 2)

private def rowsGeThree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ 3 ≤ rowSum A i)

private lemma disjoint_rowsZero_rowsOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Disjoint (rowsZero A) (rowsOne A) := by
  rw [Finset.disjoint_left]
  intro i h0 h1
  simp only [rowsZero, rowsOne, Finset.mem_filter] at h0 h1
  omega

private lemma disjoint_rowsZeroOne_rowsTwo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Disjoint (rowsZero A ∪ rowsOne A) (rowsTwo A) := by
  rw [Finset.disjoint_left]
  intro i h01 h2
  simp only [rowsZero, rowsOne, rowsTwo, Finset.mem_union, Finset.mem_filter] at h01 h2
  rcases h01 with h0 | h1 <;> omega

private lemma disjoint_rowsLeTwo_rowsGeThree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Disjoint (rowsZero A ∪ rowsOne A ∪ rowsTwo A) (rowsGeThree A) := by
  rw [Finset.disjoint_left]
  intro i h012 h3
  simp only [rowsZero, rowsOne, rowsTwo, rowsGeThree, Finset.mem_union, Finset.mem_filter]
    at h012 h3
  rcases h012 with (h0 | h1) | h2 <;> omega

private lemma rows_union_eq_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    rowsZero A ∪ rowsOne A ∪ rowsTwo A ∪ rowsGeThree A = Finset.univ := by
  ext i
  simp only [rowsZero, rowsOne, rowsTwo, rowsGeThree, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  omega

private lemma card_rows_partition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    #(rowsZero A) + #(rowsOne A) + #(rowsTwo A) + #(rowsGeThree A) = m := by
  have hu := congrArg Finset.card (rows_union_eq_univ A)
  rw [Finset.card_union_of_disjoint (disjoint_rowsLeTwo_rowsGeThree A),
    Finset.card_union_of_disjoint (disjoint_rowsZeroOne_rowsTwo A),
    Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A), Finset.card_fin] at hu
  exact hu

private lemma sum_rowsZero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    ∑ i ∈ rowsZero A, rowSum A i = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ (Finset.mem_filter.mp hi).2

private lemma sum_rowsOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    ∑ i ∈ rowsOne A, rowSum A i = #(rowsOne A) := by
  calc ∑ i ∈ rowsOne A, rowSum A i
      = ∑ _i ∈ rowsOne A, 1 := Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2
    _ = #(rowsOne A) := by simp

private lemma onesCount_add_deficit_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) :
    onesCount A + 2 * #(rowsZero A) + #(rowsOne A) =
      2 * m + ∑ i ∈ rowsGeThree A, (rowSum A i - 2) := by
  rw [onesCount_eq_sum_rowSum h01, ← rows_union_eq_univ A,
    Finset.sum_union (disjoint_rowsLeTwo_rowsGeThree A),
    Finset.sum_union (disjoint_rowsZeroOne_rowsTwo A),
    Finset.sum_union (disjoint_rowsZero_rowsOne A), sum_rowsZero, sum_rowsOne]
  have hs2 : ∑ i ∈ rowsTwo A, rowSum A i = 2 * #(rowsTwo A) := by
    calc ∑ i ∈ rowsTwo A, rowSum A i
        = ∑ _i ∈ rowsTwo A, 2 := Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2
      _ = 2 * #(rowsTwo A) := by simp [mul_comm]
  have hs3 : ∑ i ∈ rowsGeThree A, rowSum A i =
      2 * #(rowsGeThree A) + ∑ i ∈ rowsGeThree A, (rowSum A i - 2) := by
    have hcongr : ∑ i ∈ rowsGeThree A, rowSum A i =
        ∑ i ∈ rowsGeThree A, (2 + (rowSum A i - 2)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi3 : 3 ≤ rowSum A i := (Finset.mem_filter.mp hi).2
      omega
    rw [hcongr, Finset.sum_add_distrib]
    simp [mul_comm]
  have hpart := card_rows_partition A
  omega

private lemma card_rowsZero_add_rowsOne_lt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    #(rowsZero A) + #(rowsOne A) + 1 ≤ k := by
  by_contra! hge
  have hcard : k ≤ #(rowsZero A ∪ rowsOne A) := by
    rw [Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)]
    omega
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hcard
  have hcol : k + 2 ≤ #(nonnullCols A X) := card_nonnullCols_ge_of_hasNoZeroMinor hk hA hXcard
  have hsum : ∑ i ∈ X, rowSum A i ≤ k := by
    calc ∑ i ∈ X, rowSum A i
        ≤ ∑ _i ∈ X, 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi01 := hXsub hi
          simp only [rowsZero, rowsOne, Finset.mem_union, Finset.mem_filter] at hi01
          rcases hi01 with h0 | h1 <;> omega
      _ = k := by simp [hXcard]
  have hle := card_nonnullCols_le_sum h01 X
  omega

private lemma le_card_rowsLeTwo_of_lt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) (hlt : onesCount A < 4 * k + 5) :
    k ≤ #(rowsZero A) + #(rowsOne A) + #(rowsTwo A) := by
  by_contra! hlt_card
  let R012 := rowsZero A ∪ rowsOne A ∪ rowsTwo A
  have hcard012 : #R012 = #(rowsZero A) + #(rowsOne A) + #(rowsTwo A) := by
    rw [Finset.card_union_of_disjoint (disjoint_rowsZeroOne_rowsTwo A),
      Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)]
  have hpart := card_rows_partition A
  obtain ⟨Z, hZsub, hZcard⟩ :=
    Finset.exists_subset_card_eq (by omega : k - #R012 ≤ #(rowsGeThree A))
  let X := R012 ∪ Z
  have hdisj : Disjoint R012 Z :=
    Disjoint.mono_right hZsub (disjoint_rowsLeTwo_rowsGeThree A)
  have hXcard : #X = k := by
    rw [Finset.card_union_of_disjoint hdisj, hZcard]
    omega
  have hXsum : k + 2 ≤ ∑ i ∈ X, rowSum A i :=
    (card_nonnullCols_ge_of_hasNoZeroMinor hk hA hXcard).trans (card_nonnullCols_le_sum h01 X)
  have hsdiff_sub : Finset.univ \ X ⊆ rowsGeThree A := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    have huniv : i ∈ R012 ∪ rowsGeThree A := (rows_union_eq_univ A).symm ▸ hi.1
    rcases Finset.mem_union.mp huniv with h12 | h3
    · exact absurd (Finset.mem_union_left Z h12) hi.2
    · exact h3
  have hsdiff_card : #(Finset.univ \ X) = k + 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    rw [Finset.card_fin, hXcard] at this
    omega
  have hsdiff_sum : 3 * (k + 1) ≤ ∑ i ∈ Finset.univ \ X, rowSum A i := by
    calc 3 * (k + 1)
        = ∑ _i ∈ Finset.univ \ X, 3 := by simp [hsdiff_card, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ \ X, rowSum A i :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp (hsdiff_sub hi)).2
  have htot : onesCount A = ∑ i ∈ Finset.univ \ X, rowSum A i + ∑ i ∈ X, rowSum A i := by
    rw [onesCount_eq_sum_rowSum h01, ← Finset.sum_sdiff (Finset.subset_univ X)]
  omega

private lemma two_mul_rowsZero_add_rowsOne_le_of_lt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) (hlt : onesCount A < 4 * k + 5) :
    2 * #(rowsZero A) + #(rowsOne A) + 2 ≤ k := by
  have h01_lt := card_rowsZero_add_rowsOne_lt hk h01 hA
  have h012_ge := le_card_rowsLeTwo_of_lt hk h01 hA hlt
  let R01 := rowsZero A ∪ rowsOne A
  have hcard01 : #R01 = #(rowsZero A) + #(rowsOne A) :=
    Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)
  obtain ⟨Y, hYsub, hYcard⟩ :=
    Finset.exists_subset_card_eq (by omega : k - #R01 ≤ #(rowsTwo A))
  let X := R01 ∪ Y
  have hdisj : Disjoint R01 Y :=
    Disjoint.mono_right hYsub (disjoint_rowsZeroOne_rowsTwo A)
  have hXcard : #X = k := by
    rw [Finset.card_union_of_disjoint hdisj, hYcard]
    omega
  have hcol : k + 2 ≤ ∑ i ∈ X, rowSum A i :=
    (card_nonnullCols_ge_of_hasNoZeroMinor hk hA hXcard).trans (card_nonnullCols_le_sum h01 X)
  have hXsum : ∑ i ∈ X, rowSum A i = #(rowsOne A) + 2 * #Y := by
    rw [Finset.sum_union hdisj, Finset.sum_union (disjoint_rowsZero_rowsOne A),
      sum_rowsZero, sum_rowsOne, zero_add]
    have hsY : ∑ i ∈ Y, rowSum A i = 2 * #Y := by
      calc ∑ i ∈ Y, rowSum A i
          = ∑ _i ∈ Y, 2 := Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp (hYsub hi)).2
        _ = 2 * #Y := by simp [mul_comm]
    rw [hsY]
  omega

private lemma three_mul_add_four_add_excess_le_of_lt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) (hlt : onesCount A < 4 * k + 5) :
    3 * k + 4 + ∑ i ∈ rowsGeThree A, (rowSum A i - 2) ≤ onesCount A := by
  have hid := onesCount_add_deficit_eq h01
  have hdef := two_mul_rowsZero_add_rowsOne_le_of_lt hk h01 hA hlt
  omega

private lemma three_mul_add_four_le_onesCount {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    3 * k + 4 ≤ onesCount A := by
  by_cases hlt : onesCount A < 4 * k + 5
  · have h := three_mul_add_four_add_excess_le_of_lt hk h01 hA hlt
    omega
  · omega

/-- Every $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix avoiding $k \times k$ all-zero submatrices
has at least $3k + 4$ entries equal to $1$, so $3k + 4 \le \alpha(k, 2k + 1)$ for all $k \ge 1$. -/
theorem four_add_three_mul_le_alpha_odd_mid {k : ℕ} (hk : 1 ≤ k) :
    3 * k + 4 ≤ alpha k (2 * k + 1) := by
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha hk (by omega : k ≤ 2 * k + 1)
  rw [← hcnt]
  exact three_mul_add_four_le_onesCount hk h01 hA

private lemma card_rowsGeThree_le_excess {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    #(rowsGeThree A) ≤ ∑ i ∈ rowsGeThree A, (rowSum A i - 2) := by
  calc #(rowsGeThree A)
      = ∑ _i ∈ rowsGeThree A, 1 := by simp
    _ ≤ ∑ i ∈ rowsGeThree A, (rowSum A i - 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi3 : 3 ≤ rowSum A i := (Finset.mem_filter.mp hi).2
      omega

private lemma card_rowsGeThree_add_four_le {k C : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A)
    (hcnt : onesCount A ≤ 3 * k + C) (hlt : onesCount A < 4 * k + 5) :
    #(rowsGeThree A) + 4 ≤ C := by
  have hex := three_mul_add_four_add_excess_le_of_lt hk h01 hA hlt
  have hcard := card_rowsGeThree_le_excess A
  omega

end RowWeightPartition

/-! ## Weight-2 Row Closure and Un-Lossy Component Decomposition -/

section WeightTwoClosure

private def rowsLeTwo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m) :=
  rowsZero A ∪ rowsOne A ∪ rowsTwo A

private lemma rowSum_eq_two_of_mem_rowsTwo {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {i : Fin m} (hi : i ∈ rowsTwo A) : rowSum A i = 2 :=
  (Finset.mem_filter.mp hi).2

private lemma card_rowsLeTwo_add_rowsGeThree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    #(rowsLeTwo A) + #(rowsGeThree A) = m := by
  rw [rowsLeTwo, Finset.card_union_of_disjoint (disjoint_rowsZeroOne_rowsTwo A),
    Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)]
  exact card_rows_partition A

private inductive OneStepReach {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Finset (Fin m) → Prop
  | base : OneStepReach A (rowsZero A ∪ rowsOne A)
  | step {B : Finset (Fin m)} {i : Fin m} :
      OneStepReach A B → i ∈ rowsTwo A → i ∉ B →
      ¬ Disjoint (nonnullCols A {i}) (nonnullCols A B) →
      OneStepReach A (insert i B)

private lemma OneStepReach.subset_rowsLeTwo {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {B : Finset (Fin m)} (h : OneStepReach A B) : B ⊆ rowsLeTwo A := by
  induction h with
  | base => exact Finset.subset_union_left
  | step _ hi _ _ ih => exact Finset.insert_subset (Finset.mem_union_right _ hi) ih

private lemma OneStepReach.base_subset {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {B : Finset (Fin m)} (h : OneStepReach A B) : rowsZero A ∪ rowsOne A ⊆ B := by
  induction h with
  | base => exact Finset.Subset.rfl
  | step _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private lemma OneStepReach.col_deficit {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) {B : Finset (Fin m)} (h : OneStepReach A B) :
    #(nonnullCols A B) + #(rowsZero A) ≤ #B := by
  induction h with
  | base =>
    have hcard : #(rowsZero A ∪ rowsOne A) = #(rowsZero A) + #(rowsOne A) :=
      Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)
    have hcol : #(nonnullCols A (rowsZero A ∪ rowsOne A)) ≤ #(rowsOne A) := by
      calc #(nonnullCols A (rowsZero A ∪ rowsOne A))
          ≤ ∑ i ∈ rowsZero A ∪ rowsOne A, rowSum A i := card_nonnullCols_le_sum h01 _
        _ = #(rowsOne A) := by
          rw [Finset.sum_union (disjoint_rowsZero_rowsOne A), sum_rowsZero, sum_rowsOne, zero_add]
    omega
  | @step B i _ hi hni hnd ih =>
    have hcard_ins : #(insert i B) = #B + 1 := Finset.card_insert_of_notMem hni
    have hcol_ins := card_nonnullCols_insert_le_add_one h01
      (rowSum_eq_two_of_mem_rowsTwo hi) hnd
    omega

private lemma OneStepReach.card_lt {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A)
    {B : Finset (Fin (2 * k + 1))} (h : OneStepReach A B) : #B < k := by
  induction h with
  | base =>
    have hcard : #(rowsZero A ∪ rowsOne A) = #(rowsZero A) + #(rowsOne A) :=
      Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)
    have hlt := card_rowsZero_add_rowsOne_lt hk h01 hA
    omega
  | @step B i hB hi hni hnd ih =>
    have hcard_ins : #(insert i B) = #B + 1 := Finset.card_insert_of_notMem hni
    by_cases heq : #(insert i B) = k
    · have hdef := (OneStepReach.step hB hi hni hnd).col_deficit h01
      have hge := card_nonnullCols_ge_of_hasNoZeroMinor hk hA heq
      omega
    · omega

private lemma exists_maximal_oneStepReach {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    ∃ B₁ : Finset (Fin (2 * k + 1)),
      B₁ ⊆ rowsLeTwo A ∧
      rowsZero A ∪ rowsOne A ⊆ B₁ ∧
      #(nonnullCols A B₁) + #(rowsZero A) ≤ #B₁ ∧
      #B₁ < k ∧
      ∀ i ∈ rowsTwo A \ B₁, Disjoint (nonnullCols A {i}) (nonnullCols A B₁) := by
  classical
  let ℱ := (rowsLeTwo A).powerset.filter (fun B ↦ OneStepReach A B)
  have hbase_mem : rowsZero A ∪ rowsOne A ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr OneStepReach.base.subset_rowsLeTwo,
      OneStepReach.base⟩
  obtain ⟨B₁, hB₁ℱ, hmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨_, hbase_mem⟩
  have hreach : OneStepReach A B₁ := (Finset.mem_filter.mp hB₁ℱ).2
  refine ⟨B₁, hreach.subset_rowsLeTwo, hreach.base_subset, hreach.col_deficit h01,
    hreach.card_lt hk h01 hA, ?_⟩
  intro i hi
  rw [Finset.mem_sdiff] at hi
  by_contra hnd
  have hstep : OneStepReach A (insert i B₁) := OneStepReach.step hreach hi.1 hi.2 hnd
  have hins_mem : insert i B₁ ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hstep.subset_rowsLeTwo, hstep⟩
  have hle := hmax (insert i B₁) hins_mem
  rw [Finset.card_insert_of_notMem hi.2] at hle
  omega

end WeightTwoClosure

/-! ## Connected Residual Components and Crossing Bounds -/

section ConnectedPiecesAndCrossing

private def adjOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m))
    (x y : Fin m) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ¬ Disjoint (nonnullCols A {x}) (nonnullCols A {y})

private def connOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m)) :
    Fin m → Fin m → Prop :=
  Relation.ReflTransGen (adjOn A U)

private lemma adjOn_symm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {x y : Fin m} (h : adjOn A U x y) : adjOn A U y x :=
  ⟨h.2.1, h.1, fun hd ↦ h.2.2 hd.symm⟩

private lemma connOn_symm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {x y : Fin m} (h : connOn A U x y) : connOn A U y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adjOn_symm hbc)).trans ih

private noncomputable def compOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m))
    (x : Fin m) : Finset (Fin m) := by classical exact U.filter (fun y ↦ connOn A U x y)

private lemma mem_compOf_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {x y : Fin m} : y ∈ compOf A U x ↔ y ∈ U ∧ connOn A U x y := by classical simp [compOf]

private lemma self_mem_compOf {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {x : Fin m} (hx : x ∈ U) : x ∈ compOf A U x :=
  mem_compOf_iff.mpr ⟨hx, Relation.ReflTransGen.refl⟩

private lemma compOf_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m))
    (x : Fin m) : compOf A U x ⊆ U := fun _ hy ↦ (mem_compOf_iff.mp hy).1

private lemma compOf_eq_of_connOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {x y : Fin m} (hxy : connOn A U x y) : compOf A U x = compOf A U y := by
  ext z; simp only [mem_compOf_iff]
  exact ⟨fun ⟨hz, hxz⟩ ↦ ⟨hz, (connOn_symm hxy).trans hxz⟩, fun ⟨hz, hyz⟩ ↦ ⟨hz, hxy.trans hyz⟩⟩

private noncomputable def comps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m)) :
    Finset (Finset (Fin m)) := U.image (compOf A U)

private lemma comps_subset_rowsTwo {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {U : Finset (Fin m)} (hU : U ⊆ rowsTwo A) {K : Finset (Fin m)}
    (hK : K ∈ comps A U) : K ⊆ rowsTwo A := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK; exact (compOf_subset A U x).trans hU

private lemma comps_card_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} {U : Finset (Fin m)}
    {K : Finset (Fin m)} (hK : K ∈ comps A U) : 1 ≤ #K := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hK; exact Finset.card_pos.mpr ⟨x, self_mem_compOf hx⟩

private lemma comps_pairwiseDisjoint_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (U : Finset (Fin m)) : (comps A U : Set (Finset (Fin m))).PairwiseDisjoint id := by
  intro K₁ hK₁ K₂ hK₂ hne
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hK₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hK₂
  change Disjoint (compOf A U x₁) (compOf A U x₂)
  exact Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦
    hne (compOf_eq_of_connOn ((mem_compOf_iff.mp hz₁).2.trans
      (connOn_symm (mem_compOf_iff.mp hz₂).2)))

private lemma comps_pairwiseDisjoint_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (U : Finset (Fin m)) :
    (comps A U : Set (Finset (Fin m))).PairwiseDisjoint (nonnullCols A) := by
  intro K₁ hK₁ K₂ hK₂ hne
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hK₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hK₂
  change Disjoint (nonnullCols A (compOf A U x₁)) (nonnullCols A (compOf A U x₂))
  rw [Finset.disjoint_left]; intro j hj₁ hj₂
  obtain ⟨y₁, hy₁, hAy₁⟩ := mem_nonnullCols.mp hj₁
  obtain ⟨y₂, hy₂, hAy₂⟩ := mem_nonnullCols.mp hj₂
  obtain ⟨hy₁U, hcy₁⟩ := mem_compOf_iff.mp hy₁
  obtain ⟨hy₂U, hcy₂⟩ := mem_compOf_iff.mp hy₂
  have hnd : ¬ Disjoint (nonnullCols A {y₁}) (nonnullCols A {y₂}) :=
    Finset.not_disjoint_iff.mpr ⟨j,
      mem_nonnullCols.mpr ⟨y₁, Finset.mem_singleton_self y₁, hAy₁⟩,
      mem_nonnullCols.mpr ⟨y₂, Finset.mem_singleton_self y₂, hAy₂⟩⟩
  exact hne (compOf_eq_of_connOn
    ((hcy₁.trans (Relation.ReflTransGen.single ⟨hy₁U, hy₂U, hnd⟩)).trans (connOn_symm hcy₂)))

private lemma comps_biUnion_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (U : Finset (Fin m)) :
    (comps A U).biUnion id = U := by
  ext y; simp only [comps, Finset.mem_biUnion, Finset.mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hy⟩ ↦ (mem_compOf_iff.mp hy).1,
    fun hy ↦ ⟨compOf A U y, ⟨y, hy, rfl⟩, self_mem_compOf hy⟩⟩

private lemma exists_boundary_edge_of_comp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {U : Finset (Fin m)} {K : Finset (Fin m)} (hK : K ∈ comps A U)
    {S : Finset (Fin m)} (hSK : S ⊆ K) (hSne : S.Nonempty) (hKdiff : (K \ S).Nonempty) :
    ∃ s ∈ S, ∃ y ∈ K \ S, ¬ Disjoint (nonnullCols A {y}) (nonnullCols A {s}) := by
  obtain ⟨x₀, hx₀U, rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨s₀, hs₀S⟩ := hSne
  obtain ⟨z₀, hz₀diff⟩ := hKdiff
  rw [Finset.mem_sdiff] at hz₀diff
  by_contra! hall
  have hclosed : ∀ {a b : Fin m}, connOn A U a b → a ∈ S → a ∈ compOf A U x₀ → b ∈ S := by
    intro a b hab
    induction hab with
    | refl => exact fun ha _ ↦ ha
    | @tail c d hac hcd ih =>
      intro ha haK
      have hcK : c ∈ compOf A U x₀ :=
        mem_compOf_iff.mpr ⟨hcd.1, (mem_compOf_iff.mp haK).2.trans hac⟩
      have hcS : c ∈ S := ih ha haK
      have hdK : d ∈ compOf A U x₀ :=
        mem_compOf_iff.mpr ⟨hcd.2.1, (mem_compOf_iff.mp hcK).2.trans
          (Relation.ReflTransGen.single hcd)⟩
      by_contra hdS
      exact (adjOn_symm hcd).2.2 (hall c hcS d (Finset.mem_sdiff.mpr ⟨hdK, hdS⟩))
  have hsz : connOn A U s₀ z₀ :=
    (connOn_symm (mem_compOf_iff.mp (hSK hs₀S)).2).trans (mem_compOf_iff.mp hz₀diff.1).2
  exact hz₀diff.2 (hclosed hsz hs₀S (hSK hs₀S))

private lemma exists_subset_card_eq_nonnullCols_le_add_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (h01 : IsZeroOneMatrix A) {U : Finset (Fin m)}
    (hU : U ⊆ rowsTwo A) {K : Finset (Fin m)} (hK : K ∈ comps A U)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ #K) :
    ∃ S ⊆ K, #S = r ∧ #(nonnullCols A S) ≤ r + 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨x₀, hx₀U, rfl⟩ := Finset.mem_image.mp hK
      refine ⟨{x₀}, Finset.singleton_subset_iff.mpr (self_mem_compOf hx₀U),
        Finset.card_singleton x₀, ?_⟩
      rw [card_nonnullCols_singleton h01, rowSum_eq_two_of_mem_rowsTwo (hU hx₀U)]
    · obtain ⟨S, hSK, hScard, hScol⟩ := ih (by omega) (by omega)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hKdiff : (K \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨s, hsS, y, hydiff, hnd_ys⟩ := exists_boundary_edge_of_comp hK hSK hSne hKdiff
      rw [Finset.mem_sdiff] at hydiff
      have hnd_yS : ¬ Disjoint (nonnullCols A {y}) (nonnullCols A S) := fun hd ↦
        hnd_ys (Disjoint.mono_right (nonnullCols_mono A (Finset.singleton_subset_iff.mpr hsS)) hd)
      have hyTwo : y ∈ rowsTwo A := comps_subset_rowsTwo hU hK hydiff.1
      refine ⟨insert y S, Finset.insert_subset hydiff.1 hSK, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hydiff.2, hScard]
      · have hins := card_nonnullCols_insert_le_add_one h01
          (rowSum_eq_two_of_mem_rowsTwo hyTwo) hnd_yS
        omega

private lemma comp_card_nonnullCols_le_or_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) {U : Finset (Fin m)} (hU : U ⊆ rowsTwo A)
    {K : Finset (Fin m)} (hK : K ∈ comps A U) :
    #(nonnullCols A K) ≤ #K ∨ #(nonnullCols A K) = #K + 1 := by
  obtain ⟨S, hSK, hScard, hScol⟩ :=
    exists_subset_card_eq_nonnullCols_le_add_one h01 hU hK (comps_card_pos hK) le_rfl
  have hSeq : S = K := Finset.eq_of_subset_of_card_le hSK (by omega)
  subst hSeq
  omega

private lemma crossing_zeroExcess_contra {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A)
    {U : Finset (Fin (2 * k + 1))} (hU : U ⊆ rowsTwo A)
    (ℱ : Finset (Finset (Fin (2 * k + 1))))
    (hℱsub : ℱ ⊆ comps A U)
    (hℱle : ∀ K ∈ ℱ, #(nonnullCols A K) ≤ #K)
    (B : Finset (Fin (2 * k + 1))) (hBlt : #B < k) (hBdef : #(nonnullCols A B) ≤ #B)
    (hdisjB : ∀ K ∈ ℱ, Disjoint K B ∧ Disjoint (nonnullCols A K) (nonnullCols A B)) :
    #B + ∑ K ∈ ℱ, #K < k := by
  classical
  induction ℱ using Finset.induction_on generalizing B with
  | empty => simpa using hBlt
  | @insert K₀ ℱ' hK₀n ih =>
    have hK₀comp : K₀ ∈ comps A U := hℱsub (Finset.mem_insert_self K₀ ℱ')
    have hK₀disj := hdisjB K₀ (Finset.mem_insert_self K₀ ℱ')
    rw [Finset.sum_insert hK₀n]
    by_contra! hge
    by_cases hcross : k ≤ #B + #K₀
    · obtain ⟨S, hSK₀, hScard, hScol⟩ :=
        exists_subset_card_eq_nonnullCols_le_add_one h01 hU hK₀comp
          (by omega : 1 ≤ k - #B) (by omega : k - #B ≤ #K₀)
      let X := B ∪ S
      have hdisjBS : Disjoint B S := (Disjoint.mono_left hSK₀ hK₀disj.1).symm
      have hXcard : #X = k := by
        rw [Finset.card_union_of_disjoint hdisjBS, hScard]
        omega
      have hXcol : #(nonnullCols A X) ≤ k + 1 := by
        rw [nonnullCols_union]
        have := Finset.card_union_le (nonnullCols A B) (nonnullCols A S)
        omega
      have hge_col := card_nonnullCols_ge_of_hasNoZeroMinor hk hA hXcard
      omega
    · let B' := B ∪ K₀
      have hB'card : #B' = #B + #K₀ := Finset.card_union_of_disjoint hK₀disj.1.symm
      have hB'col : #(nonnullCols A B') ≤ #(nonnullCols A B) + #K₀ := by
        rw [nonnullCols_union, Finset.card_union_of_disjoint hK₀disj.2.symm]
        have := hℱle K₀ (Finset.mem_insert_self K₀ ℱ')
        omega
      have hlt' := ih (Finset.subset_insert K₀ ℱ' |>.trans hℱsub)
        (fun K hK ↦ hℱle K (Finset.mem_insert_of_mem hK))
        B' (by omega) (by omega) ?_
      · omega
      · intro K hK
        have hKcomp : K ∈ comps A U := hℱsub (Finset.mem_insert_of_mem hK)
        have hne : K ≠ K₀ := fun heq ↦ hK₀n (heq ▸ hK)
        have hKB := hdisjB K (Finset.mem_insert_of_mem hK)
        have hr_disj : Disjoint K K₀ := comps_pairwiseDisjoint_rows A U hKcomp hK₀comp hne
        have hc_disj : Disjoint (nonnullCols A K) (nonnullCols A K₀) :=
          comps_pairwiseDisjoint_cols A U hKcomp hK₀comp hne
        exact ⟨Finset.disjoint_union_right.mpr ⟨hKB.1, hr_disj⟩,
          by rw [nonnullCols_union]; exact Finset.disjoint_union_right.mpr ⟨hKB.2, hc_disj⟩⟩

private lemma crossing_oneExcess_exists {k : ℕ}
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ} (h01 : IsZeroOneMatrix A)
    {U : Finset (Fin (2 * k + 1))} (hU : U ⊆ rowsTwo A)
    (ℱ : Finset (Finset (Fin (2 * k + 1))))
    (hℱsub : ℱ ⊆ comps A U)
    (hℱeq : ∀ K ∈ ℱ, #(nonnullCols A K) = #K + 1)
    (B : Finset (Fin (2 * k + 1))) (hBlt : #B < k)
    (hdisjB : ∀ K ∈ ℱ, Disjoint K B ∧ Disjoint (nonnullCols A K) (nonnullCols A B))
    (hge : k ≤ #B + ∑ K ∈ ℱ, #K) :
    ∃ X : Finset (Fin (2 * k + 1)), #X = k ∧
      #(nonnullCols A X) + #B ≤ #(nonnullCols A B) + k + #ℱ := by
  classical
  induction ℱ using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.sum_empty, add_zero] at hge
    omega
  | @insert K₀ ℱ' hK₀n ih =>
    have hK₀comp : K₀ ∈ comps A U := hℱsub (Finset.mem_insert_self K₀ ℱ')
    have hK₀disj := hdisjB K₀ (Finset.mem_insert_self K₀ ℱ')
    have hcardℱ : #(insert K₀ ℱ') = #ℱ' + 1 := Finset.card_insert_of_notMem hK₀n
    rw [Finset.sum_insert hK₀n] at hge
    by_cases hcross : k ≤ #B + #K₀
    · obtain ⟨S, hSK₀, hScard, hScol⟩ :=
        exists_subset_card_eq_nonnullCols_le_add_one h01 hU hK₀comp
          (by omega : 1 ≤ k - #B) (by omega : k - #B ≤ #K₀)
      let X := B ∪ S
      have hdisjBS : Disjoint B S := (Disjoint.mono_left hSK₀ hK₀disj.1).symm
      have hXcard : #X = k := by
        rw [Finset.card_union_of_disjoint hdisjBS, hScard]
        omega
      refine ⟨X, hXcard, ?_⟩
      rw [nonnullCols_union, hcardℱ]
      have := Finset.card_union_le (nonnullCols A B) (nonnullCols A S)
      omega
    · let B' := B ∪ K₀
      have hB'card : #B' = #B + #K₀ := Finset.card_union_of_disjoint hK₀disj.1.symm
      have hB'col : #(nonnullCols A B') = #(nonnullCols A B) + #K₀ + 1 := by
        rw [nonnullCols_union, Finset.card_union_of_disjoint hK₀disj.2.symm,
          hℱeq K₀ (Finset.mem_insert_self K₀ ℱ')]
        omega
      have hdisjB' : ∀ K ∈ ℱ', Disjoint K B' ∧ Disjoint (nonnullCols A K) (nonnullCols A B') := by
        intro K hK
        have hKcomp : K ∈ comps A U := hℱsub (Finset.mem_insert_of_mem hK)
        have hne : K ≠ K₀ := fun heq ↦ hK₀n (heq ▸ hK)
        have hKB := hdisjB K (Finset.mem_insert_of_mem hK)
        have hr_disj : Disjoint K K₀ := comps_pairwiseDisjoint_rows A U hKcomp hK₀comp hne
        have hc_disj : Disjoint (nonnullCols A K) (nonnullCols A K₀) :=
          comps_pairwiseDisjoint_cols A U hKcomp hK₀comp hne
        exact ⟨Finset.disjoint_union_right.mpr ⟨hKB.1, hr_disj⟩,
          by rw [nonnullCols_union]; exact Finset.disjoint_union_right.mpr ⟨hKB.2, hc_disj⟩⟩
      obtain ⟨X, hXcard, hXcol⟩ := ih ((Finset.subset_insert K₀ ℱ').trans hℱsub)
        (fun K hK ↦ hℱeq K (Finset.mem_insert_of_mem hK)) B' (by omega) hdisjB' (by omega)
      refine ⟨X, hXcard, ?_⟩
      rw [hcardℱ]
      omega

private lemma exists_unlossy_params {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    ∃ b d T m : ℕ,
      b < k ∧
      d ≤ b ∧
      #(rowsZero A) ≤ d ∧
      #(rowsZero A) + #(rowsOne A) ≤ b ∧
      b + T + #(rowsGeThree A) = 2 * k + 1 ∧
      m ≤ d + #(rowsGeThree A) ∧
      (m ≤ d + 1 ∧ b + T < k ∨
        d + 1 ≤ m ∧ ∃ sSum : ℕ, b + sSum < k ∧ (d + 1) * T ≤ m * sSum) := by
  classical
  obtain ⟨B₁, hB₁le2, h01B₁, hB₁def, hB₁lt, hB₁max⟩ :=
    exists_maximal_oneStepReach hk h01 hA
  let U := rowsTwo A \ B₁
  have hUtwo : U ⊆ rowsTwo A := Finset.sdiff_subset
  have hdisj_B₁U : Disjoint B₁ U := Finset.disjoint_sdiff
  have hunion_B₁U : B₁ ∪ U = rowsLeTwo A := by
    ext x
    change x ∈ B₁ ∪ (rowsTwo A \ B₁) ↔ x ∈ (rowsZero A ∪ rowsOne A) ∪ rowsTwo A
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hxB ↦ Finset.mem_union.mp (hB₁le2 hxB)) (fun hx ↦ Or.inr hx.1),
      fun h ↦ h.elim (fun hx01 ↦ Or.inl (h01B₁ hx01))
        (fun hx2 ↦ if hxB : x ∈ B₁ then Or.inl hxB else Or.inr ⟨hx2, hxB⟩)⟩
  have hcol_disj_U : ∀ K ∈ comps A U,
      Disjoint K B₁ ∧ Disjoint (nonnullCols A K) (nonnullCols A B₁) := by
    intro K hK
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
    have hKU : compOf A U x ⊆ U := compOf_subset A U x
    refine ⟨Disjoint.mono_left hKU hdisj_B₁U.symm, Finset.disjoint_left.mpr fun j hjK hjB₁ ↦ ?_⟩
    obtain ⟨y, hyK, hAy⟩ := mem_nonnullCols.mp hjK
    exact Finset.disjoint_left.mp (hB₁max y (hKU hyK))
      (mem_nonnullCols.mpr ⟨y, Finset.mem_singleton_self y, hAy⟩) hjB₁
  let K0 := (comps A U).filter (fun K ↦ #(nonnullCols A K) ≤ #K)
  let K1 := (comps A U).filter (fun K ↦ #(nonnullCols A K) = #K + 1)
  have hK0_sub : K0 ⊆ comps A U := Finset.filter_subset _ _
  have hK1_sub : K1 ⊆ comps A U := Finset.filter_subset _ _
  have hK01_disj : Disjoint K0 K1 := Finset.disjoint_left.mpr fun K h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hK01_union : K0 ∪ K1 = comps A U := by
    ext K; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hK ↦
      (comp_card_nonnullCols_le_or_eq h01 hUtwo hK).imp (⟨hK, ·⟩) (⟨hK, ·⟩)⟩
  let Bstar := B₁ ∪ K0.biUnion id
  have hdisj_B₁K0 : Disjoint B₁ (K0.biUnion id) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun K hK ↦ (hcol_disj_U K (hK0_sub hK)).1.symm
  have hcard_Bstar : #Bstar = #B₁ + ∑ K ∈ K0, #K := by
    rw [Finset.card_union_of_disjoint hdisj_B₁K0,
      Finset.card_biUnion ((comps_pairwiseDisjoint_rows A U).subset hK0_sub)]
    rfl
  have hBstar_lt : #Bstar < k := by
    rw [hcard_Bstar]
    exact crossing_zeroExcess_contra hk h01 hA hUtwo K0 hK0_sub
      (fun K hK ↦ (Finset.mem_filter.mp hK).2) B₁ hB₁lt (by omega)
      (fun K hK ↦ hcol_disj_U K (hK0_sub hK))
  have hcol_Bstar : #(nonnullCols A Bstar) ≤ #(nonnullCols A B₁) + ∑ K ∈ K0, #K := by
    rw [nonnullCols_union, nonnullCols_biUnion]; simp only [id_eq]
    have hdisj_c : Disjoint (nonnullCols A B₁) (K0.biUnion (nonnullCols A)) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun K hK ↦ (hcol_disj_U K (hK0_sub hK)).2.symm
    rw [Finset.card_union_of_disjoint hdisj_c,
      Finset.card_biUnion ((comps_pairwiseDisjoint_cols A U).subset hK0_sub)]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun K hK ↦ (Finset.mem_filter.mp hK).2) _
  let d := #Bstar - #(nonnullCols A Bstar)
  have hd_eq : #(nonnullCols A Bstar) + d = #Bstar := by omega
  have hr01_le : #(rowsZero A) + #(rowsOne A) ≤ #Bstar := by
    have hle := Finset.card_le_card (h01B₁.trans (Finset.subset_union_left : B₁ ⊆ Bstar))
    rwa [Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)] at hle
  have hcard_U : #U = (∑ K ∈ K0, #K) + ∑ K ∈ K1, #K := by
    rw [← comps_biUnion_eq A U, Finset.card_biUnion (comps_pairwiseDisjoint_rows A U),
      ← hK01_union, Finset.sum_union hK01_disj]
    rfl
  let T := ∑ K ∈ K1, #K
  let m := #K1
  have hpart_tot : #Bstar + T + #(rowsGeThree A) = 2 * k + 1 := by
    have hle2_eq : #(rowsLeTwo A) = #Bstar + T := by
      rw [← hunion_B₁U, Finset.card_union_of_disjoint hdisj_B₁U, hcard_U, hcard_Bstar]; ring
    have hp := card_rowsLeTwo_add_rowsGeThree A; omega
  have hdisj_K1_Bstar : ∀ K ∈ K1,
      Disjoint K Bstar ∧ Disjoint (nonnullCols A K) (nonnullCols A Bstar) := by
    intro K hK
    have hKcomp := hK1_sub hK
    have hKB₁ := hcol_disj_U K hKcomp
    have hr_K0 : Disjoint K (K0.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun K' hK' ↦ comps_pairwiseDisjoint_rows A U hKcomp (hK0_sub hK')
        (fun heq ↦ Finset.disjoint_left.mp hK01_disj (heq ▸ hK') hK)
    have hc_K0 : Disjoint (nonnullCols A K) (K0.biUnion (nonnullCols A)) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun K' hK' ↦ comps_pairwiseDisjoint_cols A U hKcomp (hK0_sub hK')
        (fun heq ↦ Finset.disjoint_left.mp hK01_disj (heq ▸ hK') hK)
    refine ⟨Finset.disjoint_union_right.mpr ⟨hKB₁.1, hr_K0⟩, ?_⟩
    rw [nonnullCols_union, nonnullCols_biUnion]; simp only [id_eq]
    exact Finset.disjoint_union_right.mpr ⟨hKB₁.2, hc_K0⟩
  have hcol_tot_le : #(nonnullCols A Bstar) + T + m ≤ 2 * k + 1 := by
    have hdisj_tot : Disjoint (nonnullCols A Bstar) (K1.biUnion (nonnullCols A)) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun K hK ↦ (hdisj_K1_Bstar K hK).2.symm
    have hcard_K1c : #(K1.biUnion (nonnullCols A)) = T + m := by
      rw [Finset.card_biUnion ((comps_pairwiseDisjoint_cols A U).subset hK1_sub)]
      calc ∑ K ∈ K1, #(nonnullCols A K)
          = ∑ K ∈ K1, (#K + 1) := Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2
        _ = T + m := by simp [T, m, Finset.sum_add_distrib]
    have huniv : #(nonnullCols A Bstar ∪ K1.biUnion (nonnullCols A)) ≤ 2 * k + 1 := by
      simpa using Finset.card_le_univ (nonnullCols A Bstar ∪ K1.biUnion (nonnullCols A))
    rw [Finset.card_union_of_disjoint hdisj_tot, hcard_K1c] at huniv; omega
  have hS_bound : ∀ 𝒮 ⊆ K1, #𝒮 ≤ d + 1 → #Bstar + ∑ K ∈ 𝒮, #K < k := by
    intro 𝒮 h𝒮 h𝒮le
    by_contra! hge
    obtain ⟨X, hXcard, hXcol⟩ := crossing_oneExcess_exists h01 hUtwo 𝒮
      (h𝒮.trans hK1_sub) (fun K hK ↦ (Finset.mem_filter.mp (h𝒮 hK)).2)
      Bstar hBstar_lt (fun K hK ↦ hdisj_K1_Bstar K (h𝒮 hK)) hge
    have hge_col := card_nonnullCols_ge_of_hasNoZeroMinor hk hA hXcard
    omega
  refine ⟨#Bstar, d, T, m, hBstar_lt, by omega, by omega, hr01_le, hpart_tot, by omega, ?_⟩
  by_cases hm : m ≤ d + 1
  · exact Or.inl ⟨hm, hS_bound K1 Finset.Subset.rfl hm⟩
  · have hd1 : d + 1 ≤ m := by omega
    obtain ⟨𝒮, h𝒮sub, h𝒮card, havg⟩ := exists_subset_card_eq_and_sum_ge K1 Finset.card hd1
    exact Or.inr ⟨hd1, ∑ K ∈ 𝒮, #K, hS_bound 𝒮 h𝒮sub (by omega), havg⟩

end ConnectedPiecesAndCrossing

/-! ## Exact Small-$k$ Lower Bounds and $(3, 7)$ Canonical Block Structure -/

section ExactSmallBoundsAndStructure

/-- Exact lower bound at $k = 3$: $16 \le \alpha(3, 7)$. -/
theorem sixteen_le_alpha_three_seven : 16 ≤ alpha 3 7 := by
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha (k := 3) (n := 2 * 3 + 1) (by omega) (by omega)
  rw [show alpha 3 7 = onesCount A from hcnt.symm]
  by_contra! hlt
  have hex := three_mul_add_four_add_excess_le_of_lt (k := 3) (by omega) h01 hA (by omega)
  have hw3 := card_rowsGeThree_le_excess A
  have hid := onesCount_add_deficit_eq h01
  obtain ⟨b, d, T, m, hb, hdb, hr0d, hr01b, hpart, hmd, hbr⟩ :=
    exists_unlossy_params (k := 3) (by omega) h01 hA
  rcases hbr with ⟨_, hbT⟩ | ⟨_, sSum, hbs, havg⟩
  · omega
  · have hdT : (d + 1) * T ≤ (d + #(rowsGeThree A)) * (2 - b) :=
      havg.trans (Nat.mul_le_mul hmd (by omega))
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> omega

/-- Exact lower bound at $k = 4$: $20 \le \alpha(4, 9)$. -/
theorem twenty_le_alpha_four_nine : 20 ≤ alpha 4 9 := by
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha (k := 4) (n := 2 * 4 + 1) (by omega) (by omega)
  rw [show alpha 4 9 = onesCount A from hcnt.symm]
  by_contra! hlt
  have hex := three_mul_add_four_add_excess_le_of_lt (k := 4) (by omega) h01 hA (by omega)
  have hw3 := card_rowsGeThree_le_excess A
  have hid := onesCount_add_deficit_eq h01
  obtain ⟨b, d, T, m, hb, hdb, hr0d, hr01b, hpart, hmd, hbr⟩ :=
    exists_unlossy_params (k := 4) (by omega) h01 hA
  rcases hbr with ⟨_, hbT⟩ | ⟨_, sSum, hbs, havg⟩
  · omega
  · have hdT : (d + 1) * T ≤ (d + #(rowsGeThree A)) * (3 - b) :=
      havg.trans (Nat.mul_le_mul hmd (by omega))
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;> omega

/-- Exact lower bound at $k = 5$: $23 \le \alpha(5, 11)$. -/
theorem twenty_three_le_alpha_five_eleven : 23 ≤ alpha 5 11 := by
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha (k := 5) (n := 2 * 5 + 1) (by omega) (by omega)
  rw [show alpha 5 11 = onesCount A from hcnt.symm]
  by_contra! hlt
  have hex := three_mul_add_four_add_excess_le_of_lt (k := 5) (by omega) h01 hA (by omega)
  have hw3 := card_rowsGeThree_le_excess A
  have hid := onesCount_add_deficit_eq h01
  obtain ⟨b, d, T, m, hb, hdb, hr0d, hr01b, hpart, hmd, hbr⟩ :=
    exists_unlossy_params (k := 5) (by omega) h01 hA
  rcases hbr with ⟨_, hbT⟩ | ⟨_, sSum, hbs, havg⟩
  · omega
  · have hdT : (d + 1) * T ≤ (d + #(rowsGeThree A)) * (4 - b) :=
      havg.trans (Nat.mul_le_mul hmd (by omega))
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
      omega

private lemma card_filter_comp_perm {n : ℕ} (f : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (P : ℕ → Prop) [DecidablePred P] :
    #(Finset.univ.filter (fun i : Fin n ↦ P (f (π i)))) =
      #(Finset.univ.filter (fun i : Fin n ↦ P (f i))) :=
  Finset.card_nbij' π π.symm
    (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma monotone_le_iff_lt_card_filter {n : ℕ} {g : Fin n → ℕ} (hg : Monotone g)
    (v : ℕ) (i : Fin n) :
    g i ≤ v ↔ i.1 < #(Finset.univ.filter (fun x : Fin n ↦ g x ≤ v)) := by
  let F := Finset.univ.filter (fun x : Fin n ↦ g x ≤ v)
  change g i ≤ v ↔ i.1 < #F
  constructor
  · intro hi
    have hsub : Finset.range (i.1 + 1) ⊆ F.image Fin.val := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      refine Finset.mem_image.mpr
        ⟨⟨r, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hg (show (⟨r, by have := i.2; omega⟩ : Fin n) ≤ i from
        Nat.lt_succ_iff.mp hr)).trans hi
    have hle := (Finset.card_range (i.1 + 1)).symm.trans_le
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
    omega
  · intro hlt
    by_contra hni
    have hsub : F.image Fin.val ⊆ Finset.range i.1 := fun r hr ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hni ?_)
      exact (hg (show i ≤ x from hge)).trans (Finset.mem_filter.mp hx).2
    have hle := (Finset.card_image_of_injective F Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_range i.1).le)
    omega

private lemma zero_one_eq_ite {x : ℕ} (hx : x = 0 ∨ x = 1) (P : Prop) [Decidable P]
    (hiff : x = 1 ↔ P) : x = if P then 1 else 0 := by
  rcases hx with rfl | rfl <;> split_ifs with h <;> simp_all

/-- Every $7 \times 7$ $\{0, 1\}$-matrix avoiding $3 \times 3$ all-zero submatrices with $16$ ones
is row-and-column equivalent to a matrix whose top four rows have disjoint supports $\{0\}$,
$\{1, 2\}$, $\{3, 4\}$, $\{5, 6\}$ and whose bottom three rows each have sum $3$. -/
theorem eq_canonical_blocks_of_onesCount_eq_sixteen
    {A : Matrix (Fin 7) (Fin 7) ℕ} (h01 : IsZeroOneMatrix A)
    (hA : HasNoZeroMinor 3 A) (hcnt : onesCount A = 16) :
    ∃ B : Matrix (Fin 7) (Fin 7) ℕ,
      RowColEquiv A B ∧
      (∀ j : Fin 7, B 0 j = if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin 7, B 1 j = if j.1 = 1 ∨ j.1 = 2 then 1 else 0) ∧
      (∀ j : Fin 7, B 2 j = if j.1 = 3 ∨ j.1 = 4 then 1 else 0) ∧
      (∀ j : Fin 7, B 3 j = if j.1 = 5 ∨ j.1 = 6 then 1 else 0) ∧
      (∀ i : Fin 7, 4 ≤ i.1 → rowSum B i = 3) := by
  classical
  let E := ∑ i ∈ rowsGeThree A, (rowSum A i - 2)
  have hex : 3 * 3 + 4 + E ≤ onesCount A :=
    three_mul_add_four_add_excess_le_of_lt (k := 3) (by omega) h01 hA (by omega)
  have hw3_le_E : #(rowsGeThree A) ≤ E := card_rowsGeThree_le_excess A
  have hid := onesCount_add_deficit_eq h01
  change onesCount A + 2 * #(rowsZero A) + #(rowsOne A) = 2 * 7 + E at hid
  obtain ⟨b, d, T, m, hb, hdb, hr0d, hr01b, hpart_b, hmd, hbr⟩ :=
    exists_unlossy_params (k := 3) (by omega) h01 hA
  have hcounts : #(rowsZero A) = 0 ∧ #(rowsOne A) = 1 ∧ #(rowsGeThree A) = 3 ∧ E = 3 := by
    rcases hbr with ⟨_, hbT⟩ | ⟨_, sSum, hbs, havg⟩
    · omega
    · have hdT : (d + 1) * T ≤ (d + #(rowsGeThree A)) * (2 - b) :=
        havg.trans (Nat.mul_le_mul hmd (by omega))
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> omega
  have hr2_card : #(rowsTwo A) = 3 := by have hp := card_rows_partition A; omega
  have hrow_le3 : ∀ i : Fin 7, rowSum A i ≤ 3 := by
    intro i
    by_contra! hgt
    have hi3 : i ∈ rowsGeThree A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have her : #(rowsGeThree A) - 1 ≤ ∑ x ∈ (rowsGeThree A).erase i, (rowSum A x - 2) := by
      calc #(rowsGeThree A) - 1
          = ∑ _x ∈ (rowsGeThree A).erase i, 1 := by simp [Finset.card_erase_of_mem hi3]
        _ ≤ ∑ x ∈ (rowsGeThree A).erase i, (rowSum A x - 2) := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2; omega
    have hsum := (Finset.add_sum_erase (rowsGeThree A) (fun x ↦ rowSum A x - 2) hi3).symm
    change E = _ at hsum; omega
  let σ : Equiv.Perm (Fin 7) := Tuple.sort (rowSum A)
  let A₁ := A.submatrix σ (Equiv.refl (Fin 7))
  have h01₁ : IsZeroOneMatrix A₁ := h01.submatrix σ (Equiv.refl _)
  have hA₁ : HasNoZeroMinor 3 A₁ := (hasNoZeroMinor_submatrix_perm_iff A σ (Equiv.refl _)).mpr hA
  have hrA₁_eq : rowSum A₁ = rowSum A ∘ σ :=
    funext fun i ↦ rowSum_submatrix_perm A σ (Equiv.refl _) i
  have hmono_r : Monotone (rowSum A₁) := hrA₁_eq ▸ Tuple.monotone_sort (rowSum A)
  have hcf0 : #(Finset.univ.filter (fun i : Fin 7 ↦ rowSum A₁ i ≤ 0)) = 0 := by
    simp only [hrA₁_eq, Function.comp_def, card_filter_comp_perm (rowSum A) σ (· ≤ 0)]
    convert hcounts.1 using 2; ext i; simp [rowsZero]
  have hcf1 : #(Finset.univ.filter (fun i : Fin 7 ↦ rowSum A₁ i ≤ 1)) = 1 := by
    simp only [hrA₁_eq, Function.comp_def, card_filter_comp_perm (rowSum A) σ (· ≤ 1)]
    have heq : Finset.univ.filter (fun i : Fin 7 ↦ rowSum A i ≤ 1) = rowsZero A ∪ rowsOne A := by
      ext i; simp only [rowsZero, rowsOne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    rw [heq, Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)]; omega
  have hcf2 : #(Finset.univ.filter (fun i : Fin 7 ↦ rowSum A₁ i ≤ 2)) = 4 := by
    simp only [hrA₁_eq, Function.comp_def, card_filter_comp_perm (rowSum A) σ (· ≤ 2)]
    have heq : Finset.univ.filter (fun i : Fin 7 ↦ rowSum A i ≤ 2) = rowsLeTwo A := by
      ext i; simp only [rowsLeTwo, rowsZero, rowsOne, rowsTwo, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    rw [heq, rowsLeTwo, Finset.card_union_of_disjoint (disjoint_rowsZeroOne_rowsTwo A),
      Finset.card_union_of_disjoint (disjoint_rowsZero_rowsOne A)]; omega
  have hr_iff : ∀ i : Fin 7,
      (rowSum A₁ i ≤ 0 ↔ i.1 < 0) ∧ (rowSum A₁ i ≤ 1 ↔ i.1 < 1) ∧
      (rowSum A₁ i ≤ 2 ↔ i.1 < 4) ∧ rowSum A₁ i ≤ 3 := fun i ↦ by
    refine ⟨?_, ?_, ?_, by rw [hrA₁_eq]; exact hrow_le3 (σ i)⟩
    · rw [monotone_le_iff_lt_card_filter hmono_r 0 i, hcf0]
    · rw [monotone_le_iff_lt_card_filter hmono_r 1 i, hcf1]
    · rw [monotone_le_iff_lt_card_filter hmono_r 2 i, hcf2]
  have hr0 : rowSum A₁ 0 = 1 := by have := hr_iff 0; dsimp at this; omega
  have hr1 : rowSum A₁ 1 = 2 := by have := hr_iff 1; dsimp at this; omega
  have hr2 : rowSum A₁ 2 = 2 := by have := hr_iff 2; dsimp at this; omega
  have hr3 : rowSum A₁ 3 = 2 := by have := hr_iff 3; dsimp at this; omega
  have hr_ge4 : ∀ i : Fin 7, 4 ≤ i.1 → rowSum A₁ i = 3 := fun i hi4 ↦ by
    have := hr_iff i; omega
  let S : Fin 7 → Finset (Fin 7) := fun r ↦ nonnullCols A₁ {r}
  have hS_card : ∀ r : Fin 7, #(S r) = rowSum A₁ r := fun r ↦ card_nonnullCols_singleton h01₁ r
  have hdisj_triple : ∀ {u v : Fin 7}, (0 : Fin 7) ≠ u → (0 : Fin 7) ≠ v → u ≠ v →
      rowSum A₁ u = 2 → rowSum A₁ v = 2 → Disjoint (S 0) (S u) ∧ Disjoint (S u) (S v) := by
    intro u v h0u h0v huv hu2 hv2
    let X : Finset (Fin 7) := {0, u, v}
    have hXcard : #X = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0u, h0v]), Finset.card_pair huv]
    have hXcol : 5 ≤ #(nonnullCols A₁ X) :=
      card_nonnullCols_ge_of_hasNoZeroMinor (k := 3) (by omega) hA₁ hXcard
    have hXeq : nonnullCols A₁ X = S 0 ∪ (S u ∪ S v) := by
      change nonnullCols A₁ (insert 0 (insert u {v})) = _
      rw [nonnullCols_insert, nonnullCols_insert]
    rw [hXeq] at hXcol
    have hu_inter := Finset.card_union_add_card_inter (S u) (S v)
    have h0_inter := Finset.card_union_add_card_inter (S 0) (S u ∪ S v)
    rw [hS_card u, hS_card v, hu2, hv2] at hu_inter
    rw [hS_card 0, hr0] at h0_inter
    have hduv : Disjoint (S u) (S v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hd0uv : Disjoint (S 0) (S u ∪ S v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    exact ⟨Disjoint.mono_right Finset.subset_union_left hd0uv, hduv⟩
  obtain ⟨hd01, hd12⟩ := hdisj_triple (by decide) (by decide) (by decide) hr1 hr2
  obtain ⟨_, hd13⟩ := hdisj_triple (by decide) (by decide) (by decide) hr1 hr3
  obtain ⟨hd02, hd23⟩ := hdisj_triple (by decide) (by decide) (by decide) hr2 hr3
  obtain ⟨hd03, _⟩ := hdisj_triple (by decide) (by decide) (by decide) hr3 hr1
  have hd_01_2 : Disjoint (S 0 ∪ S 1) (S 2) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd_012_3 : Disjoint (S 0 ∪ S 1 ∪ S 2) (S 3) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hc01 : #(S 0 ∪ S 1) = 3 := by
    rw [Finset.card_union_of_disjoint hd01, hS_card, hS_card, hr0, hr1]
  have hc012 : #(S 0 ∪ S 1 ∪ S 2) = 5 := by
    rw [Finset.card_union_of_disjoint hd_01_2, hc01, hS_card, hr2]
  have huniv_S : S 0 ∪ S 1 ∪ S 2 ∪ S 3 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd_012_3, hc012, hS_card, hr3, Fintype.card_fin]
  let colKey : Fin 7 → ℕ := fun c ↦
    if c ∈ S 0 then 0 else if c ∈ S 1 then 1 else if c ∈ S 2 then 2 else 3
  have hck_mem : ∀ c : Fin 7,
      (c ∈ S 0 ↔ colKey c = 0) ∧ (c ∈ S 1 ↔ colKey c = 1) ∧
      (c ∈ S 2 ↔ colKey c = 2) ∧ (c ∈ S 3 ↔ colKey c = 3) := fun c ↦ by
    have hc_univ : c ∈ S 0 ∪ S 1 ∪ S 2 ∪ S 3 := huniv_S ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc_univ
    have hn01 := Finset.disjoint_left.mp hd01
    have hn02 := Finset.disjoint_left.mp hd02
    have hn12 := Finset.disjoint_left.mp hd12
    have hn03 := Finset.disjoint_left.mp hd03
    have hn13 := Finset.disjoint_left.mp hd13
    have hn23 := Finset.disjoint_left.mp hd23
    dsimp [colKey]
    by_cases h0 : c ∈ S 0 <;> by_cases h1 : c ∈ S 1 <;>
      by_cases h2 : c ∈ S 2 <;> by_cases h3 : c ∈ S 3 <;> simp_all
  let τ : Equiv.Perm (Fin 7) := Tuple.sort colKey
  let B := A.submatrix σ τ
  have hmono_c : Monotone (colKey ∘ τ) := Tuple.monotone_sort colKey
  have hck_le0 : #(Finset.univ.filter (fun j : Fin 7 ↦ colKey (τ j) ≤ 0)) = 1 := by
    rw [card_filter_comp_perm colKey τ (· ≤ 0)]
    have heq : Finset.univ.filter (fun c : Fin 7 ↦ colKey c ≤ 0) = S 0 := by
      ext c; simp [(hck_mem c).1]
    rw [heq, hS_card, hr0]
  have hck_le1 : #(Finset.univ.filter (fun j : Fin 7 ↦ colKey (τ j) ≤ 1)) = 3 := by
    rw [card_filter_comp_perm colKey τ (· ≤ 1)]
    have heq : Finset.univ.filter (fun c : Fin 7 ↦ colKey c ≤ 1) = S 0 ∪ S 1 := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        (hck_mem c).1, (hck_mem c).2.1]; omega
    rw [heq, hc01]
  have hck_le2 : #(Finset.univ.filter (fun j : Fin 7 ↦ colKey (τ j) ≤ 2)) = 5 := by
    rw [card_filter_comp_perm colKey τ (· ≤ 2)]
    have heq : Finset.univ.filter (fun c : Fin 7 ↦ colKey c ≤ 2) = S 0 ∪ S 1 ∪ S 2 := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        (hck_mem c).1, (hck_mem c).2.1, (hck_mem c).2.2.1]; omega
    rw [heq, hc012]
  have hck_iff : ∀ j : Fin 7,
      (colKey (τ j) ≤ 0 ↔ j.1 < 1) ∧ (colKey (τ j) ≤ 1 ↔ j.1 < 3) ∧
      (colKey (τ j) ≤ 2 ↔ j.1 < 5) ∧ colKey (τ j) ≤ 3 := fun j ↦ by
    refine ⟨?_, ?_, ?_, by dsimp [colKey]; split_ifs <;> omega⟩
    · have h := monotone_le_iff_lt_card_filter hmono_c 0 j; dsimp at h; rwa [hck_le0] at h
    · have h := monotone_le_iff_lt_card_filter hmono_c 1 j; dsimp at h; rwa [hck_le1] at h
    · have h := monotone_le_iff_lt_card_filter hmono_c 2 j; dsimp at h; rwa [hck_le2] at h
  have hB_mem : ∀ r j : Fin 7, B r j = 1 ↔ τ j ∈ S r := fun r j ↦ by
    change A₁ r (τ j) = 1 ↔ τ j ∈ nonnullCols A₁ {r}
    rw [← h01₁.ne_zero_iff_eq_one, mem_nonnullCols]; simp
  have h01B : IsZeroOneMatrix B := h01.submatrix σ τ
  refine ⟨B, ⟨σ, τ, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; apply zero_one_eq_ite (h01B 0 j)
    rw [hB_mem, (hck_mem (τ j)).1]; have := hck_iff j; omega
  · intro j; apply zero_one_eq_ite (h01B 1 j)
    rw [hB_mem, (hck_mem (τ j)).2.1]; have := hck_iff j; omega
  · intro j; apply zero_one_eq_ite (h01B 2 j)
    rw [hB_mem, (hck_mem (τ j)).2.2.1]; have := hck_iff j; omega
  · intro j; apply zero_one_eq_ite (h01B 3 j)
    rw [hB_mem, (hck_mem (τ j)).2.2.2]; have := hck_iff j; have := j.2; omega
  · intro i hi4
    rw [show B = A.submatrix σ τ from rfl, rowSum_submatrix_perm,
      ← rowSum_submatrix_perm A σ (Equiv.refl _) i]
    exact hr_ge4 i hi4

end ExactSmallBoundsAndStructure

/-! ## Quadratic Bound in Surplus and Divergence as $k \to \infty$ -/

section QuadraticBoundAndDivergence

private lemma quadratic_surplus_arith {k C b d T m sSum : ℕ}
    (hkC : 8 * C < k) (hb : b < k) (he2 : k + 2 ≤ b + d + C)
    (he3 : 2 * k + 1 ≤ b + T + 4 * C) (he4 : m ≤ d + 4 * C)
    (hS_lt : b + sSum < k) (havg : (d + 1) * T ≤ m * sSum) :
    k ≤ 4 * C ^ 2 + 8 * C := by
  let r := k - (b + 1)
  have hr_eq : b + 1 + r = k := by omega
  have hS_le_r : sSum ≤ r := by omega
  have hr_le_dC : r + 3 ≤ d + C := by omega
  have hkr_le_T : k + r + 2 ≤ T + 4 * C := by omega
  have hdT_le : (d + 1) * T ≤ (d + 4 * C) * r := le_trans havg (Nat.mul_le_mul he4 hS_le_r)
  let u := k - 8 * C
  have hu_eq : 8 * C + u = k := by omega
  have hquad : (d + 1) * u ≤ 4 * C ^ 2 := by nlinarith
  have hu_le : u ≤ (d + 1) * u := Nat.le_mul_of_pos_left u (Nat.succ_pos d)
  omega

/-- Any $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix avoiding $k \times k$ all-zero submatrices
with at most $3k + C$ entries equal to $1$ satisfies $k \le 4C^2 + 8C$. -/
theorem surplus_sq_lower_bound_of_hasNoZeroMinor {k C : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ} (h01 : IsZeroOneMatrix A)
    (hA : HasNoZeroMinor k A) (hcnt : onesCount A ≤ 3 * k + C) :
    k ≤ 4 * C ^ 2 + 8 * C := by
  by_cases hlt : onesCount A < 4 * k + 5
  · by_cases hkC : k ≤ 8 * C
    · exact hkC.trans (Nat.le_add_left _ _)
    · push Not at hkC
      have hid := onesCount_add_deficit_eq h01
      have hw3_C := card_rowsGeThree_add_four_le hk h01 hA hcnt hlt
      obtain ⟨b, d, T, m, hb, _, hr0d, hr01b, hpart, hmd, hbr⟩ :=
        exists_unlossy_params hk h01 hA
      rcases hbr with ⟨_, hbT⟩ | ⟨_, sSum, hbs, havg⟩
      · omega
      · exact quadratic_surplus_arith hkC hb (by omega) (by omega) (by omega) hbs havg
  · have hk_le_C : k ≤ C := by omega
    calc k ≤ C := hk_le_C
      _ ≤ 8 * C := by omega
      _ ≤ 4 * C ^ 2 + 8 * C := Nat.le_add_left _ _

/-- For every constant $C \in \mathbb{N}$, there exists $k_0 \ge 1$ such that
$3k + C < \alpha(k, 2k + 1)$ for all $k \ge k_0$. -/
theorem forall_exists_gt_three_mul_add (C : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → 3 * k + C < alpha k (2 * k + 1) := by
  refine ⟨4 * C ^ 2 + 8 * C + 1, by omega, fun k hk ↦ ?_⟩
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha (by omega : 1 ≤ k) (by omega : k ≤ 2 * k + 1)
  by_contra! hle
  have hk_bound := surplus_sq_lower_bound_of_hasNoZeroMinor (by omega : 1 ≤ k) h01 hA
    (hcnt.trans_le hle)
  omega

/-- The integer remainder $\alpha(k, 2k + 1) - 3k$ diverges to $+\infty$ as $k \to \infty$. -/
theorem tendsto_alpha_odd_mid_sub_three_mul_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (alpha k (2 * k + 1) : ℤ) - 3 * (k : ℤ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨k₀, _, hk₀⟩ := forall_exists_gt_three_mul_add b.toNat
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hgt := hk₀ k hk
  omega

/-- No constant $C \in \mathbb{N}$ satisfies $\alpha(k, 2k + 1) \le 3k + C$ for all $k \ge 1$. -/
theorem not_exists_add_bound_alpha_odd_mid :
    ¬ ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → alpha k (2 * k + 1) ≤ 3 * k + C := by
  rintro ⟨C, hC⟩
  obtain ⟨k₀, hk₀1, hk₀⟩ := forall_exists_gt_three_mul_add C
  have hle := hC k₀ hk₀1
  have hgt := hk₀ k₀ le_rfl
  omega

/-- The real difference $\alpha(k, 2k + 1) - 3k$ does not converge to any real constant $c$ as
$k \to \infty$. -/
theorem not_exists_tendsto_alpha_odd_mid_sub_three_mul :
    ¬ ∃ c : ℝ, Filter.Tendsto (fun k : ℕ ↦ (alpha k (2 * k + 1) : ℝ) - 3 * (k : ℝ))
      Filter.atTop (nhds c) := by
  rintro ⟨c, hc⟩
  rw [Metric.tendsto_atTop] at hc
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  obtain ⟨C, hC⟩ := exists_nat_ge (c + 1)
  obtain ⟨k₀, _, hk₀⟩ := forall_exists_gt_three_mul_add C
  let k := max N k₀
  have hdist : dist ((alpha k (2 * k + 1) : ℝ) - 3 * (k : ℝ)) c < 1 :=
    hN k (le_max_left N k₀)
  rw [Real.dist_eq, abs_lt] at hdist
  have hgt_nat : 3 * k + C < alpha k (2 * k + 1) := hk₀ k (le_max_right N k₀)
  have hgt_real : (3 : ℝ) * (k : ℝ) + (C : ℝ) < (alpha k (2 * k + 1) : ℝ) := by
    exact_mod_cast hgt_nat
  linarith

end QuadraticBoundAndDivergence

end Papers.arxiv_2011_15010
