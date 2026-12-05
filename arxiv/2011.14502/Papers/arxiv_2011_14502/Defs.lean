module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hoelscher, Eyvindur Ari Palsson,
   "Counting Restricted Partitions of Integers into Fractions: Symmetry and Modes of the
   Generating Function and a Connection to $\omega(t)$", arXiv:2011.14502,
   https://arxiv.org/abs/2011.14502. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Numerator Fractional Partitions, Generating Polynomials, Rascal Triangle, and Existence

This module establishes the foundational definitions, generating polynomials, open conjectures,
Rascal-triangle support counts, and existence theorems for restricted partitions of integers into
constant-denominator odd-numerator fractions, formalized under standard Lean axioms from
Hoelscher and Palsson (`arXiv:2011.14502`).

Given a positive denominator $j$ and target integer $k$, the paper studies representations of $k$
as sums of distinct fractions from
$$\left\{\frac{1}{j}, \frac{3}{j}, \dots, \frac{2j - 1}{j}\right\},$$
both without a part-count restriction ($f_{O_j}(k)$) and restricted to $h$ parts ($f_{O_j, h}(k)$),
together with their equivalence to bounded distinct odd integer partitions $q_{O_{2j-1}}(kj)$ and
$q_{O_{2j-1}, h}(kj)$.

## Main declarations

- `qOddSet`, `qOdd`, `qOddCardSet`, `qOddCard`, `firstOdds`: bounded distinct odd integer
  partition sets and counts ($q_{O_{2j-1}}(m)$ and $q_{O_{2j-1}, h}(m)$), minimum/maximum sum
  bounds, step recurrences, and equivalence with subsets of $\{1, 3, \dots, 2j - 1\}$.
- `oddFracSet`, `oddFracPartitions`, `oddFracCardSet`, `oddFracPartitionsCard`: literal rational
  odd-numerator fractional partition sets and counts ($f_{O_j}(k)$ and $f_{O_j, h}(k)$), together
  with the integer-partition bridges `oddFracPartitions_eq_qOdd` and
  `oddFracPartitionsCard_eq_qOddCard`.
- `qOddGenPoly`, `qOddBivarGenPoly`, `rOddPoly`, `rOddCardPoly`: univariate and bivariate
  generating polynomials and product identities `qOddGenPoly_eq_prod` and
  `qOddBivarGenPoly_eq_prod`, plus `coeff_rOddCardPoly_eq_oddFracPartitionsCard`.
- `lazyCaterer`, `cakeNumber`, `EnablesAllFracPartitions`, `LazyCatererPartitionConjecture`,
  `CakeNumberPartitionConjecture`, `IsBimodalFin`, `rOddSeq`, `ROddUnimodalOrBimodalConjecture`:
  open conjectures and verified table phenomena (`not_isUnimodalFin_rOddPoly_six`,
  `isBimodalFin_rOddPoly_six`, `rOddPoly_ten_plateau`).
- `rascalTriangle`, `rascalTriangle_mul_recurrence`, `rascalTriangle_rat_recurrence`,
  `even_iff_even_of_qOddCard_pos`, `card_support_qOddCard_eq_rascalTriangle`: Rascal triangle
  diamond recurrence, parity invariance, and exact distinct-sum count.
- `exists_oddFrac_subset_sum_eq`, `oddFracPartitions_pos`, `oddFracPartitions_two_one`: existence
  of odd-numerator fractional partitions for all $2 < j$ and $0 < k < j$, and sharpness at $j = 2$.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`).

- Section 1, lines 173–189, 204–288: `qOddSet`, `qOdd`, `qOddCardSet`, `qOddCard`, `oddFracSet`,
  `oddFracPartitions`, `oddFracCardSet`, `oddFracPartitionsCard`, and generating functions
  (`qOddGenPoly_eq_prod`, `qOddBivarGenPoly_eq_prod`, `sum_Icc_odd_div_eq`, `rOddPoly`,
  `rOddCardPoly`).
- Section 1, Conjecture 0.1 (lines 200–202) and Conjecture 0.4 (lines 299–305):
  `EnablesAllFracPartitions`, `LazyCatererPartitionConjecture`, `CakeNumberPartitionConjecture`,
  `IsBimodalFin`, `ROddUnimodalOrBimodalConjecture`, `not_isUnimodalFin_rOddPoly_six`,
  `isBimodalFin_rOddPoly_six`, `rOddPoly_ten_plateau`.
- Section 2 (lines 356–399): `rascalTriangle`, `rascalTriangle_mul_recurrence`,
  `rascalTriangle_rat_recurrence`, `even_iff_even_of_qOddCard_pos`,
  `card_support_qOddCard_eq_rascalTriangle`.
- Section 4, Proposition 0.8 and the $j = 2$ remark in Section 4.2 (lines 428–488):
  `odd_frac_equidistant_pair_sum`, `odd_frac_middle_term_eq_one`, `odd_frac_even_pair_sum_eq_one`,
  `exists_oddFrac_subset_sum_eq`, `oddFracPartitions_pos`, `oddFracPartitions_two_one`.
-/

public section

namespace Papers.arxiv_2011_14502

/-! ### Bounded distinct odd integer partitions -/

/-- Index subsets $A \subseteq \{1, \dots, j\}$ whose associated odd integers $2n - 1$ sum to
$m$. -/
def qOddSet (j m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 j).powerset.filter (fun A ↦ ∑ n ∈ A, (2 * n - 1) = m)

lemma qOddSet_def (j m : ℕ) :
    qOddSet j m = (Finset.Icc 1 j).powerset.filter (fun A ↦ ∑ n ∈ A, (2 * n - 1) = m) := by rfl

@[simp, grind =]
lemma mem_qOddSet {j m : ℕ} {A : Finset ℕ} :
    A ∈ qOddSet j m ↔ A ⊆ Finset.Icc 1 j ∧ ∑ n ∈ A, (2 * n - 1) = m := by
  simp [qOddSet]

/-- Number $q_{O_{2j-1}}(m)$ of partitions of $m$ into distinct odd positive integers bounded
above by $2j - 1$. -/
def qOdd (j m : ℕ) : ℕ := (qOddSet j m).card

lemma qOdd_def (j m : ℕ) : qOdd j m = (qOddSet j m).card := by rfl

/-- Index subsets $A \subseteq \{1, \dots, j\}$ of cardinality $h$ whose associated odd integers
$2n - 1$ sum to $m$. -/
def qOddCardSet (j h m : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 j).powersetCard h).filter (fun A ↦ ∑ n ∈ A, (2 * n - 1) = m)

lemma qOddCardSet_def (j h m : ℕ) :
    qOddCardSet j h m =
      ((Finset.Icc 1 j).powersetCard h).filter (fun A ↦ ∑ n ∈ A, (2 * n - 1) = m) := by rfl

@[simp, grind =]
lemma mem_qOddCardSet {j h m : ℕ} {A : Finset ℕ} :
    A ∈ qOddCardSet j h m ↔
      A ⊆ Finset.Icc 1 j ∧ A.card = h ∧ ∑ n ∈ A, (2 * n - 1) = m := by
  simp [qOddCardSet, Finset.mem_powersetCard, and_assoc]

/-- Number $q_{O_{2j-1}, h}(m)$ of partitions of $m$ into $h$ distinct odd positive integers
bounded above by $2j - 1$. -/
def qOddCard (j h m : ℕ) : ℕ := (qOddCardSet j h m).card

lemma qOddCard_def (j h m : ℕ) : qOddCard j h m = (qOddCardSet j h m).card := by rfl

/-- Finite set $\{1, 3, \dots, 2j - 1\}$ of the first $j$ positive odd integers. -/
def firstOdds (j : ℕ) : Finset ℕ := (Finset.Icc 1 j).image (fun n ↦ 2 * n - 1)

lemma firstOdds_def (j : ℕ) : firstOdds j = (Finset.Icc 1 j).image (fun n ↦ 2 * n - 1) := by rfl

@[simp, grind =]
lemma mem_firstOdds {j x : ℕ} : x ∈ firstOdds j ↔ Odd x ∧ x < 2 * j := by
  simp only [firstOdds, Finset.mem_image, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ⟨hn₁, hnj⟩, rfl⟩
    exact ⟨⟨n - 1, by omega⟩, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hxj⟩
    exact ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩

private lemma injOn_two_mul_sub_one (j : ℕ) :
    Set.InjOn (fun n : ℕ ↦ 2 * n - 1) (Finset.Icc 1 j) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb hab
  omega

/-- `qOdd j m` equals the number of subsets of $\{1, 3, \dots, 2j - 1\}$ summing to $m$. -/
theorem qOdd_eq_card_odd_subsets (j m : ℕ) :
    qOdd j m = ((firstOdds j).powerset.filter (fun B ↦ ∑ x ∈ B, x = m)).card := by
  rw [qOdd_def]
  refine Finset.card_bij (fun A _ ↦ A.image (fun n ↦ 2 * n - 1)) ?_ ?_ ?_
  · intro A hA
    rw [mem_qOddSet] at hA
    rw [Finset.mem_filter, Finset.mem_powerset, firstOdds_def]
    exact ⟨Finset.image_subset_image hA.1,
      by rw [Finset.sum_image ((injOn_two_mul_sub_one j).mono hA.1), hA.2]⟩
  · intro A₁ hA₁ A₂ hA₂ hEq
    rw [mem_qOddSet] at hA₁ hA₂
    ext n
    constructor <;> intro hn
    · obtain ⟨x, hx, hnx⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hn)
      have h1 := (Finset.mem_Icc.mp (hA₁.1 hn)).1
      have h2 := (Finset.mem_Icc.mp (hA₂.1 hx)).1
      obtain rfl : x = n := by omega
      exact hx
    · obtain ⟨x, hx, hnx⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem _ hn)
      have h1 := (Finset.mem_Icc.mp (hA₂.1 hn)).1
      have h2 := (Finset.mem_Icc.mp (hA₁.1 hx)).1
      obtain rfl : x = n := by omega
      exact hx
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    let A := B.image (fun x ↦ (x + 1) / 2)
    have hAB : A.image (fun n ↦ 2 * n - 1) = B := by
      ext x
      simp only [A, Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨n, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨k, rfl⟩ := (mem_firstOdds.mp (hB.1 hy)).1
        convert hy using 1; omega
      · obtain ⟨k, rfl⟩ := (mem_firstOdds.mp (hB.1 hx)).1
        exact ⟨k + 1, ⟨2 * k + 1, hx, by omega⟩, by omega⟩
    have hAsub : A ⊆ Finset.Icc 1 j := fun n hn ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨⟨k, rfl⟩, hxj⟩ := mem_firstOdds.mp (hB.1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsumA : ∑ n ∈ A, (2 * n - 1) = m := by
      have hs := Finset.sum_image (f := fun x : ℕ ↦ x) ((injOn_two_mul_sub_one j).mono hAsub)
      rw [hAB, hB.2] at hs
      exact hs.symm
    exact ⟨A, mem_qOddSet.mpr ⟨hAsub, hsumA⟩, hAB⟩

/-- `qOddCard j h m` equals the number of $h$-element subsets of $\{1, 3, \dots, 2j - 1\}$
summing to $m$. -/
theorem qOddCard_eq_card_odd_subsets (j h m : ℕ) :
    qOddCard j h m = (((firstOdds j).powersetCard h).filter (fun B ↦ ∑ x ∈ B, x = m)).card := by
  rw [qOddCard_def]
  refine Finset.card_bij (fun A _ ↦ A.image (fun n ↦ 2 * n - 1)) ?_ ?_ ?_
  · intro A hA
    rw [mem_qOddCardSet] at hA
    rw [Finset.mem_filter, Finset.mem_powersetCard, firstOdds_def]
    have hinj := (injOn_two_mul_sub_one j).mono hA.1
    exact ⟨⟨Finset.image_subset_image hA.1, by rw [Finset.card_image_of_injOn hinj, hA.2.1]⟩,
      by rw [Finset.sum_image hinj, hA.2.2]⟩
  · intro A₁ hA₁ A₂ hA₂ hEq
    rw [mem_qOddCardSet] at hA₁ hA₂
    ext n
    constructor <;> intro hn
    · obtain ⟨x, hx, hnx⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hn)
      have h1 := (Finset.mem_Icc.mp (hA₁.1 hn)).1
      have h2 := (Finset.mem_Icc.mp (hA₂.1 hx)).1
      obtain rfl : x = n := by omega
      exact hx
    · obtain ⟨x, hx, hnx⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem _ hn)
      have h1 := (Finset.mem_Icc.mp (hA₂.1 hn)).1
      have h2 := (Finset.mem_Icc.mp (hA₁.1 hx)).1
      obtain rfl : x = n := by omega
      exact hx
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    let A := B.image (fun x ↦ (x + 1) / 2)
    have hAB : A.image (fun n ↦ 2 * n - 1) = B := by
      ext x
      simp only [A, Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨n, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨k, rfl⟩ := (mem_firstOdds.mp (hB.1.1 hy)).1
        convert hy using 1; omega
      · obtain ⟨k, rfl⟩ := (mem_firstOdds.mp (hB.1.1 hx)).1
        exact ⟨k + 1, ⟨2 * k + 1, hx, by omega⟩, by omega⟩
    have hAsub : A ⊆ Finset.Icc 1 j := fun n hn ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨⟨k, rfl⟩, hxj⟩ := mem_firstOdds.mp (hB.1.1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj := (injOn_two_mul_sub_one j).mono hAsub
    have hsumA : ∑ n ∈ A, (2 * n - 1) = m := by
      have hs := Finset.sum_image (f := fun x : ℕ ↦ x) hinj
      rw [hAB, hB.2] at hs
      exact hs.symm
    exact ⟨A, mem_qOddCardSet.mpr ⟨hAsub,
      by rw [← Finset.card_image_of_injOn hinj, hAB, hB.1.2], hsumA⟩, hAB⟩

/-- For any subset $A \subseteq \{1, \dots, j\}$,
$\sum_{n \in A} (2n - 1) + |A| = 2 \sum_{n \in A} n$. -/
theorem sum_two_mul_sub_one_add_card {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (∑ n ∈ A, (2 * n - 1)) + A.card = 2 * ∑ n ∈ A, n := by
  have hcard : A.card = ∑ _ ∈ A, 1 := by simp
  rw [hcard, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ := (Finset.mem_Icc.mp (hA hn)).1
  omega

@[simp, grind =]
lemma qOddSet_zero_right (j : ℕ) : qOddSet j 0 = {∅} := by
  ext A
  rw [mem_qOddSet, Finset.mem_singleton]
  refine ⟨fun ⟨hA, hsum⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_, ?_⟩
  · have hn₁ := (Finset.mem_Icc.mp (hA hn)).1
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn (f := fun x ↦ 2 * x - 1)
    omega
  · rintro rfl; simp

/-- There is exactly one partition of $0$ into distinct odd parts bounded by $2j - 1$. -/
@[simp, grind =]
theorem qOdd_zero_right (j : ℕ) : qOdd j 0 = 1 := by simp [qOdd]

@[simp, grind =]
lemma qOddCardSet_zero_zero (j : ℕ) : qOddCardSet j 0 0 = {∅} := by
  ext A
  rw [mem_qOddCardSet, Finset.mem_singleton]
  refine ⟨fun ⟨_, hc, _⟩ ↦ Finset.card_eq_zero.mp hc, ?_⟩
  rintro rfl; simp

/-- At $h = 0$ and $m = 0$, $q_{O_{2j-1}, 0}(0) = 1$. -/
@[simp, grind =]
theorem qOddCard_zero_zero (j : ℕ) : qOddCard j 0 0 = 1 := by simp [qOddCard]

/-- Whenever $j < h$, no $h$-element subset of $\{1, \dots, j\}$ exists, so
$q_{O_{2j-1}, h}(m) = 0$. -/
theorem qOddCard_eq_zero_of_gt {j h m : ℕ} (hjh : j < h) : qOddCard j h m = 0 := by
  rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_qOddCardSet] at hA
  have hcard : A.card ≤ j := (Finset.card_le_card hA.1).trans (by rw [Nat.card_Icc]; omega)
  omega

/-- Decomposition of $q_{O_{2j-1}}(m)$ across part counts $0 \le h \le j$. -/
theorem qOdd_eq_sum_qOddCard (j m : ℕ) :
    qOdd j m = ∑ h ∈ Finset.Icc 0 j, qOddCard j h m := by
  rw [qOdd_def]
  have hmaps : ∀ A ∈ qOddSet j m, A.card ∈ Finset.Icc 0 j := fun A hA ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.card_le_card (mem_qOddSet.mp hA).1).trans (by rw [Nat.card_Icc]; omega)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [qOddCard_def]
  congr 1; ext A
  simp only [Finset.mem_filter, mem_qOddSet, mem_qOddCardSet]
  tauto

/-- Sum of the first $j$ odd positive integers: $\sum_{n=1}^j (2n - 1) = j^2$. -/
theorem sum_Icc_two_mul_sub_one (j : ℕ) : ∑ n ∈ Finset.Icc 1 j, (2 * n - 1) = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hlast : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hlast]; ring

/-- Every $h$-element subset $A \subseteq \{1, \dots, j\}$ satisfies
$h^2 \le \sum_{n \in A} (2n - 1) \le 2hj - h^2$. -/
theorem sq_le_and_le_max_sum_two_mul_sub_one {j : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 j) :
    A.card ^ 2 ≤ ∑ n ∈ A, (2 * n - 1) ∧
      ∑ n ∈ A, (2 * n - 1) ≤ 2 * A.card * j - A.card ^ 2 := by
  induction j generalizing A with
  | zero =>
    obtain rfl : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    simp
  | succ j ih =>
    by_cases hjA : j + 1 ∈ A
    · let B := A.erase (j + 1)
      have hBsub : B ⊆ Finset.Icc 1 j := fun x hx ↦ by
        obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hxA)).1,
          by have := (Finset.mem_Icc.mp (hA hxA)).2; omega⟩
      have hBcard : B.card ≤ j := (Finset.card_le_card hBsub).trans (by rw [Nat.card_Icc]; omega)
      have hAcard : A.card = B.card + 1 := (Finset.card_erase_add_one hjA).symm
      have hsum : ∑ n ∈ A, (2 * n - 1) = (∑ n ∈ B, (2 * n - 1)) + (2 * j + 1) := by
        have hins : A = insert (j + 1) B := (Finset.insert_erase hjA).symm
        have hnot : j + 1 ∉ B := Finset.notMem_erase _ _
        rw [hins, Finset.sum_insert hnot]
        omega
      obtain ⟨hlow, hhigh⟩ := ih hBsub
      rw [hAcard, hsum]
      refine ⟨by nlinarith, ?_⟩
      have hsub1 : B.card ^ 2 ≤ 2 * B.card * j := by nlinarith
      have hsub2 : (B.card + 1) ^ 2 ≤ 2 * (B.card + 1) * (j + 1) := by nlinarith
      nlinarith [Nat.sub_add_cancel hsub1, Nat.sub_add_cancel hsub2]
    · have hAsub : A ⊆ Finset.Icc 1 j := fun x hx ↦ by
        have hxne : x ≠ j + 1 := fun h ↦ hjA (h ▸ hx)
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hx)).1,
          by have := (Finset.mem_Icc.mp (hA hx)).2; omega⟩
      have hAcard : A.card ≤ j := (Finset.card_le_card hAsub).trans (by rw [Nat.card_Icc]; omega)
      obtain ⟨hlow, hhigh⟩ := ih hAsub
      refine ⟨hlow, hhigh.trans ?_⟩
      have hsub1 : A.card ^ 2 ≤ 2 * A.card * j := by nlinarith
      have hsub2 : A.card ^ 2 ≤ 2 * A.card * (j + 1) := by nlinarith
      nlinarith [Nat.sub_add_cancel hsub1, Nat.sub_add_cancel hsub2]

/-- If $m < h^2$, no $h$-element subset of odd positive integers can sum to $m$. -/
theorem qOddCard_eq_zero_of_lt_sq {j h m : ℕ} (hm : m < h ^ 2) : qOddCard j h m = 0 := by
  rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_qOddCardSet] at hA
  have hlow := (sq_le_and_le_max_sum_two_mul_sub_one hA.1).1
  rw [hA.2.1, hA.2.2] at hlow; omega

/-- If $h \le j$ and $2hj - h^2 < m$, no $h$-element subset of $\{1, \dots, j\}$ has odd sum $m$. -/
theorem qOddCard_eq_zero_of_gt_max {j h m : ℕ} (hhj : h ≤ j) (hm : 2 * h * j - h ^ 2 < m) :
    qOddCard j h m = 0 := by
  rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_qOddCardSet] at hA
  have hhigh := (sq_le_and_le_max_sum_two_mul_sub_one hA.1).2
  rw [hA.2.1, hA.2.2] at hhigh
  have : h ≤ j := hhj
  omega

private lemma qOdd_eq_zero_of_gt_sq {j m : ℕ} (hm : j ^ 2 < m) : qOdd j m = 0 := by
  rw [qOdd_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA; rw [mem_qOddSet] at hA
  have hle := Finset.sum_le_sum_of_subset (f := fun n ↦ 2 * n - 1) hA.1
  rw [hA.2, sum_Icc_two_mul_sub_one] at hle; omega

private lemma qOddCard_eq_zero_of_gt_sq {j h m : ℕ} (hm : j ^ 2 < m) : qOddCard j h m = 0 := by
  rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA; rw [mem_qOddCardSet] at hA
  have hle := Finset.sum_le_sum_of_subset (f := fun n ↦ 2 * n - 1) hA.1
  rw [hA.2.2, sum_Icc_two_mul_sub_one] at hle; omega

/-- Step recurrence for $q_{O_{2j+1}}(m)$ separating subsets according to membership of $j + 1$. -/
theorem qOdd_succ (j m : ℕ) :
    qOdd (j + 1) m = qOdd j m + (if 2 * j + 1 ≤ m then qOdd j (m - (2 * j + 1)) else 0) := by
  have hdisj :
      Disjoint ((qOddSet (j + 1) m).filter (fun A ↦ j + 1 ∉ A))
        ((qOddSet (j + 1) m).filter (fun A ↦ j + 1 ∈ A)) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁ h₂
  have hunion :
      qOddSet (j + 1) m =
        (qOddSet (j + 1) m).filter (fun A ↦ j + 1 ∉ A) ∪
          (qOddSet (j + 1) m).filter (fun A ↦ j + 1 ∈ A) := by
    ext A; by_cases h : j + 1 ∈ A <;> simp [h]
  rw [qOdd_def, hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [qOdd_def]; congr 1; ext A
    simp only [Finset.mem_filter, mem_qOddSet]
    refine ⟨fun ⟨⟨hA, hsum⟩, hnot⟩ ↦ ⟨fun x hx ↦ ?_, hsum⟩,
      fun ⟨hA, hsum⟩ ↦ ⟨⟨hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ j)), hsum⟩, ?_⟩⟩
    · have hxne : x ≠ j + 1 := fun h ↦ hnot (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hx)).1,
        by have := (Finset.mem_Icc.mp (hA hx)).2; omega⟩
    · intro hjA; have := (Finset.mem_Icc.mp (hA hjA)).2; omega
  · split_ifs with hle
    · rw [qOdd_def]
      refine Finset.card_bij (fun A _ ↦ A.erase (j + 1)) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, mem_qOddSet] at hA ⊢
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA.1.1 hxA)).1,
            by have := (Finset.mem_Icc.mp (hA.1.1 hxA)).2; omega⟩
        · have hsum := hA.1.2
          rw [← Finset.insert_erase hA.2, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum
          omega
      · intro A₁ hA₁ A₂ hA₂ hEq
        simp only [Finset.mem_filter] at hA₁ hA₂
        rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, hEq]
      · intro B hB
        rw [mem_qOddSet] at hB
        have hjB : j + 1 ∉ B := fun h ↦ by have := (Finset.mem_Icc.mp (hB.1 h)).2; omega
        refine ⟨insert (j + 1) B, ?_, Finset.erase_insert hjB⟩
        simp only [Finset.mem_filter, mem_qOddSet, Finset.mem_insert_self, and_true]
        refine ⟨fun x hx ↦ ?_, by rw [Finset.sum_insert hjB, hB.2]; omega⟩
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ j) (hB.1 hxB)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      simp only [Finset.mem_filter, mem_qOddSet] at hA
      have hsingle := Finset.single_le_sum (f := fun n ↦ 2 * n - 1) (fun _ _ ↦ Nat.zero_le _) hA.2
      rw [hA.1.2] at hsingle; omega

@[simp, grind =]
lemma qOdd_zero_left (m : ℕ) : qOdd 0 m = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [hm, ↓reduceIte, qOdd_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA; rw [mem_qOddSet] at hA
    obtain rfl : A = ∅ := Finset.subset_empty.mp (by simpa using hA.1)
    simp [hm.symm] at hA

/-! ### Rational odd-numerator fractional partitions -/

/-- Subsets $A \subseteq \{1, \dots, j\}$ (empty when $j = 0$) whose odd fractions
$\frac{2n - 1}{j}$ sum to $k \in \mathbb{N}$ in $\mathbb{Q}$. -/
def oddFracSet (j k : ℕ) : Finset (Finset ℕ) :=
  if j = 0 then ∅
  else (Finset.Icc 1 j).powerset.filter
    (fun A : Finset ℕ ↦ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ))

lemma oddFracSet_def (j k : ℕ) :
    oddFracSet j k =
      if j = 0 then ∅
      else (Finset.Icc 1 j).powerset.filter
        (fun A : Finset ℕ ↦ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ)) := by rfl

@[simp, grind =]
lemma mem_oddFracSet {j k : ℕ} {A : Finset ℕ} :
    A ∈ oddFracSet j k ↔
      j ≠ 0 ∧ A ⊆ Finset.Icc 1 j ∧ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ) := by
  rw [oddFracSet_def]; split_ifs with hj <;> simp [hj]

/-- Count $f_{O_j}(k)$ of partitions of $k$ into distinct fractions from
$\left\{\frac{1}{j}, \frac{3}{j}, \dots, \frac{2j - 1}{j}\right\}$. -/
def oddFracPartitions (j k : ℕ) : ℕ := (oddFracSet j k).card

lemma oddFracPartitions_def (j k : ℕ) : oddFracPartitions j k = (oddFracSet j k).card := by rfl

/-- Subsets $A \subseteq \{1, \dots, j\}$ of cardinality $h$ (empty when $j = 0$) whose odd
fractions $\frac{2n - 1}{j}$ sum to $k$ in $\mathbb{Q}$. -/
def oddFracCardSet (j h k : ℕ) : Finset (Finset ℕ) :=
  if j = 0 then ∅
  else ((Finset.Icc 1 j).powersetCard h).filter
    (fun A : Finset ℕ ↦ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ))

lemma oddFracCardSet_def (j h k : ℕ) :
    oddFracCardSet j h k =
      if j = 0 then ∅
      else ((Finset.Icc 1 j).powersetCard h).filter
        (fun A : Finset ℕ ↦ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ)) := by rfl

@[simp, grind =]
lemma mem_oddFracCardSet {j h k : ℕ} {A : Finset ℕ} :
    A ∈ oddFracCardSet j h k ↔
      j ≠ 0 ∧ A ⊆ Finset.Icc 1 j ∧ A.card = h ∧
        ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ) := by
  rw [oddFracCardSet_def]; split_ifs with hj <;> simp [hj, Finset.mem_powersetCard, and_assoc]

/-- Count $f_{O_j, h}(k)$ of partitions of $k$ into $h$ distinct fractions from
$\left\{\frac{1}{j}, \frac{3}{j}, \dots, \frac{2j - 1}{j}\right\}$. -/
def oddFracPartitionsCard (j h k : ℕ) : ℕ := (oddFracCardSet j h k).card

lemma oddFracPartitionsCard_def (j h k : ℕ) :
    oddFracPartitionsCard j h k = (oddFracCardSet j h k).card := by rfl

@[simp, grind =]
lemma oddFracSet_zero_left (k : ℕ) : oddFracSet 0 k = ∅ := by simp [oddFracSet]

@[simp, grind =]
lemma oddFracPartitions_zero_left (k : ℕ) : oddFracPartitions 0 k = 0 := by simp [oddFracPartitions]

@[simp, grind =]
lemma oddFracCardSet_zero_left (h k : ℕ) : oddFracCardSet 0 h k = ∅ := by simp [oddFracCardSet]

@[simp, grind =]
lemma oddFracPartitionsCard_zero_left (h k : ℕ) : oddFracPartitionsCard 0 h k = 0 := by
  simp [oddFracPartitionsCard]

/-- For $j > 0$ and $A \subseteq \{1, \dots, j\}$, the rational odd-fraction sum equals $k$ if
and only if the integer numerator sum equals $kj$. -/
theorem sum_odd_div_eq_iff {j k : ℕ} (hj : 0 < j) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ)) ↔ ∑ n ∈ A, (2 * n - 1) = k * j := by
  have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hcast :
      ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = ((∑ n ∈ A, (2 * n - 1) : ℕ) : ℚ) / (j : ℚ) := by
    rw [← Finset.sum_div, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp (hA hn)).1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast, div_eq_iff hjq, ← Nat.cast_mul, Nat.cast_inj]

/-- For every positive integer $j$, $\sum_{n=1}^j \frac{2n - 1}{j} = j$ in $\mathbb{Q}$. -/
theorem sum_Icc_odd_div_eq {j : ℕ} (hj : 0 < j) :
    ∑ n ∈ Finset.Icc 1 j, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (j : ℚ) := by
  rw [sum_odd_div_eq_iff hj Finset.Subset.rfl, sum_Icc_two_mul_sub_one, sq]

/-- For $j > 0$, `oddFracSet j k` coincides with `qOddSet j (k * j)`. -/
theorem oddFracSet_eq_qOddSet {j : ℕ} (hj : 0 < j) (k : ℕ) :
    oddFracSet j k = qOddSet j (k * j) := by
  ext A
  rw [mem_oddFracSet, mem_qOddSet]
  exact ⟨fun ⟨_, hA, hs⟩ ↦ ⟨hA, (sum_odd_div_eq_iff hj hA).mp hs⟩,
    fun ⟨hA, hs⟩ ↦ ⟨hj.ne', hA, (sum_odd_div_eq_iff hj hA).mpr hs⟩⟩

/-- For $j > 0$, $f_{O_j}(k) = q_{O_{2j-1}}(kj)$. -/
theorem oddFracPartitions_eq_qOdd {j : ℕ} (hj : 0 < j) (k : ℕ) :
    oddFracPartitions j k = qOdd j (k * j) := by
  rw [oddFracPartitions_def, qOdd_def, oddFracSet_eq_qOddSet hj]

/-- For $j > 0$, `oddFracCardSet j h k` coincides with `qOddCardSet j h (k * j)`. -/
theorem oddFracCardSet_eq_qOddCardSet {j : ℕ} (hj : 0 < j) (h k : ℕ) :
    oddFracCardSet j h k = qOddCardSet j h (k * j) := by
  ext A
  rw [mem_oddFracCardSet, mem_qOddCardSet]
  exact ⟨fun ⟨_, hA, hc, hs⟩ ↦ ⟨hA, hc, (sum_odd_div_eq_iff hj hA).mp hs⟩,
    fun ⟨hA, hc, hs⟩ ↦ ⟨hj.ne', hA, hc, (sum_odd_div_eq_iff hj hA).mpr hs⟩⟩

/-- For $j > 0$, $f_{O_j, h}(k) = q_{O_{2j-1}, h}(kj)$. -/
theorem oddFracPartitionsCard_eq_qOddCard {j : ℕ} (hj : 0 < j) (h k : ℕ) :
    oddFracPartitionsCard j h k = qOddCard j h (k * j) := by
  rw [oddFracPartitionsCard_def, qOddCard_def, oddFracCardSet_eq_qOddCardSet hj]

/-- Decomposition of $f_{O_j}(k)$ across part counts $0 \le h \le j$. -/
theorem oddFracPartitions_eq_sum_card (j k : ℕ) :
    oddFracPartitions j k = ∑ h ∈ Finset.Icc 0 j, oddFracPartitionsCard j h k := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · simp_rw [oddFracPartitions_eq_qOdd hj, oddFracPartitionsCard_eq_qOddCard hj]
    exact qOdd_eq_sum_qOddCard j (k * j)

/-- Whenever $0 < h$, no $h$-element odd-fraction subset sums to $0$. -/
theorem oddFracPartitionsCard_eq_zero_of_zero {j h : ℕ} (hh : 0 < h) :
    oddFracPartitionsCard j h 0 = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [oddFracPartitionsCard_eq_qOddCard hj, zero_mul]
    exact qOddCard_eq_zero_of_lt_sq (by positivity)

/-- Whenever $h < j$ and $j \le k$, no $h$-element odd-fraction subset sums to $k$. -/
theorem oddFracPartitionsCard_eq_zero_of_le {j h k : ℕ} (hhj : h < j) (hjk : j ≤ k) :
    oddFracPartitionsCard j h k = 0 := by
  have hj : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le h) hhj
  rw [oddFracPartitionsCard_eq_qOddCard hj]
  refine qOddCard_eq_zero_of_gt_max hhj.le ?_
  have hsub : h ^ 2 ≤ 2 * h * j := by nlinarith
  have h1 : 2 * h * j < j ^ 2 + h ^ 2 := by
    have : 0 < (j - h) ^ 2 := sq_pos_of_pos (Nat.sub_pos_of_lt hhj)
    nlinarith [Nat.sub_add_cancel hhj.le]
  have h2 : j ^ 2 ≤ k * j := by rw [sq]; exact Nat.mul_le_mul_right j hjk
  nlinarith [Nat.sub_add_cancel hsub]

/-! ### Generating polynomials -/

/-- Univariate generating polynomial $\sum_{m=0}^{j^2} q_{O_{2j-1}}(m) x^m$ for bounded distinct
odd integer partitions. -/
noncomputable def qOddGenPoly (j : ℕ) : Polynomial ℕ :=
  ∑ m ∈ Finset.Icc 0 (j ^ 2), Polynomial.monomial m (qOdd j m)

lemma qOddGenPoly_def (j : ℕ) :
    qOddGenPoly j = ∑ m ∈ Finset.Icc 0 (j ^ 2), Polynomial.monomial m (qOdd j m) := by rfl

/-- For every $m \in \mathbb{N}$, the $x^m$-coefficient of `qOddGenPoly j` is $q_{O_{2j-1}}(m)$. -/
@[simp, grind =]
theorem coeff_qOddGenPoly (j m : ℕ) : (qOddGenPoly j).coeff m = qOdd j m := by
  rw [qOddGenPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Icc,
    zero_le, true_and]
  split_ifs with hm
  · rfl
  · exact (qOdd_eq_zero_of_gt_sq (Nat.lt_of_not_ge hm)).symm

/-- Product generating identity
$\sum_{m=0}^{j^2} q_{O_{2j-1}}(m) x^m = \prod_{n=1}^j (1 + x^{2n-1})$. -/
theorem qOddGenPoly_eq_prod (j : ℕ) :
    qOddGenPoly j = ∏ n ∈ Finset.Icc 1 j, (1 + Polynomial.X ^ (2 * n - 1)) := by
  ext m
  rw [coeff_qOddGenPoly, Finset.prod_one_add, Polynomial.finsetSum_coeff, qOdd_def]
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1; ext A
  simp [qOddSet, eq_comm]

/-- Bivariate generating polynomial $\sum_{h=0}^j y^h \sum_{m=0}^{j^2} q_{O_{2j-1}, h}(m) x^m$,
represented in $(\mathbb{N}[x])[y]$ with outer variable $y$ and inner variable $x$. -/
noncomputable def qOddBivarGenPoly (j : ℕ) : Polynomial (Polynomial ℕ) :=
  ∑ h ∈ Finset.Icc 0 j,
    Polynomial.monomial h (∑ m ∈ Finset.Icc 0 (j ^ 2), Polynomial.monomial m (qOddCard j h m))

lemma qOddBivarGenPoly_def (j : ℕ) :
    qOddBivarGenPoly j =
      ∑ h ∈ Finset.Icc 0 j,
        Polynomial.monomial h
          (∑ m ∈ Finset.Icc 0 (j ^ 2), Polynomial.monomial m (qOddCard j h m)) := by rfl

/-- For all $j, h, m \in \mathbb{N}$, the $y^h x^m$-coefficient of `qOddBivarGenPoly j` is
$q_{O_{2j-1}, h}(m)$. -/
@[simp, grind =]
theorem coeff_coeff_qOddBivarGenPoly (j h m : ℕ) :
    ((qOddBivarGenPoly j).coeff h).coeff m = qOddCard j h m := by
  rw [qOddBivarGenPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Icc,
    zero_le, true_and]
  split_ifs with hh
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_Icc, zero_le, true_and]
    split_ifs with hm
    · rfl
    · exact (qOddCard_eq_zero_of_gt_sq (Nat.lt_of_not_ge hm)).symm
  · simp only [Polynomial.coeff_zero]
    exact (qOddCard_eq_zero_of_gt (Nat.lt_of_not_ge hh)).symm

private lemma prod_monomial_one_X_pow (A : Finset ℕ) (f : ℕ → ℕ) :
    ∏ n ∈ A, (Polynomial.C ((Polynomial.X : Polynomial ℕ) ^ f n) *
        (Polynomial.X : Polynomial (Polynomial ℕ))) =
      Polynomial.monomial A.card ((Polynomial.X : Polynomial ℕ) ^ ∑ n ∈ A, f n) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_add,
      Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial, add_comm 1 s.card]

/-- Bivariate product generating identity
$\sum_{h=0}^j \sum_{m=0}^{j^2} q_{O_{2j-1}, h}(m) y^h x^m = \prod_{n=1}^j (1 + y x^{2n-1})$. -/
theorem qOddBivarGenPoly_eq_prod (j : ℕ) :
    qOddBivarGenPoly j =
      ∏ n ∈ Finset.Icc 1 j, (1 + Polynomial.C (Polynomial.X ^ (2 * n - 1)) * Polynomial.X) := by
  ext h m
  rw [coeff_coeff_qOddBivarGenPoly, Finset.prod_one_add]
  simp_rw [prod_monomial_one_X_pow]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hterm :
      ∀ A : Finset ℕ,
        (if A.card = h then (Polynomial.X : Polynomial ℕ) ^ ∑ n ∈ A, (2 * n - 1) else 0).coeff m =
          if A.card = h ∧ ∑ n ∈ A, (2 * n - 1) = m then 1 else 0 := by
    intro A
    by_cases hc : A.card = h
    · simp [hc, Polynomial.coeff_X_pow, eq_comm]
    · simp [hc]
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id, qOddCard_def]
  congr 1; ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, qOddCardSet, Finset.mem_powersetCard]
  tauto

/-- Polynomial generating function $r(x) = \sum_{k=1}^{j-1} f_{O_j}(k) x^k$ for odd-numerator
fractional partitions of integers $0 < k < j$. -/
noncomputable def rOddPoly (j : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.Ioo 0 j, Polynomial.monomial k (oddFracPartitions j k)

lemma rOddPoly_def (j : ℕ) :
    rOddPoly j = ∑ k ∈ Finset.Ioo 0 j, Polynomial.monomial k (oddFracPartitions j k) := by rfl

/-- Coefficient evaluation of $r(x)$: equal to $f_{O_j}(k)$ for $0 < k < j$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_rOddPoly (j k : ℕ) :
    (rOddPoly j).coeff k = if 0 < k ∧ k < j then oddFracPartitions j k else 0 := by
  rw [rOddPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Ioo]

/-- Restricted polynomial generating function $r_h(x) = \sum_{k=1}^{j-1} f_{O_j, h}(k) x^k$ for
$h$-part odd-numerator fractional partitions of integers $0 < k < j$. -/
noncomputable def rOddCardPoly (j h : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.Ioo 0 j, Polynomial.monomial k (oddFracPartitionsCard j h k)

lemma rOddCardPoly_def (j h : ℕ) :
    rOddCardPoly j h =
      ∑ k ∈ Finset.Ioo 0 j, Polynomial.monomial k (oddFracPartitionsCard j h k) := by rfl

/-- Coefficient evaluation of $r_h(x)$: equal to $f_{O_j, h}(k)$ for $0 < k < j$ and $0$
otherwise. -/
@[simp, grind =]
theorem coeff_rOddCardPoly (j h k : ℕ) :
    (rOddCardPoly j h).coeff k = if 0 < k ∧ k < j then oddFracPartitionsCard j h k else 0 := by
  rw [rOddCardPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Ioo]

/-- Whenever $0 < h < j$, every natural exponent $k \in \mathbb{N}$ of $r_h(x)$ has coefficient
equal to $f_{O_j, h}(k)$ without boundary truncation. -/
theorem coeff_rOddCardPoly_eq_oddFracPartitionsCard {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j)
    (k : ℕ) : (rOddCardPoly j h).coeff k = oddFracPartitionsCard j h k := by
  rw [coeff_rOddCardPoly]
  split_ifs with hk
  · rfl
  · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk₀
    · exact (oddFracPartitionsCard_eq_zero_of_zero hh₀).symm
    · exact (oddFracPartitionsCard_eq_zero_of_le hhj (by omega)).symm

/-- Decomposition $r(x) = \sum_{h=0}^j r_h(x)$. -/
theorem rOddPoly_eq_sum_rOddCardPoly (j : ℕ) :
    rOddPoly j = ∑ h ∈ Finset.Icc 0 j, rOddCardPoly j h := by
  ext k
  rw [coeff_rOddPoly, Polynomial.finsetSum_coeff]
  simp_rw [coeff_rOddCardPoly]
  split_ifs with hk
  · exact oddFracPartitions_eq_sum_card j k
  · simp

/-! ### Open conjectures and benchmark table phenomena -/

/-- One-indexed Lazy Caterer's sequence $\binom{n}{2} + 1$ ($1, 2, 4, 7, 11, \dots$ for
$n = 1, 2, 3, 4, 5, \dots$; OEIS A000124). -/
def lazyCaterer (n : ℕ) : ℕ := n.choose 2 + 1

lemma lazyCaterer_def (n : ℕ) : lazyCaterer n = n.choose 2 + 1 := by rfl

@[simp, grind =]
lemma lazyCaterer_apply (n : ℕ) : lazyCaterer n = n.choose 2 + 1 := by rfl

/-- For $1 \le n$, `lazyCaterer n` equals $\binom{n-1}{0} + \binom{n-1}{1} + \binom{n-1}{2}$. -/
theorem lazyCaterer_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    lazyCaterer n = (n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [lazyCaterer_def, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_succ_succ m 1, Nat.choose_one_right]
  change m + (m.choose 2 + 1) = 1 + m + m.choose 2
  omega

/-- One-indexed Cake numbers $\binom{n-1}{0} + \binom{n-1}{1} + \binom{n-1}{2} + \binom{n-1}{3}$
($1, 2, 4, 8, 15, \dots$; OEIS A000125). -/
def cakeNumber (n : ℕ) : ℕ :=
  (n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2 + (n - 1).choose 3

lemma cakeNumber_def (n : ℕ) :
    cakeNumber n = (n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2 + (n - 1).choose 3 := by
  rfl

@[simp, grind =]
lemma cakeNumber_apply (n : ℕ) :
    cakeNumber n = (n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2 + (n - 1).choose 3 := by
  rfl

/-- Predicate expressing that a 1-indexed numerator sequence `seq` enables distinct fractional
partitions $\sum_{n \in A} \frac{\mathrm{seq}(n)}{j} = k$ for every denominator $j > 2$ and every
positive integer $k < \lfloor \sum_{n=1}^j \frac{\mathrm{seq}(n)}{j} \rfloor$. -/
def EnablesAllFracPartitions (seq : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k →
    (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 j, ((seq n : ℚ) / (j : ℚ))⌋ →
    ∃ A ⊆ Finset.Icc 1 j, ∑ n ∈ A, ((seq n : ℚ) / (j : ℚ)) = (k : ℚ)

lemma enablesAllFracPartitions_def (seq : ℕ → ℕ) :
    EnablesAllFracPartitions seq =
      (∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k →
        (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 j, ((seq n : ℚ) / (j : ℚ))⌋ →
        ∃ A ⊆ Finset.Icc 1 j, ∑ n ∈ A, ((seq n : ℚ) / (j : ℚ)) = (k : ℚ)) := by rfl

@[simp, grind =]
lemma enablesAllFracPartitions_iff {seq : ℕ → ℕ} :
    EnablesAllFracPartitions seq ↔
      ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k →
        (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 j, ((seq n : ℚ) / (j : ℚ))⌋ →
        ∃ A ⊆ Finset.Icc 1 j, ∑ n ∈ A, ((seq n : ℚ) / (j : ℚ)) = (k : ℚ) := Iff.rfl

/-- Open conjecture of Hoelscher and Palsson (`arXiv:2011.14502`): the Lazy Caterer's sequence
(OEIS A000124) satisfies `EnablesAllFracPartitions`. -/
def LazyCatererPartitionConjecture : Prop := EnablesAllFracPartitions lazyCaterer

lemma lazyCatererPartitionConjecture_def :
    LazyCatererPartitionConjecture = EnablesAllFracPartitions lazyCaterer := by rfl

@[simp, grind =]
lemma lazyCatererPartitionConjecture_iff :
    LazyCatererPartitionConjecture ↔ EnablesAllFracPartitions lazyCaterer := Iff.rfl

/-- Open conjecture of Hoelscher and Palsson (`arXiv:2011.14502`): the Cake numbers (OEIS A000125)
satisfy `EnablesAllFracPartitions`. -/
def CakeNumberPartitionConjecture : Prop := EnablesAllFracPartitions cakeNumber

lemma cakeNumberPartitionConjecture_def :
    CakeNumberPartitionConjecture = EnablesAllFracPartitions cakeNumber := by rfl

@[simp, grind =]
lemma cakeNumberPartitionConjecture_iff :
    CakeNumberPartitionConjecture ↔ EnablesAllFracPartitions cakeNumber := Iff.rfl

/-- Verified base cases $j \in \{3, 4\}$ of the Lazy Caterer fractional partition property:
at $j = 3$ the numerators $(1, 2, 4)$ give $\lfloor 7/3 \rfloor = 2$, and at $j = 4$ the
numerators $(1, 2, 4, 7)$ give $\lfloor 14/4 \rfloor = 3$. -/
theorem lazyCaterer_frac_partitions_three_four :
    (∀ k : ℕ, 0 < k →
      (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 3, ((lazyCaterer n : ℚ) / 3)⌋ →
      ∃ A ⊆ Finset.Icc 1 3, ∑ n ∈ A, ((lazyCaterer n : ℚ) / 3) = (k : ℚ)) ∧
    (∀ k : ℕ, 0 < k →
      (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 4, ((lazyCaterer n : ℚ) / 4)⌋ →
      ∃ A ⊆ Finset.Icc 1 4, ∑ n ∈ A, ((lazyCaterer n : ℚ) / 4) = (k : ℚ)) := by
  have hlc1 : lazyCaterer 1 = 1 := by decide
  have hlc2 : lazyCaterer 2 = 2 := by decide
  have hlc3 : lazyCaterer 3 = 4 := by decide
  have hlc4 : lazyCaterer 4 = 7 := by decide
  have hsum3 : ∑ n ∈ Finset.Icc 1 3, ((lazyCaterer n : ℚ) / 3) = 7 / 3 := by
    have hI3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hI3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hlc1, hlc2, hlc3]
    norm_num
  have hfl3 : ⌊(7 : ℚ) / 3⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  have hsum4 : ∑ n ∈ Finset.Icc 1 4, ((lazyCaterer n : ℚ) / 4) = 7 / 2 := by
    have hI4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hI4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hlc1, hlc2, hlc3, hlc4]
    norm_num
  have hfl4 : ⌊(7 : ℚ) / 2⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  refine ⟨fun k hk₀ hk ↦ ?_, fun k hk₀ hk ↦ ?_⟩
  · rw [hsum3, hfl3] at hk
    obtain rfl : k = 1 := by omega
    refine ⟨{1, 2}, by decide, ?_⟩
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hlc1, hlc2]; norm_num
  · rw [hsum4, hfl4] at hk
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · refine ⟨{3}, by decide, ?_⟩
      rw [Finset.sum_singleton, hlc3]; norm_num
    · refine ⟨{1, 4}, by decide, ?_⟩
      rw [Finset.sum_insert (by decide), Finset.sum_singleton, hlc1, hlc4]; norm_num

/-- Verified base cases $j \in \{3, 4\}$ of the Cake number fractional partition property:
at $j = 3$ the numerators $(1, 2, 4)$ give $\lfloor 7/3 \rfloor = 2$, and at $j = 4$ the
numerators $(1, 2, 4, 8)$ give $\lfloor 15/4 \rfloor = 3$. -/
theorem cakeNumber_frac_partitions_three_four :
    (∀ k : ℕ, 0 < k →
      (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 3, ((cakeNumber n : ℚ) / 3)⌋ →
      ∃ A ⊆ Finset.Icc 1 3, ∑ n ∈ A, ((cakeNumber n : ℚ) / 3) = (k : ℚ)) ∧
    (∀ k : ℕ, 0 < k →
      (k : ℤ) < ⌊∑ n ∈ Finset.Icc 1 4, ((cakeNumber n : ℚ) / 4)⌋ →
      ∃ A ⊆ Finset.Icc 1 4, ∑ n ∈ A, ((cakeNumber n : ℚ) / 4) = (k : ℚ)) := by
  have hcn1 : cakeNumber 1 = 1 := by decide
  have hcn2 : cakeNumber 2 = 2 := by decide
  have hcn3 : cakeNumber 3 = 4 := by decide
  have hcn4 : cakeNumber 4 = 8 := by decide
  have hsum3 : ∑ n ∈ Finset.Icc 1 3, ((cakeNumber n : ℚ) / 3) = 7 / 3 := by
    have hI3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hI3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hcn1, hcn2, hcn3]
    norm_num
  have hfl3 : ⌊(7 : ℚ) / 3⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  have hsum4 : ∑ n ∈ Finset.Icc 1 4, ((cakeNumber n : ℚ) / 4) = 15 / 4 := by
    have hI4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hI4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hcn1, hcn2, hcn3, hcn4]
    norm_num
  have hfl4 : ⌊(15 : ℚ) / 4⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  refine ⟨fun k hk₀ hk ↦ ?_, fun k hk₀ hk ↦ ?_⟩
  · rw [hsum3, hfl3] at hk
    obtain rfl : k = 1 := by omega
    refine ⟨{1, 2}, by decide, ?_⟩
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hcn1, hcn2]; norm_num
  · rw [hsum4, hfl4] at hk
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · refine ⟨{3}, by decide, ?_⟩
      rw [Finset.sum_singleton, hcn3]; norm_num
    · refine ⟨{4}, by decide, ?_⟩
      rw [Finset.sum_singleton, hcn4]; norm_num

/-- A finite sequence $a : \mathrm{Fin}\, n \to \alpha$ is bimodal if it is not unimodal and admits
indices $k_1 \le v \le k_2$ in $\mathrm{Fin}\, n$ such that $a$ is non-decreasing up to $k_1$,
non-increasing from $k_1$ to $v$, non-decreasing from $v$ to $k_2$, and non-increasing from $k_2$
onwards. -/
def IsBimodalFin {α : Type*} [Preorder α] {n : ℕ} (a : Fin n → α) : Prop :=
  ¬ IsUnimodalFin a ∧
    ∃ k₁ v k₂ : Fin n, k₁ ≤ v ∧ v ≤ k₂ ∧
      (∀ i j : Fin n, i ≤ j → j ≤ k₁ → a i ≤ a j) ∧
      (∀ i j : Fin n, k₁ ≤ i → i ≤ j → j ≤ v → a j ≤ a i) ∧
      (∀ i j : Fin n, v ≤ i → i ≤ j → j ≤ k₂ → a i ≤ a j) ∧
      (∀ i j : Fin n, k₂ ≤ i → i ≤ j → a j ≤ a i)

lemma isBimodalFin_def {α : Type*} [Preorder α] {n : ℕ} (a : Fin n → α) :
    IsBimodalFin a =
      (¬ IsUnimodalFin a ∧
        ∃ k₁ v k₂ : Fin n, k₁ ≤ v ∧ v ≤ k₂ ∧
          (∀ i j : Fin n, i ≤ j → j ≤ k₁ → a i ≤ a j) ∧
          (∀ i j : Fin n, k₁ ≤ i → i ≤ j → j ≤ v → a j ≤ a i) ∧
          (∀ i j : Fin n, v ≤ i → i ≤ j → j ≤ k₂ → a i ≤ a j) ∧
          (∀ i j : Fin n, k₂ ≤ i → i ≤ j → a j ≤ a i)) := by rfl

@[simp, grind =]
lemma isBimodalFin_iff {α : Type*} [Preorder α] {n : ℕ} {a : Fin n → α} :
    IsBimodalFin a ↔
      ¬ IsUnimodalFin a ∧
        ∃ k₁ v k₂ : Fin n, k₁ ≤ v ∧ v ≤ k₂ ∧
          (∀ i j : Fin n, i ≤ j → j ≤ k₁ → a i ≤ a j) ∧
          (∀ i j : Fin n, k₁ ≤ i → i ≤ j → j ≤ v → a j ≤ a i) ∧
          (∀ i j : Fin n, v ≤ i → i ≤ j → j ≤ k₂ → a i ≤ a j) ∧
          (∀ i j : Fin n, k₂ ≤ i → i ≤ j → a j ≤ a i) := Iff.rfl

/-- Finite sequence $(f_{O_j}(1), f_{O_j}(2), \dots, f_{O_j}(j - 1))$ of interior coefficients of
$r(x)$ for a denominator $j$. -/
def rOddSeq (j : ℕ) : Fin (j - 1) → ℕ := fun i ↦ oddFracPartitions j (i.1 + 1)

lemma rOddSeq_def (j : ℕ) :
    rOddSeq j = fun i : Fin (j - 1) ↦ oddFracPartitions j (i.1 + 1) := by rfl

@[simp, grind =]
lemma rOddSeq_apply (j : ℕ) (i : Fin (j - 1)) :
    rOddSeq j i = oddFracPartitions j (i.1 + 1) := by rfl

/-- Open conjecture of Hoelscher and Palsson (`arXiv:2011.14502`): for every $j > 2$, the
coefficient sequence $(f_{O_j}(1), \dots, f_{O_j}(j - 1))$ of $r(x)$ is either unimodal or
bimodal. -/
def ROddUnimodalOrBimodalConjecture : Prop :=
  ∀ j : ℕ, 2 < j → IsUnimodalFin (rOddSeq j) ∨ IsBimodalFin (rOddSeq j)

lemma rOddUnimodalOrBimodalConjecture_def :
    ROddUnimodalOrBimodalConjecture =
      (∀ j : ℕ, 2 < j → IsUnimodalFin (rOddSeq j) ∨ IsBimodalFin (rOddSeq j)) := by rfl

@[simp, grind =]
lemma rOddUnimodalOrBimodalConjecture_iff :
    ROddUnimodalOrBimodalConjecture ↔
      ∀ j : ℕ, 2 < j → IsUnimodalFin (rOddSeq j) ∨ IsBimodalFin (rOddSeq j) := Iff.rfl

private def qOddDP : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m => qOddDP j m + (if 2 * j + 1 ≤ m then qOddDP j (m - (2 * j + 1)) else 0)

private lemma qOddDP_eq_qOdd (j m : ℕ) : qOddDP j m = qOdd j m := by
  induction j generalizing m with
  | zero => simp [qOddDP]
  | succ j ih =>
    rw [qOddDP, qOdd_succ, ih]
    split_ifs with h
    · rw [ih]
    · rfl

/-- Exact values $(1, 3, 2, 3, 1)$ of $f_{O_6}(k)$ for $k \in \{1, 2, 3, 4, 5\}$. -/
theorem rOddSeq_six_eq : rOddSeq 6 = ![1, 3, 2, 3, 1] := by
  ext i
  rw [rOddSeq_apply, oddFracPartitions_eq_qOdd (by omega), ← qOddDP_eq_qOdd]
  fin_cases i <;> decide

/-- At $j = 6$, the coefficient sequence $(1, 3, 2, 3, 1)$ of $r(x)$ is not unimodal. -/
theorem not_isUnimodalFin_rOddPoly_six : ¬ IsUnimodalFin (rOddSeq 6) := by
  rw [rOddSeq_six_eq, isUnimodalFin_iff]
  simp only [isModeOfFin_iff]
  decide

/-- At $j = 6$, the coefficient sequence $(1, 3, 2, 3, 1)$ of $r(x)$ is bimodal. -/
theorem isBimodalFin_rOddPoly_six : IsBimodalFin (rOddSeq 6) := by
  rw [isBimodalFin_iff]
  refine ⟨not_isUnimodalFin_rOddPoly_six, ?_⟩
  rw [rOddSeq_six_eq]
  exact ⟨1, 2, 3, by decide, by decide, by decide⟩

/-- At $j = 10$, $r(x)$ attains a three-term maximum plateau
$f_{O_{10}}(4) = f_{O_{10}}(5) = f_{O_{10}}(6) = 20$. -/
theorem rOddPoly_ten_plateau :
    oddFracPartitions 10 4 = 20 ∧
      oddFracPartitions 10 5 = 20 ∧
      oddFracPartitions 10 6 = 20 := by
  simp only [oddFracPartitions_eq_qOdd (by omega : 0 < 10), ← qOddDP_eq_qOdd]
  decide

/-! ### Rascal triangle and distinct restricted sums -/

/-- Entry $T(j, n) = n(j - n) + 1$ for $0 \le n \le j$ (and $0$ for $n > j$) on row $j$ of the
Rascal triangle (OEIS A077028). -/
def rascalTriangle (j n : ℕ) : ℕ := if n ≤ j then n * (j - n) + 1 else 0

lemma rascalTriangle_def (j n : ℕ) :
    rascalTriangle j n = if n ≤ j then n * (j - n) + 1 else 0 := by rfl

@[simp, grind =]
lemma rascalTriangle_of_le {j n : ℕ} (hn : n ≤ j) : rascalTriangle j n = n * (j - n) + 1 := by
  simp [rascalTriangle, hn]

/-- Left-edge identity $T(j, 0) = 1$ of the Rascal triangle. -/
theorem rascalTriangle_zero_right (j : ℕ) : rascalTriangle j 0 = 1 := by simp

/-- Right-edge identity $T(j, j) = 1$ of the Rascal triangle. -/
theorem rascalTriangle_self (j : ℕ) : rascalTriangle j j = 1 := by simp

/-- Positivity $T(j, n) > 0$ for $n \le j$. -/
theorem rascalTriangle_pos {j n : ℕ} (hn : n ≤ j) : 0 < rascalTriangle j n := by
  rw [rascalTriangle_of_le hn]; positivity

/-- Multiplicative Rascal diamond identity
$T(j - 2, n - 1)\, T(j, n) = T(j - 1, n - 1)\, T(j - 1, n) + 1$ for $2 \le j$ and
$1 \le n \le j - 1$. -/
theorem rascalTriangle_mul_recurrence {j n : ℕ} (hj : 2 ≤ j) (hn₁ : 1 ≤ n) (hnj : n ≤ j - 1) :
    rascalTriangle (j - 2) (n - 1) * rascalTriangle j n =
      rascalTriangle (j - 1) (n - 1) * rascalTriangle (j - 1) n + 1 := by
  let a := n - 1
  let b := j - 1 - n
  have hn_eq : n = a + 1 := by omega
  rw [rascalTriangle_of_le (by omega), rascalTriangle_of_le (by omega),
    rascalTriangle_of_le (by omega), rascalTriangle_of_le (by omega)]
  have h1 : n - 1 = a := rfl
  have h2 : j - 2 - (n - 1) = b := by omega
  have h3 : j - n = b + 1 := by omega
  have h4 : j - 1 - (n - 1) = b + 1 := by omega
  have h5 : j - 1 - n = b := rfl
  rw [h1, h2, h3, h4, h5, hn_eq]; ring

/-- Rational division form of the Rascal diamond recurrence:
$T(j, n) = \frac{T(j - 1, n - 1)\, T(j - 1, n) + 1}{T(j - 2, n - 1)}$ for $2 \le j$ and
$1 \le n \le j - 1$. -/
theorem rascalTriangle_rat_recurrence {j n : ℕ} (hj : 2 ≤ j) (hn₁ : 1 ≤ n) (hnj : n ≤ j - 1) :
    rascalTriangle (j - 2) (n - 1) ≠ 0 ∧
      (rascalTriangle j n : ℚ) =
        ((rascalTriangle (j - 1) (n - 1) : ℚ) * (rascalTriangle (j - 1) n : ℚ) + 1) /
          (rascalTriangle (j - 2) (n - 1) : ℚ) := by
  have hpos : 0 < rascalTriangle (j - 2) (n - 1) := rascalTriangle_pos (by omega)
  refine ⟨hpos.ne', ?_⟩
  have hq : (rascalTriangle (j - 2) (n - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [eq_div_iff hq, mul_comm]
  exact_mod_cast rascalTriangle_mul_recurrence hj hn₁ hnj

/-- Whenever $q_{O_{2j-1}, h}(m) > 0$, the part count $h$ and sum $m$ have identical parity. -/
theorem even_iff_even_of_qOddCard_pos {j h m : ℕ} (hm : 0 < qOddCard j h m) :
    Even h ↔ Even m := by
  rw [qOddCard_def, Finset.card_pos] at hm
  obtain ⟨A, hA⟩ := hm
  rw [mem_qOddCardSet] at hA
  have hpar := sum_two_mul_sub_one_add_card hA.1
  rw [hA.2.1, hA.2.2] at hpar
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨∑ n ∈ A, n - k, by omega⟩

private lemma exists_subset_sum_two_mul_sub_one_eq {j h c : ℕ} (hhj : h ≤ j)
    (hc : c ≤ h * (j - h)) :
    ∃ A ⊆ Finset.Icc 1 j, A.card = h ∧ ∑ n ∈ A, (2 * n - 1) = h ^ 2 + 2 * c := by
  induction j generalizing h c with
  | zero =>
    obtain rfl : h = 0 := by omega
    obtain rfl : c = 0 := by omega
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh₀
    · obtain rfl : c = 0 := by omega
      exact ⟨∅, by simp, by simp, by simp⟩
    · rcases eq_or_lt_of_le hhj with rfl | hhlt
      · simp only [Nat.sub_self, mul_zero, nonpos_iff_eq_zero] at hc
        subst hc
        exact ⟨Finset.Icc 1 (j + 1), Finset.Subset.rfl, Nat.card_Icc 1 (j + 1),
          by rw [sum_Icc_two_mul_sub_one]; ring⟩
      · have hhj' : h ≤ j := Nat.lt_succ_iff.mp hhlt
        by_cases hc' : c ≤ h * (j - h)
        · obtain ⟨A, hAsub, hAcard, hAsum⟩ := ih hhj' hc'
          exact ⟨A, hAsub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ j)), hAcard, hAsum⟩
        · have hclb : j + 1 - h ≤ c := by
            have : 1 * (j - h) ≤ h * (j - h) := Nat.mul_le_mul_right (j - h) hh₀
            omega
          let c₁ := c - (j + 1 - h)
          have hc₁ : c₁ ≤ (h - 1) * (j - (h - 1)) := by
            have hstep : h * (j + 1 - h) = (h - 1) * (j - (h - 1)) + (j + 1 - h) := by
              have : j - (h - 1) = j + 1 - h := by omega
              rw [this]; cases h with | zero => omega | succ h' => simp [Nat.succ_mul]
            omega
          obtain ⟨B, hBsub, hBcard, hBsum⟩ := ih (by omega : h - 1 ≤ j) hc₁
          have hjB : j + 1 ∉ B := fun hmem ↦ by
            have := (Finset.mem_Icc.mp (hBsub hmem)).2; omega
          refine ⟨insert (j + 1) B, fun x hx ↦ ?_, ?_, ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            · exact Finset.Icc_subset_Icc_right (Nat.le_succ j) (hBsub hxB)
          · rw [Finset.card_insert_of_notMem hjB, hBcard]; omega
          · rw [Finset.sum_insert hjB, hBsum]
            have hlast : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
            have hc_eq : c = c₁ + (j + 1 - h) := (Nat.sub_add_cancel hclb).symm
            have hh_eq : h = (h - 1) + 1 := (Nat.sub_add_cancel (show 1 ≤ h from hh₀)).symm
            have hj_eq : j + 1 = (j + 1 - h) + h := (Nat.sub_add_cancel hhj).symm
            rw [hlast]
            nlinarith

/-- For every $h \le j$, the number of integers $m \in \{0, \dots, j^2\}$ admitting at least one
$h$-part bounded distinct odd partition $q_{O_{2j-1}, h}(m) > 0$ equals the Rascal triangle entry
$T(j, h) = h(j - h) + 1$. -/
theorem card_support_qOddCard_eq_rascalTriangle {j h : ℕ} (hhj : h ≤ j) :
    ((Finset.Icc 0 (j ^ 2)).filter (fun m ↦ 0 < qOddCard j h m)).card = rascalTriangle j h := by
  have himg :
      (Finset.Icc 0 (j ^ 2)).filter (fun m ↦ 0 < qOddCard j h m) =
        (Finset.Icc 0 (h * (j - h))).image (fun c ↦ h ^ 2 + 2 * c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hmpos⟩
      have hpar := even_iff_even_of_qOddCard_pos hmpos
      rw [qOddCard_def, Finset.card_pos] at hmpos
      obtain ⟨A, hA⟩ := hmpos
      rw [mem_qOddCardSet] at hA
      obtain ⟨hlow, hhigh⟩ := sq_le_and_le_max_sum_two_mul_sub_one hA.1
      rw [hA.2.1, hA.2.2] at hlow hhigh
      have hmax : 2 * h * j - h ^ 2 = h ^ 2 + 2 * (h * (j - h)) := by
        have hsub : h ^ 2 ≤ 2 * h * j := by nlinarith
        nlinarith [Nat.sub_add_cancel hhj, Nat.sub_add_cancel hsub]
      rw [hmax] at hhigh
      have heven : Even (m - h ^ 2) := by
        by_cases hh : Even h
        · obtain ⟨r, rfl⟩ := hh
          obtain ⟨s, rfl⟩ := hpar.mp ⟨r, rfl⟩
          have hr2 : (r + r) ^ 2 = 4 * r ^ 2 := by ring
          have hrs : 2 * r ^ 2 ≤ s := by nlinarith
          exact ⟨s - 2 * r ^ 2, by omega⟩
        · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hh
          obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.mp (hpar.not.mp hh)
          have hr2 : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
          have hrs : 2 * r ^ 2 + 2 * r ≤ s := by nlinarith
          exact ⟨s - (2 * r ^ 2 + 2 * r), by omega⟩
      obtain ⟨c, hc⟩ := heven
      exact ⟨c, by omega, by omega⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨A, hAsub, hAcard, hAsum⟩ := exists_subset_sum_two_mul_sub_one_eq hhj hc
      have hmle : h ^ 2 + 2 * c ≤ j ^ 2 := by
        have : h ^ 2 + 2 * (h * (j - h)) ≤ j ^ 2 := by
          nlinarith [Nat.sub_add_cancel hhj, sq_nonneg (j - h)]
        omega
      exact ⟨hmle, Finset.card_pos.mpr ⟨A, mem_qOddCardSet.mpr ⟨hAsub, hAcard, hAsum⟩⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Nat.card_Icc,
    rascalTriangle_of_le hhj]
  omega

/-! ### Existence of odd-numerator fractional partitions and sharpness at $j = 2$ -/

/-- Pairs of fractions equidistant from opposite ends of $\sum_{n=1}^j \frac{2n - 1}{j}$ sum to
$2$. -/
theorem odd_frac_equidistant_pair_sum {j n : ℕ} (hj : 0 < j) (hn : n ∈ Finset.Icc 1 j) :
    ((2 * (n : ℚ) - 1) / (j : ℚ)) + ((2 * ((j + 1 - n : ℕ) : ℚ) - 1) / (j : ℚ)) = 2 := by
  have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  obtain ⟨hn₁, hnj⟩ := Finset.mem_Icc.mp hn
  have hsub : ((j + 1 - n : ℕ) : ℚ) = (j : ℚ) + 1 - (n : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hsub, ← add_div, div_eq_iff hjq]; ring

/-- When $j$ is odd, the middle term $n = \frac{j - 1}{2} + 1$ of $\sum_{n=1}^j \frac{2n - 1}{j}$
lies in $\{1, \dots, j\}$ and equals $1$. -/
theorem odd_frac_middle_term_eq_one {j : ℕ} (hj : Odd j) :
    (j - 1) / 2 + 1 ∈ Finset.Icc 1 j ∧
      (2 * (((j - 1) / 2 + 1 : ℕ) : ℚ) - 1) / (j : ℚ) = 1 := by
  obtain ⟨m, rfl⟩ := hj
  have hmid : (2 * m + 1 - 1) / 2 + 1 = m + 1 := by omega
  rw [hmid]
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hjq : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hjq]; push_cast; ring

/-- When $j > 2$ is even, the two distinct indices $1$ and $\frac{j}{2}$ in $\{1, \dots, j\}$
yield fractions summing to $1$. -/
theorem odd_frac_even_pair_sum_eq_one {j : ℕ} (hj : 2 < j) (hje : Even j) :
    ({1, j / 2} : Finset ℕ) ⊆ Finset.Icc 1 j ∧
      ({1, j / 2} : Finset ℕ).card = 2 ∧
      ∑ n ∈ ({1, j / 2} : Finset ℕ), ((2 * (n : ℚ) - 1) / (j : ℚ)) = 1 := by
  obtain ⟨m, hm⟩ := hje
  have hmj : j = 2 * m := by omega
  subst hmj
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  have hne : (1 : ℕ) ≠ m := by omega
  refine ⟨fun x hx ↦ ?_, Finset.card_pair hne, ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.sum_pair hne, ← add_div]
    have hjq : ((2 * m : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hjq]; push_cast; ring

private lemma sum_pairUnion_two_mul_sub_one {j r : ℕ} (hr : 2 * r ≤ j) :
    Finset.Icc 1 r ∪ Finset.Icc (j + 1 - r) j ⊆ Finset.Icc 1 j ∧
      ∑ n ∈ Finset.Icc 1 r ∪ Finset.Icc (j + 1 - r) j, (2 * n - 1) = 2 * r * j := by
  refine ⟨Finset.union_subset (Finset.Icc_subset_Icc_right (by omega))
    (Finset.Icc_subset_Icc_left (by omega)), ?_⟩
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (j + 1 - r) j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have hsplit : Finset.Icc 1 j = Finset.Icc 1 (j - r) ∪ Finset.Icc (j + 1 - r) j := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 (j - r)) (Finset.Icc (j + 1 - r) j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have htot := sum_Icc_two_mul_sub_one j
  rw [hsplit, Finset.sum_union hdisj2, sum_Icc_two_mul_sub_one] at htot
  rw [Finset.sum_union hdisj, sum_Icc_two_mul_sub_one]
  nlinarith [Nat.sub_add_cancel (show r ≤ j by omega)]

/-- For every denominator $j > 2$ and every integer $0 < k < j$, there exists a subset
$A \subseteq \{1, \dots, j\}$ whose odd-numerator fractions $\frac{2n - 1}{j}$ sum to $k$. -/
theorem exists_oddFrac_subset_sum_eq {j k : ℕ} (hj : 2 < j) (hk₀ : 0 < k) (hkj : k < j) :
    ∃ A ⊆ Finset.Icc 1 j, ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (k : ℚ) := by
  have hj₀ : 0 < j := by omega
  suffices h : ∃ A ⊆ Finset.Icc 1 j, ∑ n ∈ A, (2 * n - 1) = k * j by
    obtain ⟨A, hA, hsum⟩ := h
    exact ⟨A, hA, (sum_odd_div_eq_iff hj₀ hA).mpr hsum⟩
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨hsub, hsum⟩ := sum_pairUnion_two_mul_sub_one (show 2 * r ≤ j by omega)
    exact ⟨Finset.Icc 1 r ∪ Finset.Icc (j + 1 - r) j, hsub, by simpa [two_mul, add_mul] using hsum⟩
  · rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, rfl⟩
    · have hmj : j = 2 * m := by omega
      subst hmj
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr₀
      · obtain ⟨hsub, _, hsum⟩ := odd_frac_even_pair_sum_eq_one hj ⟨m, by omega⟩
        exact ⟨{1, 2 * m / 2}, hsub, by simpa using (sum_odd_div_eq_iff hj₀ hsub).mp hsum⟩
      · let s := m - 1 - r
        obtain ⟨hUsub, hUsum⟩ := sum_pairUnion_two_mul_sub_one (show 2 * (s + 1) ≤ 2 * m by omega)
        let U := Finset.Icc 1 (s + 1) ∪ Finset.Icc (2 * m + 1 - (s + 1)) (2 * m)
        have hjU : 2 * m ∈ U :=
          Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hmU : m ∉ U := by simp only [U, Finset.mem_union, Finset.mem_Icc]; omega
        let R := insert m (U.erase (2 * m))
        have hRsub : R ⊆ Finset.Icc 1 (2 * m) := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact hUsub (Finset.mem_of_mem_erase hx')
        have hRsum : ∑ n ∈ R, (2 * n - 1) = (2 * s + 1) * (2 * m) := by
          have hmne : m ∉ U.erase (2 * m) := fun h ↦ hmU (Finset.mem_of_mem_erase h)
          rw [Finset.sum_insert hmne]
          have hUsum' : ∑ n ∈ U, (2 * n - 1) = 2 * (s + 1) * (2 * m) := hUsum
          rw [← Finset.insert_erase hjU, Finset.sum_insert (Finset.notMem_erase _ _)] at hUsum'
          have hsub1 : (2 * m - 1) + 1 = 2 * m := Nat.sub_add_cancel (by omega)
          have hsub2 : (2 * (2 * m) - 1) + 1 = 4 * m := by omega
          nlinarith
        let A := Finset.Icc 1 (2 * m) \ R
        refine ⟨A, Finset.sdiff_subset, ?_⟩
        have htot := sum_Icc_two_mul_sub_one (2 * m)
        rw [← Finset.sdiff_union_of_subset hRsub, Finset.sum_union Finset.sdiff_disjoint,
          hRsum] at htot
        have hrs : r + s + 1 = m := by omega
        nlinarith
    · obtain ⟨hUsub, hUsum⟩ := sum_pairUnion_two_mul_sub_one (show 2 * r ≤ 2 * m + 1 by omega)
      let U := Finset.Icc 1 r ∪ Finset.Icc (2 * m + 1 + 1 - r) (2 * m + 1)
      have hmidU : m + 1 ∉ U := by simp only [U, Finset.mem_union, Finset.mem_Icc]; omega
      refine ⟨insert (m + 1) U, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact hUsub hxU
      · rw [Finset.sum_insert hmidU, hUsum]
        have hmid : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hmid]; ring

/-- For every denominator $j > 2$ and every integer $0 < k < j$, $f_{O_j}(k) > 0$. -/
theorem oddFracPartitions_pos {j k : ℕ} (hj : 2 < j) (hk₀ : 0 < k) (hkj : k < j) :
    0 < oddFracPartitions j k := by
  obtain ⟨A, hA, hsum⟩ := exists_oddFrac_subset_sum_eq hj hk₀ hkj
  exact Finset.card_pos.mpr ⟨A, mem_oddFracSet.mpr ⟨by omega, hA, hsum⟩⟩

/-- The sequence of positive odd integers $n \mapsto 2n - 1$ satisfies
`EnablesAllFracPartitions`. -/
theorem enablesAllFracPartitions_odd : EnablesAllFracPartitions (fun n ↦ 2 * n - 1) := by
  rw [enablesAllFracPartitions_iff]
  intro j hj k hk₀ hk
  have hj₀ : 0 < j := by omega
  have hcast : ∀ B ⊆ Finset.Icc 1 j,
      ∑ n ∈ B, (((2 * n - 1 : ℕ) : ℚ) / (j : ℚ)) =
        ∑ n ∈ B, ((2 * (n : ℚ) - 1) / (j : ℚ)) := fun B hB ↦
    Finset.sum_congr rfl fun n hn ↦ by
      have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp (hB hn)).1
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast _ Finset.Subset.rfl, sum_Icc_odd_div_eq hj₀, Int.floor_natCast, Nat.cast_lt] at hk
  obtain ⟨A, hA, hsum⟩ := exists_oddFrac_subset_sum_eq hj hk₀ hk
  exact ⟨A, hA, by rw [hcast A hA, hsum]⟩

/-- Sharpness of $j > 2$: at $j = 2$, no subset of $\left\{\frac{1}{2}, \frac{3}{2}\right\}$ sums
to $k = 1$, so $f_{O_2}(1) = 0$. -/
theorem oddFracPartitions_two_one : oddFracPartitions 2 1 = 0 := by
  rw [oddFracPartitions_eq_qOdd (by omega), ← qOddDP_eq_qOdd]
  decide

/-- Equivalent negative witness at $j = 2, k = 1$: no subset $A \subseteq \{1, 2\}$ satisfies
$\sum_{n \in A} \frac{2n - 1}{2} = 1$. -/
theorem not_exists_oddFrac_subset_sum_eq_two_one :
    ¬ (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 2 ∧ ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (2 : ℚ)) = 1) := by
  rintro ⟨A, hA, hsum⟩
  have hpos : 0 < oddFracPartitions 2 1 :=
    Finset.card_pos.mpr ⟨A, mem_oddFracSet.mpr ⟨by omega, hA, by simpa using hsum⟩⟩
  rw [oddFracPartitions_two_one] at hpos
  exact Nat.lt_irrefl 0 hpos

end Papers.arxiv_2011_14502

end
