module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2010_02788.CombinatorialIdentities

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Algebra.Polynomial.Coeff
import Papers.arxiv_2010_02788.MainTheorem

/-!
# Franklin's Partition Theorem and Andrews–Merca Correlations

This module formalizes Franklin's partition theorem (`arXiv:2010.02788v1`, Section 1) and the
correlations to the sequences of Andrews and Merca (`arXiv:2010.02788v1`, Section 4):

1. **Franklin's theorem (`Papers.arxiv_2010_02788.franklin_theorem`)**: for all $n, j \in
   \mathbb{N}$, the number of partitions of $n$ with exactly $j$ distinct even parts
   (`evenBaseCount`) equals the number of partitions of $n$ with exactly $j$ distinct repeated
   parts (`repeatedBaseCount`). Proved via bivariate generating functions in
   $(\mathbb{Z}[Z])\llbracket X \rrbracket$, Euler's pentagonal series, and
   `Nat.Partition.hasProd_genFun`. The $j = 0$ specialization recovers Euler's odd-vs-distinct
   partition theorem (`euler_partition_identity_of_franklin`), and the $j = 1$ bridge
   `card_evenBaseCount_one_eq_card_repeatedBaseCount_one` links directly to the $k = 2$
   combinatorial bijection from `CombinatorialIdentities`.
2. **Andrews–Merca sequences and correlations (`andrews_merca_correlations`)**: definitions of
   $a(n)$, $b_e(n)$, $b_o(n)$, $c_e(n)$, $c_o(n)$ (`amDistinctEvenCount`, `amEvenLenOneEvenBase`,
   `amOddLenOneEvenBase`, `amOneRepEvenBase`, `amOneRepOddBase`), exact identities equating them
   to $a_2(n)$, $b_{2,0}(n)$, $b_{2,1}(n)$, $c_{2,0}(n)$, $c_{2,1}(n)$, and Andrews–Merca's
   Theorems 1.4 and 1.5 (`amEvenLenOneEvenBase_eq_oneRep`, `amOddLenOneEvenBase_eq_oneRep`,
   `amDistinctEvenCount_eq_sub_oneRep`, `amDistinctEvenCount_eq_sub_int`).

## Main declarations

* `Papers.arxiv_2010_02788.evenBaseCount` ($\gamma_{\mathcal{O}}(\lambda)$) and
  `Papers.arxiv_2010_02788.repeatedBaseCount` ($\gamma_{\mathcal{D}}(\lambda)$).
* `Papers.arxiv_2010_02788.franklin_theorem`: equality of partition counts for
  $\gamma_{\mathcal{O}}(\lambda) = j$ and $\gamma_{\mathcal{D}}(\lambda) = j$.
* `Papers.arxiv_2010_02788.card_evenBaseCount_one_eq_card_repeatedBaseCount_one`: bridge at
  $j = 1$ via `card_oneEvenBase_eq_card_oneRepeatedBase`.
* `Papers.arxiv_2010_02788.euler_partition_identity_of_franklin`: $j = 0$ specialization equating
  odd and distinct partitions of $n$.
* `Papers.arxiv_2010_02788.amDistinctEvenCount` ($a(n)$),
  `Papers.arxiv_2010_02788.amEvenLenOneEvenBase` ($b_e(n)$),
  `Papers.arxiv_2010_02788.amOddLenOneEvenBase` ($b_o(n)$),
  `Papers.arxiv_2010_02788.amOneRepEvenBase` ($c_e(n)$), and
  `Papers.arxiv_2010_02788.amOneRepOddBase` ($c_o(n)$).
* `Papers.arxiv_2010_02788.andrews_merca_correlations`: exact correlations with $k = 2$
  generalized sequences.
* `Papers.arxiv_2010_02788.amEvenLenOneEvenBase_eq_oneRep` and
  `Papers.arxiv_2010_02788.amOddLenOneEvenBase_eq_oneRep`: parity-switching identities relating
  $b_e(n)$, $b_o(n)$ and $c_e(n)$, $c_o(n)$.
* `Papers.arxiv_2010_02788.amDistinctEvenCount_eq_sub_oneRep` and
  `Papers.arxiv_2010_02788.amDistinctEvenCount_eq_sub_int`: Andrews–Merca difference identities
  $a(n) = c_o(n) - c_e(n) = (-1)^n (b_o(n) - b_e(n))$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788v1`):
* Section 1 (Theorem ): `evenBaseCount`, `repeatedBaseCount`, `franklin_theorem`,
  `euler_partition_identity_of_franklin`.
* Section 3.2 (Remark 3.5): `card_evenBaseCount_one_eq_card_repeatedBaseCount_one`.
* Section 1 & Section 4 (Theorem , Andrews–Merca Theorems 1.4 and 1.5):
  `amDistinctEvenCount`, `amEvenLenOneEvenBase`, `amOddLenOneEvenBase`, `amOneRepEvenBase`,
  `amOneRepOddBase`, `andrews_merca_correlations`, `amEvenLenOneEvenBase_eq_oneRep`,
  `amOddLenOneEvenBase_eq_oneRep`, `amDistinctEvenCount_eq_sub_oneRep`,
  `amDistinctEvenCount_eq_sub_int`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2010_02788

open Finset Multiset Nat.Partition

/-! ### Partition Base Statistics and Franklin's Theorem (Section 1 & Remark 3.5) -/

/-- The number $\gamma_{\mathcal{O}}(\lambda)$ of distinct even parts of a partition `p`. -/
def evenBaseCount {n : ℕ} (p : n.Partition) : ℕ :=
  (divisibleBases 2 p).card

lemma evenBaseCount_def {n : ℕ} (p : n.Partition) :
    evenBaseCount p = (divisibleBases 2 p).card := rfl

@[simp, grind =]
lemma evenBaseCount_eq_zero_iff {n : ℕ} {p : n.Partition} :
    evenBaseCount p = 0 ↔ ∀ a ∈ p.parts, ¬ 2 ∣ a := by
  simp [evenBaseCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

lemma evenBaseCount_eq_one_iff {n : ℕ} {p : n.Partition} :
    evenBaseCount p = 1 ↔ ∃ a, divisibleBases 2 p = {a} := by
  rw [evenBaseCount_def, Finset.card_eq_one]

/-- The number $\gamma_{\mathcal{D}}(\lambda)$ of distinct repeated parts (bases of multiplicity
at least `2`) of a partition `p`. -/
def repeatedBaseCount {n : ℕ} (p : n.Partition) : ℕ :=
  (highMultBases 2 p).card

lemma repeatedBaseCount_def {n : ℕ} (p : n.Partition) :
    repeatedBaseCount p = (highMultBases 2 p).card := rfl

@[simp, grind =]
lemma repeatedBaseCount_eq_zero_iff {n : ℕ} {p : n.Partition} :
    repeatedBaseCount p = 0 ↔ p.parts.Nodup := by
  rw [repeatedBaseCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Multiset.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ p.parts
    · have hlt := h a
      rw [mem_highMultBases, not_and, not_le] at hlt
      exact Nat.lt_succ_iff.mp (hlt ha)
    · rw [Multiset.count_eq_zero.mpr ha]
      omega
  · intro h a ha
    rw [mem_highMultBases] at ha
    have hle := h a
    omega

lemma repeatedBaseCount_eq_one_iff {n : ℕ} {p : n.Partition} :
    repeatedBaseCount p = 1 ↔ ∃ a, highMultBases 2 p = {a} := by
  rw [repeatedBaseCount_def, Finset.card_eq_one]

/-- Combinatorial $j = 1$ case of Franklin's theorem derived from the $k = 2$ bijection between
partitions with one distinct even part and partitions with one repeated part. -/
theorem card_evenBaseCount_one_eq_card_repeatedBaseCount_one (n : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦ evenBaseCount p = 1).card =
      (Finset.univ.filter fun p : n.Partition ↦ repeatedBaseCount p = 1).card := by
  have h1 : (Finset.univ.filter fun p : n.Partition ↦ evenBaseCount p = 1) =
      Finset.univ.filter fun p : n.Partition ↦ (divisibleBases 2 p).card = 1 := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [evenBaseCount_def]
  have h2 : (Finset.univ.filter fun p : n.Partition ↦ repeatedBaseCount p = 1) =
      Finset.univ.filter fun p : n.Partition ↦ (highMultBases 2 p).card = 1 := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [repeatedBaseCount_def]
  rw [h1, h2]
  exact card_oneEvenBase_eq_card_oneRepeatedBase n

section FranklinGenFun

open PowerSeries
open scoped PowerSeries.WithPiTopology

private def evenBaseWeight {R : Type*} [Semiring R] (Z : R) (i _ : ℕ) : R :=
  if 2 ∣ i then Z else 1

private def repBaseWeight {R : Type*} [Semiring R] (Z : R) (_ c : ℕ) : R :=
  if 2 ≤ c then Z else 1

private lemma prod_evenBaseWeight {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod (evenBaseWeight (Polynomial.X : Polynomial ℤ)) =
      Polynomial.X ^ evenBaseCount p := by
  rw [Finsupp.prod, Multiset.toFinsupp_support, evenBaseCount_def, divisibleBases_def]
  change (∏ a ∈ p.parts.toFinset, if 2 ∣ a then Polynomial.X else (1 : Polynomial ℤ)) =
    Polynomial.X ^ (p.parts.toFinset.filter (2 ∣ ·)).card
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma prod_repBaseWeight {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod (repBaseWeight (Polynomial.X : Polynomial ℤ)) =
      Polynomial.X ^ repeatedBaseCount p := by
  rw [Finsupp.prod, Multiset.toFinsupp_support, repeatedBaseCount_def, highMultBases_def]
  have hcongr : ∀ a ∈ p.parts.toFinset,
      repBaseWeight (Polynomial.X : Polynomial ℤ) a (p.parts.toFinsupp a) =
        if 2 ≤ p.parts.count a then Polynomial.X else (1 : Polynomial ℤ) := by
    intro a _
    rw [Multiset.toFinsupp_apply]
    rfl
  rw [Finset.prod_congr rfl hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

private lemma one_sub_mul_tsum_pow_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (i : ℕ) :
    ((1 : R⟦X⟧) - X ^ (i + 1)) * ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) = 1 := by
  have hcc : constantCoeff ((X : R⟦X⟧) ^ (i + 1)) = 0 := by simp
  simpa only [← pow_mul] using
    PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hcc

private lemma summable_X_pow_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    (i : ℕ) :
    Summable fun j : ℕ ↦ (X : R⟦X⟧) ^ ((i + 1) * j) := by
  have hcc : constantCoeff ((X : R⟦X⟧) ^ (i + 1)) = 0 := by simp
  simpa only [← pow_mul] using
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hcc

private lemma evenBaseFactor_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (Z : R) (i : ℕ) :
    ((1 : R⟦X⟧) - X ^ (i + 1)) *
        (1 + ∑' j : ℕ, evenBaseWeight Z (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
      if 2 ∣ i + 1 then 1 + C (Z - 1) * (X : R⟦X⟧) ^ (i + 1) else 1 := by
  have hs : Summable fun j : ℕ ↦ (X : R⟦X⟧) ^ ((i + 1) * j) := summable_X_pow_mul i
  have hgeom := one_sub_mul_tsum_pow_succ (R := R) i
  by_cases hd : 2 ∣ i + 1
  · rw [ite_eq_left hd]
    have hterm : (fun j : ℕ ↦ evenBaseWeight Z (i + 1) (j + 1) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        fun j : ℕ ↦ (C Z * (X : R⟦X⟧) ^ (i + 1)) * (X : R⟦X⟧) ^ ((i + 1) * j) := by
      ext j
      simp only [evenBaseWeight, hd, ↓reduceIte, PowerSeries.smul_eq_C_mul]
      rw [mul_add, mul_one, pow_add, mul_assoc, mul_comm ((X : R⟦X⟧) ^ ((i + 1) * j))]
    rw [hterm, hs.tsum_mul_left]
    have hlin : (1 - (X : R⟦X⟧) ^ (i + 1)) *
        (1 + (C Z * X ^ (i + 1)) * ∑' j : ℕ, X ^ ((i + 1) * j)) =
        1 - X ^ (i + 1) + (C Z * X ^ (i + 1)) *
          ((1 - X ^ (i + 1)) * ∑' j : ℕ, X ^ ((i + 1) * j)) := by
      ring
    rw [hlin, hgeom, mul_one, map_sub, map_one]
    ring
  · rw [ite_eq_right hd]
    have hterm : (fun j : ℕ ↦ evenBaseWeight Z (i + 1) (j + 1) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        fun j : ℕ ↦ (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      ext j
      simp [evenBaseWeight, hd]
    rw [hterm]
    have hsplit := hs.tsum_eq_zero_add
    simp only [mul_zero, pow_zero] at hsplit
    rw [← hsplit]
    exact hgeom

private lemma repBaseFactor_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (Z : R) (i : ℕ) :
    ((1 : R⟦X⟧) - X ^ (i + 1)) *
        (1 + ∑' j : ℕ, repBaseWeight Z (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
      1 + C (Z - 1) * (X : R⟦X⟧) ^ (2 * (i + 1)) := by
  have hsum : Summable fun j : ℕ ↦ repBaseWeight Z (i + 1) (j + 1) •
      (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) :=
    Nat.Partition.summable_genFun_term (repBaseWeight Z) i
  rw [hsum.tsum_eq_zero_add]
  have h0 : repBaseWeight Z (i + 1) 1 • (X : R⟦X⟧) ^ ((i + 1) * 1) = X ^ (i + 1) := by
    simp [repBaseWeight]
  have htail : (fun j : ℕ ↦ repBaseWeight Z (i + 1) (j + 2) •
      (X : R⟦X⟧) ^ ((i + 1) * (j + 2))) =
      fun j : ℕ ↦ (C Z * (X : R⟦X⟧) ^ (2 * (i + 1))) * (X : R⟦X⟧) ^ ((i + 1) * j) := by
    ext j
    simp only [repBaseWeight, show 2 ≤ j + 2 by omega, ↓reduceIte, PowerSeries.smul_eq_C_mul]
    rw [show (i + 1) * (j + 2) = 2 * (i + 1) + (i + 1) * j by ring, pow_add, mul_assoc]
  have hs : Summable fun j : ℕ ↦ (X : R⟦X⟧) ^ ((i + 1) * j) := summable_X_pow_mul i
  rw [h0, htail, hs.tsum_mul_left]
  have hlin : (1 - (X : R⟦X⟧) ^ (i + 1)) *
      (1 + (X ^ (i + 1) + (C Z * X ^ (2 * (i + 1))) * ∑' j : ℕ, X ^ ((i + 1) * j))) =
      (1 - X ^ (i + 1)) * (1 + X ^ (i + 1)) +
        (C Z * X ^ (2 * (i + 1))) * ((1 - X ^ (i + 1)) * ∑' j : ℕ, X ^ ((i + 1) * j)) := by
    ring
  rw [hlin, one_sub_mul_tsum_pow_succ (R := R) i, mul_one]
  have hsq : ((X : R⟦X⟧) ^ (i + 1)) ^ 2 = X ^ (2 * (i + 1)) := by
    rw [← pow_mul, mul_comm]
  rw [show (1 - (X : R⟦X⟧) ^ (i + 1)) * (1 + X ^ (i + 1)) = 1 - (X ^ (i + 1)) ^ 2 by ring,
    hsq, map_sub, map_one]
  ring

private lemma genFun_evenBaseWeight_eq_repBaseWeight {R : Type*} [CommRing R] (Z : R) :
    Nat.Partition.genFun (evenBaseWeight Z) = Nat.Partition.genFun (repBaseWeight Z) := by
  let instTop : TopologicalSpace R := ⊥
  have instDisc : DiscreteTopology R := ⟨rfl⟩
  have h1 : HasProd (fun i : ℕ ↦
      if 2 ∣ i + 1 then 1 + C (Z - 1) * (X : R⟦X⟧) ^ (i + 1) else 1)
      (pentagonalSeries R * Nat.Partition.genFun (evenBaseWeight Z)) := by
    have hmul := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).mul
      (Nat.Partition.hasProd_genFun (evenBaseWeight Z))
    convert hmul using 1
    ext1 i
    exact (evenBaseFactor_mul_one_sub Z i).symm
  have h2 : HasProd (fun m : ℕ ↦ 1 + C (Z - 1) * (X : R⟦X⟧) ^ (2 * (m + 1)))
      (pentagonalSeries R * Nat.Partition.genFun (repBaseWeight Z)) := by
    have hmul := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).mul
      (Nat.Partition.hasProd_genFun (repBaseWeight Z))
    convert hmul using 1
    ext1 m
    exact (repBaseFactor_mul_one_sub Z m).symm
  let P : ℕ → R⟦X⟧ := fun i ↦
    if 2 ∣ i + 1 then 1 + C (Z - 1) * (X : R⟦X⟧) ^ (i + 1) else 1
  let φ : ℕ → ℕ := fun m ↦ 2 * m + 1
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by dsimp [φ] at hab; omega
  have h_out : ∀ i : ℕ, i ∉ Set.range φ → P i = 1 := by
    intro i hi
    dsimp only [P]
    rw [ite_eq_right]
    intro hdvd
    apply hi
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by omega
    refine ⟨k - 1, ?_⟩
    dsimp only [φ]
    omega
  have h2' : HasProd (P ∘ φ) (pentagonalSeries R * Nat.Partition.genFun (repBaseWeight Z)) := by
    convert h2 using 1
    ext1 m
    simp [P, φ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
  have h2'' : HasProd P (pentagonalSeries R * Nat.Partition.genFun (repBaseWeight Z)) :=
    (hφ_inj.hasProd_iff h_out).mp h2'
  have hprod_eq : pentagonalSeries R * Nat.Partition.genFun (evenBaseWeight Z) =
      pentagonalSeries R * Nat.Partition.genFun (repBaseWeight Z) :=
    h1.unique h2''
  calc
    Nat.Partition.genFun (evenBaseWeight Z)
      = (Nat.Partition.partitionSeries R * pentagonalSeries R) *
          Nat.Partition.genFun (evenBaseWeight Z) := by
        rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]
    _ = Nat.Partition.partitionSeries R *
          (pentagonalSeries R * Nat.Partition.genFun (evenBaseWeight Z)) := by
        rw [mul_assoc]
    _ = Nat.Partition.partitionSeries R *
          (pentagonalSeries R * Nat.Partition.genFun (repBaseWeight Z)) := by
        rw [hprod_eq]
    _ = Nat.Partition.genFun (repBaseWeight Z) := by
        rw [← mul_assoc, Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]

end FranklinGenFun

/-- **Franklin's partition theorem**: for every $n, j \in \mathbb{N}$, the number of partitions of
`n` having exactly `j` distinct even parts equals the number of partitions of `n` having exactly
`j` distinct repeated parts (parts with multiplicity at least `2`). -/
theorem franklin_theorem (n j : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦ evenBaseCount p = j).card =
      (Finset.univ.filter fun p : n.Partition ↦ repeatedBaseCount p = j).card := by
  have hgf := congrArg (PowerSeries.coeff n)
    (genFun_evenBaseWeight_eq_repBaseWeight (Polynomial.X : Polynomial ℤ))
  rw [Nat.Partition.coeff_genFun, Nat.Partition.coeff_genFun] at hgf
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff j) hgf
  simp_rw [prod_evenBaseWeight, prod_repBaseWeight, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow] at hcoeff
  have hsum_even :
      (∑ p : n.Partition, if j = evenBaseCount p then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun p : n.Partition ↦ evenBaseCount p = j).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : j = evenBaseCount p
    · simp [h]
    · simp [h, Ne.symm h]
  have hsum_rep :
      (∑ p : n.Partition, if j = repeatedBaseCount p then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun p : n.Partition ↦ repeatedBaseCount p = j).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : j = repeatedBaseCount p
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum_even, hsum_rep] at hcoeff
  exact Nat.cast_injective hcoeff

/-- **Euler's partition identity** as the $j = 0$ case of Franklin's theorem: the number of
partitions of `n` into odd parts equals the number of partitions of `n` into distinct parts. -/
theorem euler_partition_identity_of_franklin (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card := by
  have h0 := franklin_theorem n 0
  have hodds : (Finset.univ.filter fun p : n.Partition ↦ evenBaseCount p = 0) =
      Nat.Partition.odds n := by
    ext p
    simp [Nat.Partition.odds, Nat.Partition.restricted, even_iff_two_dvd]
  have hdist : (Finset.univ.filter fun p : n.Partition ↦ repeatedBaseCount p = 0) =
      Nat.Partition.distincts n := by
    ext p
    simp [Nat.Partition.distincts]
  rwa [hodds, hdist] at h0

/-! ### Andrews–Merca Sequences and Correlations (Section 4) -/

/-- The Andrews–Merca sequence $a(n)$ counting the total number of even parts across all
partitions of `n` into distinct parts. -/
def amDistinctEvenCount (n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.distincts n, (p.parts.filter (2 ∣ ·)).card

lemma amDistinctEvenCount_def (n : ℕ) :
    amDistinctEvenCount n = ∑ p ∈ Nat.Partition.distincts n, (p.parts.filter (2 ∣ ·)).card := rfl

/-- The Andrews–Merca sequence $b_e(n)$ counting partitions of `n` into an even number of parts
having exactly one distinct even base. -/
def amEvenLenOneEvenBase (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : n.Partition ↦ Even p.parts.card ∧ evenBaseCount p = 1).card

lemma amEvenLenOneEvenBase_def (n : ℕ) :
    amEvenLenOneEvenBase n =
      (Finset.univ.filter fun p : n.Partition ↦ Even p.parts.card ∧ evenBaseCount p = 1).card :=
  rfl

/-- The Andrews–Merca sequence $b_o(n)$ counting partitions of `n` into an odd number of parts
having exactly one distinct even base. -/
def amOddLenOneEvenBase (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : n.Partition ↦ Odd p.parts.card ∧ evenBaseCount p = 1).card

lemma amOddLenOneEvenBase_def (n : ℕ) :
    amOddLenOneEvenBase n =
      (Finset.univ.filter fun p : n.Partition ↦ Odd p.parts.card ∧ evenBaseCount p = 1).card :=
  rfl

/-- The Andrews–Merca sequence $c_e(n)$ counting partitions of `n` in which exactly one part is
repeated (has multiplicity at least `2`), and that repeated part is even. -/
noncomputable def amOneRepEvenBase (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Even a).card

lemma amOneRepEvenBase_def (n : ℕ)
    [DecidablePred fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Even a] :
    amOneRepEvenBase n =
      (Finset.univ.filter fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Even a).card := by
  unfold amOneRepEvenBase
  congr 1
  ext p
  simp

/-- The Andrews–Merca sequence $c_o(n)$ counting partitions of `n` in which exactly one part is
repeated (has multiplicity at least `2`), and that repeated part is odd. -/
noncomputable def amOneRepOddBase (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Odd a).card

lemma amOneRepOddBase_def (n : ℕ)
    [DecidablePred fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Odd a] :
    amOneRepOddBase n =
      (Finset.univ.filter fun p : n.Partition ↦ ∃ a, highMultBases 2 p = {a} ∧ Odd a).card := by
  unfold amOneRepOddBase
  congr 1
  ext p
  simp

private lemma even_sum_iff_even_card_of_odd {M : Multiset ℕ} (hodd : ∀ x ∈ M, ¬ 2 ∣ x) :
    Even M.sum ↔ Even M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : ¬ 2 ∣ x := hodd x (Multiset.mem_cons_self x s)
    have hs : ∀ y ∈ s, ¬ 2 ∣ y := fun y hy ↦ hodd y (Multiset.mem_cons_of_mem hy)
    have hnot : ¬ Even x := mt even_iff_two_dvd.mp hx
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.even_add, Nat.even_add_one, ih hs]
    tauto

private lemma even_card_iff_even_iff_two_dvd_count {n a : ℕ} {p : n.Partition}
    (ha : divisibleBases 2 p = {a}) :
    Even p.parts.card ↔ (Even n ↔ 2 ∣ p.parts.count a) := by
  have ha_mem : a ∈ divisibleBases 2 p := ha ▸ Finset.mem_singleton_self a
  rw [mem_divisibleBases] at ha_mem
  have h2a : 2 ∣ a := ha_mem.2
  let M := p.parts.filter (· ≠ a)
  let b := p.parts.count a
  have hsplit : p.parts = M + Multiset.replicate b a := by
    ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hxa : x = a
    · subst hxa; simp [b]
    · simp [hxa, Ne.symm hxa]
  have hM_odd : ∀ x ∈ M, ¬ 2 ∣ x := by
    intro x hx h2x
    rw [Multiset.mem_filter] at hx
    have hx_mem : x ∈ divisibleBases 2 p := mem_divisibleBases.mpr ⟨hx.1, h2x⟩
    rw [ha, Finset.mem_singleton] at hx_mem
    exact hx.2 hx_mem
  have hsum : n = M.sum + b * a := by
    have hs := congrArg Multiset.sum hsplit
    rwa [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  have heven_ba : Even (b * a) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_right h2a b)
  have heven_n : Even n ↔ Even M.card := by
    rw [hsum, Nat.even_add, iff_true_intro heven_ba, iff_true, even_sum_iff_even_card_of_odd hM_odd]
  have hcard : p.parts.card = M.card + b := by
    have hc := congrArg Multiset.card hsplit
    rwa [Multiset.card_add, Multiset.card_replicate] at hc
  rw [hcard, Nat.even_add, ← heven_n]
  simp only [b, even_iff_two_dvd]

/-- Equality $a(n) = a_2(n)$ between Andrews–Merca's $a(n)$ and `divisiblePartCount 2 n`. -/
theorem amDistinctEvenCount_eq (n : ℕ) :
    amDistinctEvenCount n = divisiblePartCount 2 n := by
  rw [amDistinctEvenCount_def, divisiblePartCount_def, Nat.Partition.countRestricted_two]

/-- Equality $c_e(n) = c_{2,0}(n)$. -/
theorem amOneRepEvenBase_eq (n : ℕ) :
    amOneRepEvenBase n = oneHighMultBaseDiv 2 n := by
  classical
  rw [amOneRepEvenBase_def, oneHighMultBaseDiv_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_oneHighMultBaseDivSet_iff_highMultBases, even_iff_two_dvd]

/-- Equality $c_o(n) = c_{2,1}(n)$. -/
theorem amOneRepOddBase_eq (n : ℕ) :
    amOneRepOddBase n = oneHighMultBaseNotDiv 2 n := by
  classical
  rw [amOneRepOddBase_def, oneHighMultBaseNotDiv_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_oneHighMultBaseNotDivSet_iff_highMultBases, ← Nat.not_even_iff_odd, even_iff_two_dvd]

/-- Correlation between $b_e(n)$ and $(b_{2,0}(n), b_{2,1}(n))$ depending on the parity of `n`. -/
theorem amEvenLenOneEvenBase_eq (n : ℕ) :
    amEvenLenOneEvenBase n =
      if Even n then oneDivisibleBaseMultDiv 2 n else oneDivisibleBaseMultNotDiv 2 n := by
  rw [amEvenLenOneEvenBase_def]
  split_ifs with hn
  · rw [oneDivisibleBaseMultDiv_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_oneDivisibleBaseMultDivSet_iff_divisibleBases, evenBaseCount_eq_one_iff]
    constructor
    · rintro ⟨hlen, a, ha⟩
      exact ⟨a, ha, ((even_card_iff_even_iff_two_dvd_count ha).mp hlen).mp hn⟩
    · rintro ⟨a, ha, hcnt⟩
      exact ⟨(even_card_iff_even_iff_two_dvd_count ha).mpr (iff_of_true hn hcnt), a, ha⟩
  · rw [oneDivisibleBaseMultNotDiv_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_oneDivisibleBaseMultNotDivSet_iff_divisibleBases, evenBaseCount_eq_one_iff]
    constructor
    · rintro ⟨hlen, a, ha⟩
      refine ⟨a, ha, fun hcnt ↦ ?_⟩
      exact hn (((even_card_iff_even_iff_two_dvd_count ha).mp hlen).mpr hcnt)
    · rintro ⟨a, ha, hcnt⟩
      exact ⟨(even_card_iff_even_iff_two_dvd_count ha).mpr (iff_of_false hn hcnt), a, ha⟩

/-- Correlation between $b_o(n)$ and $(b_{2,1}(n), b_{2,0}(n))$ depending on the parity of `n`. -/
theorem amOddLenOneEvenBase_eq (n : ℕ) :
    amOddLenOneEvenBase n =
      if Even n then oneDivisibleBaseMultNotDiv 2 n else oneDivisibleBaseMultDiv 2 n := by
  rw [amOddLenOneEvenBase_def]
  split_ifs with hn
  · rw [oneDivisibleBaseMultNotDiv_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_oneDivisibleBaseMultNotDivSet_iff_divisibleBases, evenBaseCount_eq_one_iff,
      ← Nat.not_even_iff_odd]
    constructor
    · rintro ⟨hlen, a, ha⟩
      refine ⟨a, ha, fun hcnt ↦ ?_⟩
      exact hlen ((even_card_iff_even_iff_two_dvd_count ha).mpr (iff_of_true hn hcnt))
    · rintro ⟨a, ha, hcnt⟩
      refine ⟨fun hlen ↦ hcnt (((even_card_iff_even_iff_two_dvd_count ha).mp hlen).mp hn), a, ha⟩
  · rw [oneDivisibleBaseMultDiv_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_oneDivisibleBaseMultDivSet_iff_divisibleBases, evenBaseCount_eq_one_iff,
      ← Nat.not_even_iff_odd]
    constructor
    · rintro ⟨hlen, a, ha⟩
      refine ⟨a, ha, ?_⟩
      by_contra hcnt
      exact hlen ((even_card_iff_even_iff_two_dvd_count ha).mpr (iff_of_false hn hcnt))
    · rintro ⟨a, ha, hcnt⟩
      refine ⟨fun hlen ↦ hn (((even_card_iff_even_iff_two_dvd_count ha).mp hlen).mpr hcnt), a, ha⟩

/-- **Correlations to Andrews and Merca**:
(a) $a(n) = a_2(n)$, $c_e(n) = c_{2,0}(n)$, and $c_o(n) = c_{2,1}(n)$;
(b) $b_e(n) = b_{2,0}(n)$ and $b_o(n) = b_{2,1}(n)$ when $n$ is even, while
$b_e(n) = b_{2,1}(n)$ and $b_o(n) = b_{2,0}(n)$ when $n$ is odd. -/
theorem andrews_merca_correlations (n : ℕ) :
    (amDistinctEvenCount n = divisiblePartCount 2 n ∧
      amOneRepEvenBase n = oneHighMultBaseDiv 2 n ∧
      amOneRepOddBase n = oneHighMultBaseNotDiv 2 n) ∧
    (amEvenLenOneEvenBase n =
      (if Even n then oneDivisibleBaseMultDiv 2 n else oneDivisibleBaseMultNotDiv 2 n) ∧
     amOddLenOneEvenBase n =
      (if Even n then oneDivisibleBaseMultNotDiv 2 n else oneDivisibleBaseMultDiv 2 n)) :=
  ⟨⟨amDistinctEvenCount_eq n, amOneRepEvenBase_eq n, amOneRepOddBase_eq n⟩,
    ⟨amEvenLenOneEvenBase_eq n, amOddLenOneEvenBase_eq n⟩⟩

private lemma card_oneDivisibleBaseMultDiv_eq_highMult (n : ℕ) :
    oneDivisibleBaseMultDiv 2 n = oneHighMultBaseDiv 2 n := by
  rw [oneDivisibleBaseMultDiv_def, oneHighMultBaseDiv_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oneDivisibleBaseMultDivEquiv (le_refl 2) n)

private lemma card_oneDivisibleBaseMultNotDiv_eq_highMult (n : ℕ) :
    oneDivisibleBaseMultNotDiv 2 n = oneHighMultBaseNotDiv 2 n := by
  rw [oneDivisibleBaseMultNotDiv_def, oneHighMultBaseNotDiv_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oneDivisibleBaseMultNotDivEquiv (le_refl 2) n)

/-- **Andrews–Merca parity identity for $b_e(n)$**: $b_e(n) = c_e(n)$ when $n$ is even and
$b_e(n) = c_o(n)$ when $n$ is odd, deduced directly from the Glaisher-type bijections
$B_{2,0}(n) \simeq C_{2,0}(n)$ and $B_{2,1}(n) \simeq C_{2,1}(n)$. -/
theorem amEvenLenOneEvenBase_eq_oneRep (n : ℕ) :
    amEvenLenOneEvenBase n = if Even n then amOneRepEvenBase n else amOneRepOddBase n := by
  rw [amEvenLenOneEvenBase_eq, amOneRepEvenBase_eq, amOneRepOddBase_eq,
    card_oneDivisibleBaseMultDiv_eq_highMult, card_oneDivisibleBaseMultNotDiv_eq_highMult]

/-- **Andrews–Merca parity identity for $b_o(n)$**: $b_o(n) = c_o(n)$ when $n$ is even and
$b_o(n) = c_e(n)$ when $n$ is odd, deduced directly from the Glaisher-type bijections
$B_{2,0}(n) \simeq C_{2,0}(n)$ and $B_{2,1}(n) \simeq C_{2,1}(n)$. -/
theorem amOddLenOneEvenBase_eq_oneRep (n : ℕ) :
    amOddLenOneEvenBase n = if Even n then amOneRepOddBase n else amOneRepEvenBase n := by
  rw [amOddLenOneEvenBase_eq, amOneRepEvenBase_eq, amOneRepOddBase_eq,
    card_oneDivisibleBaseMultDiv_eq_highMult, card_oneDivisibleBaseMultNotDiv_eq_highMult]

/-- Andrews–Merca difference identity for $a(n)$: $a(n) = c_o(n) - c_e(n)$ (and
$a(n) + c_e(n) = c_o(n)$) as the $k = 2$ specialization of the main identity. -/
theorem amDistinctEvenCount_eq_sub_oneRep (n : ℕ) :
    amDistinctEvenCount n = amOneRepOddBase n - amOneRepEvenBase n ∧
    amDistinctEvenCount n + amOneRepEvenBase n = amOneRepOddBase n := by
  have hmain := divisiblePartCount_add_mul_oneHighMultBaseDiv (le_refl 2) n
  rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul, ← amDistinctEvenCount_eq,
    ← amOneRepEvenBase_eq, ← amOneRepOddBase_eq] at hmain
  exact ⟨by omega, hmain⟩

/-- Integer Andrews–Merca difference identity relating $a(n)$, $b_e(n)$, $b_o(n)$, $c_e(n)$,
and $c_o(n)$: $a(n) = c_o(n) - c_e(n) = (-1)^n (b_o(n) - b_e(n))$ for all $n \in \mathbb{N}$. -/
theorem amDistinctEvenCount_eq_sub_int (n : ℕ) :
    (amDistinctEvenCount n : ℤ) = (amOneRepOddBase n : ℤ) - (amOneRepEvenBase n : ℤ) ∧
    (amDistinctEvenCount n : ℤ) =
      (-1 : ℤ) ^ n * ((amOddLenOneEvenBase n : ℤ) - (amEvenLenOneEvenBase n : ℤ)) := by
  obtain ⟨_, hadd⟩ := amDistinctEvenCount_eq_sub_oneRep n
  have hc : (amDistinctEvenCount n : ℤ) =
      (amOneRepOddBase n : ℤ) - (amOneRepEvenBase n : ℤ) := by
    have hz := congrArg (Nat.cast : ℕ → ℤ) hadd
    push_cast at hz
    omega
  have he := congrArg (Nat.cast : ℕ → ℤ) (amEvenLenOneEvenBase_eq_oneRep n)
  have ho := congrArg (Nat.cast : ℕ → ℤ) (amOddLenOneEvenBase_eq_oneRep n)
  rcases Nat.even_or_odd n with hne | hno
  · simp only [hne, ↓reduceIte] at he ho
    rw [hne.neg_one_pow, one_mul, he, ho]
    exact ⟨hc, hc⟩
  · simp only [Nat.not_even_iff_odd.mpr hno, ↓reduceIte] at he ho
    rw [hno.neg_one_pow, he, ho]
    exact ⟨hc, by linarith⟩

/-! ### Non-Vacuity Witnesses on Partitions of 4 -/

/-- Non-vacuity witness: `4.Partition` contains concrete partitions witnessing both zero and one
even/repeated bases, as well as both even-length (`2 + 2`) and odd-length (`4`) partitions with
one even base. -/
theorem exists_franklin_and_am_witnesses_four :
    (∃ p : (4 : ℕ).Partition, evenBaseCount p = 0 ∧ repeatedBaseCount p = 0) ∧
    (∃ p : (4 : ℕ).Partition, evenBaseCount p = 1 ∧ Even p.parts.card ∧
      ∃ a, highMultBases 2 p = {a} ∧ Even a) ∧
    (∃ p : (4 : ℕ).Partition, evenBaseCount p = 1 ∧ Odd p.parts.card) ∧
    (∃ p : (4 : ℕ).Partition, ∃ a, highMultBases 2 p = {a} ∧ Odd a) := by
  let p31 : (4 : ℕ).Partition := ⟨{3, 1}, by simp, rfl⟩
  let p22 : (4 : ℕ).Partition := ⟨{2, 2}, by simp, rfl⟩
  let p4 : (4 : ℕ).Partition := ⟨{4}, by simp, rfl⟩
  let p211 : (4 : ℕ).Partition := ⟨{2, 1, 1}, by simp, rfl⟩
  have hp22_mem : ∀ x, x ∈ p22.parts ↔ x = 2 := by
    intro x
    simp [p22]
  have hp22_cnt : p22.parts.count 2 = 2 := by
    simp [p22]
  have hp211_mem : ∀ x, x ∈ p211.parts ↔ x = 2 ∨ x = 1 := by
    intro x
    simp [p211]
  have hp211_cnt2 : p211.parts.count 2 = 1 := by
    simp [p211]
  have hp211_cnt1 : p211.parts.count 1 = 2 := by
    simp [p211]
  refine ⟨⟨p31, ?_, ?_⟩, ⟨p22, ?_, ?_, 2, ?_, by decide⟩, ⟨p4, ?_, ?_⟩, ⟨p211, 1, ?_, by decide⟩⟩
  · rw [evenBaseCount_eq_zero_iff]
    intro a ha
    have ha' : a = 3 ∨ a = 1 := by simpa [p31] using ha
    rcases ha' with rfl | rfl <;> decide
  · rw [repeatedBaseCount_eq_zero_iff]
    change ({3, 1} : Multiset ℕ).Nodup
    decide
  · rw [evenBaseCount_eq_one_iff]
    refine ⟨2, ?_⟩
    ext x
    simp only [mem_divisibleBases, hp22_mem, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by subst hx; decide⟩⟩
  · change Even ({2, 2} : Multiset ℕ).card
    decide
  · ext x
    simp only [mem_highMultBases, hp22_mem, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by rw [hx, hp22_cnt]⟩⟩
  · rw [evenBaseCount_eq_one_iff]
    refine ⟨4, ?_⟩
    ext x
    simp only [mem_divisibleBases, p4, Multiset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun h ↦ by subst h; exact ⟨rfl, by decide⟩⟩
  · change Odd ({4} : Multiset ℕ).card
    decide
  · ext x
    simp only [mem_highMultBases, hp211_mem, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hcnt⟩
      · omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by omega⟩

end Papers.arxiv_2010_02788
