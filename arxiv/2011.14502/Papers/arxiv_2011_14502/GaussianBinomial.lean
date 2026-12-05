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
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic

/-!
# Gaussian Binomial Generating Functions, Unimodality, and Monotone Subsampling

This module establishes the generating-function, symmetry, unimodality, and subsampling
foundations for Gaussian $q$-binomial coefficients required for the unimodality and symmetry
analysis of restricted fractional partition counts:

- Subset-sum generating polynomial identities expressing $X^{\binom{h+1}{2}} \binom{j}{h}_X$ as
  the sum of $X^{\sum_{n \in A} n}$ over $h$-element subsets $A \subseteq \{1, \dots, j\}$, the
  resulting partition-count coefficient formula `boundedDistinctPartCount`, and the bivariate
  product expansion $\prod_{n=1}^j (1 + Y X^n)$.
- Degree bounds and reversal symmetry (palindromicity at formal degree $h(j - h)$) of
  `QAnalogue.polyQBinom` via the order-reversing involution $n \mapsto j + 1 - n$ on
  $\{1, \dots, j\}$.
- Proctor's elementary $\mathfrak{sl}_2(\mathbb{Q})$ linear-algebraic proof of unimodality of
  Gaussian binomial coefficients under standard Lean axioms, proving centered-mode attainment at
  $\lfloor h(j - h) / 2 \rfloor$, `IsUnimodalFin`, and `IsLefschetzAt`.
- Preservation of modes and unimodality under composition with monotone index maps
  $\iota : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$, together with the explicit degree-$11$
  benchmark evaluation for $j = 6$, $h = 2$.

## Main declarations

- `Papers.arxiv_2011_14502.boundedDistinctPartCount`: count of $h$-element subsets of
  $\{1, \dots, j\}$ summing to $m$.
- `Papers.arxiv_2011_14502.X_pow_choose_mul_polyQBinom_eq_sum`,
  `Papers.arxiv_2011_14502.X_pow_choose_mul_polyQBinom_int_eq_sum`: subset-sum expansion of
  $X^{\binom{h+1}{2}} \binom{j}{h}_X$ over $\mathbb{N}[X]$ and $\mathbb{Z}[X]$.
- `Papers.arxiv_2011_14502.coeff_polyQBinom_nat_eq_boundedDistinctPartCount`,
  `Papers.arxiv_2011_14502.coeff_polyQBinom_int_eq_boundedDistinctPartCount`: coefficient
  interpretation of $\binom{j}{h}_X$ via `boundedDistinctPartCount`.
- `Papers.arxiv_2011_14502.prod_Icc_one_add_C_X_pow_mul_X_eq_sum`: bivariate generating
  product $\prod_{n=1}^j (1 + Y X^n)$ in $(\mathbb{N}[X])[Y]$.
- `Papers.arxiv_2011_14502.natDegree_polyQBinom_le`,
  `Papers.arxiv_2011_14502.coeff_polyQBinom_sub`,
  `Papers.arxiv_2011_14502.isPalindromicAt_polyQBinom_nat`,
  `Papers.arxiv_2011_14502.isPalindromicAt_polyQBinom`: degree bound and palindromic symmetry
  of $\binom{j}{h}_X$ at formal degree $h(j - h)$.
- `Papers.arxiv_2011_14502.coeff_polyQBinom_le_succ_of_two_mul_lt`,
  `Papers.arxiv_2011_14502.isModeOfFin_polyQBinom_nat_half`,
  `Papers.arxiv_2011_14502.isUnimodalFin_polyQBinom_nat`,
  `Papers.arxiv_2011_14502.isLefschetzAt_polyQBinom`: unimodality, centered mode, and Lefschetz
  property of Gaussian binomial polynomials.
- `Papers.arxiv_2011_14502.IsModeOfFin.comp_monotone_of_eq`,
  `Papers.arxiv_2011_14502.IsUnimodalFin.comp_monotone`: preservation of modes and unimodality
  under monotone subsampling of finite sequences.
- `Papers.arxiv_2011_14502.polyQBinom_six_two`,
  `Papers.arxiv_2011_14502.X_pow_choose_mul_polyQBinom_six_two`,
  `Papers.arxiv_2011_14502.coeff_X_pow_choose_mul_polyQBinom_six_two`: explicit evaluation for
  $j = 6$, $h = 2$.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`, Section 5.1, lines 494–580):

- Lines 495–508: Gaussian binomial generating function
  $q^{\binom{h+1}{2}} \binom{j}{h}_q$ for partitions into $h$ distinct parts from $\{1, \dots, j\}$
  (`boundedDistinctPartCount`, `X_pow_choose_mul_polyQBinom_eq_sum`,
  `coeff_polyQBinom_nat_eq_boundedDistinctPartCount`).
- Lines 518–520: bivariate generating product $\prod_{n=1}^j (1 + y x^n)$
  (`prod_Icc_one_add_C_X_pow_mul_X_eq_sum`).
- Lines 560–563: benchmark expansion of $q^{\binom{2+1}{2}} \binom{6}{2}_q$
  (`polyQBinom_six_two`, `X_pow_choose_mul_polyQBinom_six_two`,
  `coeff_X_pow_choose_mul_polyQBinom_six_two`).
- Unimodality and symmetry of $\binom{j}{h}_q$ (lines 574–578, 609):
  `coeff_polyQBinom_sub`, `isPalindromicAt_polyQBinom`, `coeff_polyQBinom_le_succ_of_two_mul_lt`,
  `isModeOfFin_polyQBinom_nat_half`, `isUnimodalFin_polyQBinom_nat`, `isLefschetzAt_polyQBinom`.
- Order-preserving subsampling of unimodal polynomials (line 579):
  `IsModeOfFin.comp_monotone_of_eq`, `IsUnimodalFin.comp_monotone`.
-/

@[expose] public section

namespace Papers.arxiv_2011_14502

section GeneratingFunction

/-- The number of $h$-element subsets of $\{1, \dots, j\}$ whose elements sum to $m$, counting
partitions of $m$ into $h$ distinct parts in $\{1, \dots, j\}$. -/
def boundedDistinctPartCount (j h m : ℕ) : ℕ :=
  (((Finset.Icc 1 j).powersetCard h).filter (fun A ↦ ∑ n ∈ A, n = m)).card

/-- Explicit unfolding of `boundedDistinctPartCount` as the cardinality of the filtered
`powersetCard` of `Finset.Icc 1 j`. -/
lemma boundedDistinctPartCount_def (j h m : ℕ) :
    boundedDistinctPartCount j h m =
      (((Finset.Icc 1 j).powersetCard h).filter (fun A ↦ ∑ n ∈ A, n = m)).card :=
  rfl

/-- With $0$ parts, the empty subset sums to $0$, so `boundedDistinctPartCount j 0 m` is $1$ at
$m = 0$ and $0$ otherwise. -/
@[simp, grind =]
lemma boundedDistinctPartCount_zero_parts (j m : ℕ) :
    boundedDistinctPartCount j 0 m = if m = 0 then 1 else 0 := by
  rw [boundedDistinctPartCount_def, Finset.powersetCard_zero, Finset.filter_singleton]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm, ite_eq_right (by simpa [eq_comm] using hm), Finset.card_empty]

/-- Over the empty interval $\{1, \dots, 0\}$, there are no nonempty subsets, so
`boundedDistinctPartCount 0 (h + 1) m = 0`. -/
@[simp, grind =]
lemma boundedDistinctPartCount_zero_bound_succ (h m : ℕ) :
    boundedDistinctPartCount 0 (h + 1) m = 0 := by
  simp [boundedDistinctPartCount_def]

/-- When $j < h$, $\{1, \dots, j\}$ has fewer than $h$ elements, so
`boundedDistinctPartCount j h m = 0`. -/
lemma boundedDistinctPartCount_eq_zero_of_lt {j h : ℕ} (hjh : j < h) (m : ℕ) :
    boundedDistinctPartCount j h m = 0 := by
  rw [boundedDistinctPartCount_def, Finset.powersetCard_eq_empty.mpr, Finset.filter_empty,
    Finset.card_empty]
  simpa using hjh

private lemma Icc_one_succ_eq_insert (j : ℕ) :
    Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma choose_two_succ (k : ℕ) :
    (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma two_mul_choose_two (k : ℕ) :
    2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [choose_two_succ, Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Subset-sum generating polynomial identity over $\mathbb{N}[X]$: multiplying the Gaussian
$q$-binomial polynomial $\binom{j}{h}_X$ by $X^{\binom{h+1}{2}}$ enumerates all $h$-element
subsets of $\{1, \dots, j\}$ weighted by the sum of their elements. -/
theorem X_pow_choose_mul_polyQBinom_eq_sum (j h : ℕ) :
    (Polynomial.X : Polynomial ℕ) ^ (h + 1).choose 2 * QAnalogue.polyQBinom ℕ j h =
      ∑ A ∈ (Finset.Icc 1 j).powersetCard h, (Polynomial.X : Polynomial ℕ) ^ (∑ n ∈ A, n) := by
  induction j generalizing h with
  | zero =>
    cases h with
    | zero => simp [Nat.choose]
    | succ k =>
      have hemp : (Finset.Icc 1 0).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [hemp]
      simp
  | succ j ih =>
    cases h with
    | zero => simp [Nat.choose]
    | succ k =>
      have hnotMem : j + 1 ∉ Finset.Icc 1 j := by
        simp only [Finset.mem_Icc]
        omega
      have hdisj : Disjoint ((Finset.Icc 1 j).powersetCard (k + 1))
          (((Finset.Icc 1 j).powersetCard k).image (insert (j + 1))) := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_powersetCard] at hA1
        rw [Finset.mem_image] at hA2
        obtain ⟨B, _, rfl⟩ := hA2
        exact hnotMem (hA1.1 (Finset.mem_insert_self (j + 1) B))
      have hinj : Set.InjOn (insert (j + 1)) (((Finset.Icc 1 j).powersetCard k : Set (Finset ℕ))) :=
        fun B₁ hB₁ B₂ hB₂ hEq ↦ by
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
          have h1 : j + 1 ∉ B₁ := fun hm ↦ hnotMem (hB₁.1 hm)
          have h2 : j + 1 ∉ B₂ := fun hm ↦ hnotMem (hB₂.1 hm)
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
            congr_arg (fun S ↦ S.erase (j + 1)) hEq
      rw [Icc_one_succ_eq_insert j, Finset.powersetCard_succ_insert hnotMem k,
        Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsum_ins :
          (∑ B ∈ (Finset.Icc 1 j).powersetCard k,
              (Polynomial.X : Polynomial ℕ) ^ (∑ n ∈ insert (j + 1) B, n)) =
            (Polynomial.X : Polynomial ℕ) ^ (j + 1) *
              ∑ B ∈ (Finset.Icc 1 j).powersetCard k,
                (Polynomial.X : Polynomial ℕ) ^ (∑ n ∈ B, n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [Finset.mem_powersetCard] at hB
        have hnotB : j + 1 ∉ B := fun hm ↦ hnotMem (hB.1 hm)
        rw [Finset.sum_insert hnotB, pow_add]
      rw [hsum_ins, ← ih (k + 1), ← ih k, QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ',
        ← QAnalogue.polyQBinom_def, ← QAnalogue.polyQBinom_def, mul_add]
      congr 1
      rcases lt_or_ge j k with hjk | hkj
      · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hjk]
        simp
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        rw [choose_two_succ (k + 1)]
        omega

/-- Subset-sum generating polynomial identity over $\mathbb{Z}[X]$ for
$X^{\binom{h+1}{2}} \binom{j}{h}_X$. -/
theorem X_pow_choose_mul_polyQBinom_int_eq_sum (j h : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ (h + 1).choose 2 * QAnalogue.polyQBinom ℤ j h =
      ∑ A ∈ (Finset.Icc 1 j).powersetCard h, (Polynomial.X : Polynomial ℤ) ^ (∑ n ∈ A, n) := by
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    QAnalogue.map_polyQBinom, Polynomial.map_sum] using
    congr_arg (Polynomial.map (Nat.castRingHom ℤ)) (X_pow_choose_mul_polyQBinom_eq_sum j h)

/-- The degree-$c$ coefficient of the Gaussian binomial polynomial $\binom{j}{h}_X \in
\mathbb{N}[X]$ equals the number of partitions of $\binom{h+1}{2} + c$ into $h$ distinct parts
drawn from $\{1, \dots, j\}$. -/
theorem coeff_polyQBinom_nat_eq_boundedDistinctPartCount (j h c : ℕ) :
    (QAnalogue.polyQBinom ℕ j h).coeff c =
      boundedDistinctPartCount j h ((h + 1).choose 2 + c) := by
  have heq := congr_arg (fun p : Polynomial ℕ ↦ p.coeff (c + (h + 1).choose 2))
    (X_pow_choose_mul_polyQBinom_eq_sum j h)
  rw [Polynomial.coeff_X_pow_mul, Polynomial.finsetSum_coeff] at heq
  rw [heq, boundedDistinctPartCount_def]
  have hterm :
      (∑ A ∈ (Finset.Icc 1 j).powersetCard h,
          ((Polynomial.X : Polynomial ℕ) ^ ∑ n ∈ A, n).coeff (c + (h + 1).choose 2)) =
        ∑ A ∈ (Finset.Icc 1 j).powersetCard h,
          if ∑ n ∈ A, n = (h + 1).choose 2 + c then 1 else 0 := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    congr 1
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hterm, Finset.sum_boole, Nat.cast_id]

/-- Over $\mathbb{Z}[X]$, the degree-$c$ coefficient of $\binom{j}{h}_X$ is the integer cast of
`boundedDistinctPartCount j h ((h + 1).choose 2 + c)`. -/
theorem coeff_polyQBinom_int_eq_boundedDistinctPartCount (j h c : ℕ) :
    (QAnalogue.polyQBinom ℤ j h).coeff c =
      (boundedDistinctPartCount j h ((h + 1).choose 2 + c) : ℤ) := by
  rw [← QAnalogue.map_polyQBinom (Nat.castRingHom ℤ) j h, Polynomial.coeff_map,
    Nat.coe_castRingHom, coeff_polyQBinom_nat_eq_boundedDistinctPartCount]

/-- Bivariate generating polynomial identity in $(\mathbb{N}[X])[Y]$: expanding
$\prod_{n=1}^j (1 + X^n Y)$ by powers of $Y$ yields $X^{\binom{h+1}{2}} \binom{j}{h}_X$ as the
coefficient of $Y^h$ for $0 \le h \le j$. -/
theorem prod_Icc_one_add_C_X_pow_mul_X_eq_sum (j : ℕ) :
    ∏ n ∈ Finset.Icc 1 j,
        (1 + Polynomial.C (Polynomial.X ^ n) * (Polynomial.X : Polynomial (Polynomial ℕ))) =
      ∑ h ∈ Finset.Icc 0 j,
        Polynomial.monomial h
          ((Polynomial.X : Polynomial ℕ) ^ (h + 1).choose 2 * QAnalogue.polyQBinom ℕ j h) := by
  rw [Finset.prod_one_add, Finset.powerset_card_biUnion, Finset.sum_biUnion]
  · have hcard : (Finset.Icc 1 j).card = j := by simp
    have hrange : Finset.range (j + 1) = Finset.Icc 0 j := by
      ext h
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hcard, hrange]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [X_pow_choose_mul_polyQBinom_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.prod_mul_distrib, Finset.prod_const, hA.2, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Polynomial.C_mul_X_pow_eq_monomial]
  · exact ((Finset.Icc 1 j).pairwise_disjoint_powersetCard).set_pairwise _

end GeneratingFunction

section Palindromicity

private lemma choose_two_succ_le_sum_of_pos :
    ∀ (k : ℕ) (A : Finset ℕ), A.card = k → (∀ n ∈ A, 1 ≤ n) →
      (k + 1).choose 2 ≤ ∑ n ∈ A, n
  | 0, _, _, _ => by simp [Nat.choose]
  | k + 1, A, hcard, hpos => by
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let m := A.max' hne
    have hmA : m ∈ A := Finset.max'_mem A hne
    let B := A.erase m
    have hBcard : B.card = k := by
      dsimp only [B]; rw [Finset.card_erase_of_mem hmA, hcard]; omega
    have hBsub : B ⊆ Finset.Icc 1 (m - 1) := fun x hx ↦
      Finset.mem_Icc.mpr ⟨hpos x (Finset.mem_of_mem_erase hx), by
        have := Finset.ne_of_mem_erase hx
        have := Finset.le_max' A x (Finset.mem_of_mem_erase hx)
        omega⟩
    have hkm : k + 1 ≤ m := by
      have hle := Finset.card_le_card hBsub
      have := hpos m hmA
      rw [hBcard, Nat.card_Icc] at hle
      omega
    have ih := choose_two_succ_le_sum_of_pos k B hBcard
      (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
    have hsum : m + ∑ n ∈ B, n = ∑ n ∈ A, n := Finset.add_sum_erase A id hmA
    rw [choose_two_succ (k + 1)]
    omega

private lemma reflectElem_mem_Icc {j n : ℕ} (hn : n ∈ Finset.Icc 1 j) :
    j + 1 - n ∈ Finset.Icc 1 j := by
  rw [Finset.mem_Icc] at hn ⊢; omega

private lemma reflectElem_involutive {j n : ℕ} (hn : n ∈ Finset.Icc 1 j) :
    j + 1 - (j + 1 - n) = n := by
  rw [Finset.mem_Icc] at hn; omega

private lemma injOn_reflectElem {j : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 j) :
    Set.InjOn (fun n ↦ j + 1 - n) ↑A := by
  intro x hx y hy hxy
  dsimp only at hxy
  rw [← reflectElem_involutive (hsub hx), hxy, reflectElem_involutive (hsub hy)]

private lemma reflectSet_mem_powersetCard {j h : ℕ} {A : Finset ℕ}
    (hA : A ∈ (Finset.Icc 1 j).powersetCard h) :
    A.image (fun n ↦ j + 1 - n) ∈ (Finset.Icc 1 j).powersetCard h := by
  rw [Finset.mem_powersetCard] at hA ⊢
  refine ⟨fun y hy ↦ ?_, by rw [Finset.card_image_of_injOn (injOn_reflectElem hA.1), hA.2]⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact reflectElem_mem_Icc (hA.1 hx)

private lemma reflectSet_involutive {j h : ℕ} {A : Finset ℕ}
    (hA : A ∈ (Finset.Icc 1 j).powersetCard h) :
    (A.image (fun n ↦ j + 1 - n)).image (fun n ↦ j + 1 - n) = A := by
  have hsub := (Finset.mem_powersetCard.mp hA).1
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Function.comp_apply]
  refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, reflectElem_involutive (hsub hx)⟩⟩
  rw [← heq, reflectElem_involutive (hsub hy)]
  exact hy

private lemma sum_reflectSet_add_sum {j h : ℕ} {A : Finset ℕ}
    (hA : A ∈ (Finset.Icc 1 j).powersetCard h) :
    (∑ x ∈ A.image (fun n ↦ j + 1 - n), x) + ∑ n ∈ A, n =
      2 * (h + 1).choose 2 + h * (j - h) := by
  have hhj : h ≤ j := by
    have hle := Finset.card_le_card (Finset.mem_powersetCard.mp hA).1
    rw [(Finset.mem_powersetCard.mp hA).2] at hle
    simpa using hle
  rw [Finset.mem_powersetCard] at hA
  rw [Finset.sum_image (injOn_reflectElem hA.1), ← Finset.sum_add_distrib]
  have hpoint : ∑ n ∈ A, (j + 1 - n + n) = ∑ _n ∈ A, (j + 1) :=
    Finset.sum_congr rfl fun n hn ↦ by have := Finset.mem_Icc.mp (hA.1 hn); omega
  have hch := two_mul_choose_two (h + 1)
  simp only [Nat.add_sub_cancel] at hch
  rw [Nat.mul_comm (h + 1) h] at hch
  have hsplit : h * (h + 1) + h * (j - h) = h * (j + 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [hpoint, Finset.sum_const, hA.2, smul_eq_mul, ← hsplit, ← hch]

private lemma sum_bounds_of_mem_powersetCard {j h : ℕ} {A : Finset ℕ}
    (hA : A ∈ (Finset.Icc 1 j).powersetCard h) :
    (h + 1).choose 2 ≤ ∑ n ∈ A, n ∧ ∑ n ∈ A, n ≤ (h + 1).choose 2 + h * (j - h) := by
  have hlo := choose_two_succ_le_sum_of_pos h A (Finset.mem_powersetCard.mp hA).2
    (fun n hn ↦ (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hA).1 hn)).1)
  have hA' := reflectSet_mem_powersetCard hA
  have hlo' := choose_two_succ_le_sum_of_pos h _ (Finset.mem_powersetCard.mp hA').2
    (fun n hn ↦ (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hA').1 hn)).1)
  have htot := sum_reflectSet_add_sum hA
  exact ⟨hlo, by omega⟩

/-- Over any semiring `R`, the Gaussian binomial polynomial $\binom{j}{h}_X \in R[X]$ has
`natDegree` at most $h(j - h)$. -/
theorem natDegree_polyQBinom_le (R : Type*) [Semiring R] (j h : ℕ) :
    (QAnalogue.polyQBinom R j h).natDegree ≤ h * (j - h) := by
  have hnat : (QAnalogue.polyQBinom ℕ j h).natDegree ≤ h * (j - h) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro c hc
    rw [coeff_polyQBinom_nat_eq_boundedDistinctPartCount, boundedDistinctPartCount_def,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hsum
    have hb := (sum_bounds_of_mem_powersetCard hA).2
    omega
  rw [← QAnalogue.map_polyQBinom (Nat.castRingHom R) j h]
  exact le_trans Polynomial.natDegree_map_le hnat

/-- Coefficient reversal symmetry of $\binom{j}{h}_X \in \mathbb{N}[X]$ at formal degree
$h(j - h)$ for $h \le j$, proved via the involution $n \mapsto j + 1 - n$ on $\{1, \dots, j\}$. -/
theorem coeff_polyQBinom_sub {j h c : ℕ} (hhj : h ≤ j) (hc : c ≤ h * (j - h)) :
    (QAnalogue.polyQBinom ℕ j h).coeff (h * (j - h) - c) =
      (QAnalogue.polyQBinom ℕ j h).coeff c := by
  let _ := hhj
  rw [coeff_polyQBinom_nat_eq_boundedDistinctPartCount,
    coeff_polyQBinom_nat_eq_boundedDistinctPartCount, boundedDistinctPartCount_def,
    boundedDistinctPartCount_def]
  refine Finset.card_bij (fun A _ ↦ A.image (fun n ↦ j + 1 - n)) ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter] at hA ⊢
    have htot := sum_reflectSet_add_sum hA.1
    exact ⟨reflectSet_mem_powersetCard hA.1, by omega⟩
  · intro A₁ hA₁ A₂ hA₂ hEq
    rw [Finset.mem_filter] at hA₁ hA₂
    rw [← reflectSet_involutive hA₁.1, hEq, reflectSet_involutive hA₂.1]
  · intro B hB
    rw [Finset.mem_filter] at hB
    refine ⟨B.image (fun n ↦ j + 1 - n), ?_, reflectSet_involutive hB.1⟩
    rw [Finset.mem_filter]
    have htot := sum_reflectSet_add_sum hB.1
    exact ⟨reflectSet_mem_powersetCard hB.1, by omega⟩

/-- A polynomial $p \in R[X]$ is palindromic at formal degree $d$ if $\deg(p) \le d$ and
$[X^{d - k}] p = [X^k] p$ for all $k \le d$. -/
def IsPalindromicAt {R : Type*} [Semiring R] (p : Polynomial R) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k ≤ d, p.coeff (d - k) = p.coeff k

/-- Coefficient characterization of `IsPalindromicAt`. -/
lemma isPalindromicAt_iff_coeff {R : Type*} [Semiring R] {p : Polynomial R} {d : ℕ} :
    IsPalindromicAt p d ↔ p.natDegree ≤ d ∧ ∀ k ≤ d, p.coeff (d - k) = p.coeff k :=
  Iff.rfl

/-- Palindromicity at formal degree $d$ is preserved under ring homomorphisms. -/
theorem IsPalindromicAt.map {R S : Type*} [Semiring R] [Semiring S] {p : Polynomial R} {d : ℕ}
    (hp : IsPalindromicAt p d) (f : R →+* S) :
    IsPalindromicAt (p.map f) d :=
  ⟨le_trans Polynomial.natDegree_map_le hp.1, fun k hk ↦ by
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hp.2 k hk]⟩

/-- For $h \le j$, the Gaussian binomial polynomial $\binom{j}{h}_X \in \mathbb{N}[X]$ is
palindromic at formal degree $h(j - h)$. -/
theorem isPalindromicAt_polyQBinom_nat {j h : ℕ} (hhj : h ≤ j) :
    IsPalindromicAt (QAnalogue.polyQBinom ℕ j h) (h * (j - h)) :=
  ⟨natDegree_polyQBinom_le ℕ j h, fun _ hc ↦ coeff_polyQBinom_sub hhj hc⟩

/-- For $h \le j$, the Gaussian binomial polynomial $\binom{j}{h}_X \in \mathbb{Z}[X]$ is
palindromic at formal degree $h(j - h)$. -/
theorem isPalindromicAt_polyQBinom {j h : ℕ} (hhj : h ≤ j) :
    IsPalindromicAt (QAnalogue.polyQBinom ℤ j h) (h * (j - h)) := by
  rw [← QAnalogue.map_polyQBinom (Nat.castRingHom ℤ) j h]
  exact (isPalindromicAt_polyQBinom_nat hhj).map (Nat.castRingHom ℤ)

end Palindromicity

section ProctorSl2Unimodality

private abbrev SubsetCard (j h : ℕ) : Type :=
  { S : Finset (Fin j) // S.card = h }

private def finSuccEmb (j : ℕ) : Fin j ↪ ℕ :=
  ⟨fun i ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩

private lemma map_finSuccEmb_mem_powersetCard {j h : ℕ} (S : SubsetCard j h) :
    S.1.map (finSuccEmb j) ∈ (Finset.Icc 1 j).powersetCard h := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, S.2]⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  change i.val + 1 ∈ Finset.Icc 1 j
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma sum_map_finSuccEmb {j h : ℕ} (S : SubsetCard j h) :
    ∑ n ∈ S.1.map (finSuccEmb j), n = (∑ i ∈ S.1, i.val) + h := by
  rw [Finset.sum_map]
  change (∑ i ∈ S.1, (i.val + 1)) = (∑ i ∈ S.1, i.val) + h
  rw [Finset.sum_add_distrib, Finset.sum_const, S.2, smul_eq_mul, mul_one]

private def wt {j h : ℕ} (S : SubsetCard j h) : ℕ :=
  (∑ i ∈ S.1, i.val) - h.choose 2

private lemma choose_two_le_sum_val {j h : ℕ} (S : SubsetCard j h) :
    h.choose 2 ≤ ∑ i ∈ S.1, i.val := by
  have hlo := (sum_bounds_of_mem_powersetCard (map_finSuccEmb_mem_powersetCard S)).1
  rw [sum_map_finSuccEmb, choose_two_succ] at hlo
  omega

private lemma sum_val_eq_choose_two_add_wt {j h : ℕ} (S : SubsetCard j h) :
    ∑ i ∈ S.1, i.val = h.choose 2 + wt S := by
  have hlo := choose_two_le_sum_val S
  dsimp only [wt]; omega

private lemma filter_finSuccEmb_map {j : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 j) :
    (Finset.univ.filter (fun i : Fin j ↦ i.val + 1 ∈ A)).map (finSuccEmb j) = A := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, finSuccEmb]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hx ↦ ?_⟩
  have hxIcc := Finset.mem_Icc.mp (hsub hx)
  exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hxIcc.1] using hx,
    Nat.sub_add_cancel hxIcc.1⟩

private lemma card_wt_eq_coeff_polyQBinom (j h c : ℕ) :
    Fintype.card { S : SubsetCard j h // wt S = c } =
      (QAnalogue.polyQBinom ℕ j h).coeff c := by
  rw [coeff_polyQBinom_nat_eq_boundedDistinctPartCount, boundedDistinctPartCount_def,
    ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun S ↦ ⟨S.1.1.map (finSuccEmb j), ?_⟩
      invFun := fun A ↦ ⟨⟨Finset.univ.filter (fun i : Fin j ↦ i.val + 1 ∈ A.1), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_filter]
    refine ⟨map_finSuccEmb_mem_powersetCard S.1, ?_⟩
    rw [sum_map_finSuccEmb, sum_val_eq_choose_two_add_wt, S.2, choose_two_succ]
    omega
  · have hA := Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1
    rw [← Finset.card_map (finSuccEmb j), filter_finSuccEmb_map hA.1, hA.2]
  · have hAf := Finset.mem_filter.mp A.2
    have hAp := Finset.mem_powersetCard.mp hAf.1
    let S₀ : SubsetCard j h :=
      ⟨Finset.univ.filter (fun i : Fin j ↦ i.val + 1 ∈ A.1), by
        rw [← Finset.card_map (finSuccEmb j), filter_finSuccEmb_map hAp.1, hAp.2]⟩
    have hsum := sum_map_finSuccEmb S₀
    have hmap : S₀.1.map (finSuccEmb j) = A.1 := filter_finSuccEmb_map hAp.1
    rw [hmap, hAf.2, sum_val_eq_choose_two_add_wt S₀, choose_two_succ] at hsum
    change wt S₀ = c
    omega
  · intro S
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ (finSuccEmb j).injective heq ▸ ha, fun hi ↦ ⟨i, hi, rfl⟩⟩
  · intro A
    have hAp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1
    exact Subtype.ext (filter_finSuccEmb_map hAp.1)

private def StepUp {j h : ℕ} (S T : SubsetCard j h) : Prop :=
  ∃ a b : Fin j, b.val = a.val + 1 ∧ a ∈ S.1 ∧ b ∉ S.1 ∧ T.1 = insert b (S.1.erase a)

private instance decStepUp {j h : ℕ} : DecidableRel (@StepUp j h) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

private def edgeWt {j h : ℕ} (S T : SubsetCard j h) : ℚ :=
  ∑ x ∈ T.1 \ S.1, (x.val : ℚ) * ((j : ℚ) - (x.val : ℚ))

private lemma sdiff_right_of_stepUp {j h : ℕ} {S T : SubsetCard j h} {a b : Fin j}
    (haS : a ∈ S.1) (hbS : b ∉ S.1) (hT : T.1 = insert b (S.1.erase a)) :
    T.1 \ S.1 = {b} := by
  let _ := haS
  ext x
  simp only [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun ⟨_, hx⟩ ↦ absurd hx h2), fun hx ↦ ⟨Or.inl hx, hx ▸ hbS⟩⟩

private lemma sdiff_left_of_stepUp {j h : ℕ} {S T : SubsetCard j h} {a b : Fin j}
    (hab : b.val = a.val + 1) (haS : a ∈ S.1) (hT : T.1 = insert b (S.1.erase a)) :
    S.1 \ T.1 = {a} := by
  have hba : a ≠ b := fun h ↦ by subst h; omega
  ext x
  simp only [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  refine ⟨fun ⟨hxS, hnot⟩ ↦ ?_, ?_⟩
  · by_contra hxa; exact hnot (Or.inr ⟨hxa, hxS⟩)
  · rintro rfl; exact ⟨haS, fun h ↦ h.elim hba (fun ⟨hne, _⟩ ↦ hne rfl)⟩

private lemma edgeWt_of_stepUp {j h : ℕ} {S T : SubsetCard j h} {a b : Fin j}
    (haS : a ∈ S.1) (hbS : b ∉ S.1) (hT : T.1 = insert b (S.1.erase a)) :
    edgeWt S T = (b.val : ℚ) * ((j : ℚ) - (b.val : ℚ)) := by
  rw [edgeWt, sdiff_right_of_stepUp haS hbS hT, Finset.sum_singleton]

private lemma wt_eq_succ_of_stepUp {j h : ℕ} {S T : SubsetCard j h} (hST : StepUp S T) :
    wt T = wt S + 1 := by
  obtain ⟨a, b, hab, haS, hbS, hT⟩ := hST
  have hb_erase : b ∉ S.1.erase a := fun hm ↦ hbS (Finset.mem_of_mem_erase hm)
  have hsumT : ∑ x ∈ T.1, x.val = (∑ x ∈ S.1, x.val) + 1 := by
    rw [hT, Finset.sum_insert hb_erase]
    have her := Finset.add_sum_erase S.1 (fun x : Fin j ↦ x.val) haS
    omega
  have hlo := choose_two_le_sum_val S
  dsimp only [wt]; omega

private abbrev WtSpace (j h : ℕ) : Type :=
  SubsetCard j h → ℚ

private def opE (j h : ℕ) : WtSpace j h →ₗ[ℚ] WtSpace j h where
  toFun v T := ∑ S : SubsetCard j h, if StepUp S T then v S else 0
  map_add' v w := by
    ext T; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' r v := by
    ext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private def opF (j h : ℕ) : WtSpace j h →ₗ[ℚ] WtSpace j h where
  toFun v S := ∑ T : SubsetCard j h, if StepUp S T then edgeWt S T * v T else 0
  map_add' v w := by
    ext S; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' r v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · ring
    · simp

private def opH (j h : ℕ) : WtSpace j h →ₗ[ℚ] WtSpace j h where
  toFun v S := (2 * (wt S : ℚ) - ((h * (j - h) : ℕ) : ℚ)) * v S
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def diamondSwap {j : ℕ} (U S X : Finset (Fin j)) : Finset (Fin j) :=
  (U ∩ S) ∪ ((U ∪ S) \ X)

private lemma offDiag_stepUp_forward {j h : ℕ} {U S R : SubsetCard j h} (hne : S ≠ U)
    (hRU : StepUp R U) (hRS : StepUp R S) :
    ∃ T : SubsetCard j h, T.1 = diamondSwap U.1 S.1 R.1 ∧
      StepUp U T ∧ StepUp S T ∧ diamondSwap U.1 S.1 T.1 = R.1 ∧ edgeWt R S = edgeWt U T := by
  obtain ⟨a₁, b₁, hb₁, ha₁R, hb₁R, hU⟩ := hRU
  obtain ⟨a₂, b₂, hb₂, ha₂R, hb₂R, hS⟩ := hRS
  have ha12 : a₁ ≠ a₂ := fun heq ↦ by
    subst heq
    have hb12 : b₁ = b₂ := Fin.ext (by omega)
    subst hb12
    exact hne (Subtype.ext (hS.trans hU.symm))
  have hb12 : b₁ ≠ b₂ := fun heq ↦ ha12 (Fin.ext (by rw [heq] at hb₁; omega))
  have ha1b1 : a₁ ≠ b₁ := fun heq ↦ by subst heq; omega
  have ha2b2 : a₂ ≠ b₂ := fun heq ↦ by subst heq; omega
  have hb1a2 : b₁ ≠ a₂ := fun heq ↦ hb₁R (heq ▸ ha₂R)
  have hb2a1 : b₂ ≠ a₁ := fun heq ↦ hb₂R (heq ▸ ha₁R)
  have ha2U : a₂ ∈ U.1 := by
    rw [hU, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨ha12.symm, ha₂R⟩
  have hb2U : b₂ ∉ U.1 := by
    rw [hU, Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim (fun heq ↦ hb12 heq.symm) (fun ⟨_, hm⟩ ↦ hb₂R hm)
  have ha1S : a₁ ∈ S.1 := by
    rw [hS, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨ha12, ha₁R⟩
  have hb1S : b₁ ∉ S.1 := by
    rw [hS, Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim hb12 (fun ⟨_, hm⟩ ↦ hb₁R hm)
  let Tset : Finset (Fin j) := insert b₂ (U.1.erase a₂)
  have hTcard : Tset.card = h := by
    dsimp only [Tset]
    rw [Finset.card_insert_of_notMem (fun hm ↦ hb2U (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem ha2U, U.2]
    have hpos : 1 ≤ U.1.card := Finset.card_pos.mpr ⟨a₂, ha2U⟩
    rw [U.2] at hpos; omega
  let T : SubsetCard j h := ⟨Tset, hTcard⟩
  have hT_eq_S : T.1 = insert b₁ (S.1.erase a₁) := by
    change insert b₂ (U.1.erase a₂) = insert b₁ (S.1.erase a₁)
    rw [hU, hS]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  have hT_swap : T.1 = diamondSwap U.1 S.1 R.1 := by
    change insert b₂ (U.1.erase a₂) = (U.1 ∩ S.1) ∪ ((U.1 ∪ S.1) \ R.1)
    rw [hU, hS]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    grind
  have hR_swap : diamondSwap U.1 S.1 T.1 = R.1 := by
    change (U.1 ∩ S.1) ∪ ((U.1 ∪ S.1) \ insert b₂ (U.1.erase a₂)) = R.1
    rw [hU, hS]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    grind
  exact ⟨T, hT_swap, ⟨a₂, b₂, hb₂, ha2U, hb2U, rfl⟩, ⟨a₁, b₁, hb₁, ha1S, hb1S, hT_eq_S⟩,
    hR_swap, by rw [edgeWt_of_stepUp ha₂R hb₂R hS, edgeWt_of_stepUp ha2U hb2U rfl]⟩

private lemma offDiag_stepUp_backward {j h : ℕ} {U S T : SubsetCard j h} (hne : S ≠ U)
    (hUT : StepUp U T) (hST : StepUp S T) :
    ∃ R : SubsetCard j h, R.1 = diamondSwap U.1 S.1 T.1 ∧ StepUp R U ∧ StepUp R S ∧
      diamondSwap U.1 S.1 R.1 = T.1 := by
  obtain ⟨a₂, b₂, hb₂, ha2U, hb2U, hTU⟩ := hUT
  obtain ⟨a₁, b₁, hb₁, ha1S, hb1S, hTS⟩ := hST
  have ha2b2 : a₂ ≠ b₂ := fun heq ↦ by subst heq; omega
  have ha1b1 : a₁ ≠ b₁ := fun heq ↦ by subst heq; omega
  have hU_from_T : U.1 = insert a₂ (T.1.erase b₂) := by
    rw [hTU]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  have hS_from_T : S.1 = insert a₁ (T.1.erase b₁) := by
    rw [hTS]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  have hb12 : b₁ ≠ b₂ := fun heq ↦ by
    subst heq
    have ha12 : a₁ = a₂ := Fin.ext (by omega)
    subst ha12
    exact hne (Subtype.ext (hS_from_T.trans hU_from_T.symm))
  have ha12 : a₁ ≠ a₂ := fun heq ↦ hb12 (Fin.ext (by rw [heq] at hb₁; omega))
  have hb2T : b₂ ∈ T.1 := by rw [hTU]; exact Finset.mem_insert_self _ _
  have hb1T : b₁ ∈ T.1 := by rw [hTS]; exact Finset.mem_insert_self _ _
  have ha2T : a₂ ∉ T.1 := by
    rw [hTU, Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim ha2b2 (fun ⟨hne', _⟩ ↦ hne' rfl)
  have ha1T : a₁ ∉ T.1 := by
    rw [hTS, Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim ha1b1 (fun ⟨hne', _⟩ ↦ hne' rfl)
  have ha1U : a₁ ∉ U.1 := by
    rw [hU_from_T, Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim ha12 (fun ⟨_, hm⟩ ↦ ha1T hm)
  have hb1U : b₁ ∈ U.1 := by
    rw [hU_from_T, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hb12, hb1T⟩
  let Rset : Finset (Fin j) := insert a₁ (U.1.erase b₁)
  have hRcard : Rset.card = h := by
    dsimp only [Rset]
    rw [Finset.card_insert_of_notMem (fun hm ↦ ha1U (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hb1U, U.2]
    have hpos : 1 ≤ U.1.card := Finset.card_pos.mpr ⟨b₁, hb1U⟩
    rw [U.2] at hpos; omega
  let R : SubsetCard j h := ⟨Rset, hRcard⟩
  have hR_swap : R.1 = diamondSwap U.1 S.1 T.1 := by
    change insert a₁ (U.1.erase b₁) = (U.1 ∩ S.1) ∪ ((U.1 ∪ S.1) \ T.1)
    rw [hU_from_T, hS_from_T]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    grind
  have hT_swap : diamondSwap U.1 S.1 R.1 = T.1 := by
    change (U.1 ∩ S.1) ∪ ((U.1 ∪ S.1) \ insert a₁ (U.1.erase b₁)) = T.1
    rw [hU_from_T, hS_from_T]; ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    grind
  have ha1R : a₁ ∈ R.1 := Finset.mem_insert_self _ _
  have hb1R : b₁ ∉ R.1 := by
    change b₁ ∉ insert a₁ (U.1.erase b₁); simp [ha1b1.symm]
  have hU_eq : U.1 = insert b₁ (R.1.erase a₁) := by
    change U.1 = insert b₁ ((insert a₁ (U.1.erase b₁)).erase a₁)
    ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  have ha2R : a₂ ∈ R.1 := by
    change a₂ ∈ insert a₁ (U.1.erase b₁)
    rw [Finset.mem_insert, Finset.mem_erase]
    exact Or.inr ⟨fun heq ↦ ha2T (heq ▸ hb1T), ha2U⟩
  have hb2R : b₂ ∉ R.1 := by
    change b₂ ∉ insert a₁ (U.1.erase b₁)
    rw [Finset.mem_insert, Finset.mem_erase]
    exact fun h ↦ h.elim (fun heq ↦ ha1T (heq ▸ hb2T)) (fun ⟨_, hm⟩ ↦ hb2U hm)
  have hS_eq : S.1 = insert b₂ (R.1.erase a₂) := by
    change S.1 = insert b₂ ((insert a₁ (U.1.erase b₁)).erase a₂)
    rw [hU_from_T, hS_from_T]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
  exact ⟨R, hR_swap, ⟨a₁, b₁, hb₁, ha1R, hb1R, hU_eq⟩, ⟨a₂, b₂, hb₂, ha2R, hb2R, hS_eq⟩,
    hT_swap⟩

private lemma offDiag_sum_eq {j h : ℕ} {U S : SubsetCard j h} (hne : S ≠ U) :
    (∑ R : SubsetCard j h, if StepUp R U ∧ StepUp R S then edgeWt R S else 0) =
      ∑ T : SubsetCard j h, if StepUp U T ∧ StepUp S T then edgeWt U T else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun R ↦ if hR : StepUp R U ∧ StepUp R S then
        (offDiag_stepUp_forward hne hR.1 hR.2).choose else U)
    (fun T ↦ if hT : StepUp U T ∧ StepUp S T then
        (offDiag_stepUp_backward hne hT.1 hT.2).choose else U)
    ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter] at hR ⊢
    rw [dite_eq_left hR.2]
    have hspec := (offDiag_stepUp_forward hne hR.2.1 hR.2.2).choose_spec
    exact ⟨Finset.mem_univ _, hspec.2.1, hspec.2.2.1⟩
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    rw [dite_eq_left hT.2]
    have hspec := (offDiag_stepUp_backward hne hT.2.1 hT.2.2).choose_spec
    exact ⟨Finset.mem_univ _, hspec.2.1, hspec.2.2.1⟩
  · intro R hR
    rw [Finset.mem_filter] at hR
    rw [dite_eq_left hR.2]
    have hspec := (offDiag_stepUp_forward hne hR.2.1 hR.2.2).choose_spec
    have hT : StepUp U _ ∧ StepUp S _ := ⟨hspec.2.1, hspec.2.2.1⟩
    rw [dite_eq_left hT]
    have hback := (offDiag_stepUp_backward hne hT.1 hT.2).choose_spec
    exact Subtype.ext (hback.1.trans hspec.2.2.2.1)
  · intro T hT
    rw [Finset.mem_filter] at hT
    rw [dite_eq_left hT.2]
    have hspec := (offDiag_stepUp_backward hne hT.2.1 hT.2.2).choose_spec
    have hR : StepUp _ U ∧ StepUp _ S := ⟨hspec.2.1, hspec.2.2.1⟩
    rw [dite_eq_left hR]
    have hforw := (offDiag_stepUp_forward hne hR.1 hR.2).choose_spec
    exact Subtype.ext (hforw.1.trans hspec.2.2.2)
  · intro R hR
    rw [Finset.mem_filter] at hR
    rw [dite_eq_left hR.2]
    exact (offDiag_stepUp_forward hne hR.2.1 hR.2.2).choose_spec.2.2.2.2

private def valEmb (j : ℕ) : Fin j ↪ ℕ :=
  ⟨Fin.val, Fin.val_injective⟩

private lemma mem_map_valEmb_iff {j : ℕ} {U : Finset (Fin j)} {a : Fin j} :
    a.val ∈ U.map (valEmb j) ↔ a ∈ U := by
  simp only [Finset.mem_map, valEmb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ Fin.ext heq ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma diag_down_sum_eq {j h : ℕ} (U : SubsetCard j h) :
    (∑ R : SubsetCard j h, if StepUp R U then edgeWt R U else 0) =
      ∑ k ∈ Finset.range (j - 1),
        if k ∉ U.1.map (valEmb j) ∧ k + 1 ∈ U.1.map (valEmb j) then
          ((k + 1 : ℕ) : ℚ) * ((j : ℚ) - ((k + 1 : ℕ) : ℚ))
        else 0 := by
  let M := U.1.map (valEmb j)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun R _ ↦ ∑ a ∈ R.1 \ U.1, a.val) ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter] at hR
    obtain ⟨a, b, hab, haR, hbR, hU⟩ := hR.2
    rw [sdiff_left_of_stepUp hab haR hU, Finset.sum_singleton, Finset.mem_filter, Finset.mem_range]
    have haU : a ∉ U.1 := by
      rw [hU, Finset.mem_insert, Finset.mem_erase]
      exact fun h ↦ h.elim (fun heq ↦ by subst heq; omega) (fun ⟨hne, _⟩ ↦ hne rfl)
    have hbU : b ∈ U.1 := by rw [hU]; exact Finset.mem_insert_self _ _
    refine ⟨by omega, mt mem_map_valEmb_iff.mp haU, ?_⟩
    rw [← hab]
    exact mem_map_valEmb_iff.mpr hbU
  · intro R₁ hR₁ R₂ hR₂ hEq
    rw [Finset.mem_filter] at hR₁ hR₂
    obtain ⟨a₁, b₁, hab₁, ha₁R, _, hU₁⟩ := hR₁.2
    obtain ⟨a₂, b₂, hab₂, ha₂R, _, hU₂⟩ := hR₂.2
    rw [sdiff_left_of_stepUp hab₁ ha₁R hU₁, sdiff_left_of_stepUp hab₂ ha₂R hU₂,
      Finset.sum_singleton, Finset.sum_singleton] at hEq
    have ha12 : a₁ = a₂ := Fin.ext hEq
    subst ha12
    have hb12 : b₁ = b₂ := Fin.ext (by omega)
    subst hb12
    have hab_ne : a₁ ≠ b₁ := fun h ↦ by subst h; omega
    have hR1_eq : R₁.1 = insert a₁ (U.1.erase b₁) := by
      rw [hU₁]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
    have hR2_eq : R₂.1 = insert a₁ (U.1.erase b₁) := by
      rw [hU₂]; ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
    exact Subtype.ext (hR1_eq.trans hR2_eq.symm)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    let a : Fin j := ⟨k, by omega⟩
    let b : Fin j := ⟨k + 1, by omega⟩
    have haU : a ∉ U.1 := mt mem_map_valEmb_iff.mpr hk.2.1
    have hbU : b ∈ U.1 := mem_map_valEmb_iff.mp hk.2.2
    let Rset : Finset (Fin j) := insert a (U.1.erase b)
    have hRcard : Rset.card = h := by
      dsimp only [Rset]
      rw [Finset.card_insert_of_notMem (fun hm ↦ haU (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hbU, U.2]
      have hpos : 1 ≤ U.1.card := Finset.card_pos.mpr ⟨b, hbU⟩
      rw [U.2] at hpos; omega
    let R : SubsetCard j h := ⟨Rset, hRcard⟩
    have haR : a ∈ R.1 := Finset.mem_insert_self _ _
    have hab_ne : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; dsimp [a, b] at this; omega
    have hbR : b ∉ R.1 := by change b ∉ insert a (U.1.erase b); simp [hab_ne.symm]
    have hU_eq : U.1 = insert b (R.1.erase a) := by
      change U.1 = insert b ((insert a (U.1.erase b)).erase a)
      ext x; simp only [Finset.mem_insert, Finset.mem_erase]; grind
    refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, b, rfl, haR, hbR, hU_eq⟩⟩, ?_⟩
    rw [sdiff_left_of_stepUp rfl haR hU_eq, Finset.sum_singleton]
  · intro R hR
    rw [Finset.mem_filter] at hR
    obtain ⟨a, b, hab, haR, hbR, hU⟩ := hR.2
    rw [sdiff_left_of_stepUp hab haR hU, Finset.sum_singleton, edgeWt_of_stepUp haR hbR hU, hab]

private lemma diag_up_sum_eq {j h : ℕ} (U : SubsetCard j h) :
    (∑ T : SubsetCard j h, if StepUp U T then edgeWt U T else 0) =
      ∑ k ∈ Finset.range (j - 1),
        if k ∈ U.1.map (valEmb j) ∧ k + 1 ∉ U.1.map (valEmb j) then
          ((k + 1 : ℕ) : ℚ) * ((j : ℚ) - ((k + 1 : ℕ) : ℚ))
        else 0 := by
  let M := U.1.map (valEmb j)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ ∑ a ∈ U.1 \ T.1, a.val) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨a, b, hab, haU, hbU, hT_eq⟩ := hT.2
    rw [sdiff_left_of_stepUp hab haU hT_eq, Finset.sum_singleton, Finset.mem_filter,
      Finset.mem_range]
    refine ⟨by omega, mem_map_valEmb_iff.mpr haU, ?_⟩
    rw [← hab]
    exact mt mem_map_valEmb_iff.mp hbU
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_filter] at hT₁ hT₂
    obtain ⟨a₁, b₁, hab₁, ha₁U, _, hT₁_eq⟩ := hT₁.2
    obtain ⟨a₂, b₂, hab₂, ha₂U, _, hT₂_eq⟩ := hT₂.2
    rw [sdiff_left_of_stepUp hab₁ ha₁U hT₁_eq, sdiff_left_of_stepUp hab₂ ha₂U hT₂_eq,
      Finset.sum_singleton, Finset.sum_singleton] at hEq
    have ha12 : a₁ = a₂ := Fin.ext hEq
    subst ha12
    have hb12 : b₁ = b₂ := Fin.ext (by omega)
    subst hb12
    exact Subtype.ext (hT₁_eq.trans hT₂_eq.symm)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    let a : Fin j := ⟨k, by omega⟩
    let b : Fin j := ⟨k + 1, by omega⟩
    have haU : a ∈ U.1 := mem_map_valEmb_iff.mp hk.2.1
    have hbU : b ∉ U.1 := mt mem_map_valEmb_iff.mpr hk.2.2
    let Tset : Finset (Fin j) := insert b (U.1.erase a)
    have hTcard : Tset.card = h := by
      dsimp only [Tset]
      rw [Finset.card_insert_of_notMem (fun hm ↦ hbU (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem haU, U.2]
      have hpos : 1 ≤ U.1.card := Finset.card_pos.mpr ⟨a, haU⟩
      rw [U.2] at hpos; omega
    let T : SubsetCard j h := ⟨Tset, hTcard⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, b, rfl, haU, hbU, rfl⟩⟩, ?_⟩
    rw [sdiff_left_of_stepUp rfl haU rfl, Finset.sum_singleton]
  · intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨a, b, hab, haU, hbU, hT_eq⟩ := hT.2
    rw [sdiff_left_of_stepUp hab haU hT_eq, Finset.sum_singleton, edgeWt_of_stepUp haU hbU hT_eq,
      hab]

private lemma diag_diff_eq_wt {j h : ℕ} (hhj : h ≤ j) (U : SubsetCard j h) :
    (∑ R : SubsetCard j h, if StepUp R U then edgeWt R U else 0) -
      (∑ T : SubsetCard j h, if StepUp U T then edgeWt U T else 0) =
      2 * (wt U : ℚ) - ((h * (j - h) : ℕ) : ℚ) := by
  rw [diag_down_sum_eq U, diag_up_sum_eq U, ← Finset.sum_sub_distrib]
  rcases eq_or_ne j 0 with rfl | hj0
  · obtain rfl : h = 0 := Nat.eq_zero_of_le_zero hhj
    have hUempty : U.1 = ∅ := Finset.card_eq_zero.mp U.2
    simp [wt, hUempty]
  · let M := U.1.map (valEmb j)
    let f : ℕ → ℚ := fun m ↦ (m : ℚ) * ((j : ℚ) - (m : ℚ))
    have hpoint :
        ∀ k ∈ Finset.range (j - 1),
          (if k ∉ M ∧ k + 1 ∈ M then f (k + 1) else 0) -
            (if k ∈ M ∧ k + 1 ∉ M then f (k + 1) else 0) =
            (if k + 1 ∈ M then f (k + 1) else 0) - (if k ∈ M then f (k + 1) else 0) := by
      intro k _
      by_cases hk0 : k ∈ M <;> by_cases hk1 : k + 1 ∈ M <;> simp [hk0, hk1]
    change (∑ k ∈ Finset.range (j - 1),
        ((if k ∉ M ∧ k + 1 ∈ M then f (k + 1) else 0) -
          (if k ∈ M ∧ k + 1 ∉ M then f (k + 1) else 0))) = _
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
    have hMsub : M ⊆ Finset.range j := fun m hm ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_range.mpr i.2
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [Nat.succ_sub_one]
    have hsum1 :
        (∑ k ∈ Finset.range r, if k + 1 ∈ M then f (k + 1) else 0) = ∑ m ∈ M, f m := by
      have hr0 := Finset.sum_range_succ' (fun m ↦ if m ∈ M then f m else 0) r
      have hf0 : (if 0 ∈ M then f 0 else 0) = 0 := by simp [f]
      rw [hf0, add_zero] at hr0
      rw [← hr0, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMsub]
    have hsum2 :
        (∑ k ∈ Finset.range r, if k ∈ M then f (k + 1) else 0) = ∑ m ∈ M, f (m + 1) := by
      have hrr := Finset.sum_range_succ (fun m ↦ if m ∈ M then f (m + 1) else 0) r
      have hfr : (if r ∈ M then f (r + 1) else 0) = 0 := by simp [f]
      rw [hfr, add_zero] at hrr
      rw [← hrr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMsub]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    have htele : ∀ m ∈ M, f m - f (m + 1) = 2 * (m : ℚ) - (((r + 1 : ℕ) : ℚ) - 1) := fun m _ ↦ by
      dsimp only [f]; push_cast; ring
    rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_map, U.2, nsmul_eq_mul, ← Finset.mul_sum]
    have hsumM : ∑ m ∈ M, (m : ℚ) = (h.choose 2 : ℚ) + (wt U : ℚ) := by
      have hnat : ∑ m ∈ M, m = h.choose 2 + wt U := by
        dsimp only [M, valEmb]; rw [Finset.sum_map]; exact sum_val_eq_choose_two_add_wt U
      have hq := congr_arg (Nat.cast (R := ℚ)) hnat
      rwa [Nat.cast_sum, Nat.cast_add] at hq
    have hchQ : 2 * (h.choose 2 : ℚ) = (h : ℚ) * ((h : ℚ) - 1) := by
      rcases eq_or_ne h 0 with rfl | hh0
      · simp
      · have hch := two_mul_choose_two h
        have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
        have hq : ((2 * h.choose 2 : ℕ) : ℚ) = ((h * (h - 1) : ℕ) : ℚ) := by rw [hch]
        rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hh1, Nat.cast_one] at hq
    have hdQ : ((h * (r + 1 - h) : ℕ) : ℚ) = (h : ℚ) * (((r + 1 : ℕ) : ℚ) - (h : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hhj]
    rw [hsumM, hdQ]
    push_cast
    linear_combination hchQ

private lemma commutator_opE_opF {j h : ℕ} (hhj : h ≤ j) :
    (opE j h).comp (opF j h) - (opF j h).comp (opE j h) = opH j h := by
  refine LinearMap.ext fun v ↦ funext fun U ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, opE, opF, opH,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hexp1 :
      (∑ R : SubsetCard j h,
          if StepUp R U then
            ∑ S : SubsetCard j h, if StepUp R S then edgeWt R S * v S else 0
          else 0) =
        ∑ S : SubsetCard j h,
          (∑ R : SubsetCard j h, if StepUp R U ∧ StepUp R S then edgeWt R S else 0) * v S := by
    trans ∑ R : SubsetCard j h, ∑ S : SubsetCard j h,
        if StepUp R U ∧ StepUp R S then edgeWt R S * v S else 0
    · refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hRU : StepUp R U <;> simp [hRU]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
  have hexp2 :
      (∑ T : SubsetCard j h,
          if StepUp U T then
            edgeWt U T * ∑ S : SubsetCard j h, if StepUp S T then v S else 0
          else 0) =
        ∑ S : SubsetCard j h,
          (∑ T : SubsetCard j h, if StepUp U T ∧ StepUp S T then edgeWt U T else 0) * v S := by
    trans ∑ T : SubsetCard j h, ∑ S : SubsetCard j h,
        if StepUp U T ∧ StepUp S T then edgeWt U T * v S else 0
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hUT : StepUp U T
      · rw [ite_eq_left hUT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hST : StepUp S T <;> simp [hUT, hST]
      · simp [hUT]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
  rw [hexp1, hexp2, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ S : SubsetCard j h,
        (∑ R : SubsetCard j h, if StepUp R U ∧ StepUp R S then edgeWt R S else 0) * v S -
          (∑ T : SubsetCard j h, if StepUp U T ∧ StepUp S T then edgeWt U T else 0) * v S =
          if S = U then (2 * (wt U : ℚ) - ((h * (j - h) : ℕ) : ℚ)) * v U else 0 := by
    intro S
    rw [← sub_mul]
    by_cases hSU : S = U
    · subst hSU
      simp only [and_self, ite_true]
      rw [diag_diff_eq_wt hhj S]
    · rw [ite_eq_right hSU, offDiag_sum_eq hSU, sub_self, zero_mul]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ U)]

private def wtSubspace (j h c : ℕ) : Submodule ℚ (WtSpace j h) where
  carrier := { v | ∀ S : SubsetCard j h, wt S ≠ c → v S = 0 }
  add_mem' {v w} hv hw S hne := by simp [hv S hne, hw S hne]
  zero_mem' _ _ := rfl
  smul_mem' r {v} hv S hne := by simp [hv S hne]

private def wtSubspaceEquiv (j h c : ℕ) :
    wtSubspace j h c ≃ₗ[ℚ] ({ S : SubsetCard j h // wt S = c } → ℚ) where
  toFun v S := v.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun S ↦ if hS : wt S = c then w ⟨S, hS⟩ else 0,
    fun _ hne ↦ dite_eq_right hne⟩
  left_inv v := by
    ext S
    dsimp only
    by_cases hS : wt S = c
    · exact dite_eq_left hS
    · rw [dite_eq_right hS, v.2 S hS]
  right_inv w := by
    ext ⟨S, hS⟩
    exact dite_eq_left hS

private lemma finrank_wtSubspace (j h c : ℕ) :
    Module.finrank ℚ (wtSubspace j h c) = (QAnalogue.polyQBinom ℕ j h).coeff c := by
  rw [(wtSubspaceEquiv j h c).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_wt_eq_coeff_polyQBinom]

private lemma opE_mem_wtSubspace {j h c : ℕ} {v : WtSpace j h} (hv : v ∈ wtSubspace j h c) :
    opE j h v ∈ wtSubspace j h (c + 1) := by
  intro T hne
  change (∑ S : SubsetCard j h, if StepUp S T then v S else 0) = 0
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  split_ifs with hST
  · exact hv S (fun hSc ↦ hne (by rw [wt_eq_succ_of_stepUp hST, hSc]))
  · rfl

private lemma opF_mem_wtSubspace {j h c : ℕ} {v : WtSpace j h}
    (hv : v ∈ wtSubspace j h (c + 1)) :
    opF j h v ∈ wtSubspace j h c := by
  intro S hne
  change (∑ T : SubsetCard j h, if StepUp S T then edgeWt S T * v T else 0) = 0
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  split_ifs with hST
  · rw [hv T (fun hTc ↦ hne (by have := wt_eq_succ_of_stepUp hST; omega)), mul_zero]
  · rfl

private lemma opF_eq_zero_of_mem_wtSubspace_zero {j h : ℕ} {v : WtSpace j h}
    (hv : v ∈ wtSubspace j h 0) :
    opF j h v = 0 := by
  ext S
  change (∑ T : SubsetCard j h, if StepUp S T then edgeWt S T * v T else 0) = 0
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  split_ifs with hST
  · rw [hv T (by rw [wt_eq_succ_of_stepUp hST]; omega), mul_zero]
  · rfl

private lemma opF_pow_mem_wtSubspace {j h : ℕ} :
    ∀ {c k : ℕ}, k ≤ c → ∀ {v : WtSpace j h}, v ∈ wtSubspace j h c →
      ((opF j h ^ k) v) ∈ wtSubspace j h (c - k)
  | _, 0, _, _, hv => by simpa using hv
  | c + 1, k + 1, hkc, v, hv => by
    rw [pow_succ, mul_apply_eq_comp, Nat.succ_sub_succ_eq_sub]
    exact opF_pow_mem_wtSubspace (Nat.le_of_succ_le_succ hkc) (opF_mem_wtSubspace hv)

private lemma opF_pow_succ_eq_zero {j h c : ℕ} {v : WtSpace j h} (hv : v ∈ wtSubspace j h c) :
    ((opF j h ^ (c + 1)) v) = 0 := by
  rw [pow_succ', mul_apply_eq_comp]
  exact opF_eq_zero_of_mem_wtSubspace_zero (by simpa using opF_pow_mem_wtSubspace (le_refl c) hv)

private lemma opH_apply_of_mem_wtSubspace {j h r : ℕ} {w : WtSpace j h}
    (hw : w ∈ wtSubspace j h r) :
    opH j h w = (2 * (r : ℚ) - ((h * (j - h) : ℕ) : ℚ)) • w := by
  ext S
  change (2 * (wt S : ℚ) - ((h * (j - h) : ℕ) : ℚ)) * w S =
    (2 * (r : ℚ) - ((h * (j - h) : ℕ) : ℚ)) * w S
  by_cases hS : wt S = r
  · rw [hS]
  · rw [hw S hS, mul_zero, mul_zero]

private lemma opH_opF_pow_apply {j h c : ℕ} {v : WtSpace j h} (hv : v ∈ wtSubspace j h c)
    (m : ℕ) :
    opH j h ((opF j h ^ m) v) =
      (2 * ((c : ℚ) - (m : ℚ)) - ((h * (j - h) : ℕ) : ℚ)) • ((opF j h ^ m) v) := by
  rcases le_or_gt m c with hmc | hcm
  · rw [opH_apply_of_mem_wtSubspace (opF_pow_mem_wtSubspace hmc hv), Nat.cast_sub hmc]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hcm)
    have hzero : ((opF j h ^ (c + 1 + t)) v) = 0 := by
      rw [add_comm (c + 1) t, pow_add, mul_apply_eq_comp, opF_pow_succ_eq_zero hv, map_zero]
    rw [hzero, map_zero, smul_zero]

private lemma opE_opF_pow_succ_sub {j h c : ℕ} (hhj : h ≤ j) {v : WtSpace j h}
    (hv : v ∈ wtSubspace j h c) :
    ∀ m : ℕ,
      opE j h ((opF j h ^ (m + 1)) v) - (opF j h ^ (m + 1)) (opE j h v) =
        (((m + 1 : ℕ) : ℚ) * (2 * (c : ℚ) - ((h * (j - h) : ℕ) : ℚ) - (m : ℚ))) •
          ((opF j h ^ m) v)
  | 0 => by
    have hcomm := LinearMap.congr_fun (commutator_opE_opF hhj) v
    simpa [opH_apply_of_mem_wtSubspace hv] using hcomm
  | m + 1 => by
    have hcomm := LinearMap.congr_fun (commutator_opE_opF hhj) ((opF j h ^ (m + 1)) v)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    have hsplit :
        opE j h ((opF j h ^ (m + 2)) v) - (opF j h ^ (m + 2)) (opE j h v) =
          (opE j h (opF j h ((opF j h ^ (m + 1)) v)) -
              opF j h (opE j h ((opF j h ^ (m + 1)) v))) +
            opF j h (opE j h ((opF j h ^ (m + 1)) v) - (opF j h ^ (m + 1)) (opE j h v)) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ' (opF j h) (m + 1), mul_apply_eq_comp,
        mul_apply_eq_comp, map_sub]
      abel
    rw [hsplit, hcomm, opH_opF_pow_apply hv (m + 1), opE_opF_pow_succ_sub hhj hv m,
      map_smul, ← mul_apply_eq_comp (opF j h) (opF j h ^ m), ← pow_succ' (opF j h) m,
      ← add_smul]
    congr 1
    push_cast
    ring

private lemma eq_zero_of_opE_eq_zero {j h c : ℕ} (hhj : h ≤ j) (hc : 2 * c < h * (j - h))
    {v : WtSpace j h} (hv : v ∈ wtSubspace j h c) (hEv : opE j h v = 0) :
    v = 0 := by
  have hdesc : ∀ k : ℕ, ((opF j h ^ (c + 1 - k)) v) = 0 := by
    intro k
    induction k with
    | zero => simpa using opF_pow_succ_eq_zero hv
    | succ k ih =>
      rcases le_or_gt k c with hkc | hck
      · let m := c - k
        have hm1 : c + 1 - k = m + 1 := by omega
        have hm0 : c + 1 - (k + 1) = m := by omega
        rw [hm1] at ih
        rw [hm0]
        have hrel := opE_opF_pow_succ_sub hhj hv m
        rw [ih, hEv, map_zero, map_zero, sub_self] at hrel
        have hscal_ne :
            (((m + 1 : ℕ) : ℚ) * (2 * (c : ℚ) - ((h * (j - h) : ℕ) : ℚ) - (m : ℚ))) ≠ 0 := by
          refine mul_ne_zero (by positivity) ?_
          have hltQ : (2 * (c : ℚ)) < ((h * (j - h) : ℕ) : ℚ) := by exact_mod_cast hc
          have hmQ : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
          linarith
        rcases smul_eq_zero.mp hrel.symm with hbad | hzero
        · exact absurd hbad hscal_ne
        · exact hzero
      · have heq : c + 1 - (k + 1) = c + 1 - k := by omega
        rwa [heq]
  simpa using hdesc (c + 1)

/-- Strict lower-half monotonicity of Gaussian binomial coefficients: for $h \le j$ and
$2c < h(j - h)$, the coefficient at degree $c$ of $\binom{j}{h}_X \in \mathbb{N}[X]$ is at most
the coefficient at degree $c + 1$. -/
theorem coeff_polyQBinom_le_succ_of_two_mul_lt {j h c : ℕ} (hhj : h ≤ j)
    (hc : 2 * c < h * (j - h)) :
    (QAnalogue.polyQBinom ℕ j h).coeff c ≤ (QAnalogue.polyQBinom ℕ j h).coeff (c + 1) := by
  let f : wtSubspace j h c →ₗ[ℚ] wtSubspace j h (c + 1) :=
    { toFun := fun v ↦ ⟨opE j h v.1, opE_mem_wtSubspace v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (opE j h) v.1 w.1)
      map_smul' := fun r v ↦ Subtype.ext (map_smul (opE j h) r v.1) }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    exact Subtype.ext (eq_zero_of_opE_eq_zero hhj hc v.2 (congr_arg Subtype.val hv))
  rw [← finrank_wtSubspace j h c, ← finrank_wtSubspace j h (c + 1)]
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- The central index $\lfloor h(j - h) / 2 \rfloor$ is a mode of the coefficient sequence of
$\binom{j}{h}_X \in \mathbb{N}[X]$ on $\mathrm{Fin}\, (h(j - h) + 1)$ for all $j, h \in
\mathbb{N}$. -/
theorem isModeOfFin_polyQBinom_nat_half (j h : ℕ) :
    IsModeOfFin (fun i : Fin (h * (j - h) + 1) ↦ (QAnalogue.polyQBinom ℕ j h).coeff i)
      ⟨(h * (j - h)) / 2, Nat.lt_succ_of_le (Nat.div_le_self _ 2)⟩ := by
  rcases lt_or_ge j h with hjh | hhj
  · have hd0 : h * (j - h) = 0 := by rw [Nat.sub_eq_zero_of_le hjh.le, mul_zero]
    refine IsModeOfFin.of_adjacent (fun i hi _ ↦ ?_) (fun i hi _ ↦ ?_) <;> omega
  · refine IsModeOfFin.of_adjacent (fun i _ hik ↦ ?_) (fun c hc hkc ↦ ?_)
    · have hik' : i.1 < (h * (j - h)) / 2 := Fin.lt_def.mp hik
      exact coeff_polyQBinom_le_succ_of_two_mul_lt hhj (by omega)
    · have hkc' : (h * (j - h)) / 2 ≤ c.1 := Fin.le_iff_val_le_val.mp hkc
      have hc1 : c.1 + 1 ≤ h * (j - h) := by omega
      have hc0 : c.1 ≤ h * (j - h) := by omega
      rw [← coeff_polyQBinom_sub hhj hc1, ← coeff_polyQBinom_sub hhj hc0]
      have hsub : h * (j - h) - c.1 = (h * (j - h) - (c.1 + 1)) + 1 := by omega
      rw [hsub]
      exact coeff_polyQBinom_le_succ_of_two_mul_lt hhj (by omega)

/-- The coefficient sequence of the Gaussian binomial polynomial $\binom{j}{h}_X \in
\mathbb{N}[X]$ on $\mathrm{Fin}\, (h(j - h) + 1)$ is unimodal for all $j, h \in \mathbb{N}$. -/
theorem isUnimodalFin_polyQBinom_nat (j h : ℕ) :
    IsUnimodalFin (fun i : Fin (h * (j - h) + 1) ↦ (QAnalogue.polyQBinom ℕ j h).coeff i) :=
  isUnimodalFin_iff.mpr ⟨_, isModeOfFin_polyQBinom_nat_half j h⟩

/-- A polynomial $p \in R[X]$ over an ordered semiring is Lefschetz at formal degree $d$ if it is
palindromic at degree $d$, has nonnegative coefficients, and its coefficient sequence on
$\mathrm{Fin}\, (d + 1)$ has a mode at $\lfloor d / 2 \rfloor$ (hence is unimodal). -/
def IsLefschetzAt {R : Type*} [Semiring R] [PartialOrder R] (p : Polynomial R) (d : ℕ) : Prop :=
  IsPalindromicAt p d ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧
    IsModeOfFin (fun i : Fin (d + 1) ↦ p.coeff i)
      ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩

/-- Any Lefschetz polynomial at formal degree $d$ has a unimodal coefficient sequence on
$\mathrm{Fin}\, (d + 1)$. -/
theorem IsLefschetzAt.isUnimodalFin {R : Type*} [Semiring R] [PartialOrder R]
    {p : Polynomial R} {d : ℕ} (hp : IsLefschetzAt p d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i) :=
  isUnimodalFin_iff.mpr ⟨_, hp.2.2⟩

/-- For $h \le j$, the Gaussian binomial polynomial $\binom{j}{h}_X \in \mathbb{Z}[X]$ is
Lefschetz at formal degree $h(j - h)$: it is palindromic at degree $h(j - h)$, has nonnegative
coefficients, and has unimodal coefficients on $\mathrm{Fin}\, (h(j - h) + 1)$. -/
theorem isLefschetzAt_polyQBinom {j h : ℕ} (hhj : h ≤ j) :
    IsLefschetzAt (QAnalogue.polyQBinom ℤ j h) (h * (j - h)) := by
  refine ⟨isPalindromicAt_polyQBinom hhj, fun k ↦ ?_, ?_⟩
  · rw [coeff_polyQBinom_int_eq_boundedDistinctPartCount]
    exact Nat.cast_nonneg _
  · have hmode := isModeOfFin_polyQBinom_nat_half j h
    rw [isModeOfFin_iff] at hmode ⊢
    have hcast : ∀ i : Fin (h * (j - h) + 1),
        (QAnalogue.polyQBinom ℤ j h).coeff i = ((QAnalogue.polyQBinom ℕ j h).coeff i : ℤ) := by
      intro i
      rw [coeff_polyQBinom_int_eq_boundedDistinctPartCount,
        coeff_polyQBinom_nat_eq_boundedDistinctPartCount]
    refine ⟨fun x y hxy hym ↦ ?_, fun x y hmx hxy ↦ ?_⟩
    · rw [hcast x, hcast y]; exact Nat.cast_le.mpr (hmode.1 x y hxy hym)
    · rw [hcast x, hcast y]; exact Nat.cast_le.mpr (hmode.2 x y hmx hxy)

end ProctorSl2Unimodality

section MonotoneSubsampling

/-- If $\iota : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ is monotone and maps $r$ to a mode $k$ of
$a : \mathrm{Fin}\, n \to \alpha$, then $r$ is a mode of the subsampled sequence $a \circ \iota$. -/
theorem IsModeOfFin.comp_monotone_of_eq {α : Type*} [Preorder α] {m n : ℕ} {a : Fin n → α}
    {k : Fin n} (ha : IsModeOfFin a k) {ι : Fin m → Fin n} (hι : Monotone ι) {r : Fin m}
    (hr : ι r = k) :
    IsModeOfFin (a ∘ ι) r := by
  rw [isModeOfFin_iff]
  exact ⟨fun _ _ hij hjr ↦ ha.mono_left (hι hij) (hr ▸ hι hjr),
    fun _ _ hri hij ↦ ha.anti_right (hr ▸ hι hri) (hι hij)⟩

/-- Any nonempty monotone subsampling $a \circ \iota : \mathrm{Fin}\, m \to \alpha$ of a unimodal
finite sequence $a : \mathrm{Fin}\, n \to \alpha$ over a linearly ordered type $\alpha$ is
unimodal. -/
theorem IsUnimodalFin.comp_monotone {α : Type*} [LinearOrder α] {m n : ℕ} {a : Fin n → α}
    (ha : IsUnimodalFin a) {ι : Fin m → Fin n} (hι : Monotone ι) (hm : 0 < m) :
    IsUnimodalFin (a ∘ ι) := by
  obtain ⟨k, hk⟩ := isUnimodalFin_iff.mp ha
  rw [isUnimodalFin_iff]
  let S := Finset.univ.filter (fun i : Fin m ↦ ι i ≤ k)
  by_cases hS : S.Nonempty
  · let p : Fin m := S.max' hS
    have hp_le : ι p ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hgt_of_lt : ∀ i : Fin m, p < i → k ≤ ι i := fun i hpi ↦ by
      by_contra hnot
      exact not_lt_of_ge
        (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_not_ge hnot⟩)) hpi
    by_cases hp1 : p.1 + 1 < m
    · let q : Fin m := ⟨p.1 + 1, hp1⟩
      have hpq : p < q := Fin.lt_def.mpr (Nat.lt_succ_self p.1)
      have hkq : k ≤ ι q := hgt_of_lt q hpq
      rcases le_total (a (ι p)) (a (ι q)) with hpq_val | hqp_val
      · refine ⟨q, isModeOfFin_iff.mpr ⟨fun i j hij hjq ↦ ?_, fun i j hqi hij ↦ ?_⟩⟩
        · rcases eq_or_lt_of_le hjq with rfl | hjlt
          · rcases eq_or_lt_of_le hij with rfl | hilt
            · exact le_rfl
            · have hip : i ≤ p := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hilt))
              exact le_trans (hk.mono_left (hι hip) hp_le) hpq_val
          · have hjp : j ≤ p := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hjlt))
            exact hk.mono_left (hι hij) (le_trans (hι hjp) hp_le)
        · exact hk.anti_right (le_trans hkq (hι hqi)) (hι hij)
      · refine ⟨p, isModeOfFin_iff.mpr ⟨fun i j hij hjp ↦ ?_, fun i j hpi hij ↦ ?_⟩⟩
        · exact hk.mono_left (hι hij) (le_trans (hι hjp) hp_le)
        · rcases eq_or_lt_of_le hpi with rfl | hp_lt_i
          · rcases eq_or_lt_of_le hij with rfl | hp_lt_j
            · exact le_rfl
            · have hqj : q ≤ j := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hp_lt_j)
              exact le_trans (hk.anti_right hkq (hι hqj)) hqp_val
          · exact hk.anti_right
              (le_trans hkq (hι (Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hp_lt_i)))) (hι hij)
    · refine ⟨p, isModeOfFin_iff.mpr ⟨fun i j hij hjp ↦ ?_, fun i j _ _ ↦ ?_⟩⟩
      · exact hk.mono_left (hι hij) (le_trans (hι hjp) hp_le)
      · rw [show i = p from Fin.ext (by have := i.2; omega),
          show j = p from Fin.ext (by have := j.2; omega)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall : ∀ i : Fin m, k ≤ ι i := fun i ↦ by
      by_contra hnot
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_not_ge hnot⟩
      rw [hS] at hmem
      exact Finset.notMem_empty i hmem
    let r₀ : Fin m := ⟨0, hm⟩
    refine ⟨r₀, isModeOfFin_iff.mpr ⟨fun i j hij hjr ↦ ?_, fun i j _ hij ↦ ?_⟩⟩
    · have hj0 : j = r₀ := Fin.ext (by
        have := Fin.le_iff_val_le_val.mp hjr; dsimp [r₀] at this ⊢; omega)
      have hi0 : i = r₀ := Fin.ext (by
        rw [hj0] at hij; have := Fin.le_iff_val_le_val.mp hij; dsimp [r₀] at this ⊢; omega)
      rw [hi0, hj0]
    · exact hk.anti_right (hall i) (hι hij)

end MonotoneSubsampling

section BenchmarkSixTwo

/-- Explicit polynomial expansion of the Gaussian binomial polynomial $\binom{6}{2}_X \in
\mathbb{N}[X]$. -/
theorem polyQBinom_six_two :
    QAnalogue.polyQBinom ℕ 6 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
  rw [QAnalogue.polyQBinom_def]
  simp only [QAnalogue.qBinom_succ_succ', QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_zero_left_succ, QAnalogue.qBinom_one_right, QAnalogue.qInt_zero]
  ring

/-- Explicit expansion of $X^{\binom{2+1}{2}} \binom{6}{2}_X \in \mathbb{N}[X]$, enumerating the
$15$ two-part subsets of $\{1, \dots, 6\}$ by sum. -/
theorem X_pow_choose_mul_polyQBinom_six_two :
    (Polynomial.X : Polynomial ℕ) ^ (2 + 1).choose 2 * QAnalogue.polyQBinom ℕ 6 2 =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        3 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 +
        Polynomial.X ^ 10 + Polynomial.X ^ 11 := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [hch, polyQBinom_six_two]
  ring

/-- The degree-$0$ through degree-$11$ coefficient vector of
$X^{\binom{2+1}{2}} \binom{6}{2}_X \in \mathbb{N}[X]$ equals
`![0, 0, 0, 1, 1, 2, 2, 3, 2, 2, 1, 1]`. -/
theorem coeff_X_pow_choose_mul_polyQBinom_six_two :
    (fun i : Fin 12 ↦
        ((Polynomial.X : Polynomial ℕ) ^ (2 + 1).choose 2 *
          QAnalogue.polyQBinom ℕ 6 2).coeff i) =
      ![0, 0, 0, 1, 1, 2, 2, 3, 2, 2, 1, 1] := by
  ext i
  rw [X_pow_choose_mul_polyQBinom_six_two]
  simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  fin_cases i <;> decide

end BenchmarkSixTwo

end Papers.arxiv_2011_14502
