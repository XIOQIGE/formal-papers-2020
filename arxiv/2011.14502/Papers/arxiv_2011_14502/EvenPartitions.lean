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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Even-Numerator Fraction Partitions and Distinct Prime Factors

This module formalizes the enumeration of restricted partitions of a positive integer $t$ into
fractions whose numerators are the first $x$ consecutive positive even integers $2, 4, \dots, 2x$
and whose denominators are all equal to $y$, subject to $0 < y < x < t$:
$$t = \sum_{n=1}^{x} \frac{2n}{y}.$$

Following the algebraic reduction to the Diophantine equation $\frac{x^2 + x}{y} = t$ and the
relaxed box constraints $1 \le x \le t$, $1 \le y \le t + 1$, we establish the congruence bridge to
solutions of $z^2 + z \equiv 0 \pmod{t}$ in $\mathbb{Z}/t\mathbb{Z}$, coprime multiplicativity via
the Chinese Remainder Theorem, the prime and prime-power evaluations, and the closed-form count in
terms of the prime omega function $\omega(t)$ (`ArithmeticFunction.cardDistinctFactors`), all proved
under standard Lean axioms. We also formalize the integer sub-sum partitioning examples and parity
obstruction for concrete series.

Note that the identity $F_E(t) = 2^{\omega(t)} - 2$ and the supporting boundary lemmas in
Subsection 6.1 require $t \ge 2$ (with $t = 1$ witnesses provided below and documented in
`README.md`), while the relaxed box count satisfies `evenBoxPartitions t = 2 ^ ω(t)` for all
$t \ge 1$.

## Main declarations

* `Papers.arxiv_2011_14502.evenFracSolSet`: finite set of pairs $(x, y)$ with $0 < y < x < t$
  such that $\sum_{n=1}^{x} \frac{2n}{y} = t$ in $\mathbb{Q}$.
* `Papers.arxiv_2011_14502.evenFracPartitions`: count $F_E(t)$ of even-numerator fraction series
  summing to $t$.
* `Papers.arxiv_2011_14502.sum_Icc_two_mul` and
  `Papers.arxiv_2011_14502.sum_Icc_even_div_eq`: closed-form identities
  $\sum_{n=1}^{x} 2n = x^2 + x$ and $\sum_{n=1}^{x} \frac{2n}{y} = \frac{x^2 + x}{y}$.
* `Papers.arxiv_2011_14502.mem_evenFracSolSet_iff_div` and
  `Papers.arxiv_2011_14502.mem_evenFracSolSet_iff_mul`: Diophantine characterizations of
  membership in `evenFracSolSet t`.
* `Papers.arxiv_2011_14502.evenBoxSolSet` and
  `Papers.arxiv_2011_14502.evenBoxPartitions`: relaxed solution set on
  $1 \le x \le t$, $1 \le y \le t + 1$ and its cardinality.
* `Papers.arxiv_2011_14502.evenBoxSolSet_sdiff_evenFracSolSet_eq` and
  `Papers.arxiv_2011_14502.evenBoxPartitions_eq_evenFracPartitions_add_two`: for $t \ge 2$,
  relaxing $0 < y < x < t$ to the box adds exactly the two trivial solutions $(t - 1, t - 1)$ and
  $(t, t + 1)$.
* `Papers.arxiv_2011_14502.evenBoxPartitions_eq_card_dvd` and
  `Papers.arxiv_2011_14502.evenBoxPartitions_eq_card_zmod`: bijections with
  $\{x \in [1, t] \mid t \mid x^2 + x\}$ and $\{z \in \mathbb{Z}/t\mathbb{Z} \mid z^2 + z = 0\}$.
* `Papers.arxiv_2011_14502.evenBoxPartitions_eq_prod_primeFactors`: prime-power factorization of
  `evenBoxPartitions t` via the Chinese Remainder Theorem.
* `Papers.arxiv_2011_14502.exists_prime_dvd_of_mem_evenBoxSolSet`: for $t \ge 2$, every relaxed
  solution with $x \neq t - 1$ shares a prime factor with $t$.
* `Papers.arxiv_2011_14502.evenBoxPartitions_of_prime` and
  `Papers.arxiv_2011_14502.evenBoxPartitions_prime_pow_eq`: prime and prime-power counts.
* `Papers.arxiv_2011_14502.evenBoxPartitions_eq_two_pow_omega`: for all $t > 0$,
  `evenBoxPartitions t = 2 ^ ω(t)`.
* `Papers.arxiv_2011_14502.two_le_two_pow_omega`,
  `Papers.arxiv_2011_14502.evenFracPartitions_int_eq`, and
  `Papers.arxiv_2011_14502.evenFracPartitions_eq`: for all $t \ge 2$, $2 \le 2^{\omega(t)}$ and
  $F_E(t) = 2^{\omega(t)} - 2$.
* `Papers.arxiv_2011_14502.IsEvenFracSubSum`: representability of an integer $k$ as a sub-sum of
  the fraction series $\frac{2}{y}, \dots, \frac{2x}{y}$, together with concrete series evaluations.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`).

* Section 1, displayed examples for $t = 6, 10, 14$, and Theorem 0.5:
  `evenFracSolSet`, `evenFracPartitions`, `evenFracPartitions_int_eq`,
  `evenFracPartitions_eq`, `evenFracSolSet_six`, `evenFracSolSet_ten`,
  `mem_evenFracSolSet_fourteen_seven_four`.
* Section 6.1, Diophantine reduction: `sum_Icc_two_mul`, `sum_Icc_even_div_eq`,
  `mem_evenFracSolSet_iff_div`, `mem_evenFracSolSet_iff_mul`.
* Section 6.1, Lemma 1.1: `snd_ne_self_of_mem_evenBoxSolSet`,
  `evenBoxSolSet_sdiff_evenFracSolSet_eq`, `card_evenBoxSolSet_sdiff_evenFracSolSet`,
  `evenBoxPartitions_eq_evenFracPartitions_add_two`.
* Section 6.1, Lemma 1.2: `evenBoxPartitions_eq_card_dvd`, `evenBoxPartitions_eq_card_zmod`,
  `evenBoxPartitions_mul_of_coprime`, `evenBoxPartitions_eq_prod_primeFactors`.
* Section 6.1, Lemma 1.3: `exists_prime_dvd_of_mem_evenBoxSolSet`.
* Section 6.1, Lemma 1.4: `evenBoxSolSet_of_prime`, `evenBoxPartitions_of_prime`.
* Section 6.1, Lemma 1.5: `evenBoxPartitions_prime_pow`, `evenBoxPartitions_prime_pow_eq`.
* Section 9.1: `IsEvenFracSubSum`, `even_of_isEvenFracSubSum_of_odd`,
  `isEvenFracSubSum_three_two_of_mem_Ioo`, `isEvenFracSubSum_four_two_of_mem_Ioo`,
  `not_isEvenFracSubSum_five_three_one`, `filter_isEvenFracSubSum_five_three`.
-/

public section

namespace Papers.arxiv_2011_14502

open scoped ArithmeticFunction.omega

/-! ### Literal even-numerator fraction series and Diophantine reduction -/

/-- Finite set of positive integer pairs `(x, y)` with `0 < y < x < t` whose first `x` even
fractions `2 / y, 4 / y, ..., 2x / y` sum to `t` in `ℚ`. -/
def evenFracSolSet (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioo 0 t ×ˢ Finset.Ioo 0 t).filter fun p ↦
    p.2 < p.1 ∧ ∑ n ∈ Finset.Icc (1 : ℕ) p.1, ((2 * (n : ℚ)) / (p.2 : ℚ)) = (t : ℚ)

/-- Unfolding equation for `evenFracSolSet`. -/
theorem evenFracSolSet_def (t : ℕ) :
    evenFracSolSet t =
      (Finset.Ioo 0 t ×ˢ Finset.Ioo 0 t).filter fun p ↦
        p.2 < p.1 ∧ ∑ n ∈ Finset.Icc (1 : ℕ) p.1, ((2 * (n : ℚ)) / (p.2 : ℚ)) = (t : ℚ) := by
  rfl

/-- Number $F_E(t)$ of restricted partitions of `t` into the first `x` consecutive positive even
numerators over a common denominator `y` with `0 < y < x < t`. -/
def evenFracPartitions (t : ℕ) : ℕ :=
  (evenFracSolSet t).card

/-- Unfolding equation for `evenFracPartitions`. -/
theorem evenFracPartitions_def (t : ℕ) :
    evenFracPartitions t = (evenFracSolSet t).card := by
  rfl

@[simp, grind =]
theorem mem_evenFracSolSet {t : ℕ} {p : ℕ × ℕ} :
    p ∈ evenFracSolSet t ↔
      0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t ∧
        ∑ n ∈ Finset.Icc 1 p.1, ((2 * (n : ℚ)) / (p.2 : ℚ)) = (t : ℚ) := by
  simp only [evenFracSolSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨⟨_, hp1t⟩, ⟨hp20, _⟩⟩, hp21, hsum⟩
    exact ⟨hp20, hp21, hp1t, hsum⟩
  · rintro ⟨hp20, hp21, hp1t, hsum⟩
    exact ⟨⟨⟨lt_trans hp20 hp21, hp1t⟩, ⟨hp20, lt_trans hp21 hp1t⟩⟩, hp21, hsum⟩

/-- The sum of the first `x` positive even natural numbers equals `x ^ 2 + x`. -/
theorem sum_Icc_two_mul (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, 2 * n = x ^ 2 + x := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    ring

/-- Over `ℚ`, summing `2n / y` for `n` from `1` to `x` with positive denominator `y` yields
`(x ^ 2 + x) / y`. -/
theorem sum_Icc_even_div_eq {x y : ℕ} (hy : 0 < y) :
    ∑ n ∈ Finset.Icc 1 x, ((2 * (n : ℚ)) / (y : ℚ)) = ((x : ℚ) ^ 2 + (x : ℚ)) / (y : ℚ) := by
  have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  rw [eq_div_iff hy0, Finset.sum_mul]
  have hterm : ∀ n ∈ Finset.Icc 1 x,
      ((2 * (n : ℚ)) / (y : ℚ)) * (y : ℚ) = ((2 * n : ℕ) : ℚ) := by
    intro n _
    rw [div_mul_cancel₀ _ hy0, Nat.cast_mul, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_Icc_two_mul]
  push_cast
  rfl

/-- Membership in `evenFracSolSet t` is equivalent to `0 < y < x < t` and the rational Diophantine
identity `(x ^ 2 + x) / y = t`. -/
theorem mem_evenFracSolSet_iff_div {t x y : ℕ} :
    (x, y) ∈ evenFracSolSet t ↔
      0 < y ∧ y < x ∧ x < t ∧ ((x : ℚ) ^ 2 + (x : ℚ)) / (y : ℚ) = (t : ℚ) := by
  rw [mem_evenFracSolSet]
  constructor
  · rintro ⟨hy, hyx, hxt, hsum⟩
    rw [sum_Icc_even_div_eq hy] at hsum
    exact ⟨hy, hyx, hxt, hsum⟩
  · rintro ⟨hy, hyx, hxt, hdiv⟩
    rw [sum_Icc_even_div_eq hy]
    exact ⟨hy, hyx, hxt, hdiv⟩

/-- Membership in `evenFracSolSet t` is equivalent to `0 < y < x < t` and the polynomial identity
`x ^ 2 + x = t * y` in `ℕ`. -/
theorem mem_evenFracSolSet_iff_mul {t x y : ℕ} :
    (x, y) ∈ evenFracSolSet t ↔
      0 < y ∧ y < x ∧ x < t ∧ x ^ 2 + x = t * y := by
  rw [mem_evenFracSolSet_iff_div]
  constructor
  · rintro ⟨hy, hyx, hxt, hdiv⟩
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    rw [div_eq_iff hy0] at hdiv
    exact ⟨hy, hyx, hxt, by exact_mod_cast hdiv⟩
  · rintro ⟨hy, hyx, hxt, hmul⟩
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    refine ⟨hy, hyx, hxt, ?_⟩
    rw [div_eq_iff hy0]
    exact_mod_cast hmul

/-- At `t = 0`, there are no solutions in `evenFracSolSet 0`. -/
theorem evenFracSolSet_zero : evenFracSolSet 0 = ∅ := by
  ext ⟨x, y⟩
  simp

/-- At `t = 0`, the restricted partition count vanishes. -/
theorem evenFracPartitions_zero : evenFracPartitions 0 = 0 := by
  simp [evenFracPartitions, evenFracSolSet_zero]

/-- At `t = 1`, the strict inequality `0 < y < x < 1` admits no natural solutions. -/
theorem evenFracSolSet_one : evenFracSolSet 1 = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_evenFracSolSet, Finset.notMem_empty, iff_false, not_and]
  intro hy hyx hxt _
  omega

/-- At `t = 1`, the restricted partition count `evenFracPartitions 1` equals `0`. -/
theorem evenFracPartitions_one : evenFracPartitions 1 = 0 := by
  simp [evenFracPartitions, evenFracSolSet_one]

/-! ### Relaxed box solution set, trivial solutions, and the `t = 1` boundary -/

/-- Relaxed Diophantine solution set for `(x ^ 2 + x) / y = t` on the box `1 ≤ x ≤ t` and
`1 ≤ y ≤ t + 1` (defined to be empty at `t = 0`). -/
def evenBoxSolSet (t : ℕ) : Finset (ℕ × ℕ) :=
  if t = 0 then ∅
  else (Finset.Icc 1 t ×ˢ Finset.Icc 1 (t + 1)).filter fun p ↦
    ((p.1 : ℚ) ^ 2 + (p.1 : ℚ)) / (p.2 : ℚ) = (t : ℚ)

/-- Unfolding equation for `evenBoxSolSet`. -/
theorem evenBoxSolSet_def (t : ℕ) :
    evenBoxSolSet t =
      if t = 0 then ∅
      else (Finset.Icc 1 t ×ˢ Finset.Icc 1 (t + 1)).filter fun p ↦
        ((p.1 : ℚ) ^ 2 + (p.1 : ℚ)) / (p.2 : ℚ) = (t : ℚ) := by
  rfl

/-- Number of integral solutions `(x, y)` in the relaxed box `evenBoxSolSet t`. -/
def evenBoxPartitions (t : ℕ) : ℕ :=
  (evenBoxSolSet t).card

/-- Unfolding equation for `evenBoxPartitions`. -/
theorem evenBoxPartitions_def (t : ℕ) :
    evenBoxPartitions t = (evenBoxSolSet t).card := by
  rfl

/-- At `t = 0`, the relaxed box solution set is empty. -/
theorem evenBoxSolSet_zero : evenBoxSolSet 0 = ∅ := by
  rfl

/-- At `t = 0`, the relaxed box count vanishes. -/
theorem evenBoxPartitions_zero : evenBoxPartitions 0 = 0 := by
  rfl

@[simp, grind =]
theorem mem_evenBoxSolSet {t : ℕ} {p : ℕ × ℕ} :
    p ∈ evenBoxSolSet t ↔
      0 < t ∧ 1 ≤ p.1 ∧ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 ≤ t + 1 ∧ p.1 ^ 2 + p.1 = t * p.2 := by
  by_cases ht : t = 0
  · subst ht
    simp [evenBoxSolSet]
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    simp only [evenBoxSolSet, ite_eq_right_iff.mpr fun h ↦ (ht h).elim, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hx1, hxt⟩, ⟨hy1, hyt⟩⟩, hdiv⟩
      have hy0 : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_iff hy0] at hdiv
      exact ⟨htpos, hx1, hxt, hy1, hyt, by exact_mod_cast hdiv⟩
    · rintro ⟨_, hx1, hxt, hy1, hyt, hmul⟩
      have hy0 : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨⟨⟨hx1, hxt⟩, ⟨hy1, hyt⟩⟩, ?_⟩
      rw [div_eq_iff hy0]
      exact_mod_cast hmul

/-- Characterization of `(x, y) ∈ evenBoxSolSet t` for positive `t` via the rational equation
`(x ^ 2 + x) / y = t`. -/
theorem mem_evenBoxSolSet_iff_div {t x y : ℕ} (ht : 0 < t) :
    (x, y) ∈ evenBoxSolSet t ↔
      1 ≤ x ∧ x ≤ t ∧ 1 ≤ y ∧ y ≤ t + 1 ∧ ((x : ℚ) ^ 2 + (x : ℚ)) / (y : ℚ) = (t : ℚ) := by
  simp only [evenBoxSolSet, ite_eq_right_iff.mpr fun h ↦ (ht.ne' h).elim, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  tauto

/-- Characterization of `(x, y) ∈ evenBoxSolSet t` for positive `t` via the polynomial equation
`x ^ 2 + x = t * y` on `1 ≤ x ≤ t` and `1 ≤ y ≤ t + 1`. -/
theorem mem_evenBoxSolSet_iff {t x y : ℕ} (ht : 0 < t) :
    (x, y) ∈ evenBoxSolSet t ↔
      1 ≤ x ∧ x ≤ t ∧ 1 ≤ y ∧ y ≤ t + 1 ∧ x ^ 2 + x = t * y := by
  simp [ht]

/-- Every strict fraction-partition solution in `evenFracSolSet t` belongs to the relaxed box
`evenBoxSolSet t`. -/
theorem evenFracSolSet_subset_evenBoxSolSet (t : ℕ) :
    evenFracSolSet t ⊆ evenBoxSolSet t := by
  rintro ⟨x, y⟩ hmem
  rw [mem_evenFracSolSet_iff_mul] at hmem
  rcases hmem with ⟨hy, hyx, hxt, hmul⟩
  rw [mem_evenBoxSolSet]
  exact ⟨by omega, by omega, by omega, by omega, by omega, hmul⟩

/-- No solution `(x, y)` in `evenBoxSolSet t` can have `y = t`, because `x(x + 1) = t ^ 2` has no
positive integral solution (`x ^ 2 < x(x + 1) < (x + 1) ^ 2`). -/
theorem snd_ne_self_of_mem_evenBoxSolSet {t x y : ℕ} (hmem : (x, y) ∈ evenBoxSolSet t) :
    y ≠ t := by
  rintro rfl
  rw [mem_evenBoxSolSet] at hmem
  rcases hmem with ⟨_, hx1, _, _, _, hmul⟩
  rcases le_or_gt y x with hyx | hxy
  · nlinarith
  · have hx1_le : x + 1 ≤ y := hxy
    nlinarith

/-- For every integer `t ≥ 2`, relaxing the strict inequality `0 < y < x < t` to the box
`1 ≤ x ≤ t` and `1 ≤ y ≤ t + 1` adds precisely the two trivial solutions `(t - 1, t - 1)` and
`(t, t + 1)`. -/
theorem evenBoxSolSet_sdiff_evenFracSolSet_eq {t : ℕ} (ht : 2 ≤ t) :
    evenBoxSolSet t \ evenFracSolSet t = {(t - 1, t - 1), (t, t + 1)} := by
  have ht0 : 0 < t := by omega
  ext ⟨x, y⟩
  simp only [Finset.mem_sdiff, mem_evenBoxSolSet_iff ht0, mem_evenFracSolSet_iff_mul,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx1, hxt, hy1, hyt, hmul⟩, hnot⟩
    have hmul' : x * (x + 1) = t * y := by linarith
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hxeq : x = t := by
        by_contra hne
        exact hnot ⟨by omega, hyx, lt_of_le_of_ne hxt hne, hmul⟩
      subst hxeq
      nlinarith
    · left
      have hy_add : y + 1 = t := by nlinarith
      omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxy) with hy_eq | hy_gt
      · right
        have hxeq : x = t := by nlinarith
        omega
      · exfalso
        have hy_ge : x + 2 ≤ y := hy_gt
        nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, ?_⟩
      · cases t with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      · intro ⟨_, hlt, _, _⟩
        exact lt_irrefl _ hlt
    · refine ⟨⟨by omega, le_rfl, by omega, le_rfl, by ring⟩, ?_⟩
      intro ⟨_, _, hlt, _⟩
      exact lt_irrefl _ hlt

/-- For every integer `t ≥ 2`, there are exactly two integral solutions in `evenBoxSolSet t` that
do not satisfy `0 < y < x < t`. -/
theorem card_evenBoxSolSet_sdiff_evenFracSolSet {t : ℕ} (ht : 2 ≤ t) :
    (evenBoxSolSet t \ evenFracSolSet t).card = 2 := by
  rw [evenBoxSolSet_sdiff_evenFracSolSet_eq ht, Finset.card_pair]
  intro h
  injection h with h1 _
  omega

/-- For every integer `t ≥ 2`, the relaxed box count exceeds the strict fraction-partition count by
exactly `2`. -/
theorem evenBoxPartitions_eq_evenFracPartitions_add_two {t : ℕ} (ht : 2 ≤ t) :
    evenBoxPartitions t = evenFracPartitions t + 2 := by
  rw [evenBoxPartitions, evenFracPartitions,
    ← Finset.card_sdiff_add_card_eq_card (evenFracSolSet_subset_evenBoxSolSet t),
    card_evenBoxSolSet_sdiff_evenFracSolSet ht, add_comm]

/-- At `t = 1`, the relaxed box `1 ≤ x ≤ 1`, `1 ≤ y ≤ 2` contains only the single pair `(1, 2)`,
since `(t - 1, t - 1) = (0, 0)` violates `1 ≤ x`. -/
theorem evenBoxSolSet_one : evenBoxSolSet 1 = {(1, 2)} := by
  ext ⟨x, y⟩
  simp only [mem_evenBoxSolSet_iff Nat.one_pos, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hx1, hxt, _, _, hmul⟩
    have hx : x = 1 := le_antisymm hxt hx1
    subst hx
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    omega

/-- At `t = 1`, the relaxed box count `evenBoxPartitions 1` equals `1`. -/
theorem evenBoxPartitions_one : evenBoxPartitions 1 = 1 := by
  simp [evenBoxPartitions, evenBoxSolSet_one]

/-- At `t = 1`, the set difference `evenBoxSolSet 1 \ evenFracSolSet 1` has cardinality `1`. -/
theorem card_evenBoxSolSet_sdiff_one :
    (evenBoxSolSet 1 \ evenFracSolSet 1).card = 1 := by
  simp [evenBoxSolSet_one, evenFracSolSet_one]

/-- Counterexample at `t = 1` to the unrestricted two-solution boundary statement: relaxing
`0 < y < x < 1` to `1 ≤ x ≤ 1` and `1 ≤ y ≤ 2` adds `1` solution rather than `2`. -/
theorem card_evenBoxSolSet_sdiff_one_ne_two :
    (evenBoxSolSet 1 \ evenFracSolSet 1).card ≠ 2 := by
  rw [card_evenBoxSolSet_sdiff_one]
  decide

/-! ### Congruence bridge, Chinese Remainder Theorem multiplicativity, and prime powers -/

/-- For `0 < t` and `x ∈ Finset.Icc 1 t`, divisibility `t ∣ x ^ 2 + x` is equivalent to the
existence of a multiplier `y ∈ Finset.Icc 1 (t + 1)` with `x ^ 2 + x = t * y`. -/
theorem exists_mem_Icc_mul_eq_iff_dvd {t x : ℕ} (ht : 0 < t) (hx : x ∈ Finset.Icc 1 t) :
    (∃ y ∈ Finset.Icc 1 (t + 1), x ^ 2 + x = t * y) ↔ t ∣ x ^ 2 + x := by
  rw [Finset.mem_Icc] at hx
  rcases hx with ⟨hx1, hxt⟩
  constructor
  · rintro ⟨y, _, hmul⟩
    exact ⟨y, hmul⟩
  · rintro ⟨y, hmul⟩
    refine ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmul⟩
    · by_contra hy0
      have hyz : y = 0 := by omega
      subst hyz
      nlinarith
    · have hbound : t * y ≤ t * (t + 1) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hbound ht

/-- For `0 < t`, projecting onto the first coordinate maps `evenBoxSolSet t` onto the set of
integers `x ∈ Finset.Icc 1 t` satisfying `t ∣ x ^ 2 + x`. -/
theorem evenBoxSolSet_image_fst {t : ℕ} (ht : 0 < t) :
    (evenBoxSolSet t).image Prod.fst = (Finset.Icc 1 t).filter fun x ↦ t ∣ x ^ 2 + x := by
  ext x
  simp only [Finset.mem_image, Prod.exists, mem_evenBoxSolSet_iff ht, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨x', y, ⟨hx1, hxt, _, _, hmul⟩, rfl⟩
    exact ⟨⟨hx1, hxt⟩, y, hmul⟩
  · rintro ⟨⟨hx1, hxt⟩, hdvd⟩
    obtain ⟨y, hy, hmul⟩ :=
      (exists_mem_Icc_mul_eq_iff_dvd ht (Finset.mem_Icc.mpr ⟨hx1, hxt⟩)).mpr hdvd
    rw [Finset.mem_Icc] at hy
    exact ⟨x, y, ⟨hx1, hxt, hy.1, hy.2, hmul⟩, rfl⟩

/-- For `0 < t`, `evenBoxPartitions t` equals the number of integers `x ∈ [1, t]` satisfying
`t ∣ x ^ 2 + x`. -/
theorem evenBoxPartitions_eq_card_dvd {t : ℕ} (ht : 0 < t) :
    evenBoxPartitions t = ((Finset.Icc 1 t).filter fun x ↦ t ∣ x ^ 2 + x).card := by
  rw [evenBoxPartitions, ← evenBoxSolSet_image_fst ht, Finset.card_image_of_injOn]
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (rfl : x₁ = x₂)
  rw [Finset.mem_coe, mem_evenBoxSolSet_iff ht] at h₁ h₂
  have heq : t * y₁ = t * y₂ := h₁.2.2.2.2.symm.trans h₂.2.2.2.2
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ht heq)

/-- For nonzero `t`, `evenBoxPartitions t` equals the number of roots of `z ^ 2 + z = 0` in
`ZMod t`. -/
theorem evenBoxPartitions_eq_card_zmod_of_neZero {t : ℕ} [NeZero t] :
    evenBoxPartitions t = Fintype.card { z : ZMod t // z ^ 2 + z = 0 } := by
  have ht : 0 < t := NeZero.pos t
  rw [evenBoxPartitions_eq_card_dvd ht, Fintype.card_subtype]
  refine Finset.card_bij (fun x _ ↦ (x : ZMod t)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((x ^ 2 + x : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hx.2
    push_cast at hcast
    exact hcast
  · intro x₁ hx₁ x₂ hx₂ hcast
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    rcases eq_or_lt_of_le hx₁.1.2 with rfl | hlt₁ <;>
      rcases eq_or_lt_of_le hx₂.1.2 with rfl | hlt₂
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at hcast
      omega
    · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_self] at hcast
      omega
    · rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hcast
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, le_rfl⟩, ⟨t + 1, by ring⟩⟩, ?_⟩
      exact ZMod.natCast_self t
    · have hval_pos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz0 ((ZMod.val_eq_zero z).mp h)
      have hval_lt : z.val < t := ZMod.val_lt z
      have hdvd : t ∣ z.val ^ 2 + z.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hz
      exact ⟨z.val,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hval_pos, hval_lt.le⟩, hdvd⟩,
        ZMod.natCast_zmod_val z⟩

/-- For `0 < t`, `evenBoxPartitions t` equals the finite cardinality of the set of roots of
`z ^ 2 + z = 0` in `ZMod t`. -/
theorem evenBoxPartitions_eq_card_zmod {t : ℕ} (ht : 0 < t) :
    have : NeZero t := ⟨ht.ne'⟩
    evenBoxPartitions t = Fintype.card { z : ZMod t // z ^ 2 + z = 0 } :=
  let _ : NeZero t := ⟨ht.ne'⟩
  evenBoxPartitions_eq_card_zmod_of_neZero

/-- Variant of `evenBoxPartitions_eq_card_zmod` formulated with `Nat.card` and an explicit
positivity hypothesis `0 < t`. -/
theorem evenBoxPartitions_eq_natCard_zmod {t : ℕ} (ht : 0 < t) :
    evenBoxPartitions t = Nat.card { z : ZMod t // z ^ 2 + z = 0 } := by
  have : NeZero t := ⟨ht.ne'⟩
  rw [evenBoxPartitions_eq_card_zmod_of_neZero, Nat.card_eq_fintype_card]

/-- Coprime multiplicativity of `evenBoxPartitions`: for positive coprime integers `a` and `b`,
`evenBoxPartitions (a * b) = evenBoxPartitions a * evenBoxPartitions b`. -/
theorem evenBoxPartitions_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    evenBoxPartitions (a * b) = evenBoxPartitions a * evenBoxPartitions b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [evenBoxPartitions_eq_card_zmod_of_neZero, evenBoxPartitions_eq_card_zmod_of_neZero,
    evenBoxPartitions_eq_card_zmod_of_neZero, ← Fintype.card_prod]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hab
  refine Fintype.card_congr
    { toFun := fun z ↦
        have hez : (e z.1) ^ 2 + e z.1 = 0 := by
          rw [← map_pow, ← map_add, z.2, map_zero]
        ⟨⟨(e z.1).1, congr_arg Prod.fst hez⟩, ⟨(e z.1).2, congr_arg Prod.snd hez⟩⟩
      invFun := fun pq ↦
        ⟨e.symm (pq.1.1, pq.2.1), by
          apply e.injective
          rw [map_add, map_pow, e.apply_symm_apply, map_zero]
          exact Prod.ext pq.1.2 pq.2.2⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun pq ↦ by
        ext <;> simp [e.apply_symm_apply] }

private lemma evenBoxPartitions_prod_prime_pow {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) :
    evenBoxPartitions (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, evenBoxPartitions (p ^ f p) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp [evenBoxPartitions_one]
  | cons q s hqs ih =>
    have hq_prime : q.Prime := hs q (Finset.mem_cons_self q s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_cons.mpr (Or.inr hp))
    have hq_pos : 0 < q ^ f q := pow_pos hq_prime.pos _
    have hs_pos : 0 < ∏ p ∈ s, p ^ f p :=
      Finset.prod_pos fun p hp ↦ pow_pos (hs_prime p hp).pos _
    have hcop : (q ^ f q).Coprime (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hne : q ≠ p := fun h ↦ hqs (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime (hs_prime p hp)).mpr hne).pow _ _
    rw [Finset.prod_cons, Finset.prod_cons,
      evenBoxPartitions_mul_of_coprime hq_pos hs_pos hcop, ih hs_prime]

/-- For every positive integer `t`, `evenBoxPartitions t` equals the product of
`evenBoxPartitions (p ^ t.factorization p)` over the prime factors `p` of `t`. -/
theorem evenBoxPartitions_eq_prod_primeFactors {t : ℕ} (ht : 0 < t) :
    evenBoxPartitions t = ∏ p ∈ t.primeFactors, evenBoxPartitions (p ^ t.factorization p) := by
  have hprod : ∏ p ∈ t.primeFactors, p ^ t.factorization p = t := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self ht.ne'
  conv_lhs => rw [← hprod]
  exact evenBoxPartitions_prod_prime_pow (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) _

/-- For every integer `t ≥ 2`, any relaxed box solution `(x, y) ∈ evenBoxSolSet t` with
`x ≠ t - 1` shares at least one prime factor with `t`. -/
theorem exists_prime_dvd_of_mem_evenBoxSolSet {t x y : ℕ} (ht : 2 ≤ t)
    (hmem : (x, y) ∈ evenBoxSolSet t) (hx : x ≠ t - 1) :
    ∃ p ∈ t.primeFactors, p ∣ x := by
  rw [mem_evenBoxSolSet_iff (by omega)] at hmem
  rcases hmem with ⟨hx1, hxt, hy1, _, hmul⟩
  by_cases hcop : x.Coprime t
  · exfalso
    have hmul' : x * (x + 1) = t * y := by linarith
    have hdvd : x ∣ t * y := ⟨x + 1, hmul'.symm⟩
    obtain ⟨a, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have haz : a = 0 := by omega
      subst haz
      omega
    have hx_eq : x + 1 = t * a := by nlinarith
    rcases eq_or_lt_of_le ha1 with rfl | ha_gt
    · exact hx (by omega)
    · have ha2 : 2 ≤ a := ha_gt
      nlinarith
  · obtain ⟨p, hp, hpx, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩, hpx⟩

/-- Counterexample at `t = 1` to the unrestricted shared-prime-factor lemma: `(1, 2)` belongs to
`evenBoxSolSet 1` with `1 ≠ 1 - 1`, yet no prime divides `1`. -/
theorem mem_evenBoxSolSet_one_two :
    (1, 2) ∈ evenBoxSolSet 1 ∧ (1 : ℕ) ≠ 1 - 1 ∧ ¬ ∃ p, p.Prime ∧ p ∣ 1 ∧ p ∣ 1 := by
  refine ⟨by simp [evenBoxSolSet_one], by decide, ?_⟩
  rintro ⟨p, hp, hp1, _⟩
  exact hp.not_dvd_one hp1

/-- When `t` is prime, the relaxed box `evenBoxSolSet t` consists strictly of the two trivial
solutions `(t - 1, t - 1)` and `(t, t + 1)`. -/
theorem evenBoxSolSet_of_prime {t : ℕ} (ht : t.Prime) :
    evenBoxSolSet t = {(t - 1, t - 1), (t, t + 1)} := by
  have ht2 : 2 ≤ t := ht.two_le
  ext ⟨x, y⟩
  simp only [mem_evenBoxSolSet_iff ht.pos, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hx1, hxt, hy1, hyt, hmul⟩
    by_cases hx : x = t - 1
    · left
      subst hx
      have hmul' : (t - 1) * t = t * y := by
        cases t with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel] at hmul ⊢
          linarith
      exact ⟨rfl, by nlinarith⟩
    · right
      have hmem : (x, y) ∈ evenBoxSolSet t :=
        (mem_evenBoxSolSet_iff ht.pos).mpr ⟨hx1, hxt, hy1, hyt, hmul⟩
      obtain ⟨p, hp_mem, hpx⟩ := exists_prime_dvd_of_mem_evenBoxSolSet ht2 hmem hx
      rw [ht.primeFactors, Finset.mem_singleton] at hp_mem
      rw [hp_mem] at hpx
      have hxeq : x = t := le_antisymm hxt (Nat.le_of_dvd hx1 hpx)
      subst hxeq
      exact ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      cases t with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    · exact ⟨by omega, le_rfl, by omega, le_rfl, by ring⟩

/-- When `t` is prime, there are exactly `2` solutions in `evenBoxSolSet t`. -/
theorem evenBoxPartitions_of_prime {t : ℕ} (ht : t.Prime) :
    evenBoxPartitions t = 2 := by
  have ht2 : 2 ≤ t := ht.two_le
  rw [evenBoxPartitions, evenBoxSolSet_of_prime ht, Finset.card_pair]
  intro h
  injection h with h1 _
  omega

/-- For any prime `p` and positive exponent `n`, `evenBoxPartitions (p ^ n)` equals `2`, realized
by the two residue classes `x = p ^ n - 1` and `x = p ^ n`. -/
theorem evenBoxPartitions_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    evenBoxPartitions (p ^ n) = 2 := by
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have hpn_ge_two : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow hn.ne' p)
  rw [evenBoxPartitions_eq_card_dvd hpn_pos]
  have hset : ((Finset.Icc 1 (p ^ n)).filter fun x ↦ p ^ n ∣ x ^ 2 + x) = {p ^ n - 1, p ^ n} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hxle⟩, hdvd⟩
      have hfac : x ^ 2 + x = x * (x + 1) := by ring
      rw [hfac] at hdvd
      by_cases hpx : p ∣ x
      · right
        have hnot : ¬ p ∣ x + 1 := fun hp1 ↦ hp.not_dvd_one ((Nat.dvd_add_right hpx).mp hp1)
        have hcop : (p ^ n).Coprime (x + 1) := (hp.coprime_iff_not_dvd.mpr hnot).pow_left n
        have hdvd_x : p ^ n ∣ x := hcop.dvd_of_dvd_mul_right hdvd
        exact le_antisymm hxle (Nat.le_of_dvd hx1 hdvd_x)
      · left
        have hcop : (p ^ n).Coprime x := (hp.coprime_iff_not_dvd.mpr hpx).pow_left n
        obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hdvd
        have hk1 : k = 1 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · omega
          · by_contra hk_ne
            have hk2 : 2 ≤ k := by omega
            nlinarith
        subst hk1
        rw [mul_one] at hk
        exact Nat.eq_sub_of_add_eq hk
    · rintro (rfl | rfl)
      · refine ⟨⟨by omega, by omega⟩, p ^ n - 1, ?_⟩
        obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by omega⟩
        rw [hm]
        simp only [Nat.add_sub_cancel]
        ring
      · exact ⟨⟨by omega, le_rfl⟩, p ^ n + 1, by ring⟩
  rw [hset, Finset.card_pair]
  omega

/-- For any prime `p` and positive exponent `n`, `p ^ n` has the same number of relaxed box
solutions as `p`. -/
theorem evenBoxPartitions_prime_pow_eq {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    evenBoxPartitions (p ^ n) = evenBoxPartitions p := by
  rw [evenBoxPartitions_prime_pow hp hn, evenBoxPartitions_of_prime hp]

/-! ### Closed-form evaluation via `ω(t)` and concrete sub-sum benchmarks -/

/-- For every positive integer `t`, the number of relaxed box solutions equals `2 ^ ω(t)`, where
`ω(t)` (`ArithmeticFunction.cardDistinctFactors t`) is the number of distinct prime factors of
`t`. -/
theorem evenBoxPartitions_eq_two_pow_omega {t : ℕ} (ht : 0 < t) :
    evenBoxPartitions t = 2 ^ ω t := by
  rw [evenBoxPartitions_eq_prod_primeFactors ht]
  have hcongr : ∀ p ∈ t.primeFactors, evenBoxPartitions (p ^ t.factorization p) = 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hexp : 0 < t.factorization p := hp_prime.factorization_pos_of_dvd ht.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    exact evenBoxPartitions_prime_pow hp_prime hexp
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- Every integer `t ≥ 2` has at least one prime factor, so `2 ≤ 2 ^ ω(t)`. -/
theorem two_le_two_pow_omega {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ 2 ^ ω t := by
  have hpos : 0 < ω t := ArithmeticFunction.cardDistinctFactors_pos.mpr ht
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ ω t := Nat.pow_le_pow_right (by norm_num) hpos

/-- Closed-form identity over `ℤ` for `t ≥ 2`: the number of even-numerator fraction partitions
satisfies `(evenFracPartitions t : ℤ) = 2 ^ ω(t) - 2`. -/
theorem evenFracPartitions_int_eq {t : ℕ} (ht : 2 ≤ t) :
    (evenFracPartitions t : ℤ) = (2 : ℤ) ^ ω t - 2 := by
  have hbox := evenBoxPartitions_eq_evenFracPartitions_add_two ht
  have homega := evenBoxPartitions_eq_two_pow_omega (by omega : 0 < t)
  have heq : evenFracPartitions t + 2 = 2 ^ ω t := hbox.symm.trans homega
  have hcast : ((evenFracPartitions t + 2 : ℕ) : ℤ) = ((2 ^ ω t : ℕ) : ℤ) :=
    congr_arg Nat.cast heq
  push_cast at hcast
  linarith

/-- Closed-form identity in `ℕ` for `t ≥ 2`: the number of even-numerator fraction partitions
satisfies `evenFracPartitions t = 2 ^ ω(t) - 2` (with `2 ≤ 2 ^ ω(t)` guaranteed by
`two_le_two_pow_omega`). -/
theorem evenFracPartitions_eq {t : ℕ} (ht : 2 ≤ t) :
    evenFracPartitions t = 2 ^ ω t - 2 := by
  have hbox := evenBoxPartitions_eq_evenFracPartitions_add_two ht
  have homega := evenBoxPartitions_eq_two_pow_omega (by omega : 0 < t)
  omega

/-- For `t ≥ 2`, there are zero strict even-numerator fraction partitions of `t` if and only if `t`
is a prime power. -/
theorem evenFracPartitions_eq_zero_iff_isPrimePow {t : ℕ} (ht : 2 ≤ t) :
    evenFracPartitions t = 0 ↔ IsPrimePow t := by
  rw [evenFracPartitions_eq ht, ← ArithmeticFunction.cardDistinctFactors_eq_one_iff]
  have hpos : 0 < ω t := ArithmeticFunction.cardDistinctFactors_pos.mpr ht
  constructor
  · intro hzero
    by_contra hne
    have hge2 : 2 ≤ ω t := by omega
    have hpow : 4 ≤ 2 ^ ω t := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ω t := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  · intro hone
    rw [hone]
    rfl

/-- Counterexample at `t = 1` over `ℤ`: `evenFracPartitions 1 = 0`, whereas `2 ^ ω(1) - 2 = -1`. -/
theorem evenFracPartitions_one_int_ne :
    (evenFracPartitions 1 : ℤ) ≠ (2 : ℤ) ^ ω 1 - 2 := by
  rw [evenFracPartitions_one, ArithmeticFunction.cardDistinctFactors_one]
  norm_num

/-- For `t = 6`, the strict solution set is `{(2, 1), (3, 2)}`, corresponding to `6 = 2/1 + 4/1`
and `6 = 2/2 + 4/2 + 6/2`. -/
theorem evenFracSolSet_six : evenFracSolSet 6 = {(2, 1), (3, 2)} := by
  ext ⟨x, y⟩
  simp only [mem_evenFracSolSet_iff_mul, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hyx, hx6, hmul⟩
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- For `t = 6`, `evenFracPartitions 6 = 2 = 2 ^ ω(6) - 2`. -/
theorem evenFracPartitions_six : evenFracPartitions 6 = 2 := by
  simp [evenFracPartitions, evenFracSolSet_six]

/-- The fraction series `6 = 2/2 + 4/2 + 6/2` gives `(3, 2) ∈ evenFracSolSet 6`. -/
theorem mem_evenFracSolSet_six_three_two : (3, 2) ∈ evenFracSolSet 6 := by
  simp [evenFracSolSet_six]

/-- For `t = 10`, the strict solution set is `{(4, 2), (5, 3)}`, corresponding to
`10 = 2/2 + 4/2 + 6/2 + 8/2` and `10 = 2/3 + 4/3 + 6/3 + 8/3 + 10/3`. -/
theorem evenFracSolSet_ten : evenFracSolSet 10 = {(4, 2), (5, 3)} := by
  ext ⟨x, y⟩
  simp only [mem_evenFracSolSet_iff_mul, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hyx, hx10, hmul⟩
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- For `t = 10`, `evenFracPartitions 10 = 2 = 2 ^ ω(10) - 2`. -/
theorem evenFracPartitions_ten : evenFracPartitions 10 = 2 := by
  simp [evenFracPartitions, evenFracSolSet_ten]

/-- For `t = 14`, the strict solution set is `{(6, 3), (7, 4)}`. -/
theorem evenFracSolSet_fourteen : evenFracSolSet 14 = {(6, 3), (7, 4)} := by
  ext ⟨x, y⟩
  simp only [mem_evenFracSolSet_iff_mul, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hyx, hx14, hmul⟩
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- The seven-term series `14 = 2/4 + 4/4 + ... + 14/4` gives `(7, 4) ∈ evenFracSolSet 14`. -/
theorem mem_evenFracSolSet_fourteen_seven_four : (7, 4) ∈ evenFracSolSet 14 := by
  simp [evenFracSolSet_fourteen]

/-- Predicate asserting that `k` can be represented as the sum of a subcollection of fractions from
the series `2 / y, 4 / y, ..., 2x / y` with positive denominator `y`. -/
def IsEvenFracSubSum (x y k : ℕ) : Prop :=
  0 < y ∧ ∃ s ∈ (Finset.Icc (1 : ℕ) x).powerset,
    ∑ n ∈ s, ((2 * (n : ℚ)) / (y : ℚ)) = (k : ℚ)

/-- Unfolding equation for `IsEvenFracSubSum`. -/
theorem isEvenFracSubSum_def (x y k : ℕ) :
    IsEvenFracSubSum x y k ↔
      0 < y ∧ ∃ s ∈ (Finset.Icc (1 : ℕ) x).powerset,
        ∑ n ∈ s, ((2 * (n : ℚ)) / (y : ℚ)) = (k : ℚ) := by
  rfl

@[simp, grind =]
theorem isEvenFracSubSum_iff_mul {x y k : ℕ} :
    IsEvenFracSubSum x y k ↔
      0 < y ∧ ∃ s ⊆ Finset.Icc 1 x, ∑ n ∈ s, 2 * n = k * y := by
  rw [isEvenFracSubSum_def]
  constructor
  · rintro ⟨hy, s, hs, hsum⟩
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hmul : (∑ n ∈ s, ((2 * (n : ℚ)) / (y : ℚ))) * (y : ℚ) = (k : ℚ) * (y : ℚ) :=
      congr_arg (· * (y : ℚ)) hsum
    rw [Finset.sum_mul] at hmul
    have hterm : ∀ n ∈ s, ((2 * (n : ℚ)) / (y : ℚ)) * (y : ℚ) = ((2 * n : ℕ) : ℚ) := by
      intro n _
      rw [div_mul_cancel₀ _ hy0, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← Nat.cast_mul] at hmul
    exact ⟨hy, s, Finset.mem_powerset.mp hs, Nat.cast_injective hmul⟩
  · rintro ⟨hy, s, hs, hmul⟩
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    refine ⟨hy, s, Finset.mem_powerset.mpr hs, mul_right_cancel₀ hy0 ?_⟩
    rw [Finset.sum_mul]
    have hterm : ∀ n ∈ s, ((2 * (n : ℚ)) / (y : ℚ)) * (y : ℚ) = ((2 * n : ℕ) : ℚ) := by
      intro n _
      rw [div_mul_cancel₀ _ hy0, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← Nat.cast_mul]
    exact congr_arg Nat.cast hmul

/-- Computable decidability instance for `IsEvenFracSubSum`. -/
instance instDecidableIsEvenFracSubSum (x y k : ℕ) : Decidable (IsEvenFracSubSum x y k) :=
  decidable_of_iff
    (0 < y ∧ ∃ s ∈ (Finset.Icc (1 : ℕ) x).powerset, ∑ n ∈ s, 2 * n = k * y)
    (by
      rw [isEvenFracSubSum_iff_mul]
      simp only [Finset.mem_powerset])

/-- Parity obstruction: whenever the common denominator `y` is odd, every integer `k` representable
as a sub-sum of `2 / y, 4 / y, ..., 2x / y` must be even. -/
theorem even_of_isEvenFracSubSum_of_odd {x y k : ℕ} (hy : Odd y)
    (h : IsEvenFracSubSum x y k) : Even k := by
  rw [isEvenFracSubSum_iff_mul] at h
  rcases h with ⟨_, s, _, hsum⟩
  rw [← Finset.mul_sum] at hsum
  have hdvd : 2 ∣ k * y := ⟨∑ n ∈ s, n, hsum.symm⟩
  have hnot2 : ¬ 2 ∣ y := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hy
  have hcop : Nat.Coprime 2 y := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
  exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_right hdvd)

/-- Every integer `k ∈ {1, 2, 3, 4, 5}` is a sub-sum of the series `6 = 2/2 + 4/2 + 6/2`. -/
theorem isEvenFracSubSum_three_two_of_mem_Ioo {k : ℕ} (hk : k ∈ Finset.Ioo 0 6) :
    IsEvenFracSubSum 3 2 k := by
  rcases Finset.mem_Ioo.mp hk with ⟨hk0, hk6⟩
  rw [isEvenFracSubSum_iff_mul]
  refine ⟨by norm_num, ?_⟩
  interval_cases k
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{2, 3}, by decide, by decide⟩

/-- Every integer `k ∈ {1, ..., 9}` is a sub-sum of the series `10 = 2/2 + 4/2 + 6/2 + 8/2`. -/
theorem isEvenFracSubSum_four_two_of_mem_Ioo {k : ℕ} (hk : k ∈ Finset.Ioo 0 10) :
    IsEvenFracSubSum 4 2 k := by
  rcases Finset.mem_Ioo.mp hk with ⟨hk0, hk10⟩
  rw [isEvenFracSubSum_iff_mul]
  refine ⟨by norm_num, ?_⟩
  interval_cases k
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{1, 4}, by decide, by decide⟩
  · exact ⟨{2, 4}, by decide, by decide⟩
  · exact ⟨{3, 4}, by decide, by decide⟩
  · exact ⟨{1, 3, 4}, by decide, by decide⟩
  · exact ⟨{2, 3, 4}, by decide, by decide⟩

/-- No odd integer `k` is a sub-sum of the series `10 = 2/3 + 4/3 + 6/3 + 8/3 + 10/3`. -/
theorem not_isEvenFracSubSum_five_three_of_odd {k : ℕ} (hk : Odd k) :
    ¬ IsEvenFracSubSum 5 3 k := by
  intro hsub
  have heven : Even k := even_of_isEvenFracSubSum_of_odd ⟨1, rfl⟩ hsub
  exact (Nat.not_even_iff_odd.mpr hk) heven

/-- In particular, `k = 1` cannot be formed as a sub-sum of `2/3, 4/3, 6/3, 8/3, 10/3`, confirming
that not every solution series in `evenFracSolSet t` partitions into all integers `0 < k < t`. -/
theorem not_isEvenFracSubSum_five_three_one :
    ¬ IsEvenFracSubSum 5 3 1 :=
  not_isEvenFracSubSum_five_three_of_odd odd_one

/-- Among integers `0 < k < 10`, the sub-sums of `10 = 2/3 + 4/3 + 6/3 + 8/3 + 10/3` are precisely
the even integers `{2, 4, 6, 8}`. -/
theorem filter_isEvenFracSubSum_five_three :
    ((Finset.Ioo 0 10).filter fun k ↦ IsEvenFracSubSum 5 3 k) = {2, 4, 6, 8} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hk0, hk10⟩, hsub⟩
    have heven : Even k := even_of_isEvenFracSubSum_of_odd ⟨1, rfl⟩ hsub
    rcases heven with ⟨m, rfl⟩
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by norm_num, by norm_num⟩, isEvenFracSubSum_iff_mul.mpr ⟨by norm_num,
        {3}, by decide, by decide⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, isEvenFracSubSum_iff_mul.mpr ⟨by norm_num,
        {1, 5}, by decide, by decide⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, isEvenFracSubSum_iff_mul.mpr ⟨by norm_num,
        {4, 5}, by decide, by decide⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, isEvenFracSubSum_iff_mul.mpr ⟨by norm_num,
        {3, 4, 5}, by decide, by decide⟩⟩

end Papers.arxiv_2011_14502
