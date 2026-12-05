module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Digits.Lemmas

import Mathlib.Data.List.GetD

/-!
# Balanced Base-$b$ Expansions, Geometric Sums, and Lucas Dichotomy

This module formalizes the arithmetic and combinatorial foundations of Section 4 of Trevor Hyde,
*Euler characteristic of the space of real multivariate irreducible polynomials*
(`arXiv:2011.05572v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2011_05572.IsBalancedBaseExpansion`,
  `Papers.arxiv_2011_05572.HasBalancedBaseExpansion`:
  Balanced base-$b$ exponent sequences of even length and their existence predicate.
* `Papers.arxiv_2011_05572.balancedCoeff`,
  `Papers.arxiv_2011_05572.balancedBaseExpansionOfDigits`:
  Signed coefficient sequence `b_e ∈ {-1, 0, 1}` and canonical construction from digit runs.
* `Papers.arxiv_2011_05572.hasBalancedBaseExpansion_iff_digits`,
  `Papers.arxiv_2011_05572.existsUnique_isBalancedBaseExpansion_of_digits`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_unique`,
  `Papers.arxiv_2011_05572.existsUnique_isBalancedBinaryExpansion`,
  `Papers.arxiv_2011_05572.balancedCoeff_eq_sub_indicator`:
  Characterization and uniqueness of balanced base-$b$ expansions via base-$b$ digits in
  `{0, b - 1}`, plus the binary specialization and difference-of-indicators formula.
* `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_55`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_13`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_1`:
  Explicit balanced binary expansions of `55`, `13`, and `1`.
* `Papers.arxiv_2011_05572.geom_sum_eq_zero_of_pow_eq_one`,
  `Papers.arxiv_2011_05572.geom_sum_eq_geom_sum_mod`,
  `Papers.arxiv_2011_05572.geom_sum_eq_of_modEq`:
  Periodicity of geometric sums `[m]_ζ` modulo `n` at a nontrivial `n`-th root of unity.
* `Papers.arxiv_2011_05572.lucas_choose_modEq`, `Papers.arxiv_2011_05572.IsPComplementary`,
  `Papers.arxiv_2011_05572.choose_add_mod_prime_of_isPComplementary`,
  `Papers.arxiv_2011_05572.choose_add_mod_prime_of_not_isPComplementary`,
  `Papers.arxiv_2011_05572.geom_sum_choose_add_eq_ite`:
  Lucas's congruence modulo a prime `p`, $p$-complementarity, and the dichotomy evaluating
  `[Nat.choose (d + n) n]_ζ` at a nontrivial $p$-th root of unity when `n` has a balanced
  base-$p$ expansion.

## Source correspondence

* Definition 4.1 (`main.tex`, lines 433–440):
  `Papers.arxiv_2011_05572.IsBalancedBaseExpansion`,
  `Papers.arxiv_2011_05572.HasBalancedBaseExpansion`, `Papers.arxiv_2011_05572.balancedCoeff`.
* Lemma 4.2 (`main.tex`, lines 442–445):
  `Papers.arxiv_2011_05572.hasBalancedBaseExpansion_iff_digits`,
  `Papers.arxiv_2011_05572.existsUnique_isBalancedBaseExpansion_of_digits`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_unique`.
* Examples 1.2, 1.3, and 4.3 (`main.tex`, lines 125–129, 148, 469–474):
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_13`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_1`,
  `Papers.arxiv_2011_05572.isBalancedBaseExpansion_two_55`,
  `Papers.arxiv_2011_05572.existsUnique_isBalancedBinaryExpansion`.
* Lemma 4.5 (`main.tex`, lines 493–496): `Papers.arxiv_2011_05572.geom_sum_eq_of_modEq`,
  `Papers.arxiv_2011_05572.geom_sum_eq_geom_sum_mod`.
* Lemma 4.6 (`main.tex`, lines 517–528): `Papers.arxiv_2011_05572.lucas_choose_modEq`,
  `Papers.arxiv_2011_05572.lucas_choose_modEq_of_digits_length_le`.
* $p$-complementarity and Lucas dichotomy (`main.tex`, lines 554–597):
  `Papers.arxiv_2011_05572.IsPComplementary`,
  `Papers.arxiv_2011_05572.choose_add_mod_prime_of_isPComplementary`,
  `Papers.arxiv_2011_05572.choose_add_mod_prime_of_not_isPComplementary`,
  `Papers.arxiv_2011_05572.geom_sum_choose_add_eq_ite`.

## Formalization notes

* In Definition 4.1 (`main.tex`, lines 435–439), the exponent indices are written
  `k_1, ..., k_{2m}` in the display on line 437 versus `0 ≤ k_0 < k_1 < ... < k_{2m}` on
  line 439 (which would have odd length `2m + 1`), and line 435 states `n ≥ 1` while Lemma 4.2
  (line 444) applies to `n ≥ 0`. Here we use 0-based indices `0 ≤ k_0 < k_1 < ... < k_{2m - 1}`
  of even length `2m` (with the empty sequence `[]` representing `n = 0`), matching the paper's
  examples and proofs.
-/

@[expose] public section

namespace Papers.arxiv_2011_05572

/-! ### 1. Balanced base-$b$ expansions and coefficient functions -/

/-- A strictly increasing list `k` of natural numbers of even length is a balanced base-`b`
exponent sequence for `n` if `(n : ℤ) = ∑ i : Fin k.length, (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ k[i]`,
i.e. `n = b ^ k_{2m - 1} - b ^ k_{2m - 2} + ⋯ + b ^ k_1 - b ^ k_0`. -/
def IsBalancedBaseExpansion (b n : ℕ) (k : List ℕ) : Prop :=
  Even k.length ∧ k.Pairwise (· < ·) ∧
    (n : ℤ) = ∑ i : Fin k.length, (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ k[i]

/-- Definitional unfolding of `IsBalancedBaseExpansion`. -/
theorem isBalancedBaseExpansion_def {b n : ℕ} {k : List ℕ} :
    IsBalancedBaseExpansion b n k ↔
      Even k.length ∧ k.Pairwise (· < ·) ∧
        (n : ℤ) = ∑ i : Fin k.length, (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ k[i] :=
  Iff.rfl

/-- A natural number `n` has a balanced base-`b` expansion if there exists a strictly increasing
even-length sequence `k` satisfying `IsBalancedBaseExpansion b n k`. -/
def HasBalancedBaseExpansion (b n : ℕ) : Prop :=
  ∃ k : List ℕ, IsBalancedBaseExpansion b n k

/-- Definitional unfolding of `HasBalancedBaseExpansion`. -/
theorem hasBalancedBaseExpansion_def {b n : ℕ} :
    HasBalancedBaseExpansion b n ↔ ∃ k : List ℕ, IsBalancedBaseExpansion b n k :=
  Iff.rfl

/-- The signed coefficient of `b ^ e` associated to an exponent sequence `k`. When `k` is
strictly increasing, `balancedCoeff k e` is `(-1) ^ (i + 1)` if `k[i] = e`, and `0` otherwise. -/
def balancedCoeff (k : List ℕ) (e : ℕ) : ℤ :=
  ∑ i : Fin k.length, if k[i] = e then (-1 : ℤ) ^ (i.1 + 1) else 0

/-- Definitional unfolding of `balancedCoeff`. -/
theorem balancedCoeff_def (k : List ℕ) (e : ℕ) :
    balancedCoeff k e = ∑ i : Fin k.length, if k[i] = e then (-1 : ℤ) ^ (i.1 + 1) else 0 :=
  rfl

@[simp, grind =]
theorem balancedCoeff_nil (e : ℕ) : balancedCoeff [] e = 0 := by
  simp [balancedCoeff_def]

/-- The empty list is a balanced base-`b` expansion of `0` for every base `b`. -/
theorem isBalancedBaseExpansion_nil (b : ℕ) : IsBalancedBaseExpansion b 0 [] := by
  simp [isBalancedBaseExpansion_def]

/-- `0` has a balanced base-`b` expansion for every base `b`. -/
theorem hasBalancedBaseExpansion_zero (b : ℕ) : HasBalancedBaseExpansion b 0 :=
  ⟨[], isBalancedBaseExpansion_nil b⟩

/-- If `e` does not appear in `k`, then `balancedCoeff k e = 0`. -/
theorem balancedCoeff_eq_zero_of_not_mem {k : List ℕ} {e : ℕ} (he : e ∉ k) :
    balancedCoeff k e = 0 := by
  rw [balancedCoeff_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : k[i] ≠ e := fun h ↦ he (h ▸ List.getElem_mem i.isLt)
  rw [ite_eq_right]
  exact fun h ↦ absurd h hne

/-- For a strictly increasing list `k`, `balancedCoeff k k[i] = (-1 : ℤ) ^ (i.1 + 1)`. -/
theorem balancedCoeff_get {k : List ℕ} (hk : k.Pairwise (· < ·)) (i : Fin k.length) :
    balancedCoeff k k[i] = (-1 : ℤ) ^ (i.1 + 1) := by
  rw [balancedCoeff_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : k[j] ≠ k[i] := fun h ↦ by
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · exact absurd h (ne_of_lt ((List.pairwise_iff_getElem.mp hk) j.1 i.1 j.isLt i.isLt hlt))
      · exact hj (Fin.ext heq)
      · exact absurd h.symm
          (ne_of_lt ((List.pairwise_iff_getElem.mp hk) i.1 j.1 i.isLt j.isLt hgt))
    rw [ite_eq_right]
    exact fun h ↦ absurd h hne
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When `k` is strictly increasing, every `balancedCoeff k e` lies in `{-1, 0, 1}`. -/
theorem balancedCoeff_eq_neg_one_or_zero_or_one {k : List ℕ} (hk : k.Pairwise (· < ·)) (e : ℕ) :
    balancedCoeff k e = -1 ∨ balancedCoeff k e = 0 ∨ balancedCoeff k e = 1 := by
  by_cases he : e ∈ k
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hget : balancedCoeff k k[i] = (-1 : ℤ) ^ (i + 1) := balancedCoeff_get hk ⟨i, hi⟩
    rw [hget]
    rcases Nat.even_or_odd i with hpar | hpar
    · exact Or.inl hpar.add_one.neg_one_pow
    · exact Or.inr (Or.inr hpar.add_one.neg_one_pow)
  · exact Or.inr (Or.inl (balancedCoeff_eq_zero_of_not_mem he))

/-- For a strictly increasing list `k`, `balancedCoeff k e ≠ 0` if and only if `e ∈ k`. -/
theorem balancedCoeff_ne_zero_iff_mem {k : List ℕ} (hk : k.Pairwise (· < ·)) (e : ℕ) :
    balancedCoeff k e ≠ 0 ↔ e ∈ k := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (balancedCoeff_eq_zero_of_not_mem hnot), fun he ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hget : balancedCoeff k k[i] = (-1 : ℤ) ^ (i + 1) := balancedCoeff_get hk ⟨i, hi⟩
  rw [hget]
  exact pow_ne_zero _ (by norm_num)

/-- Summation of `balancedCoeff k e * (b : ℤ) ^ e` over `Finset.range l` when all elements of `k`
are strictly less than `l`. -/
theorem sum_range_balancedCoeff_mul_pow_eq (b : ℕ) {k : List ℕ} {l : ℕ}
    (hl : ∀ x ∈ k, x < l) :
    ∑ e ∈ Finset.range l, balancedCoeff k e * (b : ℤ) ^ e =
      ∑ i : Fin k.length, (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ k[i] := by
  simp_rw [balancedCoeff_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : k[i] ∈ Finset.range l := Finset.mem_range.mpr (hl k[i] (List.getElem_mem i.isLt))
  rw [Finset.sum_eq_single k[i]]
  · simp
  · intro e _ he
    have hne : k[i] ≠ e := Ne.symm he
    rw [ite_eq_right]
    · exact zero_mul _
    · exact fun h ↦ absurd h hne
  · intro hk; exact absurd hmem hk

/-- If `IsBalancedBaseExpansion b n k` and every element of `k` is less than `l`, then
`∑ e ∈ Finset.range l, balancedCoeff k e * (b : ℤ) ^ e = n`. -/
theorem sum_range_balancedCoeff_mul_pow {b n : ℕ} {k : List ℕ} (hk : IsBalancedBaseExpansion b n k)
    {l : ℕ} (hl : ∀ x ∈ k, x < l) :
    ∑ e ∈ Finset.range l, balancedCoeff k e * (b : ℤ) ^ e = (n : ℤ) := by
  rw [sum_range_balancedCoeff_mul_pow_eq b hl, ← hk.2.2]

/-- Infinite-support sum formula `∑ᶠ e, balancedCoeff k e * (b : ℤ) ^ e = n` for a balanced
base-`b` expansion `k` of `n`. -/
theorem finsum_balancedCoeff_mul_pow {b n : ℕ} {k : List ℕ} (hk : IsBalancedBaseExpansion b n k) :
    ∑ᶠ e : ℕ, balancedCoeff k e * (b : ℤ) ^ e = (n : ℤ) := by
  let l : ℕ := k.sum + 1
  have hl : ∀ x ∈ k, x < l := fun x hx ↦ Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  have hsupp : Function.support (fun e ↦ balancedCoeff k e * (b : ℤ) ^ e) ⊆ Finset.range l := by
    intro e he
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at he
    have hek : e ∈ k := by_contra fun hnot ↦ he.1 (balancedCoeff_eq_zero_of_not_mem hnot)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hl e hek))
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_range_balancedCoeff_mul_pow hk hl]

/-! ### 2. Canonical construction and Lemma 4.2 -/

/-- Canonical candidate balanced base-`b` exponent sequence of `n`, formed by the transition
indices where the boolean condition `(n / b ^ e) % b = b - 1` changes. -/
def balancedBaseExpansionOfDigits (b n : ℕ) : List ℕ :=
  (List.range ((Nat.digits b n).length + 1)).filter fun e ↦
    decide (0 < e ∧ (n / b ^ (e - 1)) % b = b - 1) != decide ((n / b ^ e) % b = b - 1)

/-- Definitional unfolding of `balancedBaseExpansionOfDigits`. -/
theorem balancedBaseExpansionOfDigits_def (b n : ℕ) :
    balancedBaseExpansionOfDigits b n =
      (List.range ((Nat.digits b n).length + 1)).filter fun e ↦
        decide (0 < e ∧ (n / b ^ (e - 1)) % b = b - 1) != decide ((n / b ^ e) % b = b - 1) :=
  rfl

@[simp, grind =]
theorem balancedBaseExpansionOfDigits_zero {b : ℕ} (hb : 2 ≤ b) :
    balancedBaseExpansionOfDigits b 0 = [] := by
  rw [balancedBaseExpansionOfDigits_def, Nat.digits_zero, List.length_nil]
  have hb1 : 0 ≠ b - 1 := by lia
  simp [List.range_succ, hb1]

/-- For `b ≥ 2`, every base-`b` digit of `n` lies in `{0, b - 1}` if and only if
`(n / b ^ e) % b` equals `0` or `b - 1` for every `e : ℕ`. -/
theorem forall_digits_eq_zero_or_sub_one_iff {b n : ℕ} (hb : 2 ≤ b) :
    (∀ d ∈ Nat.digits b n, d = 0 ∨ d = b - 1) ↔
      ∀ e : ℕ, (n / b ^ e) % b = 0 ∨ (n / b ^ e) % b = b - 1 := by
  refine ⟨fun h e ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [← Nat.getD_digits n e hb]
    by_cases he : e < (Nat.digits b n).length
    · rw [List.getD_eq_getElem _ _ he]; exact h _ (List.getElem_mem he)
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.mp he))
  · obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [← List.getD_eq_getElem _ 0 he, Nat.getD_digits n e hb]
    exact h e

private lemma ofDigits_eq_sum_range_getD (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b L = ∑ e ∈ Finset.range L.length, L.getD e 0 * b ^ e := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp_rw [mul_left_comm b _ (b ^ _), ← pow_succ']
    simp [add_comm]

private def transitionList (f : ℕ → Bool) (m : ℕ) : List ℕ :=
  (List.range m).filter fun e ↦ (if 0 < e then f (e - 1) else false) != f e

private lemma transitionList_spec (f : ℕ → Bool) (m : ℕ) :
    (Even (transitionList f m).length ↔ (if 0 < m then f (m - 1) else false) = false) ∧
      ∀ i : Fin (transitionList f m).length,
        (if 0 < (transitionList f m)[i] then f ((transitionList f m)[i] - 1) else false) =
          decide (Odd i.1) ∧
          f (transitionList f m)[i] = decide (Even i.1) := by
  induction m with
  | zero => simp [transitionList]
  | succ m ih =>
    let p : Bool := if 0 < m then f (m - 1) else false
    have ih_len : Even (transitionList f m).length ↔ p = false := by
      simpa [p] using ih.1
    by_cases hne : (p != f m) = true
    · have hp_ne : ((if 0 < m then f (m - 1) else false) != f m) = true := hne
      have hstep : transitionList f (m + 1) = transitionList f m ++ [m] := by
        rw [transitionList, List.range_succ, List.filter_append,
          List.filter_cons_of_pos (by simpa using hp_ne), List.filter_nil, transitionList]
      have hlen : (transitionList f (m + 1)).length = (transitionList f m).length + 1 := by
        simp [hstep]
      have heven : Even (transitionList f (m + 1)).length ↔ f m = false := by
        rw [hlen, Nat.even_add_one, ih_len]
        cases h1 : p <;> cases h2 : f m <;> simp_all
      refine ⟨by simpa using heven, fun i ↦ ?_⟩
      by_cases hi : i.1 < (transitionList f m).length
      · have hget : (transitionList f (m + 1))[i] = (transitionList f m)[i.1] := by
          simp [hstep, List.getElem_append_left hi]
        simpa [hget] using ih.2 ⟨i.1, hi⟩
      · have hieq : i.1 = (transitionList f m).length := by lia
        have hget : (transitionList f (m + 1))[i] = m := by simp [hstep, hieq]
        rw [hget]
        change p = decide (Odd i.1) ∧ f m = decide (Even i.1)
        rcases Nat.even_or_odd i.1 with hpar | hpar
        · have hp : p = false := ih_len.mp (hieq ▸ hpar)
          have hfm : f m = true := by cases h2 : f m <;> simp_all
          simp [hp, hfm, hpar, Nat.not_odd_iff_even.mpr hpar]
        · have hp : p = true := by
            have hnot : ¬ p = false := mt ih_len.mpr (hieq ▸ Nat.not_even_iff_odd.mpr hpar)
            cases h1 : p <;> simp_all
          have hfm : f m = false := by cases h2 : f m <;> simp_all
          simp [hp, hfm, hpar, Nat.not_even_iff_odd.mpr hpar]
    · have heq : p = f m := by cases h1 : p <;> cases h2 : f m <;> simp_all
      have hp_eq : ((if 0 < m then f (m - 1) else false) != f m) = false := by
        cases h : (p != f m) <;> simp_all [p]
      have hlist : transitionList f (m + 1) = transitionList f m := by
        rw [transitionList, List.range_succ, List.filter_append,
          List.filter_cons_of_neg (by simpa using hp_eq), List.filter_nil, List.append_nil,
          transitionList]
      refine ⟨?_, fun i ↦ ?_⟩
      · have : Even (transitionList f (m + 1)).length ↔ p = false := by simpa [hlist] using ih_len
        simpa [heq] using this
      · have hi' : i.1 < (transitionList f m).length := hlist ▸ i.isLt
        have hget : (transitionList f (m + 1))[i] = (transitionList f m)[i.1] := by simp [hlist]
        simpa [hget] using ih.2 ⟨i.1, hi'⟩

/-- If every base-`b` digit of `n` lies in `{0, b - 1}`, then `balancedBaseExpansionOfDigits b n`
is a balanced base-`b` expansion of `n`. -/
theorem isBalancedBaseExpansion_balancedBaseExpansionOfDigits {b n : ℕ} (hb : 2 ≤ b)
    (h : ∀ d ∈ Nat.digits b n, d = 0 ∨ d = b - 1) :
    IsBalancedBaseExpansion b n (balancedBaseExpansionOfDigits b n) := by
  let f : ℕ → Bool := fun e ↦ decide ((n / b ^ e) % b = b - 1)
  let L : ℕ := (Nat.digits b n).length
  have hk_eq : balancedBaseExpansionOfDigits b n = transitionList f (L + 1) := by
    rw [balancedBaseExpansionOfDigits_def, transitionList]
    exact List.filter_congr fun e _ ↦ by cases e <;> simp [f]
  have hfL : f L = false := by
    have hdiv : n / b ^ L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (by lia))
    have hne : 0 % b ≠ b - 1 := by rw [Nat.zero_mod]; lia
    simpa [f, hdiv] using hne
  have hspec := transitionList_spec f (L + 1)
  have hpair : (transitionList f (L + 1)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  let c : ℕ → ℤ := fun e ↦
    (if 0 < e ∧ f (e - 1) = true then (1 : ℤ) else 0) - (if f e = true then (1 : ℤ) else 0)
  have hterm : ∀ i : Fin (transitionList f (L + 1)).length,
      (-1 : ℤ) ^ (i.1 + 1) = c (transitionList f (L + 1))[i] := fun i ↦ by
    obtain ⟨h1, h2⟩ := hspec.2 i
    dsimp only [Fin.getElem_fin] at h1 h2 ⊢
    rcases Nat.even_or_odd i.1 with hpar | hpar
    · have h0 : ¬ (0 < (transitionList f (L + 1))[i.1] ∧
          f ((transitionList f (L + 1))[i.1] - 1) = true) := fun ⟨hp, ht⟩ ↦ by
        simp [Nat.not_odd_iff_even.mpr hpar, hp, ht] at h1
      have hft : f (transitionList f (L + 1))[i.1] = true := by simpa [hpar] using h2
      simp [c, h0, hft, hpar.add_one.neg_one_pow]
    · have hp : 0 < (transitionList f (L + 1))[i.1] ∧
          f ((transitionList f (L + 1))[i.1] - 1) = true := by
        simp only [hpar, decide_true] at h1
        split_ifs at h1 with hpos
        exact ⟨hpos, h1⟩
      have hff : f (transitionList f (L + 1))[i.1] = false := by
        simpa [Nat.not_even_iff_odd.mpr hpar] using h2
      simp [c, hp, hff, hpar.add_one.neg_one_pow]
  have hsum_list : (∑ i : Fin (transitionList f (L + 1)).length,
        (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ (transitionList f (L + 1))[i]) =
      ∑ e ∈ Finset.range (L + 1), c e * (b : ℤ) ^ e := by
    have hsub : (transitionList f (L + 1)).toFinset ⊆ Finset.range (L + 1) := fun e he ↦ by
      rw [List.mem_toFinset, transitionList, List.mem_filter, List.mem_range] at he
      exact Finset.mem_range.mpr he.1
    have hzero : ∀ e ∈ Finset.range (L + 1),
        e ∉ (transitionList f (L + 1)).toFinset → c e * (b : ℤ) ^ e = 0 := fun e he hnot ↦ by
      rw [List.mem_toFinset, transitionList, List.mem_filter, List.mem_range, not_and] at hnot
      have hfalse := hnot (Finset.mem_range.mp he)
      by_cases hpos : 0 < e <;> cases hfe : f e <;> simp_all [c]
    calc
      ∑ i : Fin (transitionList f (L + 1)).length,
          (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ (transitionList f (L + 1))[i]
        = ∑ i : Fin (transitionList f (L + 1)).length,
            c (transitionList f (L + 1))[i] * (b : ℤ) ^ (transitionList f (L + 1))[i] :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
      _ = ∑ e ∈ (transitionList f (L + 1)).toFinset, c e * (b : ℤ) ^ e := by
          refine Finset.sum_bij (fun i _ ↦ (transitionList f (L + 1))[i])
            (fun i _ ↦ List.mem_toFinset.mpr (List.getElem_mem i.isLt))
            (fun i₁ _ i₂ _ heq ↦ Fin.ext (hpair.nodup.getElem_inj_iff.mp heq))
            (fun e he ↦ by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
              exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ e ∈ Finset.range (L + 1), c e * (b : ℤ) ^ e := Finset.sum_subset hsub hzero
  have hdigits_nat : n = ∑ e ∈ Finset.range L, (if f e = true then b - 1 else 0) * b ^ e := by
    rw [(Nat.ofDigits_digits b n).symm.trans (ofDigits_eq_sum_range_getD b (Nat.digits b n))]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heL : e < L := Finset.mem_range.mp he
    rw [List.getD_eq_getElem _ _ heL]
    have hmod : (n / b ^ e) % b = (Nat.digits b n)[e] := by
      rw [← List.getD_eq_getElem _ 0 heL, Nat.getD_digits n e hb]
    rcases h _ (List.getElem_mem heL) with h0 | hb1
    · have hnot : f e ≠ true := by simp [f, hmod, h0]; lia
      simp [h0, hnot]
    · simp [hb1, show f e = true by simp [f, hmod, hb1]]
  have hsum_c : ∑ e ∈ Finset.range (L + 1), c e * (b : ℤ) ^ e = (n : ℤ) := by
    have h1 : (∑ e ∈ Finset.range (L + 1),
        (if 0 < e ∧ f (e - 1) = true then (1 : ℤ) else 0) * (b : ℤ) ^ e) =
        ∑ e ∈ Finset.range L, (if f e = true then (1 : ℤ) else 0) * (b : ℤ) ^ (e + 1) := by
      rw [Finset.sum_range_succ']; simp
    have h2 : (∑ e ∈ Finset.range (L + 1), (if f e = true then (1 : ℤ) else 0) * (b : ℤ) ^ e) =
        ∑ e ∈ Finset.range L, (if f e = true then (1 : ℤ) else 0) * (b : ℤ) ^ e := by
      rw [Finset.sum_range_succ]; simp [hfL]
    simp_rw [c, sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hcast : (n : ℤ) =
        ∑ e ∈ Finset.range L, (if f e = true then ((b : ℤ) - 1) else 0) * (b : ℤ) ^ e := by
      have := congrArg (Nat.cast : ℕ → ℤ) hdigits_nat
      simpa only [Nat.cast_sum, Nat.cast_mul, apply_ite (Nat.cast : ℕ → ℤ),
        Nat.cast_zero, Nat.cast_pow, Nat.cast_sub (by lia : 1 ≤ b), Nat.cast_one] using this
    rw [hcast]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases hfe : f e <;> simp [pow_succ'] ; ring
  refine ⟨hk_eq ▸ hspec.1.mpr (by simp [hfL]), hk_eq ▸ hpair, ?_⟩
  rw [hk_eq]
  exact (hsum_list.trans hsum_c).symm

private def runSet (k : List ℕ) : Finset ℕ :=
  (Finset.range (k.length / 2)).biUnion fun j ↦ Finset.Ico (k.getD (2 * j) 0) (k.getD (2 * j + 1) 0)

private lemma mem_runSet_iff {k : List ℕ} (hk_even : Even k.length) (u : ℕ) :
    u ∈ runSet k ↔
      ∃ j : ℕ, ∃ _ : 2 * j + 1 < k.length, k[2 * j] ≤ u ∧ u < k[2 * j + 1] := by
  have hlen : k.length = 2 * (k.length / 2) := (Nat.two_mul_div_two_of_even hk_even).symm
  simp only [runSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  refine ⟨fun ⟨j, hj, hu⟩ ↦ ?_, fun ⟨j, hj1, hu⟩ ↦ ⟨j, by lia, ?_⟩⟩
  · have hj1 : 2 * j + 1 < k.length := by lia
    rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ hj1] at hu
    exact ⟨j, hj1, hu⟩
  · rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ hj1]
    exact hu

private lemma pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact absurd ((hm y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hm x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with rfl | hx
        · rfl
        · rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with rfl | hy
          · rfl
          · exact absurd (List.rel_of_pairwise_cons h₁ hy)
              (lt_asymm (List.rel_of_pairwise_cons h₂ hx))
      subst hxy
      refine congrArg (x :: ·) (ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 ?_)
      intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hne : z ≠ x := ne_of_gt (List.rel_of_pairwise_cons h₁ hz)
        exact (List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
      · have hne : z ≠ x := ne_of_gt (List.rel_of_pairwise_cons h₂ hz)
        exact (List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne

private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma balanced_runSet_spec {b n : ℕ} {k : List ℕ} (hb : 2 ≤ b)
    (hk : IsBalancedBaseExpansion b n k) (e : ℕ) :
    (n / b ^ e) % b = if e ∈ runSet k then b - 1 else 0 := by
  let m : ℕ := k.length / 2
  have hlen : k.length = 2 * m := (Nat.two_mul_div_two_of_even hk.1).symm
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ)
      (fun j ↦ Finset.Ico (k.getD (2 * j) 0) (k.getD (2 * j + 1) 0)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ico, List.getD_eq_getElem _ _ (by lia),
      List.getD_eq_getElem _ _ (by lia)] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (List.pairwise_iff_getElem.mp hk.2.1) (2 * j₁ + 1) (2 * j₂) (by lia) (by lia) (by lia)
      lia
    · have := (List.pairwise_iff_getElem.mp hk.2.1) (2 * j₂ + 1) (2 * j₁) (by lia) (by lia) (by lia)
      lia
  let f_ext : ℕ → ℤ := fun i ↦
    if hi : i < k.length then (-1 : ℤ) ^ (i + 1) * (b : ℤ) ^ k[i] else 0
  have hsum_int : (n : ℤ) = ∑ u ∈ runSet k, ((b : ℤ) - 1) * (b : ℤ) ^ u := by
    calc
      (n : ℤ) = ∑ i : Fin k.length, (-1 : ℤ) ^ (i.1 + 1) * (b : ℤ) ^ k[i] := hk.2.2
      _ = ∑ i : Fin k.length, f_ext i.1 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [f_ext, i.isLt]
      _ = ∑ i ∈ Finset.range (2 * m), f_ext i := by rw [Fin.sum_univ_eq_sum_range, hlen]
      _ = ∑ j ∈ Finset.range m, (f_ext (2 * j) + f_ext (2 * j + 1)) := sum_range_two_mul m f_ext
      _ = ∑ j ∈ Finset.range m,
          ((b : ℤ) ^ k.getD (2 * j + 1) 0 - (b : ℤ) ^ k.getD (2 * j) 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hj0 : 2 * j < k.length := by lia
          have hj1 : 2 * j + 1 < k.length := by lia
          have hpar0 : Odd (2 * j + 1) := ⟨j, by ring⟩
          have hpar1 : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
          have hf0 : f_ext (2 * j) = (-1 : ℤ) ^ (2 * j + 1) * (b : ℤ) ^ k[2 * j] := by
            simp [f_ext, hj0]
          have hf1 : f_ext (2 * j + 1) = (-1 : ℤ) ^ (2 * j + 1 + 1) * (b : ℤ) ^ k[2 * j + 1] := by
            simp [f_ext, hj1]
          rw [hf0, hf1, List.getD_eq_getElem _ _ hj0, List.getD_eq_getElem _ _ hj1,
            hpar0.neg_one_pow, hpar1.neg_one_pow]
          ring
      _ = ∑ j ∈ Finset.range m,
          ∑ u ∈ Finset.Ico (k.getD (2 * j) 0) (k.getD (2 * j + 1) 0),
            ((b : ℤ) - 1) * (b : ℤ) ^ u := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hle : k.getD (2 * j) 0 ≤ k.getD (2 * j + 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
            exact ((List.pairwise_iff_getElem.mp hk.2.1) (2 * j) (2 * j + 1)
              (by lia) (by lia) (by lia)).le
          rw [← Finset.mul_sum, mul_comm ((b : ℤ) - 1), geom_sum_Ico_mul (b : ℤ) hle]
      _ = ∑ u ∈ runSet k, ((b : ℤ) - 1) * (b : ℤ) ^ u := (Finset.sum_biUnion hdisj).symm
  have hsum_nat : n = ∑ u ∈ runSet k, (b - 1) * b ^ u := by
    zify [show 1 ≤ b by lia]; exact hsum_int
  let L : ℕ := max (e + 1) ((runSet k).sup id + 1)
  have hSL : ∀ x ∈ runSet k, x < L := fun x hx ↦
    lt_of_le_of_lt (Finset.le_sup (f := id) hx)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  let D : List ℕ := (List.range L).map fun i ↦ if i ∈ runSet k then b - 1 else 0
  have hD_lt : ∀ d ∈ D, d < b := fun d hd ↦ by
    rw [List.mem_map] at hd; obtain ⟨i, _, rfl⟩ := hd; split_ifs <;> lia
  have hof : Nat.ofDigits b D = n := by
    rw [ofDigits_eq_sum_range_getD, hsum_nat]
    have hD_len : D.length = L := by simp [D]
    rw [hD_len]
    have hrange : ∑ i ∈ Finset.range L, D.getD i 0 * b ^ i =
        ∑ i ∈ Finset.range L, (if i ∈ runSet k then (b - 1) * b ^ i else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [List.getD_eq_getElem _ _ (by simpa [hD_len] using Finset.mem_range.mp hi)]
      simp only [D, List.getElem_map, List.getElem_range]
      split_ifs <;> ring
    rw [hrange, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact hSL i
  have heL : e < L := lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_left _ _)
  have hdiv : n / b ^ e = Nat.ofDigits b (D.drop e) := by
    rw [← hof]; exact Nat.ofDigits_div_pow_eq_ofDigits_drop e (by lia) D hD_lt
  rw [hdiv, Nat.ofDigits_mod_eq_head!, List.drop_eq_getElem_cons (by simpa [D] using heL)]
  simp only [List.head!_cons, D, List.getElem_map, List.getElem_range]
  split_ifs
  · exact Nat.mod_eq_of_lt (by lia)
  · exact Nat.zero_mod b

private lemma balancedCoeff_eq_sub_runSet {k : List ℕ} (hk_even : Even k.length)
    (hk_pair : k.Pairwise (· < ·)) (e : ℕ) :
    balancedCoeff k e =
      (if 0 < e ∧ e - 1 ∈ runSet k then (1 : ℤ) else 0) -
        (if e ∈ runSet k then (1 : ℤ) else 0) := by
  have hmem_S := mem_runSet_iff hk_even
  have hk_get_lt : ∀ {a b : ℕ} (ha : a < k.length) (hb : b < k.length), a < b → k[a] < k[b] :=
    fun ha hb hab ↦ (List.pairwise_iff_getElem.mp hk_pair) _ _ ha hb hab
  have hk_get_le : ∀ {a b : ℕ} (ha : a < k.length) (hb : b < k.length), a ≤ b → k[a] ≤ k[b] :=
    fun ha hb hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hk_get_lt ha hb hlt).le
  by_cases he : e ∈ k
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have hget : balancedCoeff k k[idx] = (-1 : ℤ) ^ (idx + 1) :=
      balancedCoeff_get hk_pair ⟨idx, hidx⟩
    rw [hget]
    rcases Nat.even_or_odd idx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj1 : 2 * j + 1 < k.length := by obtain ⟨m, hm⟩ := hk_even; lia
      have hin : k[j + j] ∈ runSet k := (hmem_S _).mpr
        ⟨j, hj1, by simp [two_mul], hk_get_lt hidx hj1 (by lia)⟩
      have hnot_prev : ¬ (0 < k[j + j] ∧ k[j + j] - 1 ∈ runSet k) := fun ⟨_, hprev⟩ ↦ by
        obtain ⟨j', hj', _, hhi⟩ := (hmem_S _).mp hprev
        have hj_lt : 2 * j' < j + j := by
          by_contra hge
          have := hk_get_le hidx (by lia) (not_lt.mp hge)
          lia
        have := hk_get_lt hj' hidx (by lia)
        lia
      have hodd : Odd (j + j + 1) := ⟨j, by ring⟩
      simp [hin, hnot_prev, hodd.neg_one_pow]
    · have hj1 : 2 * j + 1 < k.length := hidx
      have hprev : 0 < k[2 * j + 1] ∧ k[2 * j + 1] - 1 ∈ runSet k := by
        have hlt := hk_get_lt (by lia) hj1 (by lia : 2 * j < 2 * j + 1)
        exact ⟨by lia, (hmem_S _).mpr ⟨j, hj1, by lia, by lia⟩⟩
      have hnot_in : k[2 * j + 1] ∉ runSet k := fun hin ↦ by
        obtain ⟨j', hj', hlo, hhi⟩ := (hmem_S _).mp hin
        rcases lt_or_ge (2 * j + 1) (2 * j') with hlt' | hge'
        · have := hk_get_lt hj1 (by lia) hlt'; lia
        · have := hk_get_le hj' hj1 (by lia : 2 * j' + 1 ≤ 2 * j + 1); lia
      have heven : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      simp [hprev, hnot_in, heven.neg_one_pow]
  · rw [balancedCoeff_eq_zero_of_not_mem he]
    by_cases hin : e ∈ runSet k
    · obtain ⟨j, hj, hlo, _⟩ := (hmem_S e).mp hin
      have hlt : k[2 * j] < e := lt_of_le_of_ne hlo fun h ↦ he (h ▸ List.getElem_mem (by lia))
      have hprev : 0 < e ∧ e - 1 ∈ runSet k :=
        ⟨by lia, (hmem_S (e - 1)).mpr ⟨j, hj, by lia, by lia⟩⟩
      simp [hin, hprev]
    · have hnot_prev : ¬ (0 < e ∧ e - 1 ∈ runSet k) := fun ⟨_, hprev⟩ ↦ by
        obtain ⟨j, hj, _, _⟩ := (hmem_S (e - 1)).mp hprev
        have heq : e = k[2 * j + 1] := by_contra fun hne ↦
          hin ((hmem_S e).mpr ⟨j, hj, by lia, lt_of_le_of_ne (by lia) hne⟩)
        exact he (heq ▸ List.getElem_mem hj)
      simp [hin, hnot_prev]

/-- Difference-of-indicators formula for `balancedCoeff`: if `k` is a balanced base-`b`
expansion of `n` (`b ≥ 2`), then for every `e : ℕ`,
`balancedCoeff k e = (if 0 < e ∧ (n / b ^ (e - 1)) % b = b - 1 then 1 else 0) -
  (if (n / b ^ e) % b = b - 1 then 1 else 0)`. -/
theorem balancedCoeff_eq_sub_indicator {b n : ℕ} (hb : 2 ≤ b) {k : List ℕ}
    (hk : IsBalancedBaseExpansion b n k) (e : ℕ) :
    balancedCoeff k e =
      (if 0 < e ∧ (n / b ^ (e - 1)) % b = b - 1 then (1 : ℤ) else 0) -
        (if (n / b ^ e) % b = b - 1 then (1 : ℤ) else 0) := by
  have hb1 : b - 1 ≠ 0 := by lia
  have he_S : ∀ u : ℕ, ((n / b ^ u) % b = b - 1) ↔ u ∈ runSet k := fun u ↦ by
    rw [balanced_runSet_spec hb hk u]
    split_ifs with h <;> simp [h, hb1.symm]
  simp_rw [he_S]
  exact balancedCoeff_eq_sub_runSet hk.1 hk.2.1 e

/-- Specialization of `balancedCoeff_eq_sub_indicator` at `e = 0`. -/
theorem balancedCoeff_zero_eq {b n : ℕ} (hb : 2 ≤ b) {k : List ℕ}
    (hk : IsBalancedBaseExpansion b n k) :
    balancedCoeff k 0 = if n % b = b - 1 then -1 else 0 := by
  rw [balancedCoeff_eq_sub_indicator hb hk 0]
  simp only [lt_self_iff_false, false_and, ↓reduceIte, pow_zero, Nat.div_one, zero_sub]
  split_ifs <;> rfl

/-- Uniqueness of balanced base-`b` expansions (`b ≥ 2`): any balanced base-`b` expansion of `n`
equals `balancedBaseExpansionOfDigits b n`. -/
theorem isBalancedBaseExpansion_eq_balancedBaseExpansionOfDigits {b n : ℕ} (hb : 2 ≤ b)
    {k : List ℕ} (hk : IsBalancedBaseExpansion b n k) :
    k = balancedBaseExpansionOfDigits b n := by
  refine pairwise_lt_eq_of_mem_iff hk.2.1 (List.pairwise_lt_range.filter _) fun e ↦ ?_
  have hmem_k : e ∈ k ↔
      (decide (0 < e ∧ (n / b ^ (e - 1)) % b = b - 1) !=
        decide ((n / b ^ e) % b = b - 1)) = true := by
    rw [← balancedCoeff_ne_zero_iff_mem hk.2.1 e, balancedCoeff_eq_sub_indicator hb hk e]
    by_cases h1 : 0 < e ∧ (n / b ^ (e - 1)) % b = b - 1 <;>
      by_cases h2 : (n / b ^ e) % b = b - 1 <;> simp [h1, h2]
  rw [hmem_k, balancedBaseExpansionOfDigits_def, List.mem_filter, List.mem_range]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have hlt_pow : n < b ^ (Nat.digits b n).length := Nat.lt_base_pow_length_digits (by lia)
  have hb1 : 0 ≠ b - 1 := by lia
  by_contra hge
  have h1 : (n / b ^ (e - 1)) % b = 0 := by
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by lia) (by lia)))]
    exact Nat.zero_mod b
  have h2 : (n / b ^ e) % b = 0 := by
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by lia) (by lia)))]
    exact Nat.zero_mod b
  simp [h1, h2, hb1] at h

/-- **Uniqueness of balanced base-`b` expansions** (Lemma 4.2, second part): for `b ≥ 2`, a
natural number `n` has at most one balanced base-`b` expansion. -/
theorem isBalancedBaseExpansion_unique {b n : ℕ} (hb : 2 ≤ b) {k₁ k₂ : List ℕ}
    (h₁ : IsBalancedBaseExpansion b n k₁) (h₂ : IsBalancedBaseExpansion b n k₂) :
    k₁ = k₂ :=
  (isBalancedBaseExpansion_eq_balancedBaseExpansionOfDigits hb h₁).trans
    (isBalancedBaseExpansion_eq_balancedBaseExpansionOfDigits hb h₂).symm

/-- **Lemma 4.2** (`lem balanced`): for `b ≥ 2`, `n` has a balanced base-`b` expansion if and
only if every base-`b` digit of `n` is `0` or `b - 1`. -/
theorem hasBalancedBaseExpansion_iff_digits {b n : ℕ} (hb : 2 ≤ b) :
    HasBalancedBaseExpansion b n ↔ ∀ d ∈ Nat.digits b n, d = 0 ∨ d = b - 1 := by
  refine ⟨fun ⟨k, hk⟩ ↦ (forall_digits_eq_zero_or_sub_one_iff hb).mpr fun e ↦ ?_,
    fun h ↦ ⟨balancedBaseExpansionOfDigits b n,
      isBalancedBaseExpansion_balancedBaseExpansionOfDigits hb h⟩⟩
  rw [balanced_runSet_spec hb hk e]
  split_ifs <;> simp

/-- Existence and uniqueness of the balanced base-`b` expansion when all base-`b` digits of `n`
lie in `{0, b - 1}`. -/
theorem existsUnique_isBalancedBaseExpansion_of_digits {b n : ℕ} (hb : 2 ≤ b)
    (h : ∀ d ∈ Nat.digits b n, d = 0 ∨ d = b - 1) :
    ∃! k : List ℕ, IsBalancedBaseExpansion b n k :=
  ⟨balancedBaseExpansionOfDigits b n,
    isBalancedBaseExpansion_balancedBaseExpansionOfDigits hb h,
    fun _ hk ↦ isBalancedBaseExpansion_eq_balancedBaseExpansionOfDigits hb hk⟩

/-- Every natural number `n` has a unique balanced binary (`b = 2`) expansion. -/
theorem existsUnique_isBalancedBinaryExpansion (n : ℕ) :
    ∃! k : List ℕ, IsBalancedBaseExpansion 2 n k :=
  existsUnique_isBalancedBaseExpansion_of_digits (by norm_num) fun d hd ↦ by
    have hlt : d < 2 := Nat.digits_lt_base (by norm_num) hd
    lia

/-! ### 3. Examples (`n = 55`, `n = 13`, `n = 1`) -/

/-- Example (Section 4): the balanced binary expansion of `55` is `2^6 - 2^4 + 2^3 - 1`. -/
theorem isBalancedBaseExpansion_two_55 : IsBalancedBaseExpansion 2 55 [0, 3, 4, 6] :=
  ⟨by decide, by decide, by simp [Fin.sum_univ_four]⟩

/-- Example (Introduction): the balanced binary expansion of `13` is `2^4 - 2^2 + 2^1 - 1`. -/
theorem isBalancedBaseExpansion_two_13 : IsBalancedBaseExpansion 2 13 [0, 1, 2, 4] :=
  ⟨by decide, by decide, by simp [Fin.sum_univ_four]⟩

/-- Example (Introduction): the balanced binary expansion of `1` is `2 - 1`. -/
theorem isBalancedBaseExpansion_two_1 : IsBalancedBaseExpansion 2 1 [0, 1] :=
  ⟨by decide, by decide, by simp [Fin.sum_univ_two]⟩

/-! ### 4. Periodicity of geometric sums at roots of unity (Lemma 4.5) -/

/-- If `ζ` is a nontrivial `n`-th root of unity in a domain (`ζ ^ n = 1` and `ζ ≠ 1`), then the
geometric sum `∑ i ∈ Finset.range n, ζ ^ i` vanishes. -/
theorem geom_sum_eq_zero_of_pow_eq_one {A : Type*} [Ring A] [IsDomain A] {n : ℕ} {ζ : A}
    (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1) : ∑ i ∈ Finset.range n, ζ ^ i = 0 := by
  have hmul : (∑ i ∈ Finset.range n, ζ ^ i) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζn, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ1)

/-- **Lemma 4.5** (`lem qint`, remainder form): if `ζ ^ n = 1` and `ζ ≠ 1` in a domain `A`,
then `∑ i ∈ Finset.range m, ζ ^ i = ∑ i ∈ Finset.range (m % n), ζ ^ i`. -/
theorem geom_sum_eq_geom_sum_mod {A : Type*} [Ring A] [IsDomain A] {n : ℕ} {ζ : A}
    (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, ζ ^ i = ∑ i ∈ Finset.range (m % n), ζ ^ i := by
  have hmul : (∑ i ∈ Finset.range m, ζ ^ i) * (ζ - 1) =
      (∑ i ∈ Finset.range (m % n), ζ ^ i) * (ζ - 1) := by
    rw [geom_sum_mul, geom_sum_mul]
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζn, one_pow, one_mul]
  exact mul_right_cancel₀ (sub_ne_zero.mpr hζ1) hmul

/-- **Lemma 4.5** (`lem qint`): if `ζ ^ n = 1` and `ζ ≠ 1` in a domain `A`, then
`∑ i ∈ Finset.range m₁, ζ ^ i = ∑ i ∈ Finset.range m₂, ζ ^ i` whenever `m₁ ≡ m₂ [MOD n]`. -/
theorem geom_sum_eq_of_modEq {A : Type*} [Ring A] [IsDomain A] {n m₁ m₂ : ℕ} {ζ : A}
    (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1) (hm : m₁ ≡ m₂ [MOD n]) :
    ∑ i ∈ Finset.range m₁, ζ ^ i = ∑ i ∈ Finset.range m₂, ζ ^ i := by
  rw [geom_sum_eq_geom_sum_mod hζn hζ1 m₁, geom_sum_eq_geom_sum_mod hζn hζ1 m₂, hm]

/-! ### 5. Lucas's theorem and the $p$-complementarity dichotomy -/

/-- **Lemma 4.6** (`lem Lucas`): for a prime `p` and `m, n < p ^ k`,
`Nat.choose m n` is congruent modulo `p` to the product of the digitwise binomial coefficients
`∏ i ∈ Finset.range k, Nat.choose ((m / p ^ i) % p) ((n / p ^ i) % p)`. -/
theorem lucas_choose_modEq {p : ℕ} [Fact p.Prime] {m n k : ℕ} (hm : m < p ^ k) (hn : n < p ^ k) :
    Nat.choose m n ≡ ∏ i ∈ Finset.range k, Nat.choose ((m / p ^ i) % p) ((n / p ^ i) % p) [MOD p] :=
  Choose.choose_modEq_prod_range_choose_nat hm hn

/-- Variant of `lucas_choose_modEq` taking digit-length bounds `(Nat.digits p m).length ≤ k` and
`(Nat.digits p n).length ≤ k`. -/
theorem lucas_choose_modEq_of_digits_length_le {p : ℕ} [Fact p.Prime] {m n k : ℕ}
    (hm : (Nat.digits p m).length ≤ k) (hn : (Nat.digits p n).length ≤ k) :
    Nat.choose m n ≡ ∏ i ∈ Finset.range k, Nat.choose ((m / p ^ i) % p) ((n / p ^ i) % p) [MOD p] :=
  have hp : p.Prime := Fact.out
  lucas_choose_modEq
    ((Nat.digits_length_le_iff hp.one_lt m).mp hm)
    ((Nat.digits_length_le_iff hp.one_lt n).mp hn)

/-- Two natural numbers `d` and `n` are *$p$-complementary* if at every base-`p` place `i`,
at least one of their base-`p` digits `(d / p ^ i) % p` and `(n / p ^ i) % p` is `0`. -/
def IsPComplementary (p d n : ℕ) : Prop :=
  ∀ i : ℕ, (d / p ^ i) % p = 0 ∨ (n / p ^ i) % p = 0

/-- Definitional unfolding of `IsPComplementary`. -/
theorem isPComplementary_def {p d n : ℕ} :
    IsPComplementary p d n ↔ ∀ i : ℕ, (d / p ^ i) % p = 0 ∨ (n / p ^ i) % p = 0 :=
  Iff.rfl

private lemma div_pow_add_eq_add_of_forall_lt {p d n : ℕ} (hp : 0 < p) :
    ∀ i : ℕ, (∀ j < i, (d / p ^ j) % p + (n / p ^ j) % p < p) →
      (d + n) / p ^ i = d / p ^ i + n / p ^ i
  | 0, _ => by simp
  | m + 1, h => by
    have ih := div_pow_add_eq_add_of_forall_lt hp m fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ih]
    have hlt := h m (Nat.lt_succ_self m)
    have hdd := Nat.div_add_mod (d / p ^ m) p
    have hdn := Nat.div_add_mod (n / p ^ m) p
    have hmul_distrib : p * (d / p ^ m / p) + p * (n / p ^ m / p) =
        p * (d / p ^ m / p + n / p ^ m / p) := by ring
    have hrewrite : d / p ^ m + n / p ^ m =
        ((d / p ^ m) % p + (n / p ^ m) % p) + p * (d / p ^ m / p + n / p ^ m / p) := by
      omega
    rw [hrewrite, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]

/-- If `d` and `n` are $p$-complementary (`p` prime), then `Nat.choose (d + n) n ≡ 1 [MOD p]`. -/
theorem choose_add_mod_prime_of_isPComplementary {p d n : ℕ} [Fact p.Prime]
    (h : IsPComplementary p d n) : Nat.choose (d + n) n ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  have hlt_sum : ∀ j : ℕ, (d / p ^ j) % p + (n / p ^ j) % p < p := fun j ↦ by
    rcases h j with hd0 | hn0
    · rw [hd0, zero_add]; exact Nat.mod_lt _ hp.pos
    · rw [hn0, add_zero]; exact Nat.mod_lt _ hp.pos
  have hdiv : ∀ i : ℕ, (d + n) / p ^ i = d / p ^ i + n / p ^ i :=
    fun i ↦ div_pow_add_eq_add_of_forall_lt hp.pos i fun j _ ↦ hlt_sum j
  let k : ℕ := max (Nat.digits p (d + n)).length (Nat.digits p n).length
  have hluc := lucas_choose_modEq
    ((Nat.digits_length_le_iff hp.one_lt (d + n)).mp (le_max_left _ _))
    ((Nat.digits_length_le_iff hp.one_lt n).mp (le_max_right _ _))
  have hprod : ∏ i ∈ Finset.range k,
      Nat.choose (((d + n) / p ^ i) % p) ((n / p ^ i) % p) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hdiv i, Nat.add_mod_of_add_mod_lt (by simpa [Nat.mod_mod] using hlt_sum i)]
    rcases h i with hd0 | hn0
    · rw [hd0, zero_add, Nat.choose_self]
    · rw [hn0, add_zero, Nat.choose_zero_right]
  rwa [hprod] at hluc

/-- If `p` is prime, `n` has a balanced base-`p` expansion, and `d` and `n` are not
$p$-complementary, then `Nat.choose (d + n) n ≡ 0 [MOD p]`. -/
theorem choose_add_mod_prime_of_not_isPComplementary {p d n : ℕ} [Fact p.Prime]
    (hbal : HasBalancedBaseExpansion p n) (hnot : ¬ IsPComplementary p d n) :
    Nat.choose (d + n) n ≡ 0 [MOD p] := by
  classical
  have hp : p.Prime := Fact.out
  have hdigits_n : ∀ i : ℕ, (n / p ^ i) % p = 0 ∨ (n / p ^ i) % p = p - 1 :=
    (forall_digits_eq_zero_or_sub_one_iff hp.two_le).mp
      ((hasBalancedBaseExpansion_iff_digits hp.two_le).mp hbal)
  have hex : ∃ i : ℕ, (d / p ^ i) % p ≠ 0 ∧ (n / p ^ i) % p ≠ 0 := by
    simpa [isPComplementary_def, not_or] using hnot
  let i₀ : ℕ := Nat.find hex
  have hi₀_spec : (d / p ^ i₀) % p ≠ 0 ∧ (n / p ^ i₀) % p ≠ 0 := Nat.find_spec hex
  have hi₀_min : ∀ j < i₀, (d / p ^ j) % p = 0 ∨ (n / p ^ j) % p = 0 := fun j hj ↦ by
    have := Nat.find_min hex hj; tauto
  have hdiv_i₀ : (d + n) / p ^ i₀ = d / p ^ i₀ + n / p ^ i₀ := by
    refine div_pow_add_eq_add_of_forall_lt hp.pos i₀ fun j hj ↦ ?_
    rcases hi₀_min j hj with hd0 | hn0
    · rw [hd0, zero_add]; exact Nat.mod_lt _ hp.pos
    · rw [hn0, add_zero]; exact Nat.mod_lt _ hp.pos
  have hn_digit : (n / p ^ i₀) % p = p - 1 := (hdigits_n i₀).resolve_left hi₀_spec.2
  have hd_pos : 1 ≤ (d / p ^ i₀) % p := Nat.pos_of_ne_zero hi₀_spec.1
  have hd_lt : (d / p ^ i₀) % p < p := Nat.mod_lt _ hp.pos
  have hsum_mod : ((d + n) / p ^ i₀) % p = (d / p ^ i₀) % p - 1 := by
    rw [hdiv_i₀, Nat.add_mod, hn_digit]
    have h1 : (d / p ^ i₀) % p + (p - 1) = p + ((d / p ^ i₀) % p - 1) := by omega
    rw [h1, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hchoose_zero : Nat.choose (((d + n) / p ^ i₀) % p) ((n / p ^ i₀) % p) = 0 := by
    rw [hsum_mod, hn_digit]
    exact Nat.choose_eq_zero_of_lt (by omega)
  let k : ℕ := max (i₀ + 1) (max (Nat.digits p (d + n)).length (Nat.digits p n).length)
  have hk_i₀ : i₀ ∈ Finset.range k :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have h1 : d + n < p ^ k := (Nat.digits_length_le_iff hp.one_lt (d + n)).mp
    (le_trans (le_max_left _ _) (le_max_right (i₀ + 1) _))
  have h2 : n < p ^ k := (Nat.digits_length_le_iff hp.one_lt n).mp
    (le_trans (le_max_right _ _) (le_max_right (i₀ + 1) _))
  have hluc := lucas_choose_modEq h1 h2
  have hprod_zero :
      ∏ i ∈ Finset.range k, Nat.choose (((d + n) / p ^ i) % p) ((n / p ^ i) % p) = 0 :=
    Finset.prod_eq_zero hk_i₀ hchoose_zero
  rwa [hprod_zero] at hluc

/-- Evaluation of `[Nat.choose (d + n) n]_ζ` at a nontrivial `p`-th root of unity `ζ` when `n`
has a balanced base-`p` expansion: it equals `1` if `d` and `n` are $p$-complementary, and `0`
otherwise. -/
theorem geom_sum_choose_add_eq_ite {A : Type*} [Ring A] [IsDomain A] {p d n : ℕ}
    [Fact p.Prime] {ζ : A} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1)
    (hbal : HasBalancedBaseExpansion p n) :
    ∑ i ∈ Finset.range (Nat.choose (d + n) n), ζ ^ i =
      @ite A (IsPComplementary p d n) (Classical.propDecidable _) (1 : A) 0 := by
  classical
  by_cases hcomp : IsPComplementary p d n
  · simp only [hcomp, ↓reduceIte]
    rw [geom_sum_eq_of_modEq hζp hζ1 (choose_add_mod_prime_of_isPComplementary hcomp), geom_sum_one]
  · simp only [hcomp, ↓reduceIte]
    rw [geom_sum_eq_of_modEq hζp hζ1 (choose_add_mod_prime_of_not_isPComplementary hbal hcomp),
      geom_sum_zero]

end Papers.arxiv_2011_05572
