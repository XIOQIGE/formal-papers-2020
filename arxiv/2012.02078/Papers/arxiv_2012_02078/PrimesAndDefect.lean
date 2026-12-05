/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Aled Walker, "Extremal problems
   for GCDs", arXiv:2012.02078, https://arxiv.org/abs/2012.02078, DOI:
   https://doi.org/10.1017/s0963548321000092. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.PrimeSupport
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Prime Support, Valuation Defect, Defect Counting, and Elimination of Minimal Counterexamples

This module develops the arithmetic, combinatorial, and valuation-defect infrastructure for
Green and Walker's extremal GCD theorem:

* finite prime supports `Papers.«arxiv-2012.02078».finsetSupportPrimes` and small-prime truncations
  `Papers.«arxiv-2012.02078».smallPrimes` matching `Nat.supportPrimes`, together with filtered pair
  sets `Papers.«arxiv-2012.02078».gcdPairsGe` and `Papers.«arxiv-2012.02078».gcdRatioPairsLe`;
* positive, negative, and total valuation defects `Papers.«arxiv-2012.02078».defectPlus`,
  `Papers.«arxiv-2012.02078».defectMinus`, and `Papers.«arxiv-2012.02078».defect` relative to a
  base `N : ℕ`, with exact $p$-adic factorization formulas, injectivity of
  `(defectPlus N ·, defectMinus N ·)` (and of `defect N ·` on square-free integers when
  `Squarefree N`), and the multiplicative defect identity
  `Papers.«arxiv-2012.02078».defect_mul_defect_mul_gcd_sq`;
* the defect counting bound `Papers.«arxiv-2012.02078».card_defect_le`;
* the graph-averaging degree bound `Papers.«arxiv-2012.02078».card_filter_deg_ge` and the
  elimination step `Papers.«arxiv-2012.02078».not_counterexample` (via the $(0, \infty)$ scale
  versions `Papers.«arxiv-2012.02078».not_counterexample_pos_tight` and
  `Papers.«arxiv-2012.02078».not_counterexample_pos`);
* joint intended-domain non-vacuity witnesses
  (`Papers.«arxiv-2012.02078».not_counterexample_witness`).

## Main declarations

* `Papers.«arxiv-2012.02078».finsetSupportPrimes`, `Papers.«arxiv-2012.02078».smallPrimes`,
  `Papers.«arxiv-2012.02078».gcdPairsGe`, `Papers.«arxiv-2012.02078».gcdRatioPairsLe`
* `Papers.«arxiv-2012.02078».padicValRat_div_nat`
* `Papers.«arxiv-2012.02078».defectPlus`, `Papers.«arxiv-2012.02078».defectMinus`,
  `Papers.«arxiv-2012.02078».defect`
* `Papers.«arxiv-2012.02078».defect_mul_defect_mul_gcd_sq`,
  `Papers.«arxiv-2012.02078».defect_mul_defect_eq_div_gcd_sq`
* `Papers.«arxiv-2012.02078».card_defect_le_sqrt_two_mul`,
  `Papers.«arxiv-2012.02078».card_defect_le`
* `Papers.«arxiv-2012.02078».card_filter_deg_ge`
* `Papers.«arxiv-2012.02078».not_counterexample_pos_tight`,
  `Papers.«arxiv-2012.02078».not_counterexample_pos`,
  `Papers.«arxiv-2012.02078».not_counterexample`
* `Papers.«arxiv-2012.02078».not_counterexample_witness`

## Source correspondence

* `main.tex`:
  - Section 1 (`\mathscr{P}(S)`, `\mathscr{P}_{\sml}(S)`): `finsetSupportPrimes`, `smallPrimes`.
  - Section 4 (Eq. (4.2), Lemma 4.1):
    `defectPlus`, `defectMinus`, `defect`, `defect_mul_defect_eq_div_gcd_sq`, `card_defect_le`,
    `card_filter_deg_ge`.
  - Section 1 & Section 4 (Proposition 1.2 hypothesis / Proposition 1.3): `not_counterexample`,
    `not_counterexample_pos`, `not_counterexample_pos_tight`.

## Formalization notes

None for the results in this module. (See `README.md#formalization-notes` for Lemma 2.1 and
Propositions 1.2 and 3.1.)
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2012_02078

section PrimeSupports

/-- Set of prime numbers dividing at least one element of `S : Finset ℕ`. -/
def finsetSupportPrimes (S : Finset ℕ) : Finset ℕ :=
  S.biUnion Nat.primeFactors

lemma finsetSupportPrimes_def (S : Finset ℕ) :
    finsetSupportPrimes S = S.biUnion Nat.primeFactors := rfl

@[simp, grind =]
lemma mem_finsetSupportPrimes_iff {S : Finset ℕ} {p : ℕ} :
    p ∈ finsetSupportPrimes S ↔ ∃ a ∈ S, p.Prime ∧ p ∣ a ∧ a ≠ 0 := by
  simp [finsetSupportPrimes_def, Nat.mem_primeFactors]

lemma prime_of_mem_finsetSupportPrimes {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ finsetSupportPrimes S) : p.Prime := by
  rw [mem_finsetSupportPrimes_iff] at hp
  rcases hp with ⟨_, _, hpr, _⟩
  exact hpr

lemma coe_finsetSupportPrimes_eq_supportPrimes {S : Finset ℕ} (hS : ∀ a ∈ S, a ≠ 0) :
    (finsetSupportPrimes S : Set ℕ) = Nat.supportPrimes (S : Set ℕ) := by
  ext p
  simp only [Finset.mem_coe, mem_finsetSupportPrimes_iff, Nat.mem_supportPrimes_iff]
  constructor
  · rintro ⟨a, haS, hp, hpa, _⟩; exact ⟨hp, a, haS, hpa⟩
  · rintro ⟨hp, a, haS, hpa⟩; exact ⟨a, haS, hp, hpa, hS a haS⟩

@[simp]
lemma finsetSupportPrimes_empty : finsetSupportPrimes ∅ = ∅ := by simp [finsetSupportPrimes_def]

@[gcongr]
lemma finsetSupportPrimes_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    finsetSupportPrimes S ⊆ finsetSupportPrimes T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hST

/-- Small primes (`≤ p₀`) dividing at least one element of `S : Finset ℕ`. -/
def smallPrimes (p₀ : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (finsetSupportPrimes S).filter (· ≤ p₀)

lemma smallPrimes_def (p₀ : ℕ) (S : Finset ℕ) :
    smallPrimes p₀ S = (finsetSupportPrimes S).filter (· ≤ p₀) := rfl

@[simp, grind =]
lemma mem_smallPrimes_iff {p₀ : ℕ} {S : Finset ℕ} {p : ℕ} :
    p ∈ smallPrimes p₀ S ↔ p ∈ finsetSupportPrimes S ∧ p ≤ p₀ := by
  simp [smallPrimes_def]

@[gcongr]
lemma smallPrimes_mono_set (p₀ : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    smallPrimes p₀ S ⊆ smallPrimes p₀ T :=
  Finset.filter_subset_filter _ (finsetSupportPrimes_mono hST)

/-- Pairs `(a, b) ∈ A ×ˢ B` with `D ≤ gcd(a, b)`. -/
noncomputable def gcdPairsGe (A B : Finset ℕ) (D : ℝ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun ab ↦ D ≤ (Nat.gcd ab.1 ab.2 : ℝ)

lemma gcdPairsGe_def (A B : Finset ℕ) (D : ℝ) :
    gcdPairsGe A B D = (A ×ˢ B).filter fun ab ↦ D ≤ (Nat.gcd ab.1 ab.2 : ℝ) := rfl

@[simp, grind =]
lemma mem_gcdPairsGe_iff {A B : Finset ℕ} {D : ℝ} {ab : ℕ × ℕ} :
    ab ∈ gcdPairsGe A B D ↔ ab.1 ∈ A ∧ ab.2 ∈ B ∧ D ≤ (Nat.gcd ab.1 ab.2 : ℝ) := by
  simp [gcdPairsGe_def, and_assoc]

/-- Pairs `(a, b) ∈ A ×ˢ B` with `a * b / gcd(a, b) ^ 2 ≤ Q`. -/
noncomputable def gcdRatioPairsLe (A B : Finset ℕ) (Q : ℝ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun ab ↦ ((ab.1 : ℝ) * (ab.2 : ℝ)) / (Nat.gcd ab.1 ab.2 : ℝ) ^ 2 ≤ Q

lemma gcdRatioPairsLe_def (A B : Finset ℕ) (Q : ℝ) :
    gcdRatioPairsLe A B Q =
      (A ×ˢ B).filter fun ab ↦ ((ab.1 : ℝ) * (ab.2 : ℝ)) / (Nat.gcd ab.1 ab.2 : ℝ) ^ 2 ≤ Q := rfl

@[simp, grind =]
lemma mem_gcdRatioPairsLe_iff {A B : Finset ℕ} {Q : ℝ} {ab : ℕ × ℕ} :
    ab ∈ gcdRatioPairsLe A B Q ↔
      ab.1 ∈ A ∧ ab.2 ∈ B ∧ ((ab.1 : ℝ) * (ab.2 : ℝ)) / (Nat.gcd ab.1 ab.2 : ℝ) ^ 2 ≤ Q := by
  simp [gcdRatioPairsLe_def, and_assoc]

end PrimeSupports

section ValuationDefect

/-- For prime `p` and nonzero `a, N : ℕ`, the rational $p$-adic valuation `padicValRat p (a / N)`
equals `(a.factorization p : ℤ) - (N.factorization p : ℤ)`. -/
theorem padicValRat_div_nat {p a N : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hN : N ≠ 0) :
    padicValRat p ((a : ℚ) / (N : ℚ)) = (a.factorization p : ℤ) - (N.factorization p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [padicValRat.div haq hNq]
  have hva : padicValRat p (a : ℚ) = (a.factorization p : ℤ) := by
    rw [padicValRat.of_nat, (Nat.factorization_def _ hp).symm]
  have hvN : padicValRat p (N : ℚ) = (N.factorization p : ℤ) := by
    rw [padicValRat.of_nat, (Nat.factorization_def _ hp).symm]
  rw [hva, hvN]

/-- Product of all primes `p` where `v_p(a) > v_p(N)` (matching `a_+` in Green–Walker). -/
def defectPlus (N a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors with N.factorization p < a.factorization p, p

/-- Product of all primes `p` where `v_p(a) < v_p(N)` (matching `a_-` in Green–Walker). -/
def defectMinus (N a : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors with a.factorization p < N.factorization p, p

/-- The defect `a_* = a_+ a_-`, equal to the product of all primes `p` at which
`v_p(a) ≠ v_p(N)`. -/
def defect (N a : ℕ) : ℕ :=
  defectPlus N a * defectMinus N a

lemma defectPlus_def (N a : ℕ) :
    defectPlus N a = ∏ p ∈ a.primeFactors with N.factorization p < a.factorization p, p := rfl

lemma defectMinus_def (N a : ℕ) :
    defectMinus N a = ∏ p ∈ N.primeFactors with a.factorization p < N.factorization p, p := rfl

lemma defect_def (N a : ℕ) :
    defect N a = defectPlus N a * defectMinus N a := rfl

@[simp]
lemma defectPlus_pos (N a : ℕ) : 0 < defectPlus N a := by
  refine Finset.prod_pos fun p hp ↦ ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

@[simp]
lemma defectMinus_pos (N a : ℕ) : 0 < defectMinus N a := by
  refine Finset.prod_pos fun p hp ↦ ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

@[simp]
lemma defect_pos (N a : ℕ) : 0 < defect N a :=
  mul_pos (defectPlus_pos N a) (defectMinus_pos N a)

private lemma prod_filter_primeFactors_factorization (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  have hnz : ∀ p ∈ S, p ≠ 0 := fun p hp ↦ (hS p hp).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := fun p hp ↦ by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Nat.Prime.factorization_self (hS p hp)]
    · by_cases hqp : q.Prime
      · have hndvd : ¬q ∣ p := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hqp (hS p hp)).mp h).symm
        simp only [hpq, ↓reduceIte, Nat.factorization_eq_zero_of_not_dvd hndvd]
      · simp only [hpq, ↓reduceIte, Nat.factorization_eq_zero_of_not_prime p hqp]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceIte]
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ by simp only [hpq, ↓reduceIte])
      (fun h ↦ absurd hq h)]
    simp only [↓reduceIte]
  · simp only [hq, ↓reduceIte]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp only [hpq, ↓reduceIte]

lemma factorization_defectPlus (N a q : ℕ) :
    (defectPlus N a).factorization q =
      if q.Prime ∧ N.factorization q < a.factorization q then 1 else 0 := by
  rw [defectPlus_def, prod_filter_primeFactors_factorization _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1]
  by_cases hcond : q.Prime ∧ N.factorization q < a.factorization q
  · have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, Nat.factorization_zero] at hcond
      exact absurd hcond.2 (Nat.not_lt_zero _)
    have hmem : q ∈ a.primeFactors.filter fun p ↦ N.factorization p < a.factorization p := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hcond.1, hcond.1.dvd_iff_one_le_factorization ha0 |>.mpr (by omega), ha0⟩, hcond.2⟩
    simp only [hcond, hmem, and_self, ↓reduceIte]
  · have hnmem : q ∉ a.primeFactors.filter fun p ↦ N.factorization p < a.factorization p := by
      intro hm
      rw [Finset.mem_filter] at hm
      exact hcond ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩
    simp only [hcond, hnmem, ↓reduceIte]

lemma factorization_defectMinus (N a q : ℕ) :
    (defectMinus N a).factorization q =
      if q.Prime ∧ a.factorization q < N.factorization q then 1 else 0 := by
  rw [defectMinus_def, prod_filter_primeFactors_factorization _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1]
  by_cases hcond : q.Prime ∧ a.factorization q < N.factorization q
  · have hN0 : N ≠ 0 := by
      intro h0
      rw [h0, Nat.factorization_zero] at hcond
      exact absurd hcond.2 (Nat.not_lt_zero _)
    have hmem : q ∈ N.primeFactors.filter fun p ↦ a.factorization p < N.factorization p := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hcond.1, hcond.1.dvd_iff_one_le_factorization hN0 |>.mpr (by omega), hN0⟩, hcond.2⟩
    simp only [hcond, hmem, and_self, ↓reduceIte]
  · have hnmem : q ∉ N.primeFactors.filter fun p ↦ a.factorization p < N.factorization p := by
      intro hm
      rw [Finset.mem_filter] at hm
      exact hcond ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩
    simp only [hcond, hnmem, ↓reduceIte]

lemma factorization_defect (N a q : ℕ) :
    (defect N a).factorization q =
      if q.Prime ∧ a.factorization q ≠ N.factorization q then 1 else 0 := by
  rw [defect_def, Nat.factorization_mul (defectPlus_pos N a).ne' (defectMinus_pos N a).ne',
    Finsupp.coe_add, Pi.add_apply, factorization_defectPlus, factorization_defectMinus]
  by_cases hq : q.Prime
  · simp only [hq, true_and, ne_eq]
    split_ifs <;> omega
  · simp only [hq, false_and, ↓reduceIte]

lemma squarefree_defectPlus (N a : ℕ) : Squarefree (defectPlus N a) := by
  rw [Nat.squarefree_iff_factorization_le_one (defectPlus_pos N a).ne']
  intro q
  rw [factorization_defectPlus]
  split_ifs <;> decide

lemma squarefree_defectMinus (N a : ℕ) : Squarefree (defectMinus N a) := by
  rw [Nat.squarefree_iff_factorization_le_one (defectMinus_pos N a).ne']
  intro q
  rw [factorization_defectMinus]
  split_ifs <;> decide

lemma squarefree_defect (N a : ℕ) : Squarefree (defect N a) := by
  rw [Nat.squarefree_iff_factorization_le_one (defect_pos N a).ne']
  intro q
  rw [factorization_defect]
  split_ifs <;> decide

/-- When `|v_p(a / N)| ≤ 1` for every prime `p`, `a * defectMinus N a = N * defectPlus N a`. -/
theorem mul_defectMinus_eq_mul_defectPlus {N a : ℕ} (ha : a ≠ 0) (hN : N ≠ 0)
    (hval : ∀ p, p.Prime → |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1) :
    a * defectMinus N a = N * defectPlus N a := by
  refine Nat.eq_of_factorization_eq
    (mul_ne_zero ha (defectMinus_pos N a).ne')
    (mul_ne_zero hN (defectPlus_pos N a).ne') fun q ↦ ?_
  rw [Nat.factorization_mul ha (defectMinus_pos N a).ne',
    Nat.factorization_mul hN (defectPlus_pos N a).ne',
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    factorization_defectMinus, factorization_defectPlus]
  by_cases hq : q.Prime
  · have hqbd := hval q hq
    rw [padicValRat_div_nat hq ha hN, abs_le] at hqbd
    simp only [hq, true_and]
    split_ifs <;> omega
  · simp only [hq, false_and, ↓reduceIte, Nat.factorization_eq_zero_of_not_prime _ hq, add_zero]

/-- Knowing `N`, `defectPlus N a`, and `defectMinus N a` uniquely determines positive `a` satisfying
`|v_p(a / N)| ≤ 1` for all primes `p`. -/
theorem eq_of_defectPlus_defectMinus_eq {N a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0)
    (hva : ∀ p, p.Prime → |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1)
    (hvb : ∀ p, p.Prime → |padicValRat p ((b : ℚ) / (N : ℚ))| ≤ 1)
    (hplus : defectPlus N a = defectPlus N b) (hminus : defectMinus N a = defectMinus N b) :
    a = b := by
  have haeq := mul_defectMinus_eq_mul_defectPlus ha hN hva
  have hbeq := mul_defectMinus_eq_mul_defectPlus hb hN hvb
  have hmul : a * defectMinus N a = b * defectMinus N a := by
    calc a * defectMinus N a = N * defectPlus N a := haeq
      _ = N * defectPlus N b := by rw [hplus]
      _ = b * defectMinus N b := hbeq.symm
      _ = b * defectMinus N a := by rw [hminus]
  exact Nat.eq_of_mul_eq_mul_right (defectMinus_pos N a) hmul

/-- When `N` is square-free, the map `a ↦ defect N a` is injective on square-free integers `a`. -/
theorem eq_of_defect_eq_of_squarefree {N a b : ℕ} (hN : Squarefree N)
    (ha : Squarefree a) (hb : Squarefree b) (hdef : defect N a = defect N b) :
    a = b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hNa := (Nat.squarefree_iff_factorization_le_one hN.ne_zero).mp hN
  have haa := (Nat.squarefree_iff_factorization_le_one ha0).mp ha
  have hbb := (Nat.squarefree_iff_factorization_le_one hb0).mp hb
  refine Nat.eq_of_factorization_eq ha0 hb0 fun p ↦ ?_
  by_cases hp : p.Prime
  · have hfac := congrFun (congrArg DFunLike.coe (congrArg Nat.factorization hdef)) p
    rw [factorization_defect, factorization_defect] at hfac
    have hNp := hNa p
    have hap := haa p
    have hbp := hbb p
    simp only [hp, true_and, ne_eq] at hfac
    split_ifs at hfac <;> omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma defect_nat_val_aux {va vb vN : ℕ}
    (h : |(va : ℤ) - vN| + |(vb : ℤ) - vN| ≤ 1) :
    (if va ≠ vN then 1 else 0) + (if vb ≠ vN then 1 else 0) + 2 * min va vb = va + vb := by
  rcases abs_cases ((va : ℤ) - vN) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases abs_cases ((vb : ℤ) - vN) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    split_ifs <;> omega

/-- Multiplicative defect identity: if `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for
all primes `p`, then `defect N a * defect N b * gcd(a, b) ^ 2 = a * b`. -/
theorem defect_mul_defect_mul_gcd_sq {N a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0)
    (hval : ∀ p, p.Prime →
      |padicValRat p ((a : ℚ) / (N : ℚ))| + |padicValRat p ((b : ℚ) / (N : ℚ))| ≤ 1) :
    defect N a * defect N b * (Nat.gcd a b) ^ 2 = a * b := by
  have hgcd0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  refine Nat.eq_of_factorization_eq
    (mul_ne_zero (mul_ne_zero (defect_pos N a).ne' (defect_pos N b).ne') (pow_ne_zero 2 hgcd0))
    (mul_ne_zero ha hb) fun q ↦ ?_
  rw [Nat.factorization_mul (mul_ne_zero (defect_pos N a).ne' (defect_pos N b).ne')
      (pow_ne_zero 2 hgcd0),
    Nat.factorization_mul (defect_pos N a).ne' (defect_pos N b).ne',
    Nat.factorization_pow, Nat.factorization_mul ha hb,
    Nat.factorization_gcd ha hb]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    factorization_defect, Finsupp.inf_apply]
  by_cases hq : q.Prime
  · have hqbd := hval q hq
    rw [padicValRat_div_nat hq ha hN, padicValRat_div_nat hq hb hN] at hqbd
    simp only [hq, true_and, ne_eq]
    exact defect_nat_val_aux hqbd
  · simp only [hq, false_and, ↓reduceIte, Nat.factorization_eq_zero_of_not_prime _ hq,
      min_self, mul_zero, add_zero]

/-- Real division form of the multiplicative defect identity:
`(defect N a : ℝ) * (defect N b : ℝ) = (a : ℝ) * (b : ℝ) / (Nat.gcd a b : ℝ) ^ 2`. -/
theorem defect_mul_defect_eq_div_gcd_sq {N a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0)
    (hval : ∀ p, p.Prime →
      |padicValRat p ((a : ℚ) / (N : ℚ))| + |padicValRat p ((b : ℚ) / (N : ℚ))| ≤ 1) :
    (defect N a : ℝ) * (defect N b : ℝ) = (a : ℝ) * (b : ℝ) / (Nat.gcd a b : ℝ) ^ 2 := by
  have hgcd_pos : (0 : ℝ) < (Nat.gcd a b : ℝ) ^ 2 := by
    positivity [Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)]
  rw [eq_div_iff hgcd_pos.ne']
  exact_mod_cast defect_mul_defect_mul_gcd_sq ha hb hN hval

end ValuationDefect

section CountDefect

/-- Quantitative defect-counting bound: for `A ⊂ [X, 2X]` (`X > 0`, `N > 0`)
whose elements satisfy `|v_p(a / N)| ≤ 1` for all primes `p`, the number of `a ∈ A` with
`defect N a ≤ T` is at most `√2 * T` (`≤ 2 * T`). -/
theorem card_defect_le_sqrt_two_mul {X T : ℝ} {N : ℕ} {A : Finset ℕ}
    (hX : 0 < X) (hT : 0 < T) (hN : N ≠ 0)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hval : ∀ a ∈ A, ∀ p, p.Prime → |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1) :
    ((A.filter fun a ↦ (defect N a : ℝ) ≤ T).card : ℝ) ≤ √2 * T := by
  let S := A.filter fun a ↦ (defect N a : ℝ) ≤ T
  let Kplus : ℕ := Nat.floor (√(2 * X * T / (N : ℝ)))
  let Kminus : ℕ := Nat.floor (√((N : ℝ) * T / X))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let f : ℕ → ℕ × ℕ := fun a ↦ (defectPlus N a, defectMinus N a)
  have hS_inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha0 : a ≠ 0 := by
      have hXa := (hA a ha.1).1
      intro h0; subst h0; simp only [Nat.cast_zero] at hXa; linarith
    have hb0 : b ≠ 0 := by
      have hXb := (hA b hb.1).1
      intro h0; subst h0; simp only [Nat.cast_zero] at hXb; linarith
    exact eq_of_defectPlus_defectMinus_eq ha0 hb0 hN (hval a ha.1) (hval b hb.1)
      (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  have hS_map : S.image f ⊆ Finset.Icc 1 Kplus ×ˢ Finset.Icc 1 Kminus := by
    intro uv huv
    rcases Finset.mem_image.mp huv with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter] at ha
    rcases ha with ⟨haA, haT⟩
    have ha0 : a ≠ 0 := by
      have hXa := (hA a haA).1
      intro h0; subst h0; simp only [Nat.cast_zero] at hXa; linarith
    have haeq : (a : ℝ) * (defectMinus N a : ℝ) = (N : ℝ) * (defectPlus N a : ℝ) := by
      exact_mod_cast mul_defectMinus_eq_mul_defectPlus ha0 hN (hval a haA)
    have hdef : (defectPlus N a : ℝ) * (defectMinus N a : ℝ) ≤ T := by
      simpa [defect_def] using haT
    have hplus_sq : (defectPlus N a : ℝ) ^ 2 ≤ 2 * X * T / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      calc (defectPlus N a : ℝ) ^ 2 * (N : ℝ)
          = (defectPlus N a : ℝ) * ((N : ℝ) * (defectPlus N a : ℝ)) := by ring
        _ = (defectPlus N a : ℝ) * ((a : ℝ) * (defectMinus N a : ℝ)) := by rw [← haeq]
        _ = (a : ℝ) * ((defectPlus N a : ℝ) * (defectMinus N a : ℝ)) := by ring
        _ ≤ (2 * X) * T := mul_le_mul (hA a haA).2 hdef (by positivity) (by positivity)
        _ = 2 * X * T := by ring
    have hminus_sq : (defectMinus N a : ℝ) ^ 2 ≤ (N : ℝ) * T / X := by
      rw [le_div_iff₀ hX]
      calc (defectMinus N a : ℝ) ^ 2 * X
          ≤ (defectMinus N a : ℝ) ^ 2 * (a : ℝ) := by gcongr; exact (hA a haA).1
        _ = (defectMinus N a : ℝ) * ((a : ℝ) * (defectMinus N a : ℝ)) := by ring
        _ = (defectMinus N a : ℝ) * ((N : ℝ) * (defectPlus N a : ℝ)) := by rw [haeq]
        _ = (N : ℝ) * ((defectPlus N a : ℝ) * (defectMinus N a : ℝ)) := by ring
        _ ≤ (N : ℝ) * T := by gcongr
    have hplus_le : (defectPlus N a : ℝ) ≤ √(2 * X * T / (N : ℝ)) :=
      Real.le_sqrt_of_sq_le hplus_sq
    have hminus_le : (defectMinus N a : ℝ) ≤ √((N : ℝ) * T / X) :=
      Real.le_sqrt_of_sq_le hminus_sq
    have hpK : defectPlus N a ≤ Kplus := Nat.le_floor hplus_le
    have hmK : defectMinus N a ≤ Kminus := Nat.le_floor hminus_le
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨defectPlus_pos N a, hpK⟩, ⟨defectMinus_pos N a, hmK⟩⟩
  have hcard_le : S.card ≤ Kplus * Kminus := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hS_inj).symm
      _ ≤ (Finset.Icc 1 Kplus ×ˢ Finset.Icc 1 Kminus).card := Finset.card_le_card hS_map
      _ = (Finset.Icc 1 Kplus).card * (Finset.Icc 1 Kminus).card := Finset.card_product _ _
      _ = Kplus * Kminus := by simp
  have hKplus_le : (Kplus : ℝ) ≤ √(2 * X * T / (N : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hKminus_le : (Kminus : ℝ) ≤ √((N : ℝ) * T / X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  calc (S.card : ℝ) ≤ (Kplus : ℝ) * (Kminus : ℝ) := by exact_mod_cast hcard_le
    _ ≤ √(2 * X * T / (N : ℝ)) * √((N : ℝ) * T / X) :=
        mul_le_mul hKplus_le hKminus_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = √((2 * X * T / (N : ℝ)) * ((N : ℝ) * T / X)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = √(2 * T ^ 2) := by
        congr 1; field_simp [hX.ne', hN_pos.ne']
    _ = √2 * √(T ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = √2 * T := by rw [Real.sqrt_sq hT.le]

/-- Dyadic valuation-defect counting bound: for `A ⊂ [X, 2X]` (`X > 0`, `N > 0`) with
`|v_p(a / N)| ≤ 1` for all primes `p` and `T > 0`, at most `2 * T` elements `a ∈ A` satisfy
`defect N a ≤ T`. -/
theorem card_defect_le {X T : ℝ} {N : ℕ} {A : Finset ℕ}
    (hX : 0 < X) (hT : 0 < T) (hN : N ≠ 0)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hval : ∀ a ∈ A, ∀ p, p.Prime → |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1) :
    ((A.filter fun a ↦ (defect N a : ℝ) ≤ T).card : ℝ) ≤ 2 * T := by
  have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (card_defect_le_sqrt_two_mul hX hT hN hA hval).trans
    (mul_le_mul_of_nonneg_right hsqrt2 hT.le)

end CountDefect

section NotCounterexample

/-- Graph-averaging bound: for `A, B : Finset ℕ` with `B` nonempty, `0 < δ`, `Ω ⊆ A ×ˢ B`, and
`(δ / 2) * |A| * |B| ≤ |Ω|`, at least `(δ / 4) * |A|` elements `a ∈ A` satisfy
`(δ / 4) * |B| ≤ |{b ∈ B : (a, b) ∈ Ω}|`. -/
theorem card_filter_deg_ge {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)} {δ : ℝ}
    (hB_ne : B.Nonempty) (hδ : 0 < δ) (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ)) :
    (δ / 4) * (A.card : ℝ) ≤
      ((A.filter fun a ↦
        (δ / 4) * (B.card : ℝ) ≤ ((B.filter fun b ↦ (a, b) ∈ Ω).card : ℝ)).card : ℝ) := by
  classical
  let deg : ℕ → ℕ := fun a ↦ (B.filter fun b ↦ (a, b) ∈ Ω).card
  let A_tilde : Finset ℕ := A.filter fun a ↦ (δ / 4) * (B.card : ℝ) ≤ (deg a : ℝ)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hΩ_eq : Ω.card = ∑ a ∈ A, deg a := by
    have hfib : Ω.card = ∑ a ∈ A, (Ω.filter fun ab ↦ ab.1 = a).card := by
      have heq : Ω = A.biUnion fun a ↦ Ω.filter fun ab ↦ ab.1 = a := by
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨a, (Finset.mem_product.mp (hΩ h)).1, h, rfl⟩,
          fun ⟨_, _, h, _⟩ ↦ h⟩
      conv_lhs => rw [heq]
      refine Finset.card_biUnion fun a _ a' _ haa' ↦ Finset.disjoint_left.mpr fun ab h1 h2 ↦ ?_
      rw [Finset.mem_filter] at h1 h2
      exact haa' (h1.2.symm.trans h2.2)
    rw [hfib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.card_bij (fun ab _ ↦ ab.2)
      (fun ab hab ↦ by
        rw [Finset.mem_filter] at hab ⊢
        exact ⟨(Finset.mem_product.mp (hΩ hab.1)).2, hab.2 ▸ hab.1⟩)
      (fun ab₁ h1 ab₂ h2 heq ↦ by
        rw [Finset.mem_filter] at h1 h2
        exact Prod.ext (h1.2.trans h2.2.symm) heq)
      (fun b hb ↦ by
        rw [Finset.mem_filter] at hb
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨hb.2, rfl⟩, rfl⟩)
  have hsubA : A_tilde ⊆ A := Finset.filter_subset _ A
  have hsplit : (Ω.card : ℝ) =
      ∑ a ∈ A_tilde, (deg a : ℝ) + ∑ a ∈ A \ A_tilde, (deg a : ℝ) := by
    rw [hΩ_eq, Nat.cast_sum, ← Finset.sum_sdiff hsubA]
    ring
  have hpart1 : ∑ a ∈ A_tilde, (deg a : ℝ) ≤ (A_tilde.card : ℝ) * (B.card : ℝ) := by
    calc ∑ a ∈ A_tilde, (deg a : ℝ)
        ≤ ∑ _a ∈ A_tilde, (B.card : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun b ↦ (a, b) ∈ Ω) B))
      _ = (A_tilde.card : ℝ) * (B.card : ℝ) := by simp
  have hpart2 : ∑ a ∈ A \ A_tilde, (deg a : ℝ) ≤ (A.card : ℝ) * ((δ / 4) * (B.card : ℝ)) := by
    calc ∑ a ∈ A \ A_tilde, (deg a : ℝ)
        ≤ ∑ _a ∈ A \ A_tilde, ((δ / 4) * (B.card : ℝ)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at ha
          exact (ha.2 ha.1).le
      _ = ((A \ A_tilde).card : ℝ) * ((δ / 4) * (B.card : ℝ)) := by simp
      _ ≤ (A.card : ℝ) * ((δ / 4) * (B.card : ℝ)) := by
          gcongr
          exact Finset.sdiff_subset
  have htot : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤
      (A_tilde.card : ℝ) * (B.card : ℝ) + (δ / 4) * (A.card : ℝ) * (B.card : ℝ) := by
    linarith
  have hcancel : (δ / 4) * (A.card : ℝ) * (B.card : ℝ) ≤ (A_tilde.card : ℝ) * (B.card : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hcancel hB_pos

/-- Sharp `(0, ∞)` scale elimination bound: if `A ⊂ [X, 2X]`, `B ⊂ [Y, 2Y]` (`0 < X, Y`),
`0 < D, δ`, `N ≠ 0`, `Ω ⊆ A ×ˢ B` has size at least `(δ / 2) |A| |B|` with `D ≤ gcd(a, b)` and
`|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω` and all primes `p`, then
`|A| |B| ≤ 256 * δ ^ (-2) * (X * Y / D ^ 2)`. -/
theorem not_counterexample_pos_tight {X Y D δ : ℝ} {N : ℕ} {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)}
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ : 0 < δ) (hN : N ≠ 0)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ))
    (hgcd : ∀ ab ∈ Ω, D ≤ (Nat.gcd ab.1 ab.2 : ℝ))
    (hval : ∀ ab ∈ Ω, ∀ p, p.Prime →
      |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1) :
    (A.card : ℝ) * (B.card : ℝ) ≤ 256 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := by
  by_cases hAB0 : A.card = 0 ∨ B.card = 0
  · rcases hAB0 with hA0 | hB0
    · rw [hA0, Nat.cast_zero, zero_mul]; positivity
    · rw [hB0, Nat.cast_zero, mul_zero]; positivity
  push Not at hAB0
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.1)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.2)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  let deg : ℕ → ℕ := fun a ↦ (B.filter fun b ↦ (a, b) ∈ Ω).card
  let A_tilde : Finset ℕ := A.filter fun a ↦ (δ / 4) * (B.card : ℝ) ≤ (deg a : ℝ)
  have hA_tilde_card := card_filter_deg_ge hBne hδ hΩ hsize
  have hA_tilde_val : ∀ a ∈ A_tilde, ∀ p, p.Prime → |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1 := by
    intro a ha p hp
    rw [Finset.mem_filter] at ha
    have hdeg_pos : 0 < deg a := by
      have hpos : (0 : ℝ) < (δ / 4) * (B.card : ℝ) := by positivity
      exact Nat.cast_pos.mp (hpos.trans_le ha.2)
    rcases Finset.card_pos.mp hdeg_pos with ⟨b, hb⟩
    rw [Finset.mem_filter] at hb
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hval (a, b) hb.2 p hp)
  let Ta : ℝ := δ * (A.card : ℝ) / 8
  have hTa_pos : 0 < Ta := by positivity
  have hcount_a := card_defect_le_sqrt_two_mul hX hTa_pos hN
    (fun a ha ↦ hA a (Finset.mem_filter.mp ha).1) hA_tilde_val
  have hstrict_a : ((A_tilde.filter fun a ↦ (defect N a : ℝ) ≤ Ta).card : ℝ) <
      (A_tilde.card : ℝ) := by
    have hsqrt_lt : √2 / 8 < 1 / 4 := by
      have hsqrt2_lt : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hδA_pos : 0 < δ * (A.card : ℝ) := by positivity
    calc ((A_tilde.filter fun a ↦ (defect N a : ℝ) ≤ Ta).card : ℝ)
        ≤ √2 * (δ * (A.card : ℝ) / 8) := hcount_a
      _ = (√2 / 8) * (δ * (A.card : ℝ)) := by ring
      _ < (1 / 4) * (δ * (A.card : ℝ)) := by gcongr
      _ = (δ / 4) * (A.card : ℝ) := by ring
      _ ≤ (A_tilde.card : ℝ) := hA_tilde_card
  have hex_a : ∃ a ∈ A_tilde, Ta < (defect N a : ℝ) := by
    by_contra hno
    push Not at hno
    have hfull : A_tilde.filter (fun a ↦ (defect N a : ℝ) ≤ Ta) = A_tilde :=
      Finset.filter_true_of_mem hno
    rw [hfull] at hstrict_a
    exact lt_irrefl _ hstrict_a
  rcases hex_a with ⟨a, ha_tilde, ha_def⟩
  have haA : a ∈ A := (Finset.mem_filter.mp ha_tilde).1
  let B_tilde : Finset ℕ := B.filter fun b ↦ (a, b) ∈ Ω
  have hB_tilde_card : (δ / 4) * (B.card : ℝ) ≤ (B_tilde.card : ℝ) :=
    (Finset.mem_filter.mp ha_tilde).2
  have hB_tilde_val : ∀ b ∈ B_tilde, ∀ p, p.Prime → |padicValRat p ((b : ℚ) / (N : ℚ))| ≤ 1 := by
    intro b hb p hp
    rw [Finset.mem_filter] at hb
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hval (a, b) hb.2 p hp)
  let Tb : ℝ := δ * (B.card : ℝ) / 8
  have hTb_pos : 0 < Tb := by positivity
  have hcount_b := card_defect_le_sqrt_two_mul hY hTb_pos hN
    (fun b hb ↦ hB b (Finset.mem_filter.mp hb).1) hB_tilde_val
  have hstrict_b : ((B_tilde.filter fun b ↦ (defect N b : ℝ) ≤ Tb).card : ℝ) <
      (B_tilde.card : ℝ) := by
    have hsqrt_lt : √2 / 8 < 1 / 4 := by
      have hsqrt2_lt : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hδB_pos : 0 < δ * (B.card : ℝ) := by positivity
    calc ((B_tilde.filter fun b ↦ (defect N b : ℝ) ≤ Tb).card : ℝ)
        ≤ √2 * (δ * (B.card : ℝ) / 8) := hcount_b
      _ = (√2 / 8) * (δ * (B.card : ℝ)) := by ring
      _ < (1 / 4) * (δ * (B.card : ℝ)) := by gcongr
      _ = (δ / 4) * (B.card : ℝ) := by ring
      _ ≤ (B_tilde.card : ℝ) := hB_tilde_card
  have hex_b : ∃ b ∈ B_tilde, Tb < (defect N b : ℝ) := by
    by_contra hno
    push Not at hno
    have hfull : B_tilde.filter (fun b ↦ (defect N b : ℝ) ≤ Tb) = B_tilde :=
      Finset.filter_true_of_mem hno
    rw [hfull] at hstrict_b
    exact lt_irrefl _ hstrict_b
  rcases hex_b with ⟨b, hb_tilde, hb_def⟩
  have hbB : b ∈ B := (Finset.mem_filter.mp hb_tilde).1
  have habΩ : (a, b) ∈ Ω := (Finset.mem_filter.mp hb_tilde).2
  have ha0 : a ≠ 0 := by
    have hXa := (hA a haA).1
    intro h0; subst h0; simp only [Nat.cast_zero] at hXa; linarith
  have hb0 : b ≠ 0 := by
    have hYb := (hB b hbB).1
    intro h0; subst h0; simp only [Nat.cast_zero] at hYb; linarith
  have hdef_eq := defect_mul_defect_eq_div_gcd_sq ha0 hb0 hN (hval (a, b) habΩ)
  have hgcd_le := hgcd (a, b) habΩ
  have hratio_bd : (defect N a : ℝ) * (defect N b : ℝ) ≤ 4 * X * Y / D ^ 2 := by
    rw [hdef_eq]
    have hnum : (a : ℝ) * (b : ℝ) ≤ (2 * X) * (2 * Y) :=
      mul_le_mul (hA a haA).2 (hB b hbB).2 (by positivity) (by positivity)
    have hden : D ^ 2 ≤ (Nat.gcd a b : ℝ) ^ 2 := by gcongr
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
    calc (a : ℝ) * (b : ℝ) / (Nat.gcd a b : ℝ) ^ 2
        ≤ (2 * X) * (2 * Y) / D ^ 2 := div_le_div₀ (by positivity) hnum hD2_pos hden
      _ = 4 * X * Y / D ^ 2 := by ring
  have hlower : (δ * (A.card : ℝ) / 8) * (δ * (B.card : ℝ) / 8) ≤
      (defect N a : ℝ) * (defect N b : ℝ) :=
    mul_le_mul ha_def.le hb_def.le hTb_pos.le (Nat.cast_nonneg _)
  have hquad : δ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) ≤ 256 * (X * Y / D ^ 2) := by
    have h64 : (δ * (A.card : ℝ) / 8) * (δ * (B.card : ℝ) / 8) ≤ 4 * (X * Y / D ^ 2) := by
      have h4eq : 4 * X * Y / D ^ 2 = 4 * (X * Y / D ^ 2) := by ring
      exact (hlower.trans hratio_bd).trans_eq h4eq
    have hmul64 : δ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) =
        64 * ((δ * (A.card : ℝ) / 8) * (δ * (B.card : ℝ) / 8)) := by ring
    linarith
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hdiv : (A.card : ℝ) * (B.card : ℝ) ≤ 256 * (δ ^ 2)⁻¹ * (X * Y / D ^ 2) := by
    rw [mul_assoc]
    calc (A.card : ℝ) * (B.card : ℝ)
        ≤ (256 * (X * Y / D ^ 2)) / δ ^ 2 := (le_div_iff₀' hδ2_pos).mpr hquad
      _ = 256 * ((δ ^ 2)⁻¹ * (X * Y / D ^ 2)) := by ring
  have hinv_eq : (δ ^ 2)⁻¹ = δ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast]
  rwa [hinv_eq] at hdiv

/-- General `(0, ∞)` scale elimination bound: if `A ⊂ [X, 2X]`, `B ⊂ [Y, 2Y]` (`0 < X, Y`),
`0 < D, δ`, `N ≠ 0`, `Ω ⊆ A ×ˢ B` has size at least `(δ / 2) |A| |B|` with `D ≤ gcd(a, b)` and
`|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω` and all primes `p`, then
`|A| |B| ≤ 1000 * δ ^ (-2) * (X * Y / D ^ 2)`. -/
theorem not_counterexample_pos {X Y D δ : ℝ} {N : ℕ} {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)}
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ : 0 < δ) (hN : N ≠ 0)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ))
    (hgcd : ∀ ab ∈ Ω, D ≤ (Nat.gcd ab.1 ab.2 : ℝ))
    (hval : ∀ ab ∈ Ω, ∀ p, p.Prime →
      |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1) :
    (A.card : ℝ) * (B.card : ℝ) ≤ 1000 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := by
  have htight := not_counterexample_pos_tight hX hY hD hδ hN hA hB hΩ hsize hgcd hval
  have hnonneg : 0 ≤ δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := by positivity
  calc (A.card : ℝ) * (B.card : ℝ)
      ≤ 256 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := htight
    _ = 256 * (δ ^ (-2 : ℝ) * (X * Y / D ^ 2)) := mul_assoc _ _ _
    _ ≤ 1000 * (δ ^ (-2 : ℝ) * (X * Y / D ^ 2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = 1000 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := (mul_assoc _ _ _).symm

/-- Elimination of locally concentrated counterexamples:
if `A ⊂ [X, 2X]`, `B ⊂ [Y, 2Y]` (`X, Y, D ≥ 1`), `0 < δ`, `N ≥ 1`,
`Ω ⊆ A ×ˢ B` has size at least `(δ / 2) |A| |B|` with `D ≤ gcd(a, b)` and
`|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω` and all primes `p`, then
`|A| |B| ≤ 1000 * δ ^ (-2) * (X * Y / D ^ 2)`. -/
theorem not_counterexample {X Y D δ : ℝ} {N : ℕ} {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)}
    (hX1 : 1 ≤ X) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hδ0 : 0 < δ) (hN : 0 < N)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ))
    (hgcd : ∀ ab ∈ Ω, D ≤ (Nat.gcd ab.1 ab.2 : ℝ))
    (hval : ∀ ab ∈ Ω, ∀ p, p.Prime →
      |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1) :
    (A.card : ℝ) * (B.card : ℝ) ≤ 1000 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) :=
  not_counterexample_pos (zero_lt_one.trans_le hX1) (zero_lt_one.trans_le hY1)
    (zero_lt_one.trans_le hD1) hδ0 hN.ne' hA hB hΩ hsize hgcd hval

private lemma factorization_eq_zero_of_prime_mem_three {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    (6 : ℕ).factorization p = 0 ∧ (10 : ℕ).factorization p = 0 ∧ (12 : ℕ).factorization p = 0 := by
  have hnot2 : ¬p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnot3 : ¬p ∣ 3 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hnot5 : ¬p ∣ 5 := fun h ↦ hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have h6 : ¬p ∣ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, hp.dvd_mul]
    tauto
  have h10 : ¬p ∣ 10 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, hp.dvd_mul]
    tauto
  have h12 : ¬p ∣ 12 := by
    rw [show (12 : ℕ) = 2 * (2 * 3) by decide, hp.dvd_mul, hp.dvd_mul]
    tauto
  exact ⟨Nat.factorization_eq_zero_of_not_dvd h6,
    Nat.factorization_eq_zero_of_not_dvd h10,
    Nat.factorization_eq_zero_of_not_dvd h12⟩

private lemma factorization_six_ten_twelve_small :
    ((6 : ℕ).factorization 2 = 1 ∧ (6 : ℕ).factorization 3 = 1 ∧ (6 : ℕ).factorization 5 = 0) ∧
    ((10 : ℕ).factorization 2 = 1 ∧ (10 : ℕ).factorization 3 = 0 ∧ (10 : ℕ).factorization 5 = 1) ∧
    ((12 : ℕ).factorization 2 = 2 ∧
      (12 : ℕ).factorization 3 = 1 ∧ (12 : ℕ).factorization 5 = 0) := by
  have h6 : (6 : ℕ).factorization = (2 : ℕ).factorization + (3 : ℕ).factorization := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide)]
  have h10 : (10 : ℕ).factorization = (2 : ℕ).factorization + (5 : ℕ).factorization := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide)]
  have h12 : (12 : ℕ).factorization = 2 • (2 : ℕ).factorization + (3 : ℕ).factorization := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_pow]
  have h22 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h33 : (3 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  have h55 : (5 : ℕ).factorization 5 = 1 := (by decide : Nat.Prime 5).factorization_self
  have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_lt (by decide)
  have h25 : (2 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_lt (by decide)
  have h35 : (3 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_lt (by decide)
  have h32 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h52 : (5 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h53 : (5 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [h6, h10, h12, h22, h33, h55, h23, h25, h35, h32, h52, h53]

/-- Joint intended-domain non-vacuity witness for `not_counterexample`:
`A = B = {6, 10, 12}` inside `[6, 12]` (`X = Y = 6`), `D = 2`, `N = 6`, `δ = 1`, and `Ω` the
`5` pairs `(a, b) ∈ A ×ˢ B` with `a = 6 ∨ b = 6`. -/
theorem not_counterexample_witness :
    let X : ℝ := 6
    let Y : ℝ := 6
    let D : ℝ := 2
    let δ : ℝ := 1
    let N : ℕ := 6
    let A : Finset ℕ := {6, 10, 12}
    let B : Finset ℕ := {6, 10, 12}
    let Ω : Finset (ℕ × ℕ) := (A ×ˢ B).filter fun ab ↦ ab.1 = 6 ∨ ab.2 = 6
    1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ D ∧ D ≤ min X Y ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < N ∧
      (∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) ∧
      (∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y) ∧
      Ω ⊆ A ×ˢ B ∧
      (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ) ∧
      (∀ ab ∈ Ω, D ≤ (Nat.gcd ab.1 ab.2 : ℝ)) ∧
      (∀ ab ∈ Ω, ∀ p, p.Prime →
        |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1) ∧
      (A.card : ℝ) * (B.card : ℝ) ≤ 1000 * δ ^ (-2 : ℝ) * (X * Y / D ^ 2) := by
  intro X Y D δ N A B Ω
  have hsingle : ∀ a ∈ A, ∀ p, p.Prime →
      |padicValRat p ((a : ℚ) / (N : ℚ))| ≤ 1 := by
    intro a ha p hp
    have ha0 : a ≠ 0 := by simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha; omega
    have hN0 : N ≠ 0 := by decide
    rw [padicValRat_div_nat hp ha0 hN0]
    have hsmall := factorization_six_ten_twelve_small
    by_cases hp2 : p = 2
    · subst hp2
      simp only [A, N, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl <;>
        simp [hsmall.1.1, hsmall.2.1.1, hsmall.2.2.1]
    · by_cases hp3 : p = 3
      · subst hp3
        simp only [A, N, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl <;>
          simp [hsmall.1.2.1, hsmall.2.1.2.1, hsmall.2.2.2.1]
      · by_cases hp5 : p = 5
        · subst hp5
          simp only [A, N, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl <;>
            simp [hsmall.1.2.2, hsmall.2.1.2.2, hsmall.2.2.2.2]
        · have hzero := factorization_eq_zero_of_prime_mem_three hp hp2 hp3 hp5
          simp only [A, N, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl <;>
            simp [hzero.1, hzero.2.1, hzero.2.2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, ?_, ?_, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [X]
  · intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> norm_num [Y]
  · have hcardΩ : Ω.card = 5 := by decide
    have hcardA : A.card = 3 := by decide
    change (δ / 2) * (A.card : ℝ) * (A.card : ℝ) ≤ (Ω.card : ℝ)
    rw [hcardΩ, hcardA]
    norm_num [δ]
  · intro ⟨x, y⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, _⟩
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [D]
  · intro ab hab p hp
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, h6⟩
    rcases h6 with h1 | h2
    · have h0 : padicValRat p ((ab.1 : ℚ) / (N : ℚ)) = 0 := by simp [h1, N]
      rw [h0, abs_zero, zero_add]
      exact hsingle ab.2 hb p hp
    · have h0 : padicValRat p ((ab.2 : ℚ) / (N : ℚ)) = 0 := by simp [h2, N]
      rw [h0, abs_zero, add_zero]
      exact hsingle ab.1 ha p hp
  · norm_num [A, B, X, Y, D, δ]

end NotCounterexample

end Papers.arxiv_2012_02078
