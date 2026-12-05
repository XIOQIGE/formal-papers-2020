module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Raman, "The Generalized
   Superfactorial, Hyperfactorial and Primorial Functions", arXiv:2012.00882 (v1),
   https://arxiv.org/abs/2012.00882. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00882.ModularSuperfactorial
public import Papers.arxiv_2012_00882.Primorial
public import Papers.arxiv_2012_00882.SuperfactorialFactors

import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Discrepancies and Counterexamples for `arXiv:2012.00882v1`

This module formalizes concrete counterexamples on genuine carriers (`ℕ` and `ℚ`) and repaired
references for the statement and proof discrepancies identified in the compiled text
(`lines 1–728`) of Vignesh Raman's *The Generalized Superfactorial, Hyperfactorial and Primorial
Functions* (`AIOS.tex`, `arXiv:2012.00882v1`).

## Main declarations

* **Section 6, Lemma 6.5 (missing `1 ≤ n` bound)**:
  `genPrimorialDistinctFactors_one_two_eq_two`,
  `genPrimorialDistinctFactors_zero_nth_prime_one_eq_one`, and
  `not_forall_genPrimorialDistinctFactors_succ` refute the unrestricted identity at `n = 0, x = 2`
  (repaired in `genPrimorialDistinctFactors_succ` assuming `1 ≤ n` and `1 ≤ x`).
* **Section 6, Theorem 6.6 proof (product split starting index)**:
  `nthPrimorial_prod_split_ne_at_two` refutes the displayed split at `x = 2` (repeating the
  middle factor `P_{P_1}`), paired with the repaired split `nthPrimorial_eq_mul_prod_Icc`.
* **Section 7, Lemma 7.2 proof (`m ∤ n` claim)**:
  `lemma72_proof_not_dvd_counterexample` refutes `m ∤ n` at `a = 4, n = 6` (`d = 2, m = 2 ∣ 6`),
  paired with the actual coprimality condition `coprime_div_gcd_of_pos` used in
  `mod_div_gcd_eq_of_mul_mod_eq`.
* **Section 8, Corollary 8.1.1 (omitted `${}^{sf}$` and fixed outer argument `x`)**:
  `corollary811_counterexample_one_one_two`, `corollary811_counterexample_two_two_three`, and
  `not_corollary811_literal` refute the printed formula on valid prime and positive-integer inputs
  (repaired in `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal`).
* **Section 8, base-`p` digit-sum display (variable mismatch `b` vs `p`)**:
  `digit_sum_display_base_mismatch` verifies the discrepancy at `p = 2, x = 2, b = 3` (repaired
  in `sum_digits_rat_eq_sum_Icc`).

## Source correspondence

* `AIOS.tex` (`arXiv:2012.00882v1`):
  * Section 6, Lemma 6.5 (lines 345–347) — `not_forall_genPrimorialDistinctFactors_succ`
  * Section 6, Theorem 6.6 proof (line 396) — `nthPrimorial_prod_split_ne_at_two`,
    `nthPrimorial_eq_mul_prod_Icc`
  * Section 7, Lemma 7.2 proof (line 509) — `lemma72_proof_not_dvd_counterexample`,
    `coprime_div_gcd_of_pos`
  * Section 8, Corollary 8.1.1 (lines 682–686) — `corollary811_counterexample_one_one_two`,
    `corollary811_counterexample_two_two_three`, `not_corollary811_literal`
  * Section 8, digit-sum display (line 691) — `digit_sum_display_base_mismatch`
-/

public section

namespace Papers.arxiv_2012_00882

open Nat Finset

/-! ### 1. Section 6, Lemma 6.5: missing `1 ≤ n` hypothesis -/

/-- Evaluation of the first-degree primorial distinct prime-factor count at `x = 2`:
`genPrimorialDistinctFactors 1 2 = 2`. -/
theorem genPrimorialDistinctFactors_one_two_eq_two :
    genPrimorialDistinctFactors 1 2 = 2 := by
  rw [genPrimorialDistinctFactors_one]

/-- Evaluation of the zeroth-degree primorial distinct prime-factor count at the second prime:
`genPrimorialDistinctFactors 0 (Nat.nth Nat.Prime (2 - 1)) = 1`. -/
theorem genPrimorialDistinctFactors_zero_nth_prime_one_eq_one :
    genPrimorialDistinctFactors 0 (Nat.nth Nat.Prime (2 - 1)) = 1 := by
  rw [genPrimorialDistinctFactors_def, genPrimorial_zero]
  simp [ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]

/-- Refutation of the unrestricted identity
`genPrimorialDistinctFactors (n + 1) x = genPrimorialDistinctFactors n (Nat.nth Nat.Prime (x - 1))`
for `n = 0` and `1 ≤ x` (repaired for `1 ≤ n` and `1 ≤ x` by `genPrimorialDistinctFactors_succ`). -/
theorem not_forall_genPrimorialDistinctFactors_succ :
    ¬ ∀ n x : ℕ, 1 ≤ x →
      genPrimorialDistinctFactors (n + 1) x =
        genPrimorialDistinctFactors n (Nat.nth Nat.Prime (x - 1)) := by
  intro h
  exact genPrimorialDistinctFactors_one_two_ne_zero (h 0 2 (by decide))

/-! ### 2. Section 6, Theorem 6.6 proof: overlapping product-split index -/

/-- At `x = 2` (`P_1 = 2`, `P_2 = 3`), splitting the prime product over `Finset.Icc 1 P_2` with
the second factor starting at `k = P_1` rather than `k = P_1 + 1` gives `30 ≠ 90`. -/
theorem nthPrimorial_prod_split_ne_at_two :
    (∏ k ∈ Finset.Icc 1 (Nat.nth Nat.Prime 1), Nat.nth Nat.Prime (k - 1)) ≠
      (∏ k ∈ Finset.Icc 1 (Nat.nth Nat.Prime 0), Nat.nth Nat.Prime (k - 1)) *
        (∏ k ∈ Finset.Icc (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime 1),
          Nat.nth Nat.Prime (k - 1)) := by
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  rw [h13, h12, h23]
  simp [Finset.prod_insert]

/-- Corrected product splitting for `nthPrimorial`: for `a ≤ b`, the second product begins at
`a + 1`. -/
theorem nthPrimorial_eq_mul_prod_Icc {a b : ℕ} (hab : a ≤ b) :
    nthPrimorial b =
      nthPrimorial a * ∏ k ∈ Finset.Icc (a + 1) b, Nat.nth Nat.Prime (k - 1) := by
  rw [nthPrimorial_def, nthPrimorial_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_consecutive (f := fun k ↦ Nat.nth Nat.Prime (k - 1))
      (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b + 1)]

/-! ### 3. Section 7, Lemma 7.2 proof: `m ∤ n` claim when `a` and `n` are not coprime -/

/-- Counterexample showing that for non-coprime `a = 4` and `n = 6`, the reduced factor
`m = 4 / Nat.gcd 4 6 = 2` still divides `6`. -/
theorem lemma72_proof_not_dvd_counterexample :
    ¬ Nat.Coprime 4 6 ∧ (4 / Nat.gcd 4 6) ∣ 6 := by
  decide

/-- The actual divisibility-cancellation condition needed in the proof of
`mod_div_gcd_eq_of_mul_mod_eq`: `a / gcd a n` is coprime to `n / gcd a n`. -/
theorem coprime_div_gcd_of_pos {a n : ℕ} (h : 0 < a ∨ 0 < n) :
    Nat.Coprime (a / Nat.gcd a n) (n / Nat.gcd a n) := by
  refine Nat.coprime_div_gcd_div_gcd ?_
  rcases h with ha | hn
  · exact Nat.gcd_pos_of_pos_left n ha
  · exact Nat.gcd_pos_of_pos_right a hn

/-! ### 4. Section 8, Corollary 8.1.1: fixed argument `x` instead of summation index `i` -/

/-- Counterexample at `p = 2, n = 1, j = 1, x = 2`: `genSuperFactorialVal 2 1 2 = 1`, whereas
summing with the fixed argument `x = 2` on the right-hand side evaluates to `2`. -/
theorem corollary811_counterexample_one_one_two :
    genSuperFactorialVal 2 1 2 ≠
      ∑ i ∈ Finset.Icc 1 2,
        polytopicNumber (1 - 1) (2 + 1 - i) * genSuperFactorialVal 2 (1 - 1) 2 := by
  have hlhs : genSuperFactorialVal 2 1 2 = 1 := by
    rw [genSuperFactorialVal_def, genSuperFactorial_one_left, superFactorial_two]
    simp [Nat.prime_two.factorization]
  have hrhs0 : genSuperFactorialVal 2 0 2 = 1 := by
    rw [genSuperFactorialVal_zero, Nat.factorial_two]
    simp [Nat.prime_two.factorization]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hlhs, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self,
    polytopicNumber_zero_left, polytopicNumber_zero_left, one_mul, hrhs0]
  decide

/-- Counterexample with `1 < j` at `p = 2, n = 2, j = 2, x = 3`:
`genSuperFactorialVal 2 2 3 = 3`, whereas summing with the fixed argument `x = 3` evaluates to
`6`. -/
theorem corollary811_counterexample_two_two_three :
    genSuperFactorialVal 2 2 3 ≠
      ∑ i ∈ Finset.Icc 1 3,
        polytopicNumber (2 - 2) (3 + 1 - i) * genSuperFactorialVal 2 (2 - 1) 3 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [genSuperFactorialVal_two_two_three, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, Nat.sub_self, polytopicNumber_zero_left, one_mul,
    show 2 - 1 = 1 by rfl, genSuperFactorialVal_two_one_three]
  decide

/-- Refutation of the universal polytopic sum identity evaluated at the fixed outer argument `x`
for prime `p`, `1 ≤ j ≤ n`, and `1 ≤ x` (repaired with `genSuperFactorialVal p (j - 1) i` in
`genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal`). -/
theorem not_corollary811_literal :
    ¬ ∀ p n j x : ℕ, p.Prime → 1 ≤ j → j ≤ n → 1 ≤ x →
      genSuperFactorialVal p n x =
        ∑ i ∈ Finset.Icc 1 x,
          polytopicNumber (n - j) (x + 1 - i) * genSuperFactorialVal p (j - 1) x := by
  intro h
  exact corollary811_counterexample_one_one_two
    (h 2 1 1 2 Nat.prime_two le_rfl le_rfl (by decide))

/-! ### 5. Section 8, base-`p` digit-sum display: base symbol `b` vs `p` -/

/-- Counterexample showing that replacing base `p` with a distinct base `b` in the modulo-sum
expression for `s_p(x)` fails: at `p = 2, x = 2, b = 3`, `(Nat.digits 2 2).sum = 1` whereas the
`b = 3` expression equals `2` (repaired with `b = p` in `sum_digits_rat_eq_sum_Icc`). -/
theorem digit_sum_display_base_mismatch :
    ((Nat.digits 2 2).sum : ℚ) ≠
      ∑ k ∈ Finset.Icc 0 (Nat.log 2 2),
        (1 / (3 : ℚ) ^ k) * (((2 % 3 ^ (k + 1) : ℕ) : ℚ) - ((2 % 3 ^ k : ℕ) : ℚ)) := by
  have hlhs : ((Nat.digits 2 2).sum : ℚ) = 1 := by decide
  have hlog : Nat.log 2 2 = 1 := by decide
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  rw [hlhs, hlog, hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  norm_num

end Papers.arxiv_2012_00882
