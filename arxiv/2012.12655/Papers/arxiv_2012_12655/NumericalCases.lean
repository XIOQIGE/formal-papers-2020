module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "A newly-generalized problem
   from a problem for the Mathematical Olympiad and the methods to solve it", arXiv:2012.12655
   (v1), https://arxiv.org/abs/2012.12655v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2012_12655.PrimeValuationBounds
public import Papers.arxiv_2012_12655.Sequence

import Mathlib.Tactic

/-!
# Concrete Parameter Cases and Numerical Thresholds

Concrete analysis of the recurrence sequence `x_{n+1} = c + n / x_n` (`x_0 = 1`) for the
parameters `c = 1` and `c = 3` from Yasushi Ieno, "A newly-generalized problem from a problem for
the Mathematical Olympiad and the methods to solve it" (`arXiv:2012.12655v1`), proved under
standard Lean axioms.

## Main declarations

- `denomLowerBound`: the denominator lower bound `E(c, n)` for `n ≥ 2`.
- `oddPrimes_one`, `primeBaseConst_one`, `denomLowerBound_one_eq`,
  `one_lt_denomLowerBound_one_of_ten_le`, `two_le_denomLowerBound_one_of_twelve_le`: concrete
  evaluation and threshold bounds for `c = 1`.
- `erratum_eq13_c1_n10`, `erratum_eq13_c1_n11`: counterexamples showing `E(1, 10) < 2` and
  `E(1, 11) < 2`.
- `problemOne_small_values`, `problemOne_not_int_of_four_le_le_nine`: exact rational values of
  `problemOneSeq` for `0 ≤ n ≤ 9` and non-integrality for `4 ≤ n ≤ 9`.
- `oddPrimes_three`, `primeBaseConst_three`, `denomLowerBound_three_eq`, `zenka_table_seqA`,
  `zenka_table_seqGcd`, `one_lt_reducedDenom_three_of_two_le_le_fifteen`: concrete evaluation for
  `c = 3` and verification of the tabulated values for `0 ≤ n ≤ 15`.
- `one_lt_denomLowerBound_three_of_thirtyfive_le`, `four_mul_seqA_three_le_succ`,
  `seqA_three_mid_range_gt_denom`: repaired asymptotic threshold `n ≥ 35` for `1 < E(3, n)` and
  intermediate growth bridge for `16 ≤ n ≤ 34`.
- `erratum_eq21_c3_n30`, `erratum_eq22_c3_n31`, `erratum_eq22_c3_n34`: counterexamples to the
  `n = 30` estimate and the `n ≥ 31` threshold for `c = 3`.

## Source correspondence

- Section 3 (`Problem 1`, `c = 1` discussion): `denomLowerBound`, `oddPrimes_one`,
  `primeBaseConst_one`, `denomLowerBound_one_eq`, `one_lt_denomLowerBound_one_of_ten_le`,
  `two_le_denomLowerBound_one_of_twelve_le`, `erratum_eq13_c1_n10`, `erratum_eq13_c1_n11`,
  `problemOne_small_values`, `problemOne_not_int_of_four_le_le_nine`.
- Section 3 (`c = 3` analysis and figure table): `oddPrimes_three`, `primeBaseConst_three`,
  `denomLowerBound_three_eq`, `zenka_table_seqA`, `zenka_table_seqGcd`,
  `one_lt_reducedDenom_three_of_two_le_le_fifteen`,
  `one_lt_denomLowerBound_three_of_thirtyfive_le`, `four_mul_seqA_three_le_succ`,
  `seqA_three_mid_range_gt_denom`, `erratum_eq21_c3_n30`, `erratum_eq22_c3_n31`,
  `erratum_eq22_c3_n34`.

## Formalization Notes

1. In `arXiv:2012.12655v1` (`generalization_01.tex`, Section 3, `c = 1` discussion), it is stated
   that `E(1, n) ≥ 2` for all `n ≥ 10`. In fact `E(1, 10) = √(9!) / 512 ≈ 1.1765 < 2`
   (`erratum_eq13_c1_n10`) and `E(1, 11) = √(10!) / 1024 ≈ 1.8603 < 2` (`erratum_eq13_c1_n11`);
   nevertheless `1 < E(1, n)` holds for all `n ≥ 10` (`one_lt_denomLowerBound_one_of_ten_le`) and
   `2 ≤ E(1, n)` holds for all `n ≥ 12` (`two_le_denomLowerBound_one_of_twelve_le`).
2. In `arXiv:2012.12655v1` (`generalization_01.tex`, Section 3, `c = 3` analysis), the square
   `(E(3, 30))^2` is evaluated with `√(29!)` in place of `29!` in the numerator, yielding a
   claimed lower bound `≥ 0.423` and concluding `E(3, n) > 1` for `n ≥ 31`. In fact
   `(E(3, 30))^2 = 29! / (4^29 * 3^28 * 57) < 0.03` (`erratum_eq21_c3_n30`) and `E(3, n) < 1`
   for `31 ≤ n ≤ 34` (`erratum_eq22_c3_n31`, `erratum_eq22_c3_n34`); the inequality `1 < E(3, n)`
   holds for `n ≥ 35` (`one_lt_denomLowerBound_three_of_thirtyfive_le`), while the intermediate
   range `16 ≤ n ≤ 34` is bridged directly by `seqA_three_mid_range_gt_denom`.
-/

@[expose] public section

namespace Papers.arxiv_2012_12655

open scoped Nat

/-! ### Denominator lower bound function -/

/-- Denominator lower bound `E(c, n)` for `n ≥ 2`, defined by
`√((n - 1)!) / (2 ^ (n - 1) * primeBaseConst c ^ (n - 2) * (2 * n - 3) ^ (|oddPrimes c| / 2))`. -/
noncomputable def denomLowerBound (c n : ℕ) : ℝ :=
  Real.sqrt ((n - 1)! : ℝ) /
    (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
      (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))

/-- Definitional unfolding lemma for `denomLowerBound`. -/
theorem denomLowerBound_def (c n : ℕ) :
    denomLowerBound c n =
      Real.sqrt ((n - 1)! : ℝ) /
        (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := rfl

/-! ### Concrete analysis for `c = 1` -/

/-- The parameter `c = 1` has no odd prime factors. -/
theorem oddPrimes_one : oddPrimes 1 = ∅ := by
  rw [oddPrimes_def]
  simp

/-- The prime base constant for `c = 1` equals `1`. -/
theorem primeBaseConst_one : primeBaseConst 1 = 1 := by
  rw [primeBaseConst_def, oddPrimes_one, Finset.prod_empty]

/-- Simplified formula `denomLowerBound 1 n = √((n - 1)!) / 2 ^ (n - 1)`. -/
theorem denomLowerBound_one_eq (n : ℕ) :
    denomLowerBound 1 n = Real.sqrt ((n - 1)! : ℝ) / 2 ^ (n - 1) := by
  rw [denomLowerBound_def, primeBaseConst_one, oddPrimes_one]
  simp

private theorem four_pow_lt_factorial {k : ℕ} (hk : 9 ≤ k) : 4 ^ k < k ! := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ', Nat.factorial_succ]
    have h4 : 4 ≤ m + 1 := by omega
    calc 4 * 4 ^ m < 4 * m ! := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (m + 1) * m ! := Nat.mul_le_mul_right _ h4

private theorem four_mul_four_pow_le_factorial {k : ℕ} (hk : 11 ≤ k) : 4 * 4 ^ k ≤ k ! := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ', ← mul_assoc, mul_comm 4 4, mul_assoc, Nat.factorial_succ]
    have h4 : 4 ≤ m + 1 := by omega
    calc 4 * (4 * 4 ^ m) ≤ 4 * m ! := Nat.mul_le_mul_left 4 ih
      _ ≤ (m + 1) * m ! := Nat.mul_le_mul_right _ h4

private theorem denomLowerBound_one_lt_two_of_nat_lt (n : ℕ)
    (hlt : (n - 1)! < (2 * 2 ^ (n - 1)) ^ 2) : denomLowerBound 1 n < 2 := by
  rw [denomLowerBound_one_eq n, div_lt_iff₀ (by positivity)]
  refine Real.sqrt_lt' (by positivity) |>.mpr ?_
  exact_mod_cast hlt

/-- For every `n ≥ 10`, the denominator lower bound for `c = 1` exceeds `1`. -/
theorem one_lt_denomLowerBound_one_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    1 < denomLowerBound 1 n := by
  rw [denomLowerBound_one_eq n, one_lt_div (by positivity)]
  refine Real.lt_sqrt_of_sq_lt ?_
  have hsq : ((2 : ℝ) ^ (n - 1)) ^ 2 = ((4 ^ (n - 1) : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul]
    norm_num
  rw [hsq]
  exact_mod_cast four_pow_lt_factorial (by omega)

/-- For every `n ≥ 12`, the denominator lower bound for `c = 1` is at least `2`. -/
theorem two_le_denomLowerBound_one_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    2 ≤ denomLowerBound 1 n := by
  rw [denomLowerBound_one_eq n, le_div_iff₀ (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : (2 * (2 : ℝ) ^ (n - 1)) ^ 2 = ((4 * 4 ^ (n - 1) : ℕ) : ℝ) := by
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul]
    norm_num
  rw [hsq]
  exact_mod_cast four_mul_four_pow_le_factorial (by omega)

/-- Counterexample at `c = 1`, `n = 10`: `denomLowerBound 1 10 < 2`. -/
theorem erratum_eq13_c1_n10 : denomLowerBound 1 10 < 2 :=
  denomLowerBound_one_lt_two_of_nat_lt 10 (by norm_num)

/-- Counterexample at `c = 1`, `n = 11`: `denomLowerBound 1 11 < 2`. -/
theorem erratum_eq13_c1_n11 : denomLowerBound 1 11 < 2 :=
  denomLowerBound_one_lt_two_of_nat_lt 11 (by norm_num)

/-- Exact rational values of `problemOneSeq n` for `0 ≤ n ≤ 9`. -/
theorem problemOne_small_values :
    problemOneSeq 0 = 1 ∧ problemOneSeq 1 = 1 ∧ problemOneSeq 2 = 2 ∧
      problemOneSeq 3 = 2 ∧ problemOneSeq 4 = 5 / 2 ∧ problemOneSeq 5 = 13 / 5 ∧
      problemOneSeq 6 = 38 / 13 ∧ problemOneSeq 7 = 58 / 19 ∧
      problemOneSeq 8 = 191 / 58 ∧ problemOneSeq 9 = 655 / 191 := by
  have h0 : problemOneSeq 0 = 1 := problemOneSeq_zero
  have h1 : problemOneSeq 1 = 1 := by rw [problemOneSeq_succ, h0]; norm_num
  have h2 : problemOneSeq 2 = 2 := by rw [problemOneSeq_succ, h1]; norm_num
  have h3 : problemOneSeq 3 = 2 := by rw [problemOneSeq_succ, h2]; norm_num
  have h4 : problemOneSeq 4 = 5 / 2 := by rw [problemOneSeq_succ, h3]; norm_num
  have h5 : problemOneSeq 5 = 13 / 5 := by rw [problemOneSeq_succ, h4]; norm_num
  have h6 : problemOneSeq 6 = 38 / 13 := by rw [problemOneSeq_succ, h5]; norm_num
  have h7 : problemOneSeq 7 = 58 / 19 := by rw [problemOneSeq_succ, h6]; norm_num
  have h8 : problemOneSeq 8 = 191 / 58 := by rw [problemOneSeq_succ, h7]; norm_num
  have h9 : problemOneSeq 9 = 655 / 191 := by rw [problemOneSeq_succ, h8]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem rat_div_not_int {q : ℚ} {a : ℤ} {b : ℕ}
    (hq : q = (a : ℚ) / (b : ℚ)) (hb : 0 < b) (hndvd : ¬ (b : ℤ) ∣ a) :
    ¬ ∃ k : ℤ, q = k := by
  rintro ⟨k, hk⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hq' : (k : ℚ) * (b : ℚ) = (a : ℚ) := (eq_div_iff hb0).mp (hk.symm.trans hq)
  have hz : k * (b : ℤ) = a := by exact_mod_cast hq'
  exact hndvd ⟨k, by rw [← hz, mul_comm]⟩

/-- For `4 ≤ n ≤ 9`, `problemOneSeq n` is never an integer. -/
theorem problemOne_not_int_of_four_le_le_nine {n : ℕ} (hn4 : 4 ≤ n) (hn9 : n ≤ 9) :
    ¬ ∃ k : ℤ, problemOneSeq n = k := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := problemOne_small_values
  rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact rat_div_not_int h4 (by decide) (by decide)
  · exact rat_div_not_int h5 (by decide) (by decide)
  · exact rat_div_not_int h6 (by decide) (by decide)
  · exact rat_div_not_int h7 (by decide) (by decide)
  · exact rat_div_not_int h8 (by decide) (by decide)
  · exact rat_div_not_int h9 (by decide) (by decide)

/-! ### Concrete analysis for `c = 3` -/

/-- The unique odd prime factor of `c = 3` is `3`. -/
theorem oddPrimes_three : oddPrimes 3 = {3} := by
  ext p
  rw [mem_oddPrimes, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hdvd, hp2, h3⟩
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
  · rintro rfl
    exact ⟨Nat.prime_three, dvd_rfl, by decide, by decide⟩

/-- The prime base constant for `c = 3` equals `√3`. -/
theorem primeBaseConst_three : primeBaseConst 3 = Real.sqrt 3 := by
  rw [primeBaseConst_def, oddPrimes_three, Finset.prod_singleton]
  norm_num [Real.sqrt_eq_rpow]

/-- Simplified formula
`denomLowerBound 3 n = √((n - 1)!) / (2 ^ (n - 1) * (√3) ^ (n - 2) * √(2 * n - 3))`. -/
theorem denomLowerBound_three_eq (n : ℕ) :
    denomLowerBound 3 n =
      Real.sqrt ((n - 1)! : ℝ) /
        (2 ^ (n - 1) * (Real.sqrt 3) ^ (n - 2) * Real.sqrt (2 * (n : ℝ) - 3)) := by
  rw [denomLowerBound_def, primeBaseConst_three, oddPrimes_three, Finset.card_singleton]
  norm_num [Real.sqrt_eq_rpow]

private theorem denomThree_sq {n : ℕ} (hn : 2 ≤ n) :
    (2 ^ (n - 1) * (Real.sqrt 3) ^ (n - 2) * Real.sqrt (2 * (n : ℝ) - 3)) ^ 2 =
      ((4 ^ (n - 1) * 3 ^ (n - 2) * (2 * n - 3) : ℕ) : ℝ) := by
  have h2 : ((2 : ℝ) ^ (n - 1)) ^ 2 = ((4 ^ (n - 1) : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul]
    norm_num
  have h3 : ((Real.sqrt 3) ^ (n - 2)) ^ 2 = ((3 ^ (n - 2) : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm (n - 2) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (Real.sqrt (2 * (n : ℝ) - 3)) ^ 2 = ((2 * n - 3 : ℕ) : ℝ) := by
    rw [Real.sq_sqrt (by linarith), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [mul_pow, mul_pow, h2, h3, h2n]
  push_cast
  ring

private theorem denomThree_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 2 ^ (n - 1) * (Real.sqrt 3) ^ (n - 2) * Real.sqrt (2 * (n : ℝ) - 3) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (2 * (n : ℝ) - 3) := Real.sqrt_pos.mpr (by linarith)
  positivity

private theorem denomLowerBound_three_lt_one_of_nat_lt {n : ℕ} (hn : 2 ≤ n)
    (hlt : (n - 1)! < 4 ^ (n - 1) * 3 ^ (n - 2) * (2 * n - 3)) :
    denomLowerBound 3 n < 1 := by
  have hden_pos := denomThree_pos hn
  rw [denomLowerBound_three_eq n, div_lt_one hden_pos]
  refine Real.sqrt_lt' hden_pos |>.mpr ?_
  rw [denomThree_sq hn]
  exact_mod_cast hlt

/-- Tabulated values of `seqA 3 n` for `0 ≤ n ≤ 15`. -/
theorem zenka_table_seqA :
    seqA 3 0 = 1 ∧ seqA 3 1 = 3 ∧ seqA 3 2 = 10 ∧ seqA 3 3 = 36 ∧
      seqA 3 4 = 138 ∧ seqA 3 5 = 558 ∧ seqA 3 6 = 2364 ∧ seqA 3 7 = 10440 ∧
      seqA 3 8 = 47868 ∧ seqA 3 9 = 227124 ∧ seqA 3 10 = 1112184 ∧
      seqA 3 11 = 5607792 ∧ seqA 3 12 = 29057400 ∧ seqA 3 13 = 154465704 ∧
      seqA 3 14 = 841143312 ∧ seqA 3 15 = 4685949792 := by
  have a0 : seqA 3 0 = 1 := seqA_zero 3
  have a1 : seqA 3 1 = 3 := seqA_one 3
  have a2 : seqA 3 2 = 10 := by rw [seqA_succ_succ, a1, a0]
  have a3 : seqA 3 3 = 36 := by rw [seqA_succ_succ, a2, a1]
  have a4 : seqA 3 4 = 138 := by rw [seqA_succ_succ, a3, a2]
  have a5 : seqA 3 5 = 558 := by rw [seqA_succ_succ, a4, a3]
  have a6 : seqA 3 6 = 2364 := by rw [seqA_succ_succ, a5, a4]
  have a7 : seqA 3 7 = 10440 := by rw [seqA_succ_succ, a6, a5]
  have a8 : seqA 3 8 = 47868 := by rw [seqA_succ_succ, a7, a6]
  have a9 : seqA 3 9 = 227124 := by rw [seqA_succ_succ, a8, a7]
  have a10 : seqA 3 10 = 1112184 := by rw [seqA_succ_succ, a9, a8]
  have a11 : seqA 3 11 = 5607792 := by rw [seqA_succ_succ, a10, a9]
  have a12 : seqA 3 12 = 29057400 := by rw [seqA_succ_succ, a11, a10]
  have a13 : seqA 3 13 = 154465704 := by rw [seqA_succ_succ, a12, a11]
  have a14 : seqA 3 14 = 841143312 := by rw [seqA_succ_succ, a13, a12]
  have a15 : seqA 3 15 = 4685949792 := by rw [seqA_succ_succ, a14, a13]
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

private theorem seqGcd_eq_of_eq {c n a b g : ℕ}
    (h1 : seqA c (n + 1) = a) (h0 : seqA c n = b) (hg : Nat.gcd a b = g) :
    seqGcd c (n + 1) = g := by
  rw [seqGcd_succ, h1, h0, hg]

/-- Tabulated values of `seqGcd 3 n = gcd(a_n, a_{n - 1})` for `1 ≤ n ≤ 15`. -/
theorem zenka_table_seqGcd :
    seqGcd 3 1 = 1 ∧ seqGcd 3 2 = 1 ∧ seqGcd 3 3 = 2 ∧ seqGcd 3 4 = 6 ∧
      seqGcd 3 5 = 6 ∧ seqGcd 3 6 = 6 ∧ seqGcd 3 7 = 12 ∧ seqGcd 3 8 = 12 ∧
      seqGcd 3 9 = 12 ∧ seqGcd 3 10 = 108 ∧ seqGcd 3 11 = 216 ∧
      seqGcd 3 12 = 216 ∧ seqGcd 3 13 = 216 ∧ seqGcd 3 14 = 216 ∧ seqGcd 3 15 = 432 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
    zenka_table_seqA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact seqGcd_eq_of_eq a1 a0 (by decide)
  · exact seqGcd_eq_of_eq a2 a1 (by decide)
  · exact seqGcd_eq_of_eq a3 a2 (by decide)
  · exact seqGcd_eq_of_eq a4 a3 (by decide)
  · exact seqGcd_eq_of_eq a5 a4 (by decide)
  · exact seqGcd_eq_of_eq a6 a5 (by decide)
  · exact seqGcd_eq_of_eq a7 a6 (by decide)
  · exact seqGcd_eq_of_eq a8 a7 (by decide)
  · exact seqGcd_eq_of_eq a9 a8 (by decide)
  · exact seqGcd_eq_of_eq a10 a9 (by decide)
  · exact seqGcd_eq_of_eq a11 a10 (by decide)
  · exact seqGcd_eq_of_eq a12 a11 (by decide)
  · exact seqGcd_eq_of_eq a13 a12 (by decide)
  · exact seqGcd_eq_of_eq a14 a13 (by decide)
  · exact seqGcd_eq_of_eq a15 a14 (by decide)

private theorem one_lt_reducedDenom_of_eq {c n a d : ℕ}
    (ha : seqA c n = a) (hd : seqGcd c (n + 1) = d) (hlt : 1 < a / d) :
    1 < reducedDenom c (n + 1) := by
  rw [reducedDenom_succ, ha, hd]
  exact hlt

/-- For `2 ≤ n ≤ 15`, the reduced denominator `reducedDenom 3 n` strictly exceeds `1`. -/
theorem one_lt_reducedDenom_three_of_two_le_le_fifteen {n : ℕ} (hn2 : 2 ≤ n) (hn15 : n ≤ 15) :
    1 < reducedDenom 3 n := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
    zenka_table_seqA
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
    zenka_table_seqGcd
  rcases (by omega :
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_lt_reducedDenom_of_eq a1 d2 (by decide)
  · exact one_lt_reducedDenom_of_eq a2 d3 (by decide)
  · exact one_lt_reducedDenom_of_eq a3 d4 (by decide)
  · exact one_lt_reducedDenom_of_eq a4 d5 (by decide)
  · exact one_lt_reducedDenom_of_eq a5 d6 (by decide)
  · exact one_lt_reducedDenom_of_eq a6 d7 (by decide)
  · exact one_lt_reducedDenom_of_eq a7 d8 (by decide)
  · exact one_lt_reducedDenom_of_eq a8 d9 (by decide)
  · exact one_lt_reducedDenom_of_eq a9 d10 (by decide)
  · exact one_lt_reducedDenom_of_eq a10 d11 (by decide)
  · exact one_lt_reducedDenom_of_eq a11 d12 (by decide)
  · exact one_lt_reducedDenom_of_eq a12 d13 (by decide)
  · exact one_lt_reducedDenom_of_eq a13 d14 (by decide)
  · exact one_lt_reducedDenom_of_eq a14 d15 (by decide)

private theorem nat_ineq_c3_thirtyfive_le {n : ℕ} (hn : 35 ≤ n) :
    4 ^ (n - 1) * 3 ^ (n - 2) * (2 * n - 3) < (n - 1)! := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hstep : 12 * (2 * (t + 35) - 1) ≤ (t + 35) * (2 * (t + 35) - 3) := by
      rw [show 2 * (t + 35) - 1 = 2 * t + 69 by omega,
        show 2 * (t + 35) - 3 = 2 * t + 67 by omega]
      nlinarith
    have h4 : 4 ^ (t + 35) = 4 * 4 ^ (t + 34) := pow_succ' 4 (t + 34)
    have h3 : 3 ^ (t + 34) = 3 * 3 ^ (t + 33) := pow_succ' 3 (t + 33)
    have hfac : (t + 35)! = (t + 35) * (t + 34)! := Nat.factorial_succ (t + 34)
    rw [show t + 35 - 1 = t + 34 by omega, show t + 35 - 2 = t + 33 by omega] at ih
    rw [show t + 35 + 1 - 1 = t + 35 by omega,
      show t + 35 + 1 - 2 = t + 34 by omega,
      show 2 * (t + 35 + 1) - 3 = 2 * (t + 35) - 1 by omega]
    calc 4 ^ (t + 35) * 3 ^ (t + 34) * (2 * (t + 35) - 1)
      _ = (4 * 4 ^ (t + 34)) * (3 * 3 ^ (t + 33)) * (2 * (t + 35) - 1) := by rw [h4, h3]
      _ = (4 ^ (t + 34) * 3 ^ (t + 33)) * (12 * (2 * (t + 35) - 1)) := by ring
      _ ≤ (4 ^ (t + 34) * 3 ^ (t + 33)) * ((t + 35) * (2 * (t + 35) - 3)) :=
          Nat.mul_le_mul_left _ hstep
      _ = (t + 35) * (4 ^ (t + 34) * 3 ^ (t + 33) * (2 * (t + 35) - 3)) := by ring
      _ < (t + 35) * (t + 34)! := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = (t + 35)! := hfac.symm

/-- For every `n ≥ 35`, the denominator lower bound for `c = 3` strictly exceeds `1`. -/
theorem one_lt_denomLowerBound_three_of_thirtyfive_le {n : ℕ} (hn : 35 ≤ n) :
    1 < denomLowerBound 3 n := by
  have hn2 : 2 ≤ n := by omega
  have hden_pos := denomThree_pos hn2
  rw [denomLowerBound_three_eq n, one_lt_div hden_pos]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [denomThree_sq hn2]
  exact_mod_cast nat_ineq_c3_thirtyfive_le hn

/-- Growth inequality `4 * seqA 3 (k - 1) ≤ seqA 3 k` for every `k ≥ 5`. -/
theorem four_mul_seqA_three_le_succ {k : ℕ} (hk : 5 ≤ k) :
    4 * seqA 3 (k - 1) ≤ seqA 3 k := by
  have h3_le : 3 * seqA 3 (k - 3) ≤ seqA 3 (k - 2) := by
    have hrec := seqA_succ_succ 3 (k - 4)
    rw [show k - 4 + 2 = k - 2 by omega, show k - 4 + 1 = k - 3 by omega] at hrec
    omega
  have hk_mul : seqA 3 (k - 1) ≤ (k - 1) * seqA 3 (k - 2) := by
    have hrec := seqA_succ_succ 3 (k - 3)
    rw [show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at hrec
    have h3 : 3 * seqA 3 (k - 1) ≤ 3 * ((k - 1) * seqA 3 (k - 2)) := by
      calc 3 * seqA 3 (k - 1)
        _ = 9 * seqA 3 (k - 2) + (k - 2) * (3 * seqA 3 (k - 3)) := by
            rw [hrec]
            ring
        _ ≤ 9 * seqA 3 (k - 2) + (k - 2) * seqA 3 (k - 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h3_le) _
        _ = (k + 7) * seqA 3 (k - 2) := by
            have hk2 : 2 ≤ k := by omega
            zify [hk2]
            ring
        _ ≤ (3 * (k - 1)) * seqA 3 (k - 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 3 * ((k - 1) * seqA 3 (k - 2)) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by decide)
  have hrec := seqA_succ_succ 3 (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hrec
  omega

private theorem four_pow_mul_seqA_three_fifteen_le {n : ℕ} (hn : 16 ≤ n) :
    4 ^ (n - 16) * seqA 3 15 ≤ seqA 3 (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h4 : 4 * seqA 3 (m - 1) ≤ seqA 3 m := four_mul_seqA_three_le_succ (by omega)
    rw [show m + 1 - 16 = (m - 16) + 1 by omega, show m + 1 - 1 = m by omega, pow_succ']
    calc 4 * 4 ^ (m - 16) * seqA 3 15
      _ = 4 * (4 ^ (m - 16) * seqA 3 15) := by ring
      _ ≤ 4 * seqA 3 (m - 1) := Nat.mul_le_mul_left 4 ih
      _ ≤ seqA 3 m := h4

/-- Intermediate bridge for `c = 3` and `16 ≤ n ≤ 34`:
`2 ^ (n - 1) * (√3) ^ (n - 2) * √(2 * n - 3) < seqA 3 (n - 1)`. -/
theorem seqA_three_mid_range_gt_denom {n : ℕ} (hn16 : 16 ≤ n) (hn34 : n ≤ 34) :
    2 ^ (n - 1) * (Real.sqrt 3) ^ (n - 2) * Real.sqrt (2 * (n : ℝ) - 3) <
      (seqA 3 (n - 1) : ℝ) := by
  have ha15 : seqA 3 15 = 4685949792 := zenka_table_seqA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hseq_le : 4 ^ (n - 16) * seqA 3 15 ≤ seqA 3 (n - 1) :=
    four_pow_mul_seqA_three_fifteen_le hn16
  have h3_le_4 : 3 ^ (n - 16) ≤ 4 ^ (n - 16) :=
    Nat.pow_le_pow_left (show 3 ≤ 4 by decide) (n - 16)
  have h2n3 : 2 * n - 3 ≤ 65 := by omega
  have hconst : 4 ^ 15 * 3 ^ 14 * 65 < 4685949792 ^ 2 := by norm_num
  have hnat : 4 ^ (n - 1) * 3 ^ (n - 2) * (2 * n - 3) < (seqA 3 (n - 1)) ^ 2 := by
    calc 4 ^ (n - 1) * 3 ^ (n - 2) * (2 * n - 3)
      _ = (4 ^ (n - 16) * 4 ^ 15) * (3 ^ (n - 16) * 3 ^ 14) * (2 * n - 3) := by
          rw [show n - 1 = (n - 16) + 15 by omega, pow_add,
            show n - 2 = (n - 16) + 14 by omega, pow_add]
      _ ≤ (4 ^ (n - 16) * 4 ^ 15) * (4 ^ (n - 16) * 3 ^ 14) * 65 := by gcongr
      _ = (4 ^ (n - 16)) ^ 2 * (4 ^ 15 * 3 ^ 14 * 65) := by ring
      _ < (4 ^ (n - 16)) ^ 2 * 4685949792 ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hconst (by positivity)
      _ = (4 ^ (n - 16) * seqA 3 15) ^ 2 := by rw [ha15, mul_pow]
      _ ≤ (seqA 3 (n - 1)) ^ 2 := Nat.pow_le_pow_left hseq_le 2
  have hsq_lt :
      (2 ^ (n - 1) * (Real.sqrt 3) ^ (n - 2) * Real.sqrt (2 * (n : ℝ) - 3)) ^ 2 <
        ((seqA 3 (n - 1) : ℝ)) ^ 2 := by
    rw [denomThree_sq (by omega)]
    exact_mod_cast hnat
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq_lt

/-- Counterexample at `c = 3`, `n = 30`: `(denomLowerBound 3 30) ^ 2 < 0.03`. -/
theorem erratum_eq21_c3_n30 : (denomLowerBound 3 30) ^ 2 < 0.03 := by
  rw [denomLowerBound_three_eq 30, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    denomThree_sq (by decide)]
  have hnat : 100 * 29 ! < 3 * (4 ^ 29 * 3 ^ 28 * (2 * 30 - 3)) := by norm_num
  have hreal :
      (100 : ℝ) * (29 ! : ℝ) <
        3 * ((4 ^ 29 * 3 ^ 28 * (2 * 30 - 3) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Counterexample at `c = 3`, `n = 31`: `denomLowerBound 3 31 < 1`. -/
theorem erratum_eq22_c3_n31 : denomLowerBound 3 31 < 1 :=
  denomLowerBound_three_lt_one_of_nat_lt (by decide) (by norm_num)

/-- Counterexample at `c = 3`, `n = 34`: `denomLowerBound 3 34 < 1`. -/
theorem erratum_eq22_c3_n34 : denomLowerBound 3 34 < 1 :=
  denomLowerBound_three_lt_one_of_nat_lt (by decide) (by norm_num)

end Papers.arxiv_2012_12655

end
