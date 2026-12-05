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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2012_12655.GeneratingFunction
public import Papers.arxiv_2012_12655.NumericalCases
public import Papers.arxiv_2012_12655.PrimeValuationBounds
public import Papers.arxiv_2012_12655.Sequence

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Second Solution via Exponential Generating Functions and Prime Valuations

Arithmetic solution to the integrality problem for the recurrence `x_{n+1} = c + n / x_n`
(`x_0 = 1`) from Yasushi Ieno, "A newly-generalized problem from a problem for the Mathematical
Olympiad and the methods to solve it" (`arXiv:2012.12655v1`), proved under standard Lean axioms.

## Main declarations

- `egfSeqA_mul_subst_neg_X`, `sum_signed_mul_choose_seqA`,
  `seqGcd_succ_dvd_two_pow_mul_doubleFactorial`: generating function identity
  `F(x) * F(-x) = e^{x^2}` and divisibility `d_{n+1} ∣ 2^n * (2n - 1)‼`.
- `seqGcd_le_bound`: upper bound on `seqGcd c n` for `1 ≤ c` and `2 ≤ n`.
- `denomLowerBound_le_reducedDenom`, `tendsto_denomLowerBound_atTop`,
  `exists_threshold_two_le_reducedDenom`, `exists_threshold_not_int`: reduced denominator lower
  bound `E(c, n) ≤ D_n`, divergence to `+∞`, and existence of an eventual non-integrality
  threshold.
- `problemOne_not_int_of_ten_le`, `problemOne_solution_iff`: complete classification of integral
  terms for `c = 1` (`n = 0, 1, 2, 3`).
- `denomLowerBoundPow`, `denomLowerBoundPow_def`, `denomLowerBoundPow_le_reducedDenom`,
  `denomLowerBoundPow_lt_reducedDenom`: exponential denominator lower bound for `1 ≤ c` and
  `2 ≤ n`.
- `boundEven_le_denomLowerBoundPow`, `one_lt_reducedDenom_of_even`,
  `boundGeFive_le_denomLowerBoundPow_of_ge_five`, `one_lt_reducedDenom_of_primeFactors_ge_five`,
  `boundGeFive_le_denomLowerBoundPow_of_nine_dvd`, `one_lt_reducedDenom_of_nine_dvd`,
  `boundThreeMul_le_denomLowerBoundPow`, `one_lt_reducedDenom_of_three_dvd_card_ge_two`,
  `one_lt_reducedDenom_three`, `one_lt_reducedDenom`: complete case analysis showing `1 < D_n` for
  all `c ≥ 2` and `n ≥ 2`.
- `second_solution_not_int`, `second_solution_iff`: arithmetic proof that for `c ≥ 2`, `seqX c n`
  is an integer if and only if `n = 0` or `n = 1`.

## Source correspondence

- Section 3 (`Proposition 5`): `egfSeqA_mul_subst_neg_X`, `sum_signed_mul_choose_seqA`,
  `seqGcd_succ_dvd_two_pow_mul_doubleFactorial`, `seqGcd_le_bound`.
- Section 3 (`Problem 1` solution and asymptotic threshold): `denomLowerBound_le_reducedDenom`,
  `tendsto_denomLowerBound_atTop`, `exists_threshold_two_le_reducedDenom`,
  `exists_threshold_not_int`, `problemOne_not_int_of_ten_le`, `problemOne_solution_iff`.
- Section 3 (`Problem 2` arithmetic solution for `c ≥ 2`): `denomLowerBoundPow`,
  `denomLowerBoundPow_def`, `denomLowerBoundPow_le_reducedDenom`,
  `denomLowerBoundPow_lt_reducedDenom`, `boundEven_le_denomLowerBoundPow`,
  `one_lt_reducedDenom_of_even`, `boundGeFive_le_denomLowerBoundPow_of_ge_five`,
  `one_lt_reducedDenom_of_primeFactors_ge_five`, `boundGeFive_le_denomLowerBoundPow_of_nine_dvd`,
  `one_lt_reducedDenom_of_nine_dvd`, `boundThreeMul_le_denomLowerBoundPow`,
  `one_lt_reducedDenom_of_three_dvd_card_ge_two`, `one_lt_reducedDenom_three`,
  `one_lt_reducedDenom`, `second_solution_not_int`, `second_solution_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2012_12655

open scoped Nat

/-! ### Generating function identity and divisibility -/

private theorem rescale_subst_neg_X_rat (a : ℚ) (f : PowerSeries ℚ) :
    (PowerSeries.rescale a f).subst (-PowerSeries.X) = PowerSeries.rescale (-a) f := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hax : PowerSeries.HasSubst (a • PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.smul_X' a
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hax hneg, PowerSeries.subst_smul hneg,
    PowerSeries.subst_X hneg, smul_neg, ← neg_smul]

/-- Generating function product identity `egfSeqA c * (egfSeqA c).subst (-X) = exp(X^2)`. -/
theorem egfSeqA_mul_subst_neg_X (c : ℕ) :
    egfSeqA c * (egfSeqA c).subst (-PowerSeries.X) =
      (PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2) := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hx2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (R := ℚ) (by norm_num)
  set G1 : PowerSeries ℚ := PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)
  set G2 : PowerSeries ℚ :=
    (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)
  have hG2_neg : G2.subst (-PowerSeries.X) = G2 := by
    rw [PowerSeries.subst_comp_subst_apply hx2 hneg, PowerSeries.subst_pow hneg,
      PowerSeries.subst_X hneg, neg_sq]
  have hG1_mul : G1 * G1.subst (-PowerSeries.X) = 1 := by
    rw [rescale_subst_neg_X_rat, PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel]
    ext n
    cases n <;> simp
  have hG2_mul : G2 * G2 = (PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2) := by
    rw [← PowerSeries.subst_mul hx2, PowerSeries.exp_mul_exp_eq_exp_add,
      show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, PowerSeries.rescale_one, RingHom.id_apply]
  rw [egfSeqA_eq_exp c]
  change (G1 * G2) * (G1 * G2).subst (-PowerSeries.X) =
    (PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2)
  rw [PowerSeries.subst_mul hneg, hG2_neg]
  calc
    (G1 * G2) * (G1.subst (-PowerSeries.X) * G2)
        = (G1 * G1.subst (-PowerSeries.X)) * (G2 * G2) := by ring
    _ = 1 * (PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2) := by rw [hG1_mul, hG2_mul]
    _ = (PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2) := one_mul _

private theorem two_mul_factorial_eq_self (n : ℕ) :
    (2 * n)! = 2 ^ n * n ! * Nat.doubleFactorial (2 * n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show (2 * m + 1) + 1 = 2 * (m + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-- Alternating binomial sum identity for `seqA c` obtained from the generating function
product `F(x) * F(-x) = exp(x^2)`. -/
theorem sum_signed_mul_choose_seqA (c n : ℕ) :
    ∑ m ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℤ) * (seqA c m : ℤ) *
        (seqA c (2 * n - m) : ℤ) =
      (2 ^ n * Nat.doubleFactorial (2 * n - 1) : ℤ) := by
  have hsub_neg : (egfSeqA c).subst (-PowerSeries.X) =
      PowerSeries.rescale (-1 : ℚ) (egfSeqA c) := by
    have h := rescale_subst_neg_X_rat 1 (egfSeqA c)
    rw [PowerSeries.rescale_one, RingHom.id_apply] at h
    exact h
  have hcoeff := congrArg (PowerSeries.coeff (2 * n)) (egfSeqA_mul_subst_neg_X c)
  rw [PowerSeries.coeff_mul] at hcoeff
  change
    (∑ p ∈ Finset.antidiagonal (2 * n),
      PowerSeries.coeff p.1 (egfSeqA c) *
        PowerSeries.coeff p.2 ((egfSeqA c).subst (-PowerSeries.X))) =
      PowerSeries.coeff (2 * n) ((PowerSeries.exp ℚ).subst (PowerSeries.X ^ 2)) at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
      PowerSeries.coeff m (egfSeqA c) *
        PowerSeries.coeff r ((egfSeqA c).subst (-PowerSeries.X))) (2 * n),
    hsub_neg, PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) (by norm_num),
    ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by decide),
    PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hrhs : ((2 * n)! : ℚ) * (1 / (n ! : ℚ)) =
      ((2 ^ n * Nat.doubleFactorial (2 * n - 1) : ℤ) : ℚ) := by
    have hn_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac : ((2 * n)! : ℚ) =
        (2 : ℚ) ^ n * (n ! : ℚ) * (Nat.doubleFactorial (2 * n - 1) : ℚ) := by
      exact_mod_cast two_mul_factorial_eq_self n
    rw [hfac]
    push_cast
    field_simp
  have hlhs :
      ((2 * n)! : ℚ) *
        ∑ m ∈ Finset.range (2 * n + 1),
          PowerSeries.coeff m (egfSeqA c) *
            PowerSeries.coeff (2 * n - m) (PowerSeries.rescale (-1 : ℚ) (egfSeqA c)) =
      ((∑ m ∈ Finset.range (2 * n + 1),
        (-1 : ℤ) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℤ) * (seqA c m : ℤ) *
          (seqA c (2 * n - m) : ℤ) : ℤ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hle : m ≤ 2 * n := by omega
    have hfac_nat : (2 * n)! = Nat.choose (2 * n) m * m ! * (2 * n - m)! :=
      (Nat.choose_mul_factorial_mul_factorial hle).symm
    have hfac_q : ((2 * n)! : ℚ) =
        (Nat.choose (2 * n) m : ℚ) * (m ! : ℚ) * ((2 * n - m)! : ℚ) := by
      exact_mod_cast hfac_nat
    have hm_ne : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsub_ne : ((2 * n - m)! : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n - m))
    rw [PowerSeries.coeff_rescale, coeff_egfSeqA, coeff_egfSeqA, hfac_q]
    field_simp
  have hmul_eq :
      ((2 * n)! : ℚ) *
        ∑ m ∈ Finset.range (2 * n + 1),
          PowerSeries.coeff m (egfSeqA c) *
            PowerSeries.coeff (2 * n - m) (PowerSeries.rescale (-1 : ℚ) (egfSeqA c)) =
      ((2 * n)! : ℚ) * (1 / (n ! : ℚ)) :=
    congrArg (((2 * n)! : ℚ) * ·) hcoeff
  rw [hlhs, hrhs] at hmul_eq
  exact Int.cast_inj.mp hmul_eq

/-- Divisibility `seqGcd c (n + 1) ∣ 2 ^ n * Nat.doubleFactorial (2 * n - 1)` for all `c` and
`n`. -/
theorem seqGcd_succ_dvd_two_pow_mul_doubleFactorial (c n : ℕ) :
    seqGcd c (n + 1) ∣ 2 ^ n * Nat.doubleFactorial (2 * n - 1) := by
  have hdvd_sum :
      (seqGcd c (n + 1) : ℤ) ∣
        ∑ m ∈ Finset.range (2 * n + 1),
          (-1 : ℤ) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℤ) * (seqA c m : ℤ) *
            (seqA c (2 * n - m) : ℤ) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rcases le_or_gt n m with hnm | hmn
    · have hd : seqGcd c (n + 1) ∣ seqA c m :=
        seqGcd_dvd_seqA_of_le c (Nat.succ_pos n) (by omega)
      have hdz : (seqGcd c (n + 1) : ℤ) ∣ (seqA c m : ℤ) := Int.natCast_dvd_natCast.mpr hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdz _) _
    · have hd : seqGcd c (n + 1) ∣ seqA c (2 * n - m) :=
        seqGcd_dvd_seqA_of_le c (Nat.succ_pos n) (by omega)
      have hdz : (seqGcd c (n + 1) : ℤ) ∣ (seqA c (2 * n - m) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hd
      exact dvd_mul_of_dvd_right hdz _
  rw [sum_signed_mul_choose_seqA] at hdvd_sum
  exact Int.ofNat_dvd.mp (by simpa using hdvd_sum)

/-! ### Upper bound on `seqGcd` and lower bound on `reducedDenom` -/

/-- Upper bound on `seqGcd c n` for `1 ≤ c` and `2 ≤ n`. -/
theorem seqGcd_le_bound {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (seqGcd c n : ℝ) ≤
      2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
        (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hle := nat_le_two_pow_mul_prod_oddPrimes_bound hc hm1
    (seqGcd_succ_dvd_two_pow_mul_doubleFactorial c m)
    (fun p hp hpd ↦ prime_dvd_seqGcd_imp hc (Nat.succ_pos m) hp hpd)
  have hm_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have h2m : 2 * ((m + 1 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) - 1 := by push_cast; ring
  rw [show m + 1 - 2 = m - 1 by omega]
  simpa only [Nat.add_sub_cancel, h2m] using hle

private theorem reducedDenom_cast_eq_div {c n : ℕ} (hc : 1 ≤ c) :
    (reducedDenom c n : ℝ) = (seqA c (n - 1) : ℝ) / (seqGcd c n : ℝ) := by
  rw [reducedDenom_def]
  have hdvd : seqGcd c n ∣ seqA c (n - 1) := by
    rw [seqGcd_def]
    exact Nat.gcd_dvd_right _ _
  have hne : (seqGcd c n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (seqGcd_pos hc n).ne'
  exact Nat.cast_div hdvd hne

private theorem denom_factor_pos {c n : ℕ} (hn : 2 ≤ n) :
    0 < 2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
      (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by
  have hbase : 0 < primeBaseConst c := primeBaseConst_pos c
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n3 : 0 < 2 * (n : ℝ) - 3 := by linarith
  positivity

/-- Lower bound `denomLowerBound c n ≤ reducedDenom c n` for `1 ≤ c` and `2 ≤ n`. -/
theorem denomLowerBound_le_reducedDenom {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    denomLowerBound c n ≤ (reducedDenom c n : ℝ) := by
  rw [denomLowerBound_def, reducedDenom_cast_eq_div hc]
  have hden_pos := denom_factor_pos (c := c) hn
  have hgcd_pos : (0 : ℝ) < seqGcd c n := Nat.cast_pos.mpr (seqGcd_pos hc n)
  have hnum : Real.sqrt ((n - 1)! : ℝ) ≤ (seqA c (n - 1) : ℝ) :=
    sqrt_factorial_le_seqA hc (n - 1)
  have hden :
      (seqGcd c n : ℝ) ≤
        2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) :=
    seqGcd_le_bound hc hn
  calc
    Real.sqrt ((n - 1)! : ℝ) /
        (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))
      ≤ (seqA c (n - 1) : ℝ) /
          (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
            (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (seqA c (n - 1) : ℝ) / (seqGcd c n : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hgcd_pos hden

/-- Divergence `denomLowerBound c n → +∞` as `n → ∞` for `1 ≤ c`. -/
theorem tendsto_denomLowerBound_atTop {c : ℕ} (hc : 1 ≤ c) :
    Filter.Tendsto (denomLowerBound c) Filter.atTop Filter.atTop := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simpa only [← denomLowerBound_def] using
    tendsto_sqrt_factorial_div_exp_poly (primeBaseConst_pos (c' + 1)) (oddPrimes (c' + 1)).card

/-- For every `1 ≤ c`, there exists `h` such that `2 ≤ reducedDenom c n` for all `n ≥ h`. -/
theorem exists_threshold_two_le_reducedDenom {c : ℕ} (hc : 1 ≤ c) :
    ∃ h : ℕ, ∀ n : ℕ, h ≤ n → 2 ≤ reducedDenom c n := by
  obtain ⟨h₀, hh₀⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp (tendsto_denomLowerBound_atTop hc) 2)
  refine ⟨max h₀ 2, fun n hn ↦ ?_⟩
  have hle1 : (2 : ℝ) ≤ denomLowerBound c n := hh₀ n (le_trans (le_max_left _ _) hn)
  have hle2 : denomLowerBound c n ≤ (reducedDenom c n : ℝ) :=
    denomLowerBound_le_reducedDenom hc (le_trans (le_max_right _ _) hn)
  exact Nat.cast_le.mp (hle1.trans hle2)

/-- For every `1 ≤ c`, there exists `h` such that `seqX c n` is not an integer for all `n ≥ h`. -/
theorem exists_threshold_not_int {c : ℕ} (hc : 1 ≤ c) :
    ∃ h : ℕ, ∀ n : ℕ, h ≤ n → ¬ ∃ k : ℤ, seqX c n = k := by
  obtain ⟨h₀, hh₀⟩ := exists_threshold_two_le_reducedDenom hc
  refine ⟨max h₀ 1, fun n hn ↦ ?_⟩
  have h2 : 2 ≤ reducedDenom c n := hh₀ n (le_trans (le_max_left _ _) hn)
  exact (one_lt_reducedDenom_iff_not_isInt hc (le_trans (le_max_right _ _) hn)).mp (by omega)

/-! ### Complete solution for `c = 1` -/

/-- For `n ≥ 10`, `problemOneSeq n` is never an integer. -/
theorem problemOne_not_int_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ¬ ∃ k : ℤ, problemOneSeq n = k := by
  have hlt : 1 < denomLowerBound 1 n := one_lt_denomLowerBound_one_of_ten_le hn
  have hle : denomLowerBound 1 n ≤ (reducedDenom 1 n : ℝ) :=
    denomLowerBound_le_reducedDenom (by decide) (by omega)
  have hden : 1 < reducedDenom 1 n := Nat.one_lt_cast.mp (hlt.trans_le hle)
  rw [problemOneSeq_def]
  exact (one_lt_reducedDenom_iff_not_isInt (by decide) (by omega)).mp hden

/-- Complete classification for `c = 1`: `problemOneSeq n` is an integer if and only if
`n = 0`, `n = 1`, `n = 2`, or `n = 3`. -/
theorem problemOne_solution_iff (n : ℕ) :
    (∃ k : ℤ, problemOneSeq n = k) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_ge n 10 with hn10 | hn10
    · exact problemOne_not_int_of_four_le_le_nine (by omega) (by omega) h
    · exact problemOne_not_int_of_ten_le hn10 h
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, problemOne_small_values.1⟩
    · exact ⟨1, problemOne_small_values.2.1⟩
    · exact ⟨2, problemOne_small_values.2.2.1⟩
    · exact ⟨2, problemOne_small_values.2.2.2.1⟩

/-! ### Exponential denominator lower bound and complete case analysis for `c ≥ 2` -/

/-- Exponential lower bound on the reduced denominator for `n ≥ 2`, defined by
`c ^ (n - 1) / (2 ^ (n - 1) * primeBaseConst c ^ (n - 2) * (2 * n - 3) ^ (|oddPrimes c| / 2))`. -/
noncomputable def denomLowerBoundPow (c n : ℕ) : ℝ :=
  (c : ℝ) ^ (n - 1) /
    (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
      (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))

/-- Definitional unfolding lemma for `denomLowerBoundPow`. -/
theorem denomLowerBoundPow_def (c n : ℕ) :
    denomLowerBoundPow c n =
      (c : ℝ) ^ (n - 1) /
        (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := rfl

/-- Non-strict lower bound `denomLowerBoundPow c n ≤ reducedDenom c n` for `1 ≤ c` and
`2 ≤ n`. -/
theorem denomLowerBoundPow_le_reducedDenom {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    denomLowerBoundPow c n ≤ (reducedDenom c n : ℝ) := by
  rw [denomLowerBoundPow_def, reducedDenom_cast_eq_div hc]
  have hden_pos := denom_factor_pos (c := c) hn
  have hgcd_pos : (0 : ℝ) < seqGcd c n := Nat.cast_pos.mpr (seqGcd_pos hc n)
  have hnum : (c : ℝ) ^ (n - 1) ≤ (seqA c (n - 1) : ℝ) := by
    exact_mod_cast pow_le_seqA c (n - 1)
  have hden :
      (seqGcd c n : ℝ) ≤
        2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) :=
    seqGcd_le_bound hc hn
  calc
    (c : ℝ) ^ (n - 1) /
        (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))
      ≤ (seqA c (n - 1) : ℝ) /
          (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
            (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (seqA c (n - 1) : ℝ) / (seqGcd c n : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hgcd_pos hden

/-- Strict lower bound `denomLowerBoundPow c n < reducedDenom c n` for `1 ≤ c` and `2 ≤ n`. -/
theorem denomLowerBoundPow_lt_reducedDenom {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    denomLowerBoundPow c n < (reducedDenom c n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hgcd : seqGcd c 2 = 1 := by
      rw [seqGcd_succ, seqA_succ_succ, seqA_one, seqA_zero, add_comm]
      simp
    have hden : (reducedDenom c 2 : ℝ) = (c : ℝ) := by
      rw [reducedDenom_succ, hgcd, seqA_one, Nat.div_one]
    have hpow : denomLowerBoundPow c 2 = (c : ℝ) / 2 := by
      rw [denomLowerBoundPow_def]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      rw [show (2 : ℝ) * 2 - 3 = 1 by norm_num, Real.one_rpow, mul_one]
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    rw [hden, hpow]
    linarith
  · have hn2 : 2 ≤ n := by omega
    rw [denomLowerBoundPow_def, reducedDenom_cast_eq_div hc]
    have hden_pos := denom_factor_pos (c := c) hn2
    have hgcd_pos : (0 : ℝ) < seqGcd c n := Nat.cast_pos.mpr (seqGcd_pos hc n)
    have hnum : (c : ℝ) ^ (n - 1) < (seqA c (n - 1) : ℝ) := by
      exact_mod_cast pow_lt_seqA hc (by omega : 2 ≤ n - 1)
    have hden :
        (seqGcd c n : ℝ) ≤
          2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
            (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) :=
      seqGcd_le_bound hc hn2
    calc
      (c : ℝ) ^ (n - 1) /
          (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
            (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))
        < (seqA c (n - 1) : ℝ) /
            (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
              (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) :=
          div_lt_div_of_pos_right hnum hden_pos
      _ ≤ (seqA c (n - 1) : ℝ) / (seqGcd c n : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hgcd_pos hden

private theorem one_lt_reducedDenom_of_lt_seqA {c n : ℕ} (hc : 1 ≤ c)
    (hlt : (seqGcd c n : ℝ) < (seqA c (n - 1) : ℝ)) :
    1 < reducedDenom c n := by
  have hg_lt : seqGcd c n < seqA c (n - 1) := by exact_mod_cast hlt
  have hdvd : seqGcd c n ∣ seqA c (n - 1) := by
    rw [seqGcd_def]
    exact Nat.gcd_dvd_right _ _
  have hmul : seqA c (n - 1) = seqGcd c n * reducedDenom c n := by
    rw [reducedDenom_def]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hg_pos : 0 < seqGcd c n := seqGcd_pos hc n
  nlinarith

/-- Lower bound `boundEven c n ≤ denomLowerBoundPow c n` for even `c ≥ 2` and `n ≥ 2`. -/
theorem boundEven_le_denomLowerBoundPow {c n : ℕ} (hc : 2 ≤ c) (heven : Even c) (hn : 2 ≤ n) :
    boundEven c n ≤ denomLowerBoundPow c n := by
  rw [boundEven_def, denomLowerBoundPow_def]
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  have h2n3_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hU_pos : 0 < (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by positivity
  have hbase_pos : 0 < primeBaseConst c := primeBaseConst_pos c
  have hden_pos :
      0 < 2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
        (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by positivity
  rw [div_le_div_iff₀ hU_pos hden_pos]
  have hsqrt : Real.sqrt 2 * primeBaseConst c ≤ Real.sqrt (c : ℝ) :=
    sqrt_two_mul_primeBaseConst_le_sqrt (by omega) heven
  have hpow_le :
      (2 : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) * (primeBaseConst c) ^ (n - 2) ≤
        (c : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) := by
    have h0 := Real.rpow_le_rpow (by positivity) hsqrt (by linarith : 0 ≤ (n : ℝ) - 2)
    rw [Real.mul_rpow (by positivity) hbase_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hc_pos.le] at h0
    have h1 : (primeBaseConst c) ^ ((n : ℝ) - 2) = (primeBaseConst c) ^ (n - 2) := by
      rw [← hn2, Real.rpow_natCast]
    rwa [h1] at h0
  have h2split : (2 : ℝ) ^ (n - 1) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - 1), hn1, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hcsplit : (c : ℝ) ^ (n - 1) =
      (c : ℝ) ^ ((n : ℝ) / 2) * (c : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) := by
    rw [← Real.rpow_natCast (c : ℝ) (n - 1), hn1, ← Real.rpow_add hc_pos]
    congr 1
    ring
  have h2ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hleft_eq :
      ((c : ℝ) / 2) ^ ((n : ℝ) / 2) *
          (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
            (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) =
        (c : ℝ) ^ ((n : ℝ) / 2) *
          ((2 : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) * (primeBaseConst c) ^ (n - 2)) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by
    rw [Real.div_rpow hc_pos.le (by norm_num), h2split]
    field_simp
  have hright_eq :
      (c : ℝ) ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) =
        (c : ℝ) ^ ((n : ℝ) / 2) * (c : ℝ) ^ (1 / 2 * ((n : ℝ) - 2)) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by
    rw [hcsplit]
  rw [hleft_eq, hright_eq]
  gcongr

/-- For even `c ≥ 2` and `n ≥ 2`, `1 < reducedDenom c n`. -/
theorem one_lt_reducedDenom_of_even {c n : ℕ} (hc : 2 ≤ c) (heven : Even c) (hn : 2 ≤ n) :
    1 < reducedDenom c n := by
  have h1 : 1 ≤ boundEven c n := one_le_boundEven hc heven hn
  have h2 : boundEven c n ≤ denomLowerBoundPow c n :=
    boundEven_le_denomLowerBoundPow hc heven hn
  have h3 : denomLowerBoundPow c n < (reducedDenom c n : ℝ) :=
    denomLowerBoundPow_lt_reducedDenom (by omega) hn
  exact Nat.one_lt_cast.mp ((h1.trans h2).trans_lt h3)

private theorem rpow_sub_le_denomLowerBoundPow {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n)
    {α β : ℝ} (hsum : α * (n : ℝ) - β + (1 - α) * ((n : ℝ) - 2) = (n : ℝ) - 1)
    (hbase : primeBaseConst c ≤ (c : ℝ) ^ (1 - α)) :
    (c : ℝ) ^ (α * (n : ℝ) - β) /
        (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) ≤
      denomLowerBoundPow c n := by
  rw [denomLowerBoundPow_def]
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  have h2n3_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hbase_pos : 0 < primeBaseConst c := primeBaseConst_pos c
  have hden1 :
      0 < 2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by positivity
  have hden2 :
      0 < 2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
        (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hpow :
      (primeBaseConst c) ^ (n - 2) ≤ (c : ℝ) ^ ((1 - α) * ((n : ℝ) - 2)) := by
    rw [← Real.rpow_natCast (primeBaseConst c) (n - 2), hn2, Real.rpow_mul hc_pos.le]
    exact Real.rpow_le_rpow hbase_pos.le hbase (by linarith)
  have hmul :
      (c : ℝ) ^ (α * (n : ℝ) - β) * (primeBaseConst c) ^ (n - 2) ≤ (c : ℝ) ^ (n - 1) := by
    calc
      (c : ℝ) ^ (α * (n : ℝ) - β) * (primeBaseConst c) ^ (n - 2)
        ≤ (c : ℝ) ^ (α * (n : ℝ) - β) * (c : ℝ) ^ ((1 - α) * ((n : ℝ) - 2)) := by gcongr
      _ = (c : ℝ) ^ (α * (n : ℝ) - β + (1 - α) * ((n : ℝ) - 2)) :=
          (Real.rpow_add hc_pos _ _).symm
      _ = (c : ℝ) ^ ((n : ℝ) - 1) := by rw [hsum]
      _ = (c : ℝ) ^ (n - 1) := by rw [← hn1, Real.rpow_natCast]
  calc
    (c : ℝ) ^ (α * (n : ℝ) - β) *
        (2 ^ (n - 1) * (primeBaseConst c) ^ (n - 2) *
          (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))
      = ((c : ℝ) ^ (α * (n : ℝ) - β) * (primeBaseConst c) ^ (n - 2)) *
          (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := by ring
    _ ≤ (c : ℝ) ^ (n - 1) *
          (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := by gcongr

/-- Lower bound `boundGeFive c n ≤ denomLowerBoundPow c n` when all odd prime factors of `c`
are at least `5`. -/
theorem boundGeFive_le_denomLowerBoundPow_of_ge_five {c n : ℕ}
    (hc : 5 ≤ c) (hp5 : ∀ p ∈ oddPrimes c, 5 ≤ p) (hn : 2 ≤ n) :
    boundGeFive c n ≤ denomLowerBoundPow c n := by
  rw [boundGeFive_def]
  have hbase := primeBaseConst_le_rpow_quarter_of_ge_five (by omega) hp5
  refine rpow_sub_le_denomLowerBoundPow (by omega) hn (α := (3 : ℝ) / 4) (β := 1 / 2)
    (by ring) ?_
  simpa [show (1 : ℝ) - (3 : ℝ) / 4 = 1 / 4 by norm_num] using hbase

/-- For `c ≥ 5` whose odd prime factors are all at least `5`, and `n ≥ 2`,
`1 < reducedDenom c n`. -/
theorem one_lt_reducedDenom_of_primeFactors_ge_five {c n : ℕ}
    (hc : 5 ≤ c) (hp5 : ∀ p ∈ oddPrimes c, 5 ≤ p) (hn : 2 ≤ n) :
    1 < reducedDenom c n := by
  have hcard : 5 ^ (oddPrimes c).card ≤ c := by
    calc
      5 ^ (oddPrimes c).card = ∏ _p ∈ oddPrimes c, 5 := by simp
      _ ≤ ∏ p ∈ oddPrimes c, p := Finset.prod_le_prod hp5
      _ ≤ c := prod_oddPrimes_le (by omega)
  have h1 : 1 < boundGeFive c n := one_lt_boundGeFive hc hcard hn
  have h2 : boundGeFive c n ≤ denomLowerBoundPow c n :=
    boundGeFive_le_denomLowerBoundPow_of_ge_five hc hp5 hn
  have h3 : denomLowerBoundPow c n ≤ (reducedDenom c n : ℝ) :=
    denomLowerBoundPow_le_reducedDenom (by omega) hn
  exact Nat.one_lt_cast.mp ((h1.trans_le h2).trans_le h3)

/-- Lower bound `boundGeFive c n ≤ denomLowerBoundPow c n` when `c ≥ 9` is divisible by `9`. -/
theorem boundGeFive_le_denomLowerBoundPow_of_nine_dvd {c n : ℕ}
    (hc : 9 ≤ c) (h9 : 9 ∣ c) (hn : 2 ≤ n) :
    boundGeFive c n ≤ denomLowerBoundPow c n := by
  rw [boundGeFive_def]
  have hbase := primeBaseConst_le_rpow_quarter_of_nine_dvd (by omega) h9
  refine rpow_sub_le_denomLowerBoundPow (by omega) hn (α := (3 : ℝ) / 4) (β := 1 / 2)
    (by ring) ?_
  simpa [show (1 : ℝ) - (3 : ℝ) / 4 = 1 / 4 by norm_num] using hbase

/-- For `c ≥ 9` divisible by `9` and `n ≥ 2`, `1 < reducedDenom c n`. -/
theorem one_lt_reducedDenom_of_nine_dvd {c n : ℕ}
    (hc : 9 ≤ c) (h9 : 9 ∣ c) (hn : 2 ≤ n) :
    1 < reducedDenom c n := by
  have h3mem : 3 ∈ oddPrimes c :=
    mem_oddPrimes.mpr ⟨Nat.prime_three, dvd_trans (by decide) h9, by decide, by omega⟩
  set S := (oddPrimes c).erase 3
  have hcard_eq : (oddPrimes c).card = S.card + 1 := (Finset.card_erase_add_one h3mem).symm
  have h5S : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    rw [Finset.mem_erase, mem_oddPrimes] at hp
    have hp2 : 2 ≤ p := hp.2.1.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp.2.1 (by decide)
  have hcard : 5 ^ (oddPrimes c).card ≤ c := by
    rw [hcard_eq, pow_succ']
    calc
      5 * 5 ^ S.card = 5 * ∏ _p ∈ S, 5 := by simp
      _ ≤ 9 * ∏ p ∈ S, p :=
          Nat.mul_le_mul (by decide) (Finset.prod_le_prod h5S)
      _ ≤ c := nine_mul_prod_oddPrimes_erase_three_le (by omega) h9
  have h1 : 1 < boundGeFive c n := one_lt_boundGeFive (by omega) hcard hn
  have h2 : boundGeFive c n ≤ denomLowerBoundPow c n :=
    boundGeFive_le_denomLowerBoundPow_of_nine_dvd hc h9 hn
  have h3 : denomLowerBoundPow c n ≤ (reducedDenom c n : ℝ) :=
    denomLowerBoundPow_le_reducedDenom (by omega) hn
  exact Nat.one_lt_cast.mp ((h1.trans_le h2).trans_le h3)

/-- Lower bound `boundThreeMul c n ≤ denomLowerBoundPow c n` when `c ≥ 15` is divisible by `3`
and has at least two distinct odd prime factors. -/
theorem boundThreeMul_le_denomLowerBoundPow {c n : ℕ}
    (hc : 15 ≤ c) (h3 : 3 ∣ c) (hj : 2 ≤ (oddPrimes c).card) (hn : 2 ≤ n) :
    boundThreeMul c n ≤ denomLowerBoundPow c n := by
  rw [boundThreeMul_def]
  have hbase := primeBaseConst_le_rpow_two_fifths (by omega) h3 hj
  refine rpow_sub_le_denomLowerBoundPow (by omega) hn (α := (3 : ℝ) / 5) (β := 1 / 5)
    (by ring) ?_
  simpa [show (1 : ℝ) - (3 : ℝ) / 5 = 2 / 5 by norm_num] using hbase

/-- For `c ≥ 15` divisible by `3` with at least two distinct odd prime factors, and `n ≥ 2`,
`1 < reducedDenom c n`. -/
theorem one_lt_reducedDenom_of_three_dvd_card_ge_two {c n : ℕ}
    (hc : 15 ≤ c) (h3 : 3 ∣ c) (hj : 2 ≤ (oddPrimes c).card) (hn : 2 ≤ n) :
    1 < reducedDenom c n := by
  have h3mem : 3 ∈ oddPrimes c :=
    mem_oddPrimes.mpr ⟨Nat.prime_three, h3, by decide, by omega⟩
  set S := (oddPrimes c).erase 3
  have hcard_add : S.card + 1 = (oddPrimes c).card := Finset.card_erase_add_one h3mem
  have hcard_eq : (oddPrimes c).card - 1 = S.card := by omega
  have h5S : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    rw [Finset.mem_erase, mem_oddPrimes] at hp
    have hp2 : 2 ≤ p := hp.2.1.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp.2.1 (by decide)
  have hcard : 3 * 5 ^ ((oddPrimes c).card - 1) ≤ c := by
    rw [hcard_eq]
    calc
      3 * 5 ^ S.card = 3 * ∏ _p ∈ S, 5 := by simp
      _ ≤ 3 * ∏ p ∈ S, p := Nat.mul_le_mul_left 3 (Finset.prod_le_prod h5S)
      _ ≤ c := three_mul_prod_oddPrimes_erase_three_le (by omega) h3
  have h1 : 1 < boundThreeMul c n := one_lt_boundThreeMul hc hj hcard hn
  have h2 : boundThreeMul c n ≤ denomLowerBoundPow c n :=
    boundThreeMul_le_denomLowerBoundPow hc h3 hj hn
  have h3' : denomLowerBoundPow c n ≤ (reducedDenom c n : ℝ) :=
    denomLowerBoundPow_le_reducedDenom (by omega) hn
  exact Nat.one_lt_cast.mp ((h1.trans_le h2).trans_le h3')

/-- For `c = 3` and `n ≥ 2`, `1 < reducedDenom 3 n`. -/
theorem one_lt_reducedDenom_three {n : ℕ} (hn : 2 ≤ n) : 1 < reducedDenom 3 n := by
  rcases le_or_gt n 15 with hn15 | hn16
  · exact one_lt_reducedDenom_three_of_two_le_le_fifteen hn hn15
  · rcases le_or_gt n 34 with hn34 | hn35
    · have hmid := seqA_three_mid_range_gt_denom hn16 hn34
      have hgcd := seqGcd_le_bound (c := 3) (n := n) (by decide) hn
      rw [primeBaseConst_three, oddPrimes_three, Finset.card_singleton] at hgcd
      norm_num [Real.sqrt_eq_rpow] at hgcd hmid
      exact one_lt_reducedDenom_of_lt_seqA (by decide) (hgcd.trans_lt hmid)
    · have h1 : 1 < denomLowerBound 3 n := one_lt_denomLowerBound_three_of_thirtyfive_le hn35
      have h2 : denomLowerBound 3 n ≤ (reducedDenom 3 n : ℝ) :=
        denomLowerBound_le_reducedDenom (by decide) hn
      exact Nat.one_lt_cast.mp (h1.trans_le h2)

/-- For every `c ≥ 2` and `n ≥ 2`, `1 < reducedDenom c n`. -/
theorem one_lt_reducedDenom {c n : ℕ} (hc : 2 ≤ c) (hn : 2 ≤ n) : 1 < reducedDenom c n := by
  rcases Nat.even_or_odd c with heven | hodd
  · exact one_lt_reducedDenom_of_even hc heven hn
  · by_cases hp5 : ∀ p ∈ oddPrimes c, 5 ≤ p
    · obtain ⟨p, hp_prime, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpdvd)) hodd
      have hp_odd : p ∈ oddPrimes c :=
        mem_oddPrimes.mpr ⟨hp_prime, hpdvd, hp2, by omega⟩
      have hc5 : 5 ≤ c := le_trans (hp5 p hp_odd) (Nat.le_of_dvd (by omega) hpdvd)
      exact one_lt_reducedDenom_of_primeFactors_ge_five hc5 hp5 hn
    · push Not at hp5
      obtain ⟨p, hp_mem, hp_lt⟩ := hp5
      have hp3 : 3 ≤ p := three_le_of_mem_oddPrimes hp_mem
      have hp_eq : p = 3 := by
        have hp_prime := (mem_oddPrimes.mp hp_mem).1
        by_contra hne
        have hp4 : p = 4 := by omega
        subst hp4
        exact absurd hp_prime (by decide)
      subst hp_eq
      have h3dvd : 3 ∣ c := (mem_oddPrimes.mp hp_mem).2.1
      have hcard_pos : 1 ≤ (oddPrimes c).card := Finset.card_pos.mpr ⟨3, hp_mem⟩
      rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard2
      · have hsingleton : oddPrimes c = {3} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1.symm
          have h3q : (3 : ℕ) ∈ ({q} : Finset ℕ) := hq ▸ hp_mem
          rw [Finset.mem_singleton] at h3q
          rw [hq, h3q]
        have hpf : c.primeFactors = {3} := by
          ext q
          rw [Finset.mem_singleton]
          constructor
          · intro hq
            have hq2 : q ≠ 2 := by
              rintro rfl
              exact (Nat.not_odd_iff_even.mpr
                (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))) hodd
            have hq_odd : q ∈ oddPrimes c := by
              rw [oddPrimes_def, Finset.mem_filter]
              exact ⟨hq, hq2⟩
            rw [hsingleton, Finset.mem_singleton] at hq_odd
            exact hq_odd
          · rintro rfl
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, by omega⟩
        have hc_ne : c ≠ 0 := by omega
        have hc_pow : c = 3 ^ (c.factorization 3) := by
          calc
            c = ∏ q ∈ c.primeFactors, q ^ (c.factorization q) :=
                Nat.prod_primeFactors_pow_factorization hc_ne
            _ = ∏ q ∈ ({3} : Finset ℕ), q ^ (c.factorization q) := by rw [hpf]
            _ = 3 ^ (c.factorization 3) := Finset.prod_singleton _ _
        set k := c.factorization 3
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_zero : k = 0 := by omega
          rw [hk_zero, pow_zero] at hc_pow
          omega
        rcases eq_or_lt_of_le hk1 with hk_one | hk2
        · have hc3 : c = 3 := by rw [hc_pow, ← hk_one, pow_one]
          subst hc3
          exact one_lt_reducedDenom_three hn
        · have h9dvd : 9 ∣ c := by
            rw [hc_pow, show k = (k - 2) + 2 by omega, pow_add]
            exact ⟨3 ^ (k - 2), by ring⟩
          have hc9 : 9 ≤ c := Nat.le_of_dvd (by omega) h9dvd
          exact one_lt_reducedDenom_of_nine_dvd hc9 h9dvd hn
      · have hj2 : 2 ≤ (oddPrimes c).card := hcard2
        set S := (oddPrimes c).erase 3
        have hS_pos : 0 < S.card := by
          rw [Finset.card_erase_of_mem hp_mem]
          omega
        obtain ⟨q, hqS⟩ := Finset.card_pos.mp hS_pos
        have hq5 : 5 ≤ q := by
          rw [Finset.mem_erase, mem_oddPrimes] at hqS
          have hq2 : 2 ≤ q := hqS.2.1.two_le
          by_contra hlt
          have hq4 : q = 4 := by omega
          subst hq4
          exact absurd hqS.2.1 (by decide)
        have hq_le_prod : q ≤ ∏ p ∈ S, p :=
          Finset.single_le_prod (f := fun p : ℕ ↦ p)
            (fun p hp ↦ (mem_oddPrimes.mp (Finset.mem_of_mem_erase hp)).1.one_le) hqS
        have hc15 : 15 ≤ c := by
          calc
            15 = 3 * 5 := by norm_num
            _ ≤ 3 * q := Nat.mul_le_mul_left 3 hq5
            _ ≤ 3 * ∏ p ∈ S, p := Nat.mul_le_mul_left 3 hq_le_prod
            _ ≤ c := three_mul_prod_oddPrimes_erase_three_le (by omega) h3dvd
        exact one_lt_reducedDenom_of_three_dvd_card_ge_two hc15 h3dvd hj2 hn

/-- Arithmetic proof that for `c ≥ 2` and `n ≥ 2`, `seqX c n` is never an integer. -/
theorem second_solution_not_int {c n : ℕ} (hc : 2 ≤ c) (hn : 2 ≤ n) :
    ¬ ∃ k : ℤ, seqX c n = k :=
  (one_lt_reducedDenom_iff_not_isInt (by omega) (by omega)).mp (one_lt_reducedDenom hc hn)

/-- Arithmetic classification for `c ≥ 2`: `seqX c n` is an integer if and only if
`n = 0` or `n = 1`. -/
theorem second_solution_iff {c : ℕ} (hc : 2 ≤ c) (n : ℕ) :
    (∃ k : ℤ, seqX c n = k) ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_contra hne
    exact second_solution_not_int hc (by omega) h
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨(c : ℤ), by simp⟩

end Papers.arxiv_2012_12655

end
