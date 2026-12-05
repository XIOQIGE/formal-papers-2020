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
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2012_12655.Sequence

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Consecutive
import Mathlib.Tactic

/-!
# Exponential Generating Function and Congruence Properties of `seqA`

Formalization of the arithmetic recurrence properties, factorial lower bound, exponential
generating function, explicit semifactorial expansion, and prime-power divisibility constraints
for `seqA` and `seqGcd` from Yasushi Ieno, "A newly-generalized problem from a problem for the
Mathematical Olympiad and the methods to solve it" (`arXiv:2012.12655v1`).

## Main declarations

- `seqGcd_dvd_seqA_succ_succ`, `seqGcd_dvd_seqGcd_succ`, `seqGcd_dvd_seqGcd_of_le`,
  `seqGcd_dvd_seqA_of_le`: divisibility propagation of `seqGcd c m` along `seqGcd` and `seqA`.
- `factorial_le_seqA_sq`, `sqrt_factorial_le_seqA`: factorial lower bound `√(n!) ≤ seqA c n` for
  `1 ≤ c`.
- `egfSeqA`, `derivative_derivative_egfSeqA`, `derivative_egfSeqA`, `egfSeqA_eq_exp`: exponential
  generating function `F(x) = ∑ a_n / n! * x^n` and its closed form `exp(c x) * exp(x^2 / 2)`.
- `seqA_eq_sum_doubleFactorial`: explicit semifactorial summation formula for `seqA c n`.
- `seqA_modEq_pow_of_dvd`, `prime_dvd_seqGcd_imp`: odd-prime congruence `seqA c n ≡ c^n [MOD p]`
  when `p ∣ n`, and prime-divisor restriction `p = 2 ∨ p ∣ c` for `p ∣ seqGcd c n`.
- `erratum_cor4_proof_mod`: counterexample `¬ (seqA 2 3 ≡ 1 [MOD 3])` to the intermediate
  congruence `a_{pm} ≡ 1 (mod p)` stated in the compiled proof of the prime-divisor property.
-/

@[expose] public section

namespace Papers.arxiv_2012_12655

open scoped Nat

/-! ### GCD divisibility along the recurrence -/

/-- For all `c` and `n`, `seqGcd c (n + 1)` divides `seqA c (n + 2)`. -/
theorem seqGcd_dvd_seqA_succ_succ (c n : ℕ) : seqGcd c (n + 1) ∣ seqA c (n + 2) := by
  rw [seqGcd_succ, seqA_succ_succ]
  exact dvd_add
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

/-- For all `c` and `n`, `seqGcd c (n + 1)` divides `seqGcd c (n + 2)`. -/
theorem seqGcd_dvd_seqGcd_succ (c n : ℕ) : seqGcd c (n + 1) ∣ seqGcd c (n + 2) := by
  rw [seqGcd_succ c (n + 1)]
  refine Nat.dvd_gcd (seqGcd_dvd_seqA_succ_succ c n) ?_
  rw [seqGcd_succ]
  exact Nat.gcd_dvd_left _ _

/-- For all `c` and `1 ≤ m ≤ k`, `seqGcd c m` divides `seqGcd c k`. -/
theorem seqGcd_dvd_seqGcd_of_le (c : ℕ) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    seqGcd c m ∣ seqGcd c k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = (m' + 1) + d := ⟨k - (m' + 1), by omega⟩
  clear hmk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m' + 1 + d = m' + d + 1 by ring] at ih
    rw [show m' + 1 + (d + 1) = (m' + d) + 2 by ring]
    exact ih.trans (seqGcd_dvd_seqGcd_succ c (m' + d))

/-- For all `c`, `1 ≤ m`, and `m - 1 ≤ k`, `seqGcd c m` divides `seqA c k`. -/
theorem seqGcd_dvd_seqA_of_le (c : ℕ) {m k : ℕ} (hm : 1 ≤ m) (hmk : m - 1 ≤ k) :
    seqGcd c m ∣ seqA c k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hmk
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · rw [seqGcd_succ]
    exact Nat.gcd_dvd_right _ _
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine (seqGcd_dvd_seqGcd_of_le c hm hlt).trans ?_
    rw [seqGcd_succ]
    exact Nat.gcd_dvd_left _ _

/-! ### Factorial lower bound on `seqA` -/

/-- For `1 ≤ c` and every `n : ℕ`, `n ! ≤ (seqA c n) ^ 2`. -/
theorem factorial_le_seqA_sq {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : n ! ≤ (seqA c n) ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [seqA_one, Nat.factorial_one]
    exact Nat.one_le_pow 2 c hc
  | more k ih0 ih1 =>
    rw [seqA_succ_succ]
    have hc2 : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc
    have h1 : (k + 1)! ≤ c ^ 2 * seqA c (k + 1) ^ 2 := by
      simpa using Nat.mul_le_mul hc2 ih1
    have h2 : (k + 1) * (k + 1)! ≤ (k + 1) ^ 2 * seqA c k ^ 2 := by
      calc
        (k + 1) * (k + 1)! = (k + 1) ^ 2 * k ! := by
          rw [Nat.factorial_succ]
          ring
        _ ≤ (k + 1) ^ 2 * seqA c k ^ 2 := Nat.mul_le_mul_left _ ih0
    have hmul :
        c ^ 2 * seqA c (k + 1) ^ 2 + (k + 1) ^ 2 * seqA c k ^ 2 =
          (c * seqA c (k + 1)) ^ 2 + ((k + 1) * seqA c k) ^ 2 := by
      ring
    calc
      (k + 2)! = (k + 1)! + (k + 1) * (k + 1)! := by
        rw [Nat.factorial_succ]
        ring
      _ ≤ c ^ 2 * seqA c (k + 1) ^ 2 + (k + 1) ^ 2 * seqA c k ^ 2 := Nat.add_le_add h1 h2
      _ = (c * seqA c (k + 1)) ^ 2 + ((k + 1) * seqA c k) ^ 2 := hmul
      _ ≤ (c * seqA c (k + 1) + (k + 1) * seqA c k) ^ 2 := by
        rw [add_sq]
        omega

/-- For `1 ≤ c` and every `n : ℕ`, `Real.sqrt (n ! : ℝ) ≤ (seqA c n : ℝ)`. -/
theorem sqrt_factorial_le_seqA {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    Real.sqrt (n ! : ℝ) ≤ (seqA c n : ℝ) := by
  have h : ((n ! : ℕ) : ℝ) ≤ ((seqA c n : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast factorial_le_seqA_sq hc n
  calc
    Real.sqrt (n ! : ℝ) ≤ Real.sqrt ((seqA c n : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = (seqA c n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-! ### Exponential generating function -/

/-- Exponential generating function `∑_{n=0}^∞ (seqA c n / n!) X^n` in `PowerSeries ℚ`. -/
noncomputable def egfSeqA (c : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (seqA c n : ℚ) / (n ! : ℚ)

/-- Definitional unfolding of `egfSeqA`. -/
theorem egfSeqA_def (c : ℕ) :
    egfSeqA c = PowerSeries.mk (fun n ↦ (seqA c n : ℚ) / (n ! : ℚ)) := rfl

/-- Coefficient formula for `egfSeqA c`. -/
@[simp] theorem coeff_egfSeqA (c n : ℕ) :
    PowerSeries.coeff n (egfSeqA c) = (seqA c n : ℚ) / (n ! : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `egfSeqA c`. -/
@[simp] theorem constantCoeff_egfSeqA (c : ℕ) :
    PowerSeries.constantCoeff (egfSeqA c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_egfSeqA]
  simp

/-- Constant term of the formal derivative of `egfSeqA c`. -/
theorem constantCoeff_derivative_egfSeqA (c : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.derivative (egfSeqA c)) = c := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative, coeff_egfSeqA]
  simp

/-- Second-order formal differential equation satisfied by `egfSeqA c`. -/
theorem derivative_derivative_egfSeqA (c : ℕ) :
    PowerSeries.derivative (PowerSeries.derivative (egfSeqA c)) =
      (PowerSeries.C (c : ℚ) + PowerSeries.X) * PowerSeries.derivative (egfSeqA c) + egfSeqA c := by
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_derivative, coeff_egfSeqA, map_add, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_derivative_egfSeqA,
      constantCoeff_egfSeqA]
    rw [seqA_succ_succ, seqA_one, seqA_zero]
    push_cast
    norm_num
  | succ m =>
    have hm1 : ((m + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm2 : ((m + 2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
    have hm3 : ((m + 3)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 3))
    simp only [map_add, add_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_egfSeqA]
    have hfac2 : ((m + 2)! : ℚ) = ((m : ℚ) + 2) * ((m + 1)! : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac3 : ((m + 3)! : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m + 1)! : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hrec : (seqA c (m + 3) : ℚ) =
        (c : ℚ) * (seqA c (m + 2) : ℚ) + ((m : ℚ) + 2) * (seqA c (m + 1) : ℚ) := by
      rw [seqA_succ_succ]
      push_cast
      ring
    rw [hfac3, hfac2, hrec]
    push_cast
    field_simp
    ring

/-- First-order formal differential equation satisfied by `egfSeqA c`. -/
theorem derivative_egfSeqA (c : ℕ) :
    PowerSeries.derivative (egfSeqA c) = (PowerSeries.C (c : ℚ) + PowerSeries.X) * egfSeqA c := by
  set F := egfSeqA c
  set H := PowerSeries.derivative F - (PowerSeries.C (c : ℚ) + PowerSeries.X) * F
  have hconst : PowerSeries.constantCoeff H = PowerSeries.constantCoeff (0 : PowerSeries ℚ) := by
    rw [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      constantCoeff_derivative_egfSeqA, constantCoeff_egfSeqA, map_zero]
    ring
  have hderiv : PowerSeries.derivative H = PowerSeries.derivative (0 : PowerSeries ℚ) := by
    rw [map_sub, Derivation.leibniz, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X,
      zero_add, smul_eq_mul, smul_eq_mul, mul_one, map_zero, derivative_derivative_egfSeqA]
    ring
  exact sub_eq_zero.mp (PowerSeries.derivative.ext hderiv hconst)

private theorem derivative_rescale_rat (a : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.derivative (PowerSeries.rescale a f) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative f) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
  ring

private theorem subst_C_rat (a : ℚ) {g : PowerSeries ℚ} (hg : PowerSeries.HasSubst g) :
    (PowerSeries.C a).subst g = PowerSeries.C a := by
  rw [PowerSeries.C_eq_algebraMap, ← PowerSeries.coe_substAlgHom hg, AlgHom.commutes,
    ← PowerSeries.C_eq_algebraMap]

/-- Closed form `egfSeqA c = exp(c X) * exp(X^2 / 2)` in `PowerSeries ℚ`. -/
theorem egfSeqA_eq_exp (c : ℕ) :
    egfSeqA c =
      PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ) *
        (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2) := by
  set G1 : PowerSeries ℚ := PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)
  set G2 : PowerSeries ℚ :=
    (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)
  set G : PowerSeries ℚ := G1 * G2
  have hg2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (R := ℚ) (by norm_num)
  have hconstG1 : PowerSeries.constantCoeff G1 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  have hconstG2 : PowerSeries.constantCoeff G2 = 1 := by
    rw [PowerSeries.constantCoeff_subst_X_pow (R := ℚ) (S := ℚ) (by norm_num),
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
    simp
  have hconstG : PowerSeries.constantCoeff G = 1 := by
    rw [map_mul, hconstG1, hconstG2, mul_one]
  have hderivG1 : PowerSeries.derivative G1 = PowerSeries.C (c : ℚ) * G1 := by
    rw [derivative_rescale_rat, PowerSeries.derivative_exp]
  have hderivG2 : PowerSeries.derivative G2 = PowerSeries.X * G2 := by
    rw [PowerSeries.derivative_subst hg2, derivative_rescale_rat, PowerSeries.derivative_exp,
      PowerSeries.subst_mul hg2, subst_C_rat (1 / 2 : ℚ) hg2, PowerSeries.derivative_pow,
      PowerSeries.derivative_X]
    have h2 : ((2 : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 - 1) * 1 =
        PowerSeries.C (2 : ℚ) * PowerSeries.X := by
      rw [show (2 : ℕ) - 1 = 1 by rfl]
      simp only [Nat.cast_ofNat, map_ofNat, pow_one, mul_one]
    rw [h2]
    calc
      PowerSeries.C (1 / 2 : ℚ) * G2 * (PowerSeries.C (2 : ℚ) * PowerSeries.X) =
          (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (2 : ℚ)) * PowerSeries.X * G2 := by ring
      _ = PowerSeries.C ((1 / 2 : ℚ) * 2) * PowerSeries.X * G2 := by rw [← map_mul]
      _ = PowerSeries.X * G2 := by norm_num
  have hderivG : PowerSeries.derivative G = (PowerSeries.C (c : ℚ) + PowerSeries.X) * G := by
    rw [Derivation.leibniz, hderivG1, hderivG2, smul_eq_mul, smul_eq_mul]
    ring
  set D := egfSeqA c - G
  have hconstD : PowerSeries.constantCoeff D = 0 := by
    rw [map_sub, constantCoeff_egfSeqA, hconstG, sub_self]
  have hderivD : PowerSeries.derivative D = (PowerSeries.C (c : ℚ) + PowerSeries.X) * D := by
    rw [map_sub, derivative_egfSeqA, hderivG]
    ring
  have hcoeffD : ∀ n : ℕ, PowerSeries.coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hconstD]
      | succ m =>
        have h1 : PowerSeries.coeff m (PowerSeries.derivative D) =
            PowerSeries.coeff (m + 1) D * ((m : ℚ) + 1) :=
          PowerSeries.coeff_derivative D m
        have h2 : PowerSeries.coeff m (PowerSeries.derivative D) =
            (c : ℚ) * PowerSeries.coeff m D + PowerSeries.coeff m (PowerSeries.X * D) := by
          rw [hderivD, add_mul, map_add, PowerSeries.coeff_C_mul]
        have hm0 : PowerSeries.coeff m D = 0 := ih m (Nat.lt_succ_self m)
        have hxm : PowerSeries.coeff m (PowerSeries.X * D) = 0 := by
          cases m with
          | zero => simp
          | succ k =>
            rw [PowerSeries.coeff_succ_X_mul]
            exact ih k (by omega)
        have hmul0 : PowerSeries.coeff (m + 1) D * ((m : ℚ) + 1) = 0 := by
          rw [← h1, h2, hm0, hxm, mul_zero, add_zero]
        have hmne : ((m : ℚ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hmul0).resolve_right hmne
  exact sub_eq_zero.mp (PowerSeries.ext hcoeffD)

/-! ### Explicit semifactorial formula for `seqA` -/

private theorem two_mul_factorial_eq (s : ℕ) :
    (2 * s)! = 2 ^ s * s ! * (2 * s - 1)‼ := by
  cases s with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show (2 * m + 1) + 1 = 2 * (m + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-- Explicit semifactorial expansion for `seqA c n`. -/
theorem seqA_eq_sum_doubleFactorial (c n : ℕ) :
    seqA c n =
      ∑ s ∈ Finset.range (n / 2 + 1),
        c ^ (n - 2 * s) * Nat.choose n (2 * s) * Nat.doubleFactorial (2 * s - 1) := by
  have hcoeff := congrArg (PowerSeries.coeff n) (egfSeqA_eq_exp c)
  let f : ℕ × ℕ → ℚ := fun p ↦
    PowerSeries.coeff p.1 (PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)) *
      PowerSeries.coeff p.2
        ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2))
  have hswap :
      (∑ p ∈ Finset.antidiagonal n, f p) = ∑ p ∈ Finset.antidiagonal n, f p.swap :=
    Finset.Nat.sum_antidiagonal_swap.symm
  rw [coeff_egfSeqA, PowerSeries.coeff_mul] at hcoeff
  change (seqA c n : ℚ) / (n ! : ℚ) = ∑ p ∈ Finset.antidiagonal n, f p at hcoeff
  rw [hswap] at hcoeff
  have hrange :
      (∑ p ∈ Finset.antidiagonal n, f p.swap) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)) *
            PowerSeries.coeff k
              ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst
                (PowerSeries.X ^ 2)) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦
      PowerSeries.coeff m (PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)) *
        PowerSeries.coeff k
          ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2))) n
  rw [hrange] at hcoeff
  have hfilter :
      (Finset.range (n + 1)).filter (2 ∣ ·) = (Finset.range (n / 2 + 1)).image (2 * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, ⟨s, rfl⟩⟩
      exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by omega, dvd_mul_right 2 s⟩
  have hsum_even :
      (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)) *
          PowerSeries.coeff k
            ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2))) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        ((c : ℚ) ^ (n - 2 * s) * (1 / ((n - 2 * s)! : ℚ))) *
          ((1 / 2 : ℚ) ^ s * (1 / (s ! : ℚ))) := by
    have hite :
        (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.rescale (c : ℚ) (PowerSeries.exp ℚ)) *
            PowerSeries.coeff k
              ((PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2))) =
        ∑ k ∈ Finset.range (n + 1),
          if 2 ∣ k then
            ((c : ℚ) ^ (n - k) * (1 / ((n - k)! : ℚ))) *
              ((1 / 2 : ℚ) ^ (k / 2) * (1 / ((k / 2)! : ℚ)))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_subst_X_pow (R := ℚ) (S := ℚ) (by norm_num),
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter, hfilter, Finset.sum_image]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp
    · intro x _ y _ hxy
      dsimp at hxy
      omega
  rw [hsum_even] at hcoeff
  have hn_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq :
      (seqA c n : ℚ) =
        ∑ s ∈ Finset.range (n / 2 + 1),
          ((c ^ (n - 2 * s) * Nat.choose n (2 * s) * Nat.doubleFactorial (2 * s - 1) : ℕ) : ℚ) := by
    calc
      (seqA c n : ℚ) = (n ! : ℚ) * ((seqA c n : ℚ) / (n ! : ℚ)) := by
        field_simp
      _ = (n ! : ℚ) *
            ∑ s ∈ Finset.range (n / 2 + 1),
              ((c : ℚ) ^ (n - 2 * s) * (1 / ((n - 2 * s)! : ℚ))) *
                ((1 / 2 : ℚ) ^ s * (1 / (s ! : ℚ))) := by
        rw [hcoeff]
      _ = ∑ s ∈ Finset.range (n / 2 + 1),
            (n ! : ℚ) *
              (((c : ℚ) ^ (n - 2 * s) * (1 / ((n - 2 * s)! : ℚ))) *
                ((1 / 2 : ℚ) ^ s * (1 / (s ! : ℚ)))) := Finset.mul_sum _ _ _
      _ = ∑ s ∈ Finset.range (n / 2 + 1),
            ((c ^ (n - 2 * s) * Nat.choose n (2 * s) *
              Nat.doubleFactorial (2 * s - 1) : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hle : 2 * s ≤ n := by omega
        have hfac_nat :
            n ! = (n - 2 * s)! * 2 ^ s * s ! * (Nat.choose n (2 * s) * (2 * s - 1)‼) := by
          have hch := Nat.choose_mul_factorial_mul_factorial hle
          rw [two_mul_factorial_eq] at hch
          rw [← hch]
          ring
        have hfac_q :
            (n ! : ℚ) =
              ((n - 2 * s)! : ℚ) * (2 : ℚ) ^ s * (s ! : ℚ) *
                ((Nat.choose n (2 * s) : ℚ) * ((2 * s - 1)‼ : ℚ)) := by
          exact_mod_cast hfac_nat
        have hsub_ne : ((n - 2 * s)! : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * s))
        have hs_ne : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
        rw [hfac_q, one_div_pow]
        push_cast
        field_simp
  rw [← Nat.cast_sum] at hq
  exact Nat.cast_inj.mp hq

/-! ### Odd-prime congruence and prime divisor restriction -/

private theorem dvd_doubleFactorial_two_mul_sub_one {p s : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hs : 1 ≤ s) (hps : p ≤ 2 * s) :
    p ∣ (2 * s - 1)‼ := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_eq_prod_odd]
  have hp_odd : p % 2 = 1 := by
    have h2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact absurd ((hp.dvd_iff_eq (by decide)).mp hd) hp2
    · exact h1
  set i := (p - 3) / 2
  have hp_ge : 3 ≤ p := by have := hp.two_le; omega
  have hi_eq : 2 * (i + 1) + 1 = p := by omega
  have hi_mem : i ∈ Finset.range m := by
    rw [Finset.mem_range]
    omega
  have hdvd : 2 * (i + 1) + 1 ∣ ∏ j ∈ Finset.range m, (2 * (j + 1) + 1) :=
    Finset.dvd_prod_of_mem (fun j ↦ 2 * (j + 1) + 1) hi_mem
  rwa [hi_eq] at hdvd

/-- For an odd prime `p` dividing `n`, `seqA c n ≡ c ^ n [MOD p]`. -/
theorem seqA_modEq_pow_of_dvd {c p n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    seqA c n ≡ c ^ n [MOD p] := by
  rw [seqA_eq_sum_doubleFactorial, Finset.sum_range_succ']
  have h0 : c ^ (n - 2 * 0) * Nat.choose n (2 * 0) * Nat.doubleFactorial (2 * 0 - 1) = c ^ n := by
    simp
  rw [h0]
  have hdvd :
      p ∣ ∑ s ∈ Finset.range (n / 2),
        c ^ (n - 2 * (s + 1)) * Nat.choose n (2 * (s + 1)) *
          Nat.doubleFactorial (2 * (s + 1) - 1) := by
    refine Finset.dvd_sum fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rcases le_or_gt p (2 * (s + 1)) with hle | hlt
    · exact dvd_mul_of_dvd_right
        (dvd_doubleFactorial_two_mul_sub_one hp hp2 (Nat.succ_pos s) hle) _
    · have hch : p ∣ Nat.choose n (2 * (s + 1)) :=
        (hp.dvd_choose_iff hlt (by omega)).mpr ⟨0, by omega, by simpa using hpn⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hch _) _
  have hmod :
      (∑ s ∈ Finset.range (n / 2),
        c ^ (n - 2 * (s + 1)) * Nat.choose n (2 * (s + 1)) *
          Nat.doubleFactorial (2 * (s + 1) - 1)) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr hdvd
  simpa using hmod.add_right (c ^ n)

/-- For `1 ≤ c` and `1 ≤ n`, every prime factor `p` of `seqGcd c n` satisfies `p = 2 ∨ p ∣ c`. -/
theorem prime_dvd_seqGcd_imp {c n p : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hpd : p ∣ seqGcd c n) : p = 2 ∨ p ∣ c := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hne : c ≠ 0 := by omega
    have hle : n - 1 ≤ p * n := (Nat.sub_le n 1).trans (Nat.le_mul_of_pos_left n hp.pos)
    have hdvd_a : p ∣ seqA c (p * n) := hpd.trans (seqGcd_dvd_seqA_of_le c hn hle)
    have hmod : seqA c (p * n) ≡ c ^ (p * n) [MOD p] :=
      seqA_modEq_pow_of_dvd hp hp2 (dvd_mul_right p n)
    have hzero : 0 ≡ c ^ (p * n) [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hdvd_a).symm.trans hmod
    have hpow : p ∣ c ^ (p * n) := Nat.modEq_zero_iff_dvd.mp hzero.symm
    have hmem : p ∈ (c ^ (p * n)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpow, pow_ne_zero _ hne⟩
    rw [Nat.primeFactors_pow c (mul_pos hp.pos hn).ne'] at hmem
    exact (Nat.mem_primeFactors.mp hmem).2.1

/-- Counterexample showing `seqA 2 3 ≢ 1 [MOD 3]`, refuting the intermediate congruence
`a_{pm} ≡ 1 (mod p)` in the compiled proof of the prime-divisor classification. -/
theorem erratum_cor4_proof_mod : ¬ (seqA 2 3 ≡ 1 [MOD 3]) := by
  rw [seqA_succ_succ, seqA_succ_succ, seqA_one, seqA_zero, Nat.ModEq]
  norm_num

end Papers.arxiv_2012_12655

end
