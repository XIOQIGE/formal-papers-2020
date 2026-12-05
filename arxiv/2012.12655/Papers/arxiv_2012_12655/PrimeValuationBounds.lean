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
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Prime Valuation and Divisor Bounds for the Generalized Recurrence

This module establishes the prime-valuation, divisor, and asymptotic bounds used in the
arithmetic analysis of the recurrence sequence `x_{n+1} = c + n / x_n` (`x_0 = 1`) for a
positive integer parameter `c`.

## Main declarations

* `oddPrimes`, `primeBaseConst`: the finite set of odd prime factors of `c` and the base
  constant `∏ p ∈ oddPrimes c, p ^ (1 / (p - 1))`.
* `padicValNat_doubleFactorial_two_mul_sub_one`, `padicValNat_doubleFactorial_le_real`,
  `rpow_padicValNat_doubleFactorial_le`: exact `p`-adic valuation of `(2 * n - 1)‼` at odd
  primes `p` and its logarithmic and power upper bounds.
* `nat_le_two_pow_mul_prod_oddPrimes_bound`: upper bound on divisors `d` of `2 ^ n * (2 * n - 1)‼`
  supported on `{2} ∪ oddPrimes c`.
* `tendsto_sqrt_factorial_div_exp_poly`: divergence to `+∞` of
  `Real.sqrt ((n - 1)!) / (2 ^ (n - 1) * C ^ (n - 2) * (2 * n - 3) ^ (j / 2))` as `n → ∞`.
* `boundEven`, `boundGeFive`, `boundThreeMul` and their lower bounds (`≥ 1` or `> 1`) for the
  case split on `c ≥ 2` according to whether `c` is even, has all odd prime factors `≥ 5` or
  is divisible by `9`, or is divisible by `3` with at least two distinct odd prime factors.
-/

@[expose] public section

namespace Papers.arxiv_2012_12655

open scoped Nat

/-! ### Odd prime factors and base constant -/

/-- The finite set of odd prime factors of a natural number `c`. -/
def oddPrimes (c : ℕ) : Finset ℕ := c.primeFactors.filter (· ≠ 2)

/-- Definitional unfolding lemma for `oddPrimes`. -/
theorem oddPrimes_def (c : ℕ) : oddPrimes c = c.primeFactors.filter (· ≠ 2) := rfl

/-- Membership characterization for `oddPrimes c`. -/
@[simp]
theorem mem_oddPrimes {c p : ℕ} :
    p ∈ oddPrimes c ↔ Nat.Prime p ∧ p ∣ c ∧ p ≠ 2 ∧ c ≠ 0 := by
  rw [oddPrimes, Finset.mem_filter, Nat.mem_primeFactors]; tauto

/-- Membership characterization for `oddPrimes c` when `c ≠ 0`. -/
theorem mem_oddPrimes_of_ne_zero {c p : ℕ} (hc : c ≠ 0) :
    p ∈ oddPrimes c ↔ Nat.Prime p ∧ p ∣ c ∧ p ≠ 2 := by simp [hc]

/-- Every member of `oddPrimes c` is at least `3`. -/
theorem three_le_of_mem_oddPrimes {c p : ℕ} (hp : p ∈ oddPrimes c) : 3 ≤ p := by
  rw [mem_oddPrimes] at hp; have := hp.1.two_le; omega

private theorem five_le_of_mem_oddPrimes_erase_three {c p : ℕ}
    (hp : p ∈ (oddPrimes c).erase 3) : 5 ≤ p := by
  rw [Finset.mem_erase, mem_oddPrimes] at hp
  have := hp.2.1.two_le
  by_contra
  have : p = 4 := by omega
  subst this
  exact absurd hp.2.1 (by decide)

private theorem real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- The base constant `\prod_{p \in \mathrm{oddPrimes}(c)} p^{1/(p - 1)}`. -/
noncomputable def primeBaseConst (c : ℕ) : ℝ :=
  ∏ p ∈ oddPrimes c, (p : ℝ) ^ (1 / ((p : ℝ) - 1))

/-- Definitional unfolding lemma for `primeBaseConst`. -/
theorem primeBaseConst_def (c : ℕ) :
    primeBaseConst c = ∏ p ∈ oddPrimes c, (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := rfl

/-- The base constant `primeBaseConst c` is strictly positive for every `c`. -/
theorem primeBaseConst_pos (c : ℕ) : 0 < primeBaseConst c := by
  rw [primeBaseConst_def]
  exact Finset.prod_pos fun p hp ↦ Real.rpow_pos_of_pos
    (by exact_mod_cast (by have := three_le_of_mem_oddPrimes hp; omega : 0 < p)) _

/-- The product of all odd prime factors of `c` is at most `c` for `1 ≤ c`. -/
theorem prod_oddPrimes_le {c : ℕ} (hc : 1 ≤ c) : (∏ p ∈ oddPrimes c, p) ≤ c :=
  Nat.le_of_dvd hc ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd c))

/-- If `c ≥ 1` is even, twice the product of its odd prime factors is at most `c`. -/
theorem two_mul_prod_oddPrimes_le {c : ℕ} (hc : 1 ≤ c) (heven : Even c) :
    2 * (∏ p ∈ oddPrimes c, p) ≤ c := by
  have h2mem : 2 ∈ c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by omega⟩
  have hsub : insert 2 (oddPrimes c) ⊆ c.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨h2mem, Finset.filter_subset _ _⟩
  refine Nat.le_of_dvd hc ?_
  rw [← Finset.prod_insert (f := fun p : ℕ ↦ p) (by simp)]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd c)

/-- If `c ≥ 1` is divisible by `9`, then `9` times the product of odd prime factors of `c`
other than `3` is at most `c`. -/
theorem nine_mul_prod_oddPrimes_erase_three_le {c : ℕ}
    (hc : 1 ≤ c) (h9 : 9 ∣ c) :
    9 * (∏ p ∈ (oddPrimes c).erase 3, p) ≤ c := by
  have hcop : Nat.Coprime 9 (∏ p ∈ (oddPrimes c).erase 3, p) := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    rw [Finset.mem_erase, mem_oddPrimes] at hp
    simpa [show (9 : ℕ) = 3 ^ 2 by decide] using
      ((Nat.coprime_primes Nat.prime_three hp.2.1).mpr (Ne.symm hp.1)).pow_left 2
  have hdvd_prod : (∏ p ∈ (oddPrimes c).erase 3, p) ∣ c :=
    (Finset.prod_dvd_prod_of_subset _ _ _
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))).trans
      (Nat.prod_primeFactors_dvd c)
  exact Nat.le_of_dvd hc (hcop.mul_dvd_of_dvd_of_dvd h9 hdvd_prod)

/-- If `c ≥ 1` is divisible by `3`, then `3` times the product of odd prime factors of `c`
other than `3` is at most `c`. -/
theorem three_mul_prod_oddPrimes_erase_three_le {c : ℕ}
    (hc : 1 ≤ c) (h3 : 3 ∣ c) :
    3 * (∏ p ∈ (oddPrimes c).erase 3, p) ≤ c := by
  rw [Finset.mul_prod_erase (oddPrimes c) (fun p ↦ p)
    (mem_oddPrimes.mpr ⟨Nat.prime_three, h3, by decide, by omega⟩)]
  exact prod_oddPrimes_le hc

/-! ### Odd-prime valuations of double factorials and divisor bounds -/

private theorem not_two_dvd_doubleFactorial_odd (k : ℕ) :
    ¬ 2 ∣ Nat.doubleFactorial (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.prime_two.dvd_mul]
    rintro (h | h)
    · omega
    · exact ih h

private theorem two_mul_div_sub_div_of_odd {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hodd : Odd q) :
    (2 * n) / q = n / q + (2 * n - 1 + q) / (2 * q) := by
  set a := n / q
  set r := n % q
  have hmod : n = q * a + r := (Nat.div_add_mod n q).symm
  have hrlt : r < q := Nat.mod_lt n hq
  have hqa : q * (2 * a) = (2 * q) * a := by ring
  have hqa2 : 2 * (q * a) = (2 * q) * a := by ring
  have hdiv1 : (2 * n) / q = 2 * a + (2 * r) / q := by
    rw [show 2 * n = q * (2 * a) + 2 * r by omega, Nat.mul_add_div hq]
  have h2q : 0 < 2 * q := by omega
  by_cases hr0 : r = 0
  · have ha1 : 1 ≤ a := by
      by_contra ha0
      rw [show a = 0 by omega, hr0, mul_zero, add_zero] at hmod
      omega
    rw [hdiv1, show 2 * n - 1 + q = (2 * q) * a + (q - 1) by omega, Nat.mul_add_div h2q,
      hr0, Nat.zero_div, Nat.div_eq_of_lt (by omega : q - 1 < 2 * q)]
    omega
  · rw [hdiv1, show 2 * n - 1 + q = (2 * q) * a + (q + 2 * r - 1) by omega, Nat.mul_add_div h2q]
    by_cases hlt : 2 * r < q
    · rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (by omega)]; omega
    · have hne : q ≠ 2 * r := by
        intro heq; exact (Nat.not_odd_iff_even.mpr ⟨r, by omega⟩) hodd
      have hrem1 : (2 * r) / q = 1 := by
        rw [Nat.div_eq_sub_div hq (by omega), Nat.div_eq_of_lt (by omega)]
      have hrem2 : (q + 2 * r - 1) / (2 * q) = 1 := by
        rw [Nat.div_eq_sub_div h2q (by omega), Nat.div_eq_of_lt (by omega)]
      omega

/-- For an odd prime `p` and `n ≥ 1`, the `p`-adic valuation of `(2 * n - 1)‼` equals
`\sum_{k=1}^{\lfloor \log_p(2n - 1) \rfloor} \lfloor (2n - 1 + p^k) / (2 p^k) \rfloor`. -/
theorem padicValNat_doubleFactorial_two_mul_sub_one {p n : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    padicValNat p (Nat.doubleFactorial (2 * n - 1)) =
      ∑ k ∈ Finset.Icc 1 (Nat.log p (2 * n - 1)), (2 * n - 1 + p ^ k) / (2 * p ^ k) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfac : (2 * n)! = 2 ^ n * n ! * Nat.doubleFactorial (2 * n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_eq_mul_doubleFactorial (2 * m + 1),
      show (2 * m + 1) + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul]
  have hp_not_dvd_two : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hp_not_dvd_pow : ¬ p ∣ 2 ^ n := fun h ↦ hp_not_dvd_two (hp.dvd_of_dvd_pow h)
  have hmult : multiplicity p (2 * n)! =
      multiplicity p (n !) + multiplicity p (Nat.doubleFactorial (2 * n - 1)) := by
    rw [hfac,
      Nat.multiplicity_mul (mul_ne_zero (pow_ne_zero n (by decide)) (Nat.factorial_ne_zero n))
        (Nat.doubleFactorial_pos _).ne',
      Nat.multiplicity_mul (pow_ne_zero n (by decide)) (Nat.factorial_ne_zero n),
      multiplicity_eq_zero_of_not_dvd hp_not_dvd_pow, zero_add]
  set L := Nat.log p (2 * n - 1)
  have hb1 : L < L + 1 := Nat.lt_succ_self L
  have hb2 : Nat.log p n < L + 1 :=
    (Nat.log_mono_right (by omega : n ≤ 2 * n - 1)).trans_lt hb1
  have hb3 : Nat.log p (2 * n) < L + 1 := by
    have hlt : 2 * n - 1 < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n - 1)
    have hne : 2 * n ≠ p ^ (L + 1) := by
      intro heq
      have h2dvd : 2 ∣ p ^ (L + 1) := ⟨n, by omega⟩
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [Nat.padicValNat_def]
  have hsub : multiplicity p (Nat.doubleFactorial (2 * n - 1)) =
      multiplicity p (2 * n)! - multiplicity p (n !) := by omega
  have hico : Finset.Ico 1 (L + 1) = Finset.Icc 1 L := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hsub, multiplicity_factorial hb3, multiplicity_factorial hb2, hico]
  refine Nat.sub_eq_of_eq_add ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  exact (two_mul_div_sub_div_of_odd hn (one_le_pow₀ hp.pos) (hp_odd.pow)).trans (add_comm _ _)

private theorem sum_inv_pow_Icc {p : ℝ} (hp : p ≠ 0) (L : ℕ) :
    (p - 1) * (∑ k ∈ Finset.Icc 1 L, (1 / p) ^ k) = 1 - (1 / p) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    simp only [one_div_pow]
    field_simp
    ring

/-- Logarithmic upper bound on the odd-prime `p`-adic valuation of `(2 * n - 1)‼`. -/
theorem padicValNat_doubleFactorial_le_real {p n : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (padicValNat p (Nat.doubleFactorial (2 * n - 1)) : ℝ) ≤
      ((n : ℝ) - 1) / ((p : ℝ) - 1) + (Nat.log p (2 * n - 1) : ℝ) / 2 := by
  rw [padicValNat_doubleFactorial_two_mul_sub_one hp hp2 hn, Nat.cast_sum]
  set L := Nat.log p (2 * n - 1)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hstep : ∀ k ∈ Finset.Icc 1 L,
      (((2 * n - 1 + p ^ k) / (2 * p ^ k) : ℕ) : ℝ) ≤
        ((2 * (n : ℝ) - 1) / 2) * (1 / (p : ℝ)) ^ k + 1 / 2 := by
    intro k _hk
    refine (Nat.cast_div_le (m := 2 * n - 1 + p ^ k) (n := 2 * p ^ k)).trans_eq ?_
    have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_add, hsub]
    push_cast
    simp only [one_div_pow]
    have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_pos.ne'
    field_simp
  have hsum1 : (∑ k ∈ Finset.Icc 1 L, (((2 * n - 1 + p ^ k) / (2 * p ^ k) : ℕ) : ℝ)) ≤
      ((2 * (n : ℝ) - 1) / 2) * (∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k) + (L : ℝ) / 2 := by
    calc (∑ k ∈ Finset.Icc 1 L, (((2 * n - 1 + p ^ k) / (2 * p ^ k) : ℕ) : ℝ))
      _ ≤ ∑ k ∈ Finset.Icc 1 L, (((2 * (n : ℝ) - 1) / 2) * (1 / (p : ℝ)) ^ k + 1 / 2) :=
          Finset.sum_le_sum hstep
      _ = ((2 * (n : ℝ) - 1) / 2) * (∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k) + (L : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [div_eq_mul_inv]
  refine hsum1.trans ?_
  gcongr
  have hlog_real : ((p : ℝ) ^ L) ≤ 2 * (n : ℝ) - 1 := by
    have hcast : ((p ^ L : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self p (by omega))
    rw [Nat.cast_sub (by omega)] at hcast
    push_cast at hcast ⊢
    exact hcast
  have hpow_inv : 1 / (2 * (n : ℝ) - 1) ≤ (1 / (p : ℝ)) ^ L := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (pow_pos hp_pos L) hlog_real
  have hS : ∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k ≤
      (2 * (n : ℝ) - 2) / ((2 * (n : ℝ) - 1) * ((p : ℝ) - 1)) := by
    rw [le_div_iff₀ (mul_pos h2n1_pos hp1_pos)]
    have h1 : (∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k) * ((2 * (n : ℝ) - 1) * ((p : ℝ) - 1)) =
        (2 * (n : ℝ) - 1) * ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k) := by ring
    rw [h1, mul_assoc, sum_inv_pow_Icc hp_pos.ne' L]
    have h2 : (2 * (n : ℝ) - 1) * (1 - (1 / (p : ℝ)) ^ L) ≤
        (2 * (n : ℝ) - 1) * (1 - 1 / (2 * (n : ℝ) - 1)) := by gcongr
    refine h2.trans_eq ?_
    field_simp
    ring
  calc ((2 * (n : ℝ) - 1) / 2) * (∑ k ∈ Finset.Icc 1 L, (1 / (p : ℝ)) ^ k)
    _ ≤ ((2 * (n : ℝ) - 1) / 2) *
          ((2 * (n : ℝ) - 2) / ((2 * (n : ℝ) - 1) * ((p : ℝ) - 1))) := by gcongr
    _ = ((n : ℝ) - 1) / ((p : ℝ) - 1) := by field_simp

/-- Power upper bound on `p ^ padicValNat p ((2 * n - 1)‼)` for an odd prime `p` and `n ≥ 1`. -/
theorem rpow_padicValNat_doubleFactorial_le {p n : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (p : ℝ) ^ (padicValNat p (Nat.doubleFactorial (2 * n - 1))) ≤
      (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) * (2 * (n : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  set L := Nat.log p (2 * n - 1)
  calc (p : ℝ) ^ (padicValNat p (Nat.doubleFactorial (2 * n - 1)))
    _ = (p : ℝ) ^ ((padicValNat p (Nat.doubleFactorial (2 * n - 1)) : ℕ) : ℝ) :=
        (Real.rpow_natCast (p : ℝ) _).symm
    _ ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1) + (L : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (padicValNat_doubleFactorial_le_real hp hp2 hn)
    _ = (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((L : ℝ) / 2) :=
        Real.rpow_add hp_pos _ _
    _ ≤ (p : ℝ) ^ (((n : ℝ) - 1) / ((p : ℝ) - 1)) * (2 * (n : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
        gcongr
        rw [show (L : ℝ) / 2 = (L : ℝ) * ((1 : ℝ) / 2) by ring,
          Real.rpow_mul hp_pos.le, Real.rpow_natCast]
        refine Real.rpow_le_rpow (pow_nonneg hp_pos.le L) ?_ (by norm_num)
        have hlog : ((p ^ L : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self p (by omega))
        rw [Nat.cast_sub (by omega)] at hlog
        push_cast at hlog ⊢
        exact hlog

/-- Any divisor `d` of `2 ^ n * (2 * n - 1)‼` whose prime factors divide `2 * c` is bounded by
`2 ^ n * (primeBaseConst c) ^ (n - 1) * (2 * n - 1) ^ (|oddPrimes c| / 2)`. -/
theorem nat_le_two_pow_mul_prod_oddPrimes_bound {c d n : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n)
    (hd : d ∣ 2 ^ n * Nat.doubleFactorial (2 * n - 1))
    (hprime : ∀ p : ℕ, Nat.Prime p → p ∣ d → p = 2 ∨ p ∣ c) :
    (d : ℝ) ≤ 2 ^ n * (primeBaseConst c) ^ (n - 1) *
      (2 * (n : ℝ) - 1) ^ (((oddPrimes c).card : ℝ) / 2) := by
  set M := 2 ^ n * Nat.doubleFactorial (2 * n - 1)
  have hM0 : M ≠ 0 := mul_ne_zero (pow_ne_zero n (by decide)) (Nat.doubleFactorial_pos _).ne'
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM0 hd
  have hsub : d.primeFactors ⊆ insert 2 (oddPrimes c) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_insert, mem_oddPrimes]
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · rcases hprime p hp.1 hp.2.1 with rfl | hpc
      · exact absurd rfl hp2
      · exact Or.inr ⟨hp.1, hpc, hp2, by omega⟩
  have hd_prod : d ≤ 2 ^ (d.factorization 2) * ∏ p ∈ oddPrimes c, p ^ (d.factorization p) := by
    have hle_ins : (∏ p ∈ d.primeFactors, p ^ (d.factorization p)) ≤
        ∏ p ∈ insert 2 (oddPrimes c), p ^ (d.factorization p) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _hnot ↦ ?_
      refine Nat.one_le_pow _ _ (Nat.zero_lt_of_ne_zero ?_)
      rintro rfl
      simp at hp
    rw [Finset.prod_insert (by simp : 2 ∉ oddPrimes c)] at hle_ins
    calc d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) :=
        Nat.prod_primeFactors_pow_factorization hd0
      _ ≤ 2 ^ (d.factorization 2) * ∏ p ∈ oddPrimes c, p ^ (d.factorization p) := hle_ins
  have hfac_le : ∀ p : ℕ, d.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hd0 hM0).mpr hd
  have h2_le : d.factorization 2 ≤ n := by
    refine (hfac_le 2).trans_eq ?_
    rw [Nat.factorization_mul (pow_ne_zero n (by decide)) (Nat.doubleFactorial_pos _).ne',
      Nat.Prime.factorization_pow Nat.prime_two]
    have hnot2 : ¬ 2 ∣ Nat.doubleFactorial (2 * n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      exact not_two_dvd_doubleFactorial_odd m
    simp [Nat.factorization_eq_zero_of_not_dvd hnot2]
  have h2pow : ((2 ^ (d.factorization 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h2_le
  have hodd_prod : ((∏ p ∈ oddPrimes c, p ^ (d.factorization p) : ℕ) : ℝ) ≤
      (primeBaseConst c) ^ (n - 1) * (2 * (n : ℝ) - 1) ^ (((oddPrimes c).card : ℝ) / 2) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ oddPrimes c, ((p ^ (d.factorization p) : ℕ) : ℝ) ≤
        ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ (n - 1) * (2 * (n : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
      intro p hp
      have hp_mem := mem_oddPrimes.mp hp
      have hp_prime := hp_mem.1
      have hp_ne2 := hp_mem.2.2.1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
      have hp_le_val : d.factorization p ≤ padicValNat p (Nat.doubleFactorial (2 * n - 1)) := by
        refine (hfac_le p).trans_eq ?_
        rw [Nat.factorization_mul (pow_ne_zero n (by decide)) (Nat.doubleFactorial_pos _).ne',
          Nat.factorization_pow]
        have hnot2p : ¬ p ∣ 2 := fun h ↦
          hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h)
        simp [Nat.factorization_eq_zero_of_not_dvd hnot2p, Nat.factorization_def _ hp_prime,
          Nat.padicValNat_def]
      push_cast
      refine (pow_le_pow_right₀ hp1 hp_le_val).trans
        ((rpow_padicValNat_doubleFactorial_le hp_prime hp_ne2 hn).trans_eq ?_)
      congr 1
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
      rw [show ((n : ℝ) - 1) / ((p : ℝ) - 1) = (1 / ((p : ℝ) - 1)) * ((n - 1 : ℕ) : ℝ) by
        rw [hsub]; ring, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    refine (Finset.prod_le_prod₀ (fun p _hp ↦ Nat.cast_nonneg _) hterm).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← primeBaseConst_def, Finset.prod_const]
    congr 1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    ring_nf
  have hd_real : (d : ℝ) ≤ ((2 ^ (d.factorization 2) : ℕ) : ℝ) *
      ((∏ p ∈ oddPrimes c, p ^ (d.factorization p) : ℕ) : ℝ) := by
    exact_mod_cast hd_prod
  exact hd_real.trans (by
    rw [mul_assoc]; exact mul_le_mul h2pow hodd_prod (Nat.cast_nonneg _) (by positivity))

/-! ### Asymptotic divergence of the denominator lower bound -/

/-- The denominator lower bound
`Real.sqrt ((n - 1)!) / (2 ^ (n - 1) * C ^ (n - 2) * (2 * n - 3) ^ (j / 2))`
diverges to `+∞` as `n → ∞` for any `C > 0` and `j : ℕ`. -/
theorem tendsto_sqrt_factorial_div_exp_poly {C : ℝ} (hC : 0 < C) (j : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.sqrt ((n - 1)! : ℝ) /
          (2 ^ (n - 1) * C ^ (n - 2) * (2 * (n : ℝ) - 3) ^ ((j : ℝ) / 2)))
      Filter.atTop Filter.atTop := by
  set M : ℝ := 4 * max 1 (C ^ 2) * (4 : ℝ) ^ j + 1
  have hM_pos : 0 < M := by positivity
  let f : ℕ → ℝ := fun n ↦
    Real.sqrt ((n - 1)! : ℝ) /
      (2 ^ (n - 1) * C ^ (n - 2) * (2 * (n : ℝ) - 3) ^ ((j : ℝ) / 2))
  have hsq_ge : ∀ n : ℕ, 2 ≤ n → ((n - 1)! : ℝ) / M ^ n ≤ (f n) ^ 2 := by
    intro n hn
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2n3_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
    rw [show (f n) ^ 2 = ((n - 1)! : ℝ) /
        ((2 ^ (n - 1)) ^ 2 * (C ^ (n - 2)) ^ 2 * ((2 * (n : ℝ) - 3) ^ ((j : ℝ) / 2)) ^ 2) by
      dsimp [f]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring]
    have h2pow : (2 ^ (n - 1) : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
      rw [← pow_mul, show (n - 1) * 2 = 2 * (n - 1) by ring, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    have hCpow : (C ^ (n - 2)) ^ 2 ≤ (max 1 (C ^ 2)) ^ n := by
      rw [← pow_mul, mul_comm (n - 2) 2, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg C) (le_max_right 1 (C ^ 2)) (n - 2)).trans
        (pow_le_pow_right₀ (le_max_left 1 (C ^ 2)) (Nat.sub_le n 2))
    have hpoly : ((2 * (n : ℝ) - 3) ^ ((j : ℝ) / 2)) ^ 2 ≤ ((4 : ℝ) ^ j) ^ n := by
      rw [← Real.rpow_two, ← Real.rpow_mul h2n3_pos.le,
        show ((j : ℝ) / 2) * 2 = (j : ℝ) by ring, Real.rpow_natCast]
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2pow_le : 2 * (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := by
        rw [← pow_succ', show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (pow_le_pow_left₀ h2n3_pos.le (by linarith : 2 * (n : ℝ) - 3 ≤ (4 : ℝ) ^ n) j).trans_eq
        (by rw [← pow_mul, mul_comm n j, pow_mul])
    have hden_le : (2 ^ (n - 1) : ℝ) ^ 2 * (C ^ (n - 2)) ^ 2 *
        ((2 * (n : ℝ) - 3) ^ ((j : ℝ) / 2)) ^ 2 ≤ M ^ n :=
      (mul_le_mul (mul_le_mul h2pow hCpow (by positivity) (by positivity)) hpoly
        (by positivity) (by positivity)).trans (by
          rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) n)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_le
  have hratio_zero : Filter.Tendsto (fun n : ℕ ↦ M ^ n / ((n - 1)! : ℝ))
      Filter.atTop (nhds 0) := by
    have h3 := ((FloorSemiring.tendsto_pow_div_factorial_atTop M).comp
      (Filter.tendsto_sub_atTop_nat 1)).const_mul M
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ', mul_div_assoc]
  have hinv_top : Filter.Tendsto (fun n : ℕ ↦ ((n - 1)! : ℝ) / M ^ n)
      Filter.atTop Filter.atTop := by
    have hgt : Filter.Tendsto (fun n : ℕ ↦ M ^ n / ((n - 1)! : ℝ))
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hratio_zero, Filter.Eventually.of_forall fun n ↦
        div_pos (pow_pos hM_pos n) (Nat.cast_pos.mpr (Nat.factorial_pos _))⟩
    exact (tendsto_inv_nhdsGT_zero.comp hgt).congr fun n ↦ by simp [inv_div]
  have hsq_top : Filter.Tendsto (fun n : ℕ ↦ (f n) ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_ge_atTop 2 |>.mono fun n hn ↦ hsq_ge n hn) hinv_top
  refine (Real.tendsto_sqrt_atTop.comp hsq_top).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n3_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
  exact Real.sqrt_sq (by dsimp [f]; positivity)

/-! ### Case-analysis bounds for `c ≥ 2` -/

/-- Auxiliary lower-bound function for even `c`. -/
noncomputable def boundEven (c n : ℕ) : ℝ :=
  ((c : ℝ) / 2) ^ ((n : ℝ) / 2) / (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)

/-- Auxiliary lower-bound function when all odd prime factors of `c` are `≥ 5` or `9 ∣ c`. -/
noncomputable def boundGeFive (c n : ℕ) : ℝ :=
  (c : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ) - 1 / 2) /
    (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))

/-- Auxiliary lower-bound function when `3 ∣ c` with `3^2 ∤ c` and `c` has at least two
distinct odd prime factors. -/
noncomputable def boundThreeMul (c n : ℕ) : ℝ :=
  (c : ℝ) ^ ((3 : ℝ) / 5 * (n : ℝ) - 1 / 5) /
    (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2))

/-- Definitional unfolding lemma for `boundEven`. -/
theorem boundEven_def (c n : ℕ) :
    boundEven c n =
      ((c : ℝ) / 2) ^ ((n : ℝ) / 2) /
        (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2) := rfl

/-- Definitional unfolding lemma for `boundGeFive`. -/
theorem boundGeFive_def (c n : ℕ) :
    boundGeFive c n =
      (c : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ) - 1 / 2) /
        (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := rfl

/-- Definitional unfolding lemma for `boundThreeMul`. -/
theorem boundThreeMul_def (c n : ℕ) :
    boundThreeMul c n =
      (c : ℝ) ^ ((3 : ℝ) / 5 * (n : ℝ) - 1 / 5) /
        (2 ^ (n - 1) * (2 * (n : ℝ) - 3) ^ (((oddPrimes c).card : ℝ) / 2)) := rfl

private theorem prod_oddPrimes_rpow_le (s : Finset ℕ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ p ∈ s, 1 / r ≤ (p : ℝ) - 1) :
    (∏ p ∈ s, (p : ℝ) ^ (1 / ((p : ℝ) - 1))) ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ r := by
  have h1 : (∏ p ∈ s, (p : ℝ) ^ (1 / ((p : ℝ) - 1))) ≤ ∏ p ∈ s, (p : ℝ) ^ r := by
    refine Finset.prod_le_prod₀ (fun p _hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
      fun p hp ↦ ?_
    have hle : 1 / r ≤ (p : ℝ) - 1 := hs p hp
    have hexp : 1 / ((p : ℝ) - 1) ≤ r := by
      simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hr) hle
    exact Real.rpow_le_rpow_of_exponent_le (by have := one_div_pos.mpr hr; linarith) hexp
  refine h1.trans_eq ?_
  rw [real_prod_rpow s (fun p ↦ (p : ℝ)) (fun p _hp ↦ Nat.cast_nonneg p), Nat.cast_prod]

/-- For even `c ≥ 1`, `Real.sqrt 2 * primeBaseConst c ≤ Real.sqrt c`. -/
theorem sqrt_two_mul_primeBaseConst_le_sqrt {c : ℕ} (hc : 1 ≤ c) (heven : Even c) :
    Real.sqrt 2 * primeBaseConst c ≤ Real.sqrt (c : ℝ) := by
  have hprod_le : primeBaseConst c ≤ ((∏ p ∈ oddPrimes c, p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [primeBaseConst_def]
    refine prod_oddPrimes_rpow_le (oddPrimes c) (by norm_num) fun p hp ↦ ?_
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_oddPrimes hp
    linarith
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  calc (2 : ℝ) ^ ((1 : ℝ) / 2) * primeBaseConst c
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * ((∏ p ∈ oddPrimes c, p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
    _ = ((2 * ∏ p ∈ oddPrimes c, p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; push_cast; rfl
    _ ≤ (c : ℝ) ^ ((1 : ℝ) / 2) := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
        exact_mod_cast two_mul_prod_oddPrimes_le hc heven

/-- For even `c ≥ 2` and `n ≥ 2`, `1 ≤ boundEven c n`. -/
theorem one_le_boundEven {c n : ℕ} (hc : 2 ≤ c) (heven : Even c) (hn : 2 ≤ n) :
    1 ≤ boundEven c n := by
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  induction n, hn using Nat.le_induction with
  | base =>
    rw [boundEven_def]; simp only [Nat.cast_ofNat]; norm_num; linarith
  | succ m hm ih =>
    rw [boundEven_def] at ih ⊢
    set j := (oddPrimes c).card
    have hc_pos : (0 : ℝ) < (c : ℝ) / 2 := by linarith
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hu_pos : 0 < 2 * (m : ℝ) - 3 := by linarith
    have hsplit : ((c : ℝ) / 2) ^ (((m + 1 : ℕ) : ℝ) / 2) /
          (2 * ((m + 1 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2) =
        (((c : ℝ) / 2) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2)) *
          (((c : ℝ) / 2) ^ ((1 : ℝ) / 2) *
            ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2)) := by
      rw [show ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 by push_cast; ring,
        Real.rpow_add hc_pos,
        show 2 * ((m + 1 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) - 1 by push_cast; ring,
        Real.div_rpow hu_pos.le (by linarith : 0 ≤ 2 * (m : ℝ) - 1)]
      have hu_rpow : (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hu_pos _).ne'
      field_simp [hu_rpow]
    rw [hsplit]
    have hstep : 1 ≤ ((c : ℝ) / 2) ^ ((1 : ℝ) / 2) *
        ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2) := by
      have hratio_ge : (1 : ℝ) / 3 ≤ (2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hc_ge : (∏ p ∈ oddPrimes c, (p : ℝ)) ≤ (c : ℝ) / 2 := by
        have htwo : ((2 * ∏ p ∈ oddPrimes c, p : ℕ) : ℝ) ≤ (c : ℝ) := by
          exact_mod_cast two_mul_prod_oddPrimes_le (by omega : 1 ≤ c) heven
        push_cast at htwo; linarith
      have hprod1 : (1 : ℝ) ≤ (∏ p ∈ oddPrimes c, (p : ℝ)) *
          (∏ _p ∈ oddPrimes c, (1 : ℝ) / 3) := by
        rw [← Finset.prod_mul_distrib]
        conv_lhs => rw [← Finset.prod_const_one (s := oddPrimes c)]
        refine Finset.prod_le_prod₀ (fun _p _hp ↦ zero_le_one) fun p hp ↦ ?_
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_oddPrimes hp
        linarith
      have hprod_ge : (1 : ℝ) ≤ ((c : ℝ) / 2) * ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ j :=
        hprod1.trans (mul_le_mul hc_ge (by
          rw [Finset.prod_const]; exact pow_le_pow_left₀ (by norm_num) hratio_ge j)
          (by positivity) (by positivity))
      rw [show ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2) =
          (((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ j) ^ ((1 : ℝ) / 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf,
        ← Real.mul_rpow hc_pos.le (by positivity)]
      exact Real.one_le_rpow hprod_ge (by norm_num)
    exact one_le_mul_of_one_le_of_one_le ih hstep

/-- If `c ≥ 1` has all odd prime factors `≥ 5`, then `primeBaseConst c ≤ c ^ (1 / 4)`. -/
theorem primeBaseConst_le_rpow_quarter_of_ge_five {c : ℕ}
    (hc : 1 ≤ c) (hp5 : ∀ p ∈ oddPrimes c, 5 ≤ p) :
    primeBaseConst c ≤ (c : ℝ) ^ ((1 : ℝ) / 4) := by
  have hprod : primeBaseConst c ≤ ((∏ p ∈ oddPrimes c, p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [primeBaseConst_def]
    refine prod_oddPrimes_rpow_le (oddPrimes c) (by norm_num) fun p hp ↦ ?_
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5 p hp
    linarith
  refine hprod.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num))
  exact_mod_cast prod_oddPrimes_le hc

/-- If `c ≥ 1` is divisible by `9`, then `primeBaseConst c ≤ c ^ (1 / 4)`. -/
theorem primeBaseConst_le_rpow_quarter_of_nine_dvd {c : ℕ}
    (hc : 1 ≤ c) (h9 : 9 ∣ c) :
    primeBaseConst c ≤ (c : ℝ) ^ ((1 : ℝ) / 4) := by
  have h3mem : 3 ∈ oddPrimes c :=
    mem_oddPrimes.mpr ⟨Nat.prime_three, dvd_trans (by decide) h9, by decide, by omega⟩
  rw [primeBaseConst_def, ← Finset.mul_prod_erase (oddPrimes c)
    (fun p ↦ (p : ℝ) ^ (1 / ((p : ℝ) - 1))) h3mem]
  have h3_eq : (3 : ℝ) ^ (1 / ((3 : ℝ) - 1)) = (9 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrest : (∏ p ∈ (oddPrimes c).erase 3, (p : ℝ) ^ (1 / ((p : ℝ) - 1))) ≤
      ((∏ p ∈ (oddPrimes c).erase 3, p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    refine prod_oddPrimes_rpow_le ((oddPrimes c).erase 3) (by norm_num) fun p hp ↦ ?_
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast five_le_of_mem_oddPrimes_erase_three hp
    linarith
  calc (3 : ℝ) ^ (1 / ((3 : ℝ) - 1)) *
        ∏ p ∈ (oddPrimes c).erase 3, (p : ℝ) ^ (1 / ((p : ℝ) - 1))
    _ ≤ (9 : ℝ) ^ ((1 : ℝ) / 4) * ((∏ p ∈ (oddPrimes c).erase 3, p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [h3_eq]; gcongr
    _ = ((9 * ∏ p ∈ (oddPrimes c).erase 3, p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; push_cast; rfl
    _ ≤ (c : ℝ) ^ ((1 : ℝ) / 4) := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
        exact_mod_cast nine_mul_prod_oddPrimes_erase_three_le hc h9

private theorem rpow_div_succ_eq {c j m : ℕ} (hc : 0 < c) (hm : 3 ≤ m) (α β : ℝ) :
    (c : ℝ) ^ (α * ((m + 1 : ℕ) : ℝ) - β) /
        ((2 : ℝ) ^ ((m + 1) - 1) * (2 * ((m + 1 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2)) =
      ((c : ℝ) ^ (α * (m : ℝ) - β) /
        ((2 : ℝ) ^ (m - 1) * (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2))) *
      ((c : ℝ) ^ α / 2 * ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2)) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu_pos : 0 < 2 * (m : ℝ) - 3 := by linarith
  have hv_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hv_eq : 2 * ((m + 1 : ℕ) : ℝ) - 3 = 2 * (m : ℝ) - 1 := by push_cast; ring
  have hexp : α * ((m + 1 : ℕ) : ℝ) - β = (α * (m : ℝ) - β) + α := by push_cast; ring
  have h2pow : (2 : ℝ) ^ ((m + 1) - 1) = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [show (m + 1) - 1 = (m - 1) + 1 by omega, pow_succ']
  rw [hexp, Real.rpow_add hc_pos, h2pow, hv_eq, Real.div_rpow hu_pos.le hv_pos.le]
  have hu_ne : (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  calc (c : ℝ) ^ (α * (m : ℝ) - β) * (c : ℝ) ^ α /
        (2 * (2 : ℝ) ^ (m - 1) * (2 * (m : ℝ) - 1) ^ ((j : ℝ) / 2))
    _ = ((c : ℝ) ^ (α * (m : ℝ) - β) * (c : ℝ) ^ α * (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2)) /
          ((2 * (2 : ℝ) ^ (m - 1) * (2 * (m : ℝ) - 1) ^ ((j : ℝ) / 2)) *
            (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2)) :=
        (mul_div_mul_right _ _ hu_ne).symm
    _ = ((c : ℝ) ^ (α * (m : ℝ) - β) /
          ((2 : ℝ) ^ (m - 1) * (2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2))) *
        ((c : ℝ) ^ α / 2 *
          ((2 * (m : ℝ) - 3) ^ ((j : ℝ) / 2) / (2 * (m : ℝ) - 1) ^ ((j : ℝ) / 2))) := by
        rw [div_mul_div_comm, div_mul_div_comm]
        congr 1 <;> ring

private theorem one_lt_rpow_div_multiplier {c j m : ℕ} (hc : 0 < c) (hm : 3 ≤ m) {α : ℝ}
    (hstep : 2 < (c : ℝ) ^ α * ((3 : ℝ) / 5) ^ ((j : ℝ) / 2)) :
    1 < (c : ℝ) ^ α / 2 * ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio_ge : (3 : ℝ) / 5 ≤ (2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h35_le : ((3 : ℝ) / 5) ^ ((j : ℝ) / 2) ≤
      ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) hratio_ge (by positivity)
  have h2lt : 2 < (c : ℝ) ^ α * ((2 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1)) ^ ((j : ℝ) / 2) :=
    lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left h35_le (Real.rpow_nonneg hc_pos.le _))
  linarith

private theorem one_lt_rpow_div_at_three {c j B A : ℕ} (hc : 0 < c)
    {α : ℝ} (hα : α * ((2 * B : ℕ) : ℝ) = (A : ℝ))
    (hnat : 4 ^ (2 * B) * 3 ^ (B * j) < c ^ A) :
    1 < (c : ℝ) ^ α / ((2 : ℝ) ^ (3 - 1) * (2 * ((3 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2)) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hden_pos : 0 < (2 : ℝ) ^ (3 - 1) * (2 * ((3 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2) := by
    positivity
  rw [one_lt_div hden_pos]
  have hpow : ((2 : ℝ) ^ (3 - 1) * (2 * ((3 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2)) ^ (2 * B) <
      ((c : ℝ) ^ α) ^ (2 * B) := by
    have hlhs : ((2 : ℝ) ^ (3 - 1) * (2 * ((3 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2)) ^ (2 * B) =
        ((4 ^ (2 * B) * 3 ^ (B * j) : ℕ) : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * ((3 : ℕ) : ℝ) - 3) ^ ((j : ℝ) / 2)) (2 * B),
        ← Real.rpow_mul (by norm_num)]
      have hexp : ((j : ℝ) / 2) * ((2 * B : ℕ) : ℝ) = ((B * j : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, show 2 * ((3 : ℕ) : ℝ) - 3 = 3 by norm_num,
        show ((2 : ℝ) ^ (3 - 1)) ^ (2 * B) = (4 : ℝ) ^ (2 * B) by congr 1; norm_num]
      push_cast; rfl
    have hrhs : ((c : ℝ) ^ α) ^ (2 * B) = ((c ^ A : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, hα, Real.rpow_natCast]
      push_cast; rfl
    rw [hlhs, hrhs]
    exact_mod_cast hnat
  exact lt_of_pow_lt_pow_left₀ (2 * B) (by positivity) hpow

private theorem two_lt_rpow_mul_three_fifths {c j B A : ℕ} (hc : 0 < c)
    {α : ℝ} (hα : α * ((2 * B : ℕ) : ℝ) = (A : ℝ))
    (hnat : 2 ^ (2 * B) * 5 ^ (B * j) < c ^ A * 3 ^ (B * j)) :
    2 < (c : ℝ) ^ α * ((3 : ℝ) / 5) ^ ((j : ℝ) / 2) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hpow : (2 : ℝ) ^ (2 * B) < ((c : ℝ) ^ α * ((3 : ℝ) / 5) ^ ((j : ℝ) / 2)) ^ (2 * B) := by
    rw [mul_pow, ← Real.rpow_natCast ((c : ℝ) ^ α) (2 * B), ← Real.rpow_mul hc_pos.le,
      ← Real.rpow_natCast (((3 : ℝ) / 5) ^ ((j : ℝ) / 2)) (2 * B), ← Real.rpow_mul (by norm_num)]
    have hexp : ((j : ℝ) / 2) * ((2 * B : ℕ) : ℝ) = ((B * j : ℕ) : ℝ) := by push_cast; ring
    rw [hα, hexp, Real.rpow_natCast, Real.rpow_natCast, div_pow, ← mul_div_assoc,
      lt_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  exact lt_of_pow_lt_pow_left₀ (2 * B) (by positivity) hpow

private theorem nat_mul_pow_lt_mul_pow {a₀ b₀ a₁ b₁ : ℕ}
    (h0 : a₀ < b₀) (h1 : a₁ ≤ b₁) (hb1 : 0 < b₁) (k : ℕ) :
    a₀ * a₁ ^ k < b₀ * b₁ ^ k :=
  lt_of_le_of_lt (Nat.mul_le_mul_left a₀ (Nat.pow_le_pow_left h1 k))
    (Nat.mul_lt_mul_of_pos_right h0 (pow_pos hb1 k))

private theorem nat_ineq_geFive_base {c j : ℕ} (hc : 5 ≤ c) (hcard : 5 ^ j ≤ c) :
    4 ^ (2 * 2) * 3 ^ (2 * j) < c ^ 7 := by
  cases j with
  | zero => exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hc 7)
  | succ k =>
    calc 4 ^ (2 * 2) * 3 ^ (2 * (k + 1))
      _ = 2304 * 9 ^ k := by
          rw [show 4 ^ (2 * 2) = 256 by decide, show 2 * (k + 1) = 2 * k + 2 by ring,
            pow_add, pow_mul]
          ring
      _ < 78125 * 78125 ^ k := nat_mul_pow_lt_mul_pow (by decide) (by decide) (by decide) k
      _ = (5 ^ (k + 1)) ^ 7 := by
          rw [← pow_mul, mul_comm (k + 1) 7, pow_mul, pow_succ']; norm_num
      _ ≤ c ^ 7 := Nat.pow_le_pow_left hcard 7

private theorem nat_ineq_geFive_step {c j : ℕ} (hc : 5 ≤ c) (hcard : 5 ^ j ≤ c) :
    2 ^ (2 * 2) * 5 ^ (2 * j) < c ^ 3 * 3 ^ (2 * j) := by
  cases j with
  | zero =>
    exact lt_of_lt_of_le (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 3))
  | succ k =>
    calc 2 ^ (2 * 2) * 5 ^ (2 * (k + 1))
      _ = 400 * 25 ^ k := by
          rw [show 2 ^ (2 * 2) = 16 by decide, show 2 * (k + 1) = 2 * k + 2 by ring,
            pow_add, pow_mul]
          ring
      _ < 1125 * 1125 ^ k := nat_mul_pow_lt_mul_pow (by decide) (by decide) (by decide) k
      _ = (5 ^ (k + 1)) ^ 3 * 3 ^ (2 * (k + 1)) := by
          rw [show (5 ^ (k + 1)) ^ 3 = 125 * 125 ^ k by
            rw [← pow_mul, mul_comm (k + 1) 3, pow_mul, pow_succ']; norm_num]
          rw [show 3 ^ (2 * (k + 1)) = 9 * 9 ^ k by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_mul]; ring]
          rw [show 125 * 125 ^ k * (9 * 9 ^ k) = 1125 * (125 ^ k * 9 ^ k) by ring, ← mul_pow]
          rfl
      _ ≤ c ^ 3 * 3 ^ (2 * (k + 1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 3)

/-- For `c ≥ 5` satisfying `5 ^ |oddPrimes c| ≤ c` and `n ≥ 2`, `1 < boundGeFive c n`. -/
theorem one_lt_boundGeFive {c n : ℕ}
    (hc : 5 ≤ c) (hcard : 5 ^ (oddPrimes c).card ≤ c) (hn : 2 ≤ n) :
    1 < boundGeFive c n := by
  set j := (oddPrimes c).card
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [boundGeFive_def]
    have hc5 : (5 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [Nat.cast_ofNat]; norm_num; linarith
  · have hn3' : 3 ≤ n := hn3
    clear hn hn3
    induction n, hn3' using Nat.le_induction with
    | base =>
      rw [boundGeFive_def]
      exact one_lt_rpow_div_at_three (by omega) (B := 2) (A := 7)
        (by norm_num) (nat_ineq_geFive_base hc hcard)
    | succ m hm ih =>
      rw [boundGeFive_def] at ih ⊢
      rw [rpow_div_succ_eq (by omega) hm ((3 : ℝ) / 4) (1 / 2)]
      have h2lt : 2 < (c : ℝ) ^ ((3 : ℝ) / 4) * ((3 : ℝ) / 5) ^ ((j : ℝ) / 2) :=
        two_lt_rpow_mul_three_fifths (by omega) (B := 2) (A := 3)
          (by norm_num) (nat_ineq_geFive_step hc hcard)
      exact one_lt_mul ih.le (one_lt_rpow_div_multiplier (by omega) hm h2lt)

private theorem rpow_div_sub_one_mul_five_halves_le {p : ℕ} (hp : 5 ≤ p) :
    ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ ((5 : ℝ) / 2) ≤ (p : ℝ) := by
  have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Real.rpow_mul (by linarith)]
  have hexp : (1 / ((p : ℝ) - 1)) * ((5 : ℝ) / 2) ≤ 1 := by
    rw [div_mul_div_comm, one_mul, div_le_one (by linarith)]
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hexp

/-- If `c ≥ 1` is divisible by `3` with at least two distinct odd prime factors, then
`primeBaseConst c ≤ c ^ (2 / 5)`. -/
theorem primeBaseConst_le_rpow_two_fifths {c : ℕ}
    (hc : 1 ≤ c) (h3 : 3 ∣ c) (hj : 2 ≤ (oddPrimes c).card) :
    primeBaseConst c ≤ (c : ℝ) ^ ((2 : ℝ) / 5) := by
  have h3mem : 3 ∈ oddPrimes c :=
    mem_oddPrimes.mpr ⟨Nat.prime_three, h3, by decide, by omega⟩
  set S := (oddPrimes c).erase 3
  obtain ⟨p₂, hp₂S⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem h3mem]; omega : 0 < S.card)
  have hp₂_5 : 5 ≤ p₂ := five_le_of_mem_oddPrimes_erase_three hp₂S
  set T := S.erase p₂
  have hsplit : primeBaseConst c =
      (3 : ℝ) ^ (1 / ((3 : ℝ) - 1)) *
        ((p₂ : ℝ) ^ (1 / ((p₂ : ℝ) - 1)) *
          ∏ p ∈ T, (p : ℝ) ^ (1 / ((p : ℝ) - 1))) := by
    rw [primeBaseConst_def,
      ← Finset.mul_prod_erase (oddPrimes c) (fun p ↦ (p : ℝ) ^ (1 / ((p : ℝ) - 1))) h3mem,
      ← Finset.mul_prod_erase S (fun p ↦ (p : ℝ) ^ (1 / ((p : ℝ) - 1))) hp₂S]
    rfl
  have hpow52 : (primeBaseConst c) ^ ((5 : ℝ) / 2) ≤ (c : ℝ) := by
    rw [hsplit,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p₂) _)
          (Finset.prod_nonneg fun p _hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)),
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg p₂) _)
        (Finset.prod_nonneg fun p _hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg p₂),
      ← real_prod_rpow T (fun p ↦ (p : ℝ) ^ (1 / ((p : ℝ) - 1)))
        (fun p _hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    have hp₂_pos : (0 : ℝ) < p₂ := by exact_mod_cast (by omega : 0 < p₂)
    have hp₂_real : (5 : ℝ) ≤ p₂ := by exact_mod_cast hp₂_5
    have hp₂_exp : (1 / ((p₂ : ℝ) - 1)) * ((5 : ℝ) / 2) ≤ (5 : ℝ) / 8 := by
      rw [one_div, inv_mul_eq_div]
      have h1 : ((5 : ℝ) / 2) / ((p₂ : ℝ) - 1) ≤ ((5 : ℝ) / 2) / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have hpair : (3 : ℝ) ^ ((5 : ℝ) / 4) * (p₂ : ℝ) ^ ((5 : ℝ) / 8) ≤ 3 * (p₂ : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((5 : ℝ) / 4)) 8,
        ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((p₂ : ℝ) ^ ((5 : ℝ) / 8)) 8,
        ← Real.rpow_mul hp₂_pos.le,
        show ((5 : ℝ) / 4) * ((8 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        show ((5 : ℝ) / 8) * ((8 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, mul_pow]
      have hp₂_cube : (9 : ℝ) ≤ (p₂ : ℝ) ^ 3 := by
        exact_mod_cast (show 9 ≤ p₂ ^ 3 from le_trans (by decide) (Nat.pow_le_pow_left hp₂_5 3))
      calc (3 : ℝ) ^ 10 * (p₂ : ℝ) ^ 5
        _ = 9 * (3 : ℝ) ^ 8 * (p₂ : ℝ) ^ 5 := by ring
        _ ≤ (p₂ : ℝ) ^ 3 * (3 : ℝ) ^ 8 * (p₂ : ℝ) ^ 5 := by gcongr
        _ = (3 : ℝ) ^ 8 * (p₂ : ℝ) ^ 8 := by ring
    have hT_le : (∏ p ∈ T, ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ ((5 : ℝ) / 2)) ≤
        ∏ p ∈ T, (p : ℝ) :=
      Finset.prod_le_prod₀ (fun p _hp ↦ Real.rpow_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg p) _) _) fun p hp ↦
        rpow_div_sub_one_mul_five_halves_le
          (five_le_of_mem_oddPrimes_erase_three (Finset.mem_of_mem_erase hp))
    have hfirst : (3 : ℝ) ^ ((1 / ((3 : ℝ) - 1)) * ((5 : ℝ) / 2)) *
        (p₂ : ℝ) ^ ((1 / ((p₂ : ℝ) - 1)) * ((5 : ℝ) / 2)) ≤ 3 * (p₂ : ℝ) := by
      rw [show (1 / ((3 : ℝ) - 1)) * ((5 : ℝ) / 2) = (5 : ℝ) / 4 by norm_num]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hp₂_exp)
        (by positivity)).trans hpair
    rw [← mul_assoc]
    calc ((3 : ℝ) ^ ((1 / ((3 : ℝ) - 1)) * ((5 : ℝ) / 2)) *
            (p₂ : ℝ) ^ ((1 / ((p₂ : ℝ) - 1)) * ((5 : ℝ) / 2))) *
          ∏ p ∈ T, ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ ((5 : ℝ) / 2)
      _ ≤ (3 * (p₂ : ℝ)) * (∏ p ∈ T, (p : ℝ)) :=
          mul_le_mul hfirst hT_le (Finset.prod_nonneg fun p _hp ↦
            Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) _) (by positivity)
      _ = ((3 * ∏ p ∈ S, p : ℕ) : ℝ) := by
          rw [mul_assoc, Finset.mul_prod_erase S (fun p : ℕ ↦ (p : ℝ)) hp₂S]; push_cast; rfl
      _ ≤ (c : ℝ) := by exact_mod_cast three_mul_prod_oddPrimes_erase_three_le hc h3
  rw [show primeBaseConst c = ((primeBaseConst c) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) by
    rw [← Real.rpow_mul (primeBaseConst_pos c).le]; norm_num]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (primeBaseConst_pos c).le _) hpow52 (by norm_num)

private theorem nat_ineq_threeMul_base {c j : ℕ} (hj : 2 ≤ j) (hcard : 3 * 5 ^ (j - 1) ≤ c) :
    4 ^ (2 * 5) * 3 ^ (5 * j) < c ^ 16 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : 15 * 5 ^ k ≤ c := by
    calc 15 * 5 ^ k = 3 * 5 ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ c := hcard
  calc 4 ^ (2 * 5) * 3 ^ (5 * (k + 2))
    _ = 12 ^ 10 * 243 ^ k := by
        rw [show 4 ^ (2 * 5) = 1048576 by decide, show 5 * (k + 2) = 5 * k + 10 by ring,
          pow_add, pow_mul]; ring
    _ < 15 ^ 16 * (5 ^ 16) ^ k := nat_mul_pow_lt_mul_pow (by decide) (by decide) (by decide) k
    _ = (15 * 5 ^ k) ^ 16 := by rw [mul_pow, ← pow_mul, mul_comm 16 k, pow_mul]
    _ ≤ c ^ 16 := Nat.pow_le_pow_left h1 16

private theorem nat_ineq_threeMul_step {c j : ℕ} (hj : 2 ≤ j) (hcard : 3 * 5 ^ (j - 1) ≤ c) :
    2 ^ (2 * 5) * 5 ^ (5 * j) < c ^ 6 * 3 ^ (5 * j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : 15 * 5 ^ k ≤ c := by
    calc 15 * 5 ^ k = 3 * 5 ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ c := hcard
  calc 2 ^ (2 * 5) * 5 ^ (5 * (k + 2))
    _ = 10 ^ 10 * 3125 ^ k := by
        rw [show 2 ^ (2 * 5) = 1024 by decide, show 5 * (k + 2) = 5 * k + 10 by ring,
          pow_add, pow_mul]; ring
    _ < (15 ^ 6 * 3 ^ 10) * (5 ^ 6 * 243) ^ k :=
        nat_mul_pow_lt_mul_pow (by decide) (by decide) (by decide) k
    _ = (15 * 5 ^ k) ^ 6 * 3 ^ (5 * (k + 2)) := by
        rw [show (15 * 5 ^ k) ^ 6 = 15 ^ 6 * (5 ^ 6) ^ k by
          rw [mul_pow, ← pow_mul, mul_comm k 6, pow_mul],
          show 5 * (k + 2) = 5 * k + 10 by ring, pow_add, pow_mul, mul_pow]
        ring
    _ ≤ c ^ 6 * 3 ^ (5 * (k + 2)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 6)

/-- For `c ≥ 15` with `2 ≤ |oddPrimes c|`, `3 * 5 ^ (|oddPrimes c| - 1) ≤ c`, and `n ≥ 2`,
`1 < boundThreeMul c n`. -/
theorem one_lt_boundThreeMul {c n : ℕ}
    (hc : 15 ≤ c) (hj : 2 ≤ (oddPrimes c).card)
    (hcard : 3 * 5 ^ ((oddPrimes c).card - 1) ≤ c) (hn : 2 ≤ n) :
    1 < boundThreeMul c n := by
  set j := (oddPrimes c).card
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [boundThreeMul_def]
    have hc15 : (15 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [Nat.cast_ofNat]; norm_num; linarith
  · have hn3' : 3 ≤ n := hn3
    clear hn hn3
    induction n, hn3' using Nat.le_induction with
    | base =>
      rw [boundThreeMul_def]
      exact one_lt_rpow_div_at_three (by omega) (B := 5) (A := 16)
        (by norm_num) (nat_ineq_threeMul_base hj hcard)
    | succ m hm ih =>
      rw [boundThreeMul_def] at ih ⊢
      rw [rpow_div_succ_eq (by omega) hm ((3 : ℝ) / 5) (1 / 5)]
      have h2lt : 2 < (c : ℝ) ^ ((3 : ℝ) / 5) * ((3 : ℝ) / 5) ^ ((j : ℝ) / 2) :=
        two_lt_rpow_mul_three_fifths (by omega) (B := 5) (A := 6)
          (by norm_num) (nat_ineq_threeMul_step hj hcard)
      exact one_lt_mul ih.le (one_lt_rpow_div_multiplier (by omega) hm h2lt)

end Papers.arxiv_2012_12655

end
