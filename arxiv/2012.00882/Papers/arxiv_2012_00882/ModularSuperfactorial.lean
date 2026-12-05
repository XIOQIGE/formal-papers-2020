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

public import Papers.arxiv_2012_00882.Defs
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson

/-!
# Modular Arithmetic with Generalized Superfactorials

This module formalizes Section 7 of Vignesh Raman's *The Generalized Superfactorial,
Hyperfactorial and Primorial Functions* (`arXiv:2012.00882v1`), inside
`namespace Papers.«arxiv-2012.00882»`:

1. **Modular arithmetic prerequisites**: the nested-modulus remainder decomposition, linear
   congruence cancellation dividing the modulus by `Nat.gcd`, and the `(p - 2)! % p = 1`
   consequence of Wilson's theorem for primes `p`.
2. **Least prime strictly exceeding `x`**: characterization of
   `p_{π(x) + 1} = Nat.nth Nat.Prime (Nat.primeCounting x)` and the boundary condition
   `p_{π(x) + 1} = x + 1 ↔ (x + 1).Prime`.
3. **Modular superfactorial theorems**: exact evaluation of `x ! % polytopicNumber 2 x` for
   `2 ≤ x` in terms of primality of `x + 1` and of `p_{π(x) + 1}`, and the divisibility
   criterion `polytopicNumber (n + 2) x ∣ genSuperFactorial n x` for `n + 1 < x` via absence of
   primes in `(x, x + n + 1]`.

## Main declarations

* `mod_mul_eq_mod_add_mul_div_mod`, `mod_mul_eq_mod_add_mul_ratFloor_mod`: nested-modulus
  reduction identity for `d % (a * b)`.
* `mod_div_gcd_eq_of_mul_mod_eq`: cancellation of a common positive left factor from
  `(a * x) % n = a * y` with modulus divided by `Nat.gcd a n`.
* `factorial_sub_two_mod_prime`: `(p - 2)! % p = 1` for every prime `p`.
* `lt_nth_prime_primeCounting`, `prime_nth_prime_primeCounting`,
  `nth_prime_primeCounting_le_of_prime_of_lt`, `nth_prime_primeCounting_eq_add_one_iff`:
  API for `p_{π(x) + 1} = Nat.nth Nat.Prime (Nat.primeCounting x)`.
* `genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite`,
  `genSuperFactorial_zero_mod_polytopicNumber_two`,
  `genSuperFactorial_zero_mod_polytopicNumber_two_ratFloor`: exact evaluation of
  `x ! % polytopicNumber 2 x` for `2 ≤ x`.
* `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime`,
  `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff`,
  `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_ratFloor`: exact divisibility
  characterization `genSuperFactorial n x % polytopicNumber (n + 2) x = 0` for `n + 1 < x`.
* Concrete benchmark checks for both modular theorems at small arguments.

## Source correspondence

From Vignesh Raman, *The Generalized Superfactorial, Hyperfactorial and Primorial Functions*,
`arXiv:2012.00882v1` (`AIOS.tex`, Section 7, lines 466–626):

* Lemma 7.1 (lines 474–492) — `mod_mul_eq_mod_add_mul_div_mod`,
  `mod_mul_eq_mod_add_mul_ratFloor_mod`.
* Lemma 7.2 (lines 493–513) — `mod_div_gcd_eq_of_mul_mod_eq`.
* Lemma 7.3 (lines 514–527) — `factorial_sub_two_mod_prime`.
* Theorem 7.4 (lines 528–596) — `genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite`,
  `genSuperFactorial_zero_mod_polytopicNumber_two`,
  `genSuperFactorial_zero_mod_polytopicNumber_two_ratFloor`.
* Theorem 7.5 (lines 597–626) —
  `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime`,
  `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff`,
  `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_ratFloor`.
-/

public section

namespace Papers.arxiv_2012_00882

open Nat Finset

/-! ### 1. Modular arithmetic lemmas -/

/-- Nested-modulus remainder identity: for all `d a b : ℕ`,
`d % (a * b) = d % a + a * ((d / a) % b)`. -/
theorem mod_mul_eq_mod_add_mul_div_mod (d a b : ℕ) :
    d % (a * b) = d % a + a * ((d / a) % b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.mod_add_div]
  have h1 : d = d % a + a * (d / a) := (Nat.mod_add_div d a).symm
  have h2 : d / a = (d / a) % b + b * ((d / a) / b) := (Nat.mod_add_div (d / a) b).symm
  have hlt : d % a + a * ((d / a) % b) < a * b := by
    have hr : d % a < a := Nat.mod_lt d ha
    have hq : (d / a) % b + 1 ≤ b := Nat.mod_lt (d / a) hb
    calc
      d % a + a * ((d / a) % b)
        < a + a * ((d / a) % b) := Nat.add_lt_add_right hr _
      _ = a * ((d / a) % b + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left a hq
  conv_lhs => rw [h1, h2]
  rw [mul_add, ← add_assoc, ← mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Nested-modulus remainder identity using rational floor `⌊(d : ℚ) / a⌋₊` for `1 ≤ a`. -/
theorem mod_mul_eq_mod_add_mul_ratFloor_mod {d a b : ℕ} (ha : 1 ≤ a) :
    d % (a * b) = d % a + a * (⌊(d : ℚ) / a⌋₊ % b) := by
  have hfloor : ⌊(d : ℚ) / a⌋₊ = d / a := by
    have ha_pos : (0 : ℚ) < a := by exact_mod_cast ha
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg d) ha_pos.le),
      le_div_iff₀ ha_pos, div_lt_iff₀ ha_pos]
    have h1 : (d / a) * a ≤ d := Nat.div_mul_le_self d a
    have h2 : d < (d / a + 1) * a := by
      rw [add_mul, one_mul, mul_comm]
      linarith [Nat.div_add_mod d a, Nat.mod_lt d ha]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hfloor, mod_mul_eq_mod_add_mul_div_mod]

/-- Cancellation of a positive left factor from `(a * x) % n = a * y`:
`x % (n / Nat.gcd a n) = y`. -/
theorem mod_div_gcd_eq_of_mul_mod_eq {a x y n : ℕ} (ha : 0 < a) (h : (a * x) % n = a * y) :
    x % (n / Nat.gcd a n) = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.mod_zero, Nat.gcd_zero_right, Nat.zero_div] at h ⊢
    exact Nat.mul_left_cancel ha h
  · have hay_lt : a * y < n := h ▸ Nat.mod_lt (a * x) hn
    have hmodeq : a * x ≡ a * y [MOD n] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt hay_lt]
    have hcancel := hmodeq.cancel_left_div_gcd hn
    rw [Nat.gcd_comm] at hcancel
    have hdvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have hd_le_a : Nat.gcd a n ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a n)
    have hy_lt : y < n / Nat.gcd a n := by
      apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd a n)
      calc
        Nat.gcd a n * y ≤ a * y := Nat.mul_le_mul_right y hd_le_a
        _ < n := hay_lt
        _ = Nat.gcd a n * (n / Nat.gcd a n) := (Nat.mul_div_cancel' hdvd_n).symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt] at hcancel
    exact hcancel

/-- For every prime `p`, `(p - 2)! % p = 1`. -/
theorem factorial_sub_two_mod_prime {p : ℕ} (hp : p.Prime) : (p - 2)! % p = 1 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · decide
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma p
  have hfac : p - 1 = (p - 2) + 1 := by omega
  rw [hfac, Nat.factorial_succ, ← hfac, Nat.cast_mul] at hw
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hcast] at hw
  have hz : (((p - 2)! : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa [Nat.cast_one] using congrArg Neg.neg hw
  have hmod : (p - 2)! ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hmod

/-! ### 2. Least prime strictly greater than `x` -/

/-- The `(π(x) + 1)`-st prime `Nat.nth Nat.Prime (Nat.primeCounting x)` strictly exceeds `x`. -/
theorem lt_nth_prime_primeCounting (x : ℕ) :
    x < Nat.nth Nat.Prime (Nat.primeCounting x) := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  exact Nat.lt_of_succ_le (Nat.le_nth_count Nat.infinite_setOfPred_prime (x + 1))

/-- `Nat.nth Nat.Prime (Nat.primeCounting x)` is prime for every `x : ℕ`. -/
theorem prime_nth_prime_primeCounting (x : ℕ) :
    (Nat.nth Nat.Prime (Nat.primeCounting x)).Prime :=
  Nat.prime_nth_prime (Nat.primeCounting x)

/-- Minimality of `Nat.nth Nat.Prime (Nat.primeCounting x)` among primes exceeding `x`. -/
theorem nth_prime_primeCounting_le_of_prime_of_lt {x p : ℕ} (hp : p.Prime) (hxp : x < p) :
    Nat.nth Nat.Prime (Nat.primeCounting x) ≤ p := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  calc
    Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1))
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.count_monotone Nat.Prime hxp)
    _ = p := Nat.nth_count hp

/-- `Nat.nth Nat.Prime (Nat.primeCounting x) = x + 1` if and only if `x + 1` is prime. -/
theorem nth_prime_primeCounting_eq_add_one_iff {x : ℕ} :
    Nat.nth Nat.Prime (Nat.primeCounting x) = x + 1 ↔ (x + 1).Prime := by
  refine ⟨fun h ↦ h ▸ prime_nth_prime_primeCounting x, fun hp ↦ ?_⟩
  exact le_antisymm
    (nth_prime_primeCounting_le_of_prime_of_lt hp (Nat.lt_succ_self x))
    (lt_nth_prime_primeCounting x)

/-! ### 3. Modular evaluation of `x !` modulo `P_2(x)` -/

private lemma add_one_dvd_two_mul_factorial_sub_one {x : ℕ} (hx : 2 ≤ x)
    (hnp : ¬ (x + 1).Prime) : x + 1 ∣ 2 * (x - 1)! := by
  have hx3 : 3 ≤ x := by
    by_contra! hlt
    have : x = 2 := by omega
    subst this
    exact hnp Nat.prime_three
  rcases Nat.even_or_odd (x + 1) with ⟨k, hk⟩ | hodd
  · have hkdvd : k ∣ (x - 1)! := Nat.dvd_factorial (by omega) (by omega)
    have hx1 : x + 1 = 2 * k := by omega
    rw [hx1]
    exact Nat.mul_dvd_mul_left 2 hkdvd
  · let p := (x + 1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ x + 1 := Nat.minFac_dvd (x + 1)
    have hp_lt : p < x + 1 :=
      lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦ hnp (heq ▸ hp)
    have hp_ne_two : p ≠ 2 := by
      rintro heq
      rw [heq] at hp_dvd
      rcases hodd with ⟨m, hm⟩
      omega
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    let q := (x + 1) / p
    have hmul : p * q = x + 1 := Nat.mul_div_cancel' hp_dvd
    have hq_ge : 2 ≤ q := by
      by_contra! hlt
      have hle : q ≤ 1 := by omega
      have : p * q ≤ p := by simpa using Nat.mul_le_mul_left p hle
      omega
    have hpq : p ≤ q := by
      refine Nat.minFac_le_of_dvd hq_ge ⟨p, by rw [mul_comm, hmul]⟩
    have hq_le : q ≤ x - 1 := by
      have : 3 * q ≤ x + 1 := by
        calc
          3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
          _ = x + 1 := hmul
      omega
    have hdvd_fac : x + 1 ∣ (x - 1)! := by
      classical
      have hprod_fac : ∏ k ∈ Finset.Icc 1 (x - 1), k = (x - 1)! := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]
      rw [← hprod_fac]
      by_cases hpeq : p = q
      · have h2p_le : 2 * p ≤ x - 1 := by
          have : 3 * p ≤ x + 1 := by
            calc
              3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
              _ = x + 1 := by rw [← hmul, ← hpeq]
          omega
        have hsub : ({p, 2 * p} : Finset ℕ) ⊆ Finset.Icc 1 (x - 1) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk ⊢
          rcases hk with rfl | rfl <;> omega
        have hne : p ≠ 2 * p := by omega
        have hprod_sub : ∏ k ∈ ({p, 2 * p} : Finset ℕ), k = p * (2 * p) := by
          rw [Finset.prod_pair hne]
        have hdvd_prod :=
          Finset.prod_dvd_prod_of_subset _ _ (fun k ↦ k) hsub
        rw [hprod_sub] at hdvd_prod
        have hx1 : x + 1 ∣ p * (2 * p) := by
          rw [← hmul, ← hpeq]
          exact ⟨2, by ring⟩
        exact hx1.trans hdvd_prod
      · have hsub : ({p, q} : Finset ℕ) ⊆ Finset.Icc 1 (x - 1) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk ⊢
          rcases hk with rfl | rfl <;> omega
        have hprod_sub : ∏ k ∈ ({p, q} : Finset ℕ), k = p * q := by
          rw [Finset.prod_pair hpeq]
        have hdvd_prod :=
          Finset.prod_dvd_prod_of_subset _ _ (fun k ↦ k) hsub
        rw [hprod_sub, hmul] at hdvd_prod
        exact hdvd_prod
    exact dvd_mul_of_dvd_right hdvd_fac 2

/-- For `2 ≤ x`, `genSuperFactorial 0 x % polytopicNumber 2 x` equals `x` if `x + 1` is prime
and `0` otherwise. -/
theorem genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite {x : ℕ} (hx : 2 ≤ x) :
    genSuperFactorial 0 x % polytopicNumber 2 x = if (x + 1).Prime then x else 0 := by
  rw [genSuperFactorial_zero]
  split_ifs with hp
  · have hodd : Odd (x + 1) := (hp.eq_two_or_odd').resolve_left (by omega)
    have h2x : 2 ∣ x := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hP : polytopicNumber 2 x = (x / 2) * (x + 1) := by
      apply Nat.mul_left_cancel two_pos
      rw [two_mul_polytopicNumber_two, ← mul_assoc, Nat.mul_div_cancel' h2x]
    have hxf : x ! = (x / 2) * (2 * (x - 1)!) := by
      have hx1 : (x - 1) + 1 = x := by omega
      have hfact : x ! = x * (x - 1)! := by
        conv_lhs => rw [← hx1, Nat.factorial_succ, hx1]
      rw [hfact]
      calc
        x * (x - 1)! = (2 * (x / 2)) * (x - 1)! := by rw [Nat.mul_div_cancel' h2x]
        _ = (x / 2) * (2 * (x - 1)!) := by ring
    have hwilson : (x - 1)! % (x + 1) = 1 := by
      simpa [show (x + 1) - 2 = x - 1 by omega] using factorial_sub_two_mod_prime hp
    have hmod2 : (2 * (x - 1)!) % (x + 1) = 2 := by
      rw [Nat.mul_mod, hwilson, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 2 < x + 1)]
    rw [hP, mod_mul_eq_mod_add_mul_div_mod, hxf, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by omega : 0 < x / 2), zero_add, hmod2,
      mul_comm, Nat.mul_div_cancel' h2x]
  · refine Nat.mod_eq_zero_of_dvd ?_
    rw [← Nat.mul_dvd_mul_iff_left two_pos, two_mul_polytopicNumber_two]
    have hx1 : (x - 1) + 1 = x := by omega
    have hfact : x ! = x * (x - 1)! := by
      conv_lhs => rw [← hx1, Nat.factorial_succ, hx1]
    rw [hfact, mul_left_comm, Nat.mul_dvd_mul_iff_left (by omega : 0 < x)]
    exact add_one_dvd_two_mul_factorial_sub_one hx hp

/-- Remainder of `genSuperFactorial 0 x` modulo `polytopicNumber 2 x` (`2 ≤ x`) in terms of
`Nat.nth Nat.Prime (Nat.primeCounting x)`. -/
theorem genSuperFactorial_zero_mod_polytopicNumber_two {x : ℕ} (hx : 2 ≤ x) :
    genSuperFactorial 0 x % polytopicNumber 2 x =
      x * (x / (Nat.nth Nat.Prime (Nat.primeCounting x) - 1)) := by
  rw [genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite hx]
  have hlt := lt_nth_prime_primeCounting x
  split_ifs with hp
  · have heq : Nat.nth Nat.Prime (Nat.primeCounting x) - 1 = x := by
      have := nth_prime_primeCounting_eq_add_one_iff.mpr hp
      omega
    rw [heq, Nat.div_self (by omega : 0 < x), mul_one]
  · have hne : Nat.nth Nat.Prime (Nat.primeCounting x) ≠ x + 1 :=
      mt nth_prime_primeCounting_eq_add_one_iff.mp hp
    have hdiv : x / (Nat.nth Nat.Prime (Nat.primeCounting x) - 1) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hdiv, mul_zero]

/-- Rational-floor formulation of `genSuperFactorial 0 x % polytopicNumber 2 x` (`2 ≤ x`). -/
theorem genSuperFactorial_zero_mod_polytopicNumber_two_ratFloor {x : ℕ} (hx : 2 ≤ x) :
    genSuperFactorial 0 x % polytopicNumber 2 x =
      x * ⌊(x : ℚ) / ((Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - 1)⌋₊ := by
  rw [genSuperFactorial_zero_mod_polytopicNumber_two hx]
  have hq : 1 ≤ Nat.nth Nat.Prime (Nat.primeCounting x) := by
    have := lt_nth_prime_primeCounting x
    omega
  rw [show (Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - 1 =
      ((Nat.nth Nat.Prime (Nat.primeCounting x) - 1 : ℕ) : ℚ) by
    rw [Nat.cast_sub hq, Nat.cast_one], Rat.natFloor_natCast_div_natCast]

/-! ### 4. Divisibility criterion for `genSuperFactorial n x` modulo `P_{n+2}(x)` -/

private lemma prod_Icc_add_mul_factorial (x m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, (x + i)) * x ! = (x + m)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_right_comm, ih,
      ← add_assoc, Nat.factorial_succ, mul_comm]

private lemma factorial_add_two_mul_polytopicNumber (n x : ℕ) (hx : 1 ≤ x) :
    (n + 2)! * polytopicNumber (n + 2) x = x * ∏ i ∈ Finset.Icc 1 (n + 1), (x + i) := by
  apply Nat.mul_right_cancel (Nat.factorial_pos (x - 1))
  rw [polytopicNumber_def, show x + (n + 2) - 1 = x + n + 1 by omega,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc : (x + n + 1).descFactorial (n + 2) * (x - 1)! = (x + n + 1)! := by
    have heq : x + n + 1 - (n + 2) = x - 1 := by omega
    rw [← heq, mul_comm]
    exact Nat.factorial_mul_descFactorial (by omega : n + 2 ≤ x + n + 1)
  have hfac : x * (x - 1)! = x ! := by
    have hx1 : (x - 1) + 1 = x := by omega
    calc
      x * (x - 1)! = ((x - 1) + 1) * (x - 1)! := by rw [hx1]
      _ = ((x - 1) + 1)! := (Nat.factorial_succ (x - 1)).symm
      _ = x ! := by rw [hx1]
  rw [hdesc, mul_assoc, mul_comm (∏ i ∈ Finset.Icc 1 (n + 1), (x + i)) _, ← mul_assoc,
    hfac, mul_comm x ! _, prod_Icc_add_mul_factorial, add_assoc]

private lemma genSuperFactorial_eq_mul_prod (n x : ℕ) (hx : 1 ≤ x) :
    genSuperFactorial n x =
      x * ∏ k ∈ Finset.Icc 1 (x - 1), k ^ polytopicNumber n (x - k + 1) := by
  rw [genSuperFactorial_eq_prod_pow_polytopicNumber]
  have hx1 : (x - 1) + 1 = x := by omega
  conv_lhs => rw [← hx1]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ x - 1 + 1)]
  simp only [hx1, Nat.sub_self, zero_add, polytopicNumber_one_right, pow_one, mul_comm]

private lemma div_add_eq_div_of_forall_not_dvd (x d : ℕ) :
    ∀ m, (∀ i ∈ Finset.Icc 1 m, ¬ d ∣ x + i) → (x + m) / d = x / d
  | 0, _ => rfl
  | m + 1, h => by
    have hm : ∀ i ∈ Finset.Icc 1 m, ¬ d ∣ x + i := fun i hi ↦
      h i (Finset.Icc_subset_Icc_right (Nat.le_succ m) hi)
    have hm1 : ¬ d ∣ x + (m + 1) := h (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [← add_assoc, Nat.succ_div]
    split_ifs with hdvd
    · exact absurd hdvd (by simpa [add_assoc] using hm1)
    · rw [add_zero]
      exact div_add_eq_div_of_forall_not_dvd x d m hm

private lemma le_factorization_factorial_of_pow_le {p k m : ℕ} (hp : p.Prime)
    (h : p ^ k ≤ m) : k ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have hlog : k ≤ Nat.log p m := by
    calc
      k = Nat.log p (p ^ k) := (Nat.log_pow hp.one_lt k).symm
      _ ≤ Nat.log p m := Nat.log_mono_right h
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p m))]
  have hsub : Finset.Ico 1 (k + 1) ⊆ Finset.Ico 1 (Nat.log p m + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  calc
    k = ∑ _a ∈ Finset.Ico 1 (k + 1), 1 := by simp
    _ ≤ ∑ a ∈ Finset.Ico 1 (k + 1), m / p ^ a := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_le : a ≤ k := (Finset.mem_Ico.mp ha).2 |> Nat.lt_succ_iff.mp
        have hpow : p ^ a ≤ m := (Nat.pow_le_pow_right hp.pos ha_le).trans h
        exact Nat.div_pos hpow (pow_pos hp.pos a)
    _ ≤ ∑ a ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ a :=
        Finset.sum_le_sum_of_subset hsub

private lemma prod_Icc_add_dvd_factorial_mul_sq {n x : ℕ} (hn : 1 ≤ n) (hx : n + 1 < x)
    (hnp : ∀ i ∈ Finset.Icc 1 (n + 1), ¬ (x + i).Prime) :
    ∏ i ∈ Finset.Icc 1 (n + 1), (x + i) ∣ (n + 2)! * ((x - 1)!) ^ 2 := by
  classical
  set D := ∏ i ∈ Finset.Icc 1 (n + 1), (x + i)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by omega
  have hR_ne : (n + 2)! * ((x - 1)!) ^ 2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero 2 (Nat.factorial_ne_zero _))
  rw [← Nat.factorization_prime_le_iff_dvd hD_ne hR_ne]
  intro p hp
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero 2 (Nat.factorial_ne_zero _)),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hpD : p ∣ D
  · set b := Nat.log p (x + n + 1) + 1
    have hfac_prod : D * x ! = (x + n + 1)! := by
      simpa [add_assoc] using prod_Icc_add_mul_factorial x (n + 1)
    have hfac_add : D.factorization p + (x !).factorization p = ((x + n + 1)!).factorization p := by
      have h1 := congrArg (fun m ↦ m.factorization p) hfac_prod
      rwa [Nat.factorization_mul hD_ne (Nat.factorial_ne_zero x), Finsupp.coe_add,
        Pi.add_apply] at h1
    have hlog_x : Nat.log p x < b :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega : x ≤ x + n + 1))
    have hsum_add :
        ((x + n + 1)!).factorization p =
          (x !).factorization p + ∑ a ∈ Finset.Ico 1 b, ((x + n + 1) / p ^ a - x / p ^ a) := by
      rw [Nat.factorization_factorial hp (Nat.lt_add_one _),
        Nat.factorization_factorial hp hlog_x, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Nat.add_sub_cancel' (Nat.div_le_div_right (by omega : x ≤ x + n + 1))).symm
    have hD_fac :
        D.factorization p = ∑ a ∈ Finset.Ico 1 b, ((x + n + 1) / p ^ a - x / p ^ a) := by
      omega
    let S := (Finset.Ico 1 b).filter fun a ↦ ∃ i ∈ Finset.Icc 1 (n + 1), p ^ a ∣ x + i
    have h1_mem : 1 ∈ S := by
      obtain ⟨i, hi, hpi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hpD
      have hpi_le : p ≤ x + n + 1 :=
        (Nat.le_of_dvd (by omega) hpi).trans (by have := (Finset.mem_Icc.mp hi).2; omega)
      have hlog1 : 1 < b := by
        calc
          1 = Nat.log p (p ^ 1) := (Nat.log_pow hp.one_lt 1).symm
          _ = Nat.log p p := by rw [pow_one]
          _ ≤ Nat.log p (x + n + 1) := Nat.log_mono_right hpi_le
          _ < b := Nat.lt_add_one _
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlog1⟩, i, hi, by simpa using hpi⟩
    have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
    let A := S.max' hS_ne
    have hA_mem : A ∈ S := Finset.max'_mem S hS_ne
    have hA_bounds : 1 ≤ A ∧ A < b := Finset.mem_Ico.mp (Finset.mem_filter.mp hA_mem).1
    obtain ⟨i₀, hi₀, hpow_dvd⟩ := (Finset.mem_filter.mp hA_mem).2
    have hzero_tail :
        ∑ a ∈ Finset.Ico (A + 1) b, ((x + n + 1) / p ^ a - x / p ^ a) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_bounds : A + 1 ≤ a ∧ a < b := Finset.mem_Ico.mp ha
      have ha_not_S : a ∉ S := fun haS ↦ absurd (Finset.le_max' S a haS) (by omega)
      have hnot_dvd : ∀ i ∈ Finset.Icc 1 (n + 1), ¬ p ^ a ∣ x + i := by
        intro i hi hdvd
        exact ha_not_S (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, ha_bounds.2⟩, i, hi, hdvd⟩)
      have hdiv := div_add_eq_div_of_forall_not_dvd x (p ^ a) (n + 1) hnot_dvd
      rw [show x + n + 1 = x + (n + 1) by ring, hdiv, Nat.sub_self]
    have hD_cut :
        D.factorization p = ∑ a ∈ Finset.Ico 1 (A + 1), ((x + n + 1) / p ^ a - x / p ^ a) := by
      rw [hD_fac, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ A + 1) (by omega : A + 1 ≤ b),
        hzero_tail, add_zero]
    have hD_le : D.factorization p ≤ ((n + 2)!).factorization p + A := by
      have hterm : ∀ a ∈ Finset.Ico 1 (A + 1),
          (x + n + 1) / p ^ a - x / p ^ a ≤ (n + 1) / p ^ a + 1 := by
        intro a _
        rw [show x + n + 1 = x + (n + 1) by ring, Nat.add_div (pow_pos hp.pos a),
          Nat.add_assoc, Nat.add_sub_cancel_left]
        split_ifs <;> omega
      have hsum_le :
          D.factorization p ≤ (∑ a ∈ Finset.Ico 1 (A + 1), (n + 1) / p ^ a) + A := by
        calc
          D.factorization p
            ≤ ∑ a ∈ Finset.Ico 1 (A + 1), ((n + 1) / p ^ a + 1) := by
                rw [hD_cut]
                exact Finset.sum_le_sum hterm
          _ = (∑ a ∈ Finset.Ico 1 (A + 1), (n + 1) / p ^ a) + A := by
                simp [Finset.sum_add_distrib]
      let B := max (A + 1) (Nat.log p (n + 1) + 1)
      have hsum_n1 :
          ∑ a ∈ Finset.Ico 1 (A + 1), (n + 1) / p ^ a ≤ ((n + 1)!).factorization p := by
        calc
          ∑ a ∈ Finset.Ico 1 (A + 1), (n + 1) / p ^ a
            ≤ ∑ a ∈ Finset.Ico 1 B, (n + 1) / p ^ a :=
              Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (le_max_left _ _))
          _ = ((n + 1)!).factorization p :=
              (Nat.factorization_factorial hp (Nat.lt_of_lt_of_le (Nat.lt_add_one _)
                (le_max_right _ _))).symm
      have hn1_n2 : ((n + 1)!).factorization p ≤ ((n + 2)!).factorization p :=
        Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial (by omega))
          (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      omega
    have hA_le : A ≤ 2 * ((x - 1)!).factorization p := by
      by_cases hpow_le : p ^ A ≤ x - 1
      · have hle := le_factorization_factorial_of_pow_le hp hpow_le
        omega
      · have hx_le_pow : x ≤ p ^ A := by omega
        have hi₀_bounds := Finset.mem_Icc.mp hi₀
        have hpow_lt : p ^ A < 2 * x := by
          have : p ^ A ≤ x + i₀ := Nat.le_of_dvd (by omega) hpow_dvd
          omega
        have hpow_ne_x : p ^ A ≠ x := by
          rintro heq
          rw [heq] at hpow_dvd
          have hdvd_i₀ : x ∣ i₀ := (Nat.dvd_add_right (dvd_refl x)).mp hpow_dvd
          have : x ≤ i₀ := Nat.le_of_dvd (by omega) hdvd_i₀
          omega
        have hA_ne_one : A ≠ 1 := by
          intro hA1
          rw [hA1, pow_one] at hx_le_pow hpow_dvd hpow_lt hpow_ne_x
          have hp_lt_x : x < p := lt_of_le_of_ne hx_le_pow hpow_ne_x.symm
          rcases hpow_dvd with ⟨t, ht⟩
          have ht1 : 1 ≤ t := by
            by_contra! ht0
            have : t = 0 := by omega
            rw [this, mul_zero] at ht
            omega
          have ht_lt : t < 2 := by
            by_contra! ht2
            have : 2 * p ≤ p * t := by nlinarith
            omega
          have ht_eq : t = 1 := by omega
          rw [ht_eq, mul_one] at ht
          exact hnp i₀ hi₀ (ht ▸ hp)
        have hA2 : 2 ≤ A := by omega
        have hpow_pred : p ^ (A - 1) ≤ x - 1 := by
          have hpow_split : p * p ^ (A - 1) = p ^ A := by
            have hA_eq : A = (A - 1) + 1 := by omega
            conv_rhs => rw [hA_eq, _root_.pow_succ']
          have h2p : 2 * p ^ (A - 1) ≤ p * p ^ (A - 1) :=
            Nat.mul_le_mul_right _ hp.two_le
          omega
        have hle := le_factorization_factorial_of_pow_le hp hpow_pred
        omega
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
    exact Nat.zero_le _

/-- For `n + 1 < x`, `genSuperFactorial n x % polytopicNumber (n + 2) x = 0` if and only if
no integer in `Finset.Icc 1 (n + 1)` gives a prime `x + i`. -/
theorem genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime
    {n x : ℕ} (hx : n + 1 < x) :
    genSuperFactorial n x % polytopicNumber (n + 2) x = 0 ↔
      ∀ i ∈ Finset.Icc 1 (n + 1), ¬ (x + i).Prime := by
  have hx1 : 1 ≤ x := by omega
  rw [Nat.dvd_iff_mod_eq_zero.symm, ← Nat.mul_dvd_mul_iff_left (Nat.factorial_pos (n + 2)),
    factorial_add_two_mul_polytopicNumber n x hx1,
    genSuperFactorial_eq_mul_prod n x hx1, mul_left_comm,
    Nat.mul_dvd_mul_iff_left (by omega : 0 < x)]
  constructor
  · intro hdvd i hi hp
    have hi_bounds := Finset.mem_Icc.mp hi
    have hpi_dvd : x + i ∣ ∏ j ∈ Finset.Icc 1 (n + 1), (x + j) :=
      Finset.dvd_prod_of_mem _ hi
    have hmul := hpi_dvd.trans hdvd
    rcases hp.dvd_mul.mp hmul with hfac | hprod
    · have hle : x + i ≤ n + 2 := (Nat.Prime.dvd_factorial hp).mp hfac
      omega
    · obtain ⟨k, hk, hpk⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hprod
      have hpk_base : x + i ∣ k := hp.dvd_of_dvd_pow hpk
      have hk_bounds := Finset.mem_Icc.mp hk
      have hle : x + i ≤ k := Nat.le_of_dvd (by omega) hpk_base
      omega
  · intro hnp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx2 : 2 ≤ x := by omega
      have hnotp : ¬ (x + 1).Prime := hnp 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      have hmod0 : genSuperFactorial 0 x % polytopicNumber 2 x = 0 := by
        rw [genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite hx2]
        split_ifs
        rfl
      have hdvd0 : polytopicNumber 2 x ∣ genSuperFactorial 0 x :=
        Nat.dvd_of_mod_eq_zero hmod0
      rw [← Nat.mul_dvd_mul_iff_left (Nat.factorial_pos 2),
        factorial_add_two_mul_polytopicNumber 0 x hx1,
        genSuperFactorial_eq_mul_prod 0 x hx1, mul_left_comm] at hdvd0
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < x)).mp hdvd0
    · have hsq_dvd_prod :
          ((x - 1)!) ^ 2 ∣ ∏ k ∈ Finset.Icc 1 (x - 1), k ^ polytopicNumber n (x - k + 1) := by
        have hfac_sq :
            ((x - 1)!) ^ 2 = ∏ k ∈ Finset.Icc 1 (x - 1), k ^ 2 := by
          have hprod_fac : ∏ k ∈ Finset.Icc 1 (x - 1), k = (x - 1)! := by
            rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]
          rw [← hprod_fac, Finset.prod_pow]
        rw [hfac_sq]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun k hk ↦ ?_
        have hk_bounds := Finset.mem_Icc.mp hk
        have hexp : 2 ≤ polytopicNumber n (x - k + 1) := by
          rw [polytopicNumber_def]
          have hch : (n + 1).choose n ≤ (x - k + 1 + n - 1).choose n :=
            Nat.choose_le_choose n (by omega)
          have hval : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
          omega
        exact Nat.pow_dvd_pow k hexp
      exact (prod_Icc_add_dvd_factorial_mul_sq hn hx hnp).trans
        (Nat.mul_dvd_mul_left _ hsq_dvd_prod)

/-- Remainder characterization of `genSuperFactorial n x % polytopicNumber (n + 2) x = 0` for
`n + 1 < x` in terms of `Nat.nth Nat.Prime (Nat.primeCounting x)`. -/
theorem genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff {n x : ℕ} (hx : n + 1 < x) :
    genSuperFactorial n x % polytopicNumber (n + 2) x = 0 ↔
      ∑ i ∈ Finset.Icc 1 (n + 1),
        (x / (Nat.nth Nat.Prime (Nat.primeCounting x) - i)) *
          ((Nat.nth Nat.Prime (Nat.primeCounting x) - i) / x) = 0 := by
  rw [genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime hx,
    Finset.sum_eq_zero_iff]
  set q := Nat.nth Nat.Prime (Nat.primeCounting x)
  have hlt : x < q := lt_nth_prime_primeCounting x
  have hterm :
      ∀ i ∈ Finset.Icc 1 (n + 1),
        (x / (q - i)) * ((q - i) / x) = 0 ↔ q ≠ x + i := by
    intro i hi
    have hi_bounds := Finset.mem_Icc.mp hi
    have hqi : i < q := by omega
    by_cases hq_eq : q = x + i
    · have hsub : q - i = x := by omega
      rw [hsub, Nat.div_self (by omega : 0 < x), mul_one]
      simp [hq_eq]
    · constructor
      · intro _; exact hq_eq
      · intro _
        rcases lt_or_gt_of_ne (by omega : q - i ≠ x) with hlt1 | hlt2
        · rw [Nat.div_eq_of_lt hlt1, mul_zero]
        · rw [Nat.div_eq_of_lt hlt2, zero_mul]
  constructor
  · intro hnp i hi
    rw [hterm i hi]
    intro heq
    exact hnp i hi (heq ▸ prime_nth_prime_primeCounting x)
  · intro hsum i hi hp
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    have hq_le : q ≤ x + i := nth_prime_primeCounting_le_of_prime_of_lt hp (by omega)
    have hj : q - x ∈ Finset.Icc 1 (n + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt,
        Nat.sub_le_of_le_add ((hq_le.trans (Nat.add_le_add_left hin x)).trans_eq
          (Nat.add_comm x (n + 1)))⟩
    have hq_ne : q ≠ x + (q - x) := (hterm (q - x) hj).mp (hsum (q - x) hj)
    exact hq_ne (by omega)

/-- Rational-floor characterization of `genSuperFactorial n x % polytopicNumber (n + 2) x = 0`
for `n + 1 < x`. -/
theorem genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_ratFloor
    {n x : ℕ} (hx : n + 1 < x) :
    genSuperFactorial n x % polytopicNumber (n + 2) x = 0 ↔
      ∑ i ∈ Finset.Icc 1 (n + 1),
        ⌊(x : ℚ) / ((Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - i)⌋₊ *
          ⌊((Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - i) / x⌋₊ = 0 := by
  rw [genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff hx]
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n + 1),
        (x / (Nat.nth Nat.Prime (Nat.primeCounting x) - i)) *
          ((Nat.nth Nat.Prime (Nat.primeCounting x) - i) / x)) =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        ⌊(x : ℚ) / ((Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - i)⌋₊ *
          ⌊((Nat.nth Nat.Prime (Nat.primeCounting x) : ℚ) - i) / x⌋₊ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    have hlt := lt_nth_prime_primeCounting x
    have hiq : i ≤ Nat.nth Nat.Prime (Nat.primeCounting x) := by omega
    rw [← Nat.cast_sub hiq, Rat.natFloor_natCast_div_natCast, Rat.natFloor_natCast_div_natCast]
  rw [hsum]

/-! ### 5. Concrete benchmark checks -/

/-- Benchmark check at `x = 2` (`2 + 1 = 3` is prime): `2 ! % P_2(2) = 2`. -/
theorem genSuperFactorial_zero_two_mod_polytopicNumber_two :
    genSuperFactorial 0 2 % polytopicNumber 2 2 = 2 := by
  rw [genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite (by omega)]
  decide

/-- Benchmark check at `x = 3` (`3 + 1 = 4` is composite): `3 ! % P_2(3) = 0`. -/
theorem genSuperFactorial_zero_three_mod_polytopicNumber_two :
    genSuperFactorial 0 3 % polytopicNumber 2 3 = 0 := by
  rw [genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite (by omega)]
  decide

/-- Benchmark check at `x = 4` (`4 + 1 = 5` is prime): `4 ! % P_2(4) = 4`. -/
theorem genSuperFactorial_zero_four_mod_polytopicNumber_two :
    genSuperFactorial 0 4 % polytopicNumber 2 4 = 4 := by
  rw [genSuperFactorial_zero_mod_polytopicNumber_two_eq_ite (by omega)]
  decide

/-- Benchmark check at `n = 1, x = 7` (`8` and `9` composite): `sf^{(1)}(7) % P_3(7) = 0`. -/
theorem genSuperFactorial_one_seven_mod_polytopicNumber_three :
    genSuperFactorial 1 7 % polytopicNumber 3 7 = 0 := by
  rw [genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime (by omega)]
  decide

/-- Benchmark check at `n = 1, x = 3`: `sf^{(1)}(3) % P_3(3) = 2`. -/
theorem genSuperFactorial_one_three_mod_polytopicNumber_three :
    genSuperFactorial 1 3 % polytopicNumber 3 3 = 2 := by
  rw [genSuperFactorial_one_left, polytopicNumber_def]
  decide

/-- Benchmark check at `n = 1, x = 3` (`3 + 2 = 5` prime): `sf^{(1)}(3) % P_3(3) ≠ 0`. -/
theorem genSuperFactorial_one_three_mod_polytopicNumber_three_ne_zero :
    genSuperFactorial 1 3 % polytopicNumber 3 3 ≠ 0 := by
  rw [ne_eq, show (3 : ℕ) = 1 + 2 by rfl,
    genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_forall_not_prime (by omega)]
  intro h
  exact h 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_five

end Papers.arxiv_2012_00882
