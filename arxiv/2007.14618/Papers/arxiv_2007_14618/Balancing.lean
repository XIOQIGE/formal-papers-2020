module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy, "More
   Fibonacci-Bernoulli relations with and without balancing polynomials", arXiv:2007.14618v1,
   https://arxiv.org/abs/2007.14618v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See companion README.md.
-/

public import PaperLib.Data.Int.Lucas
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Balancing and Lucas-Balancing Polynomials, Fibonacci Links, and Generating Functions

Formalization of balancing polynomials $B_n^*(x)$ and Lucas-balancing polynomials $C_n(x)$,
two-sided integer extensions, integer balancing/Lucas-balancing numbers, Fibonacci and Lucas
links, the Frontczak–Goubi Bernoulli–balancing sum identities, and formal/analytic exponential
generating functions from Sections 1–2 (Lemma 1 and Theorem 11 proof) of Frontczak and Goy
(*More Fibonacci-Bernoulli relations with and without balancing polynomials*, `arXiv:2007.14618v1`).

## Main declarations

* `balancingPoly`, `lucasBalancingPoly`, `balancingPolyZ`, `lucasBalancingPolyZ`,
  `balancingNum`, `lucasBalancingNum`: $\mathbb{N}$- and $\mathbb{Z}$-indexed polynomials/numbers.
* `aeval_balancingPolyZ_eq_lucasUZ`, `two_mul_aeval_lucasBalancingPolyZ_eq_lucasVZ`,
  `balancingPoly_comp_neg_X`, `lucasBalancingPolyZ_eq_sub`, `lucasBalancingPolyZ_eq_mul_add`,
  `aeval_half_balancingPolyZ`: `LinearRecurrence` bridges, symmetries, companions, and $1/2$.
* `aeval_lucas_two_mul_div_six_balancingPolyZ`, `aeval_lucas_two_mul_div_six_lucasBalancingPolyZ`,
  `aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ`,
  `aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ`: Fibonacci and Lucas links.
* `goubi_balancing_sum`, `frontczak_balancing_sum_even`,
  `goubi_balancing_sum_iff_frontczak_balancing_sum_even`: Bernoulli–balancing sum identities.
* `balancingOddEGF`, `balancingEvenEGF`, `lucasBalancingOddEGF`, `lucasBalancingEvenEGF`,
  `balancingEGF`, `lucasBalancingEGF`, and `hasSum_*`: formal and analytic generating functions.

## Source correspondence

* Section 1: $B_n^*(x)$, $C_n(x)$, $B_n^*$, $C_n$; links at $L_{2m}/6$ and $i L_{2m+1}/6$;
  Frontczak and Goubi Bernoulli–balancing sum identities and their equivalence (Eqs. (1)–(4)).
* Section 2 (Lemma 1, Theorem 11 proof): companions, $x = 1/2$, negation symmetry, and EGFs.

## Formalization notes

* For Eq. (1) ($B_n^*(L_{2m}/6) = F_{2mn}/F_{2m}$), `1 ≤ m` ensures $F_{2m} \ne 0$; divided EGF
  identities for $b_1, b_2, b$ assume $9x^2 \ne 1$.
-/

@[expose] public section

namespace Papers.arxiv_2007_14618

open Finset Nat

/-! ### Two-sided uniqueness helper -/

private theorem eq_of_twoSided_rec_unit {R : Type*} [CommRing R] (p q qinv : R)
    (hq : q * qinv = 1) (u v : ℤ → R)
    (hu : ∀ k : ℤ, u (k + 2) = p * u (k + 1) - q * u k)
    (hv : ∀ k : ℤ, v (k + 2) = p * v (k + 1) - q * v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ k : ℤ, u k = v k := by
  let d : ℤ → R := fun k ↦ u k - v k
  have hd (k : ℤ) : d (k + 2) = p * d (k + 1) - q * d k := by simp only [d, hu k, hv k]; ring
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hd1 : d 1 = 0 := sub_eq_zero.mpr h1
  have hfwd : ∀ n : ℕ, d n = 0 ∧ d ((n : ℤ) + 1) = 0 := by
    intro n; induction n with
    | zero => exact ⟨hd0, by simpa using hd1⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_add] using ih.2, ?_⟩
      have hstep := hd n
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring, hstep, ih.1, ih.2]; ring
  have hbwd : ∀ n : ℕ, d (-n) = 0 ∧ d (-(n : ℤ) + 1) = 0 := by
    intro n; induction n with
    | zero => exact ⟨by simpa using hd0, by simpa using hd1⟩
    | succ n ih =>
      have hmid : d (-(n + 1 : ℕ) + 1) = 0 := by
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]; exact ih.1
      refine ⟨?_, hmid⟩
      have hstep := hd (-(n + 1 : ℕ))
      rw [show -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring, hmid, ih.2,
        mul_zero, zero_sub] at hstep
      have hq0 : q * d (-(n + 1 : ℕ)) = 0 := by linear_combination hstep
      calc d (-(n + 1 : ℕ)) = qinv * (q * d (-(n + 1 : ℕ))) := by
            rw [← mul_assoc, mul_comm qinv q, hq, one_mul]
        _ = 0 := by rw [hq0, mul_zero]
  intro k; refine sub_eq_zero.mp ?_
  cases k with | ofNat n => exact (hfwd n).1 | negSucc n => exact (hbwd (n + 1)).1

private theorem eq_of_twoSided_rec_one {R : Type*} [CommRing R] (p : R) (u v : ℤ → R)
    (hu : ∀ k : ℤ, u (k + 2) = p * u (k + 1) - u k)
    (hv : ∀ k : ℤ, v (k + 2) = p * v (k + 1) - v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ k : ℤ, u k = v k :=
  eq_of_twoSided_rec_unit p 1 1 (one_mul 1) u v
    (fun k ↦ by simpa [one_mul] using hu k) (fun k ↦ by simpa [one_mul] using hv k) h0 h1

private theorem eq_of_twoSided_rec_neg_one {R : Type*} [CommRing R] (p : R) (u v : ℤ → R)
    (hu : ∀ k : ℤ, u (k + 2) = p * u (k + 1) + u k)
    (hv : ∀ k : ℤ, v (k + 2) = p * v (k + 1) + v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ k : ℤ, u k = v k :=
  eq_of_twoSided_rec_unit p (-1) (-1) (by ring) u v
    (fun k ↦ by simpa [sub_neg_eq_add] using hu k)
    (fun k ↦ by simpa [sub_neg_eq_add] using hv k) h0 h1

private theorem negSucc_add_two_casts (k : ℕ) :
    (Int.negSucc (k + 2) + 2 = -((k + 1 : ℕ) : ℤ)) ∧
    (Int.negSucc (k + 2) + 1 = -((k + 2 : ℕ) : ℤ)) ∧
    (Int.negSucc (k + 2) = -((k + 3 : ℕ) : ℤ)) := by omega

/-! ### Balancing and Lucas-balancing polynomials (`ℕ`-indexed) -/

/-- The $n$-th balancing polynomial $B_n^*(X) \in \mathbb{Q}[X]$: $B_0^*(X) = 0$, $B_1^*(X) = 1$,
and $B_{n+2}^*(X) = 6X B_{n+1}^*(X) - B_n^*(X)$. -/
noncomputable def balancingPoly : ℕ → Polynomial ℚ
  | 0 => 0 | 1 => 1 | n + 2 => 6 * Polynomial.X * balancingPoly (n + 1) - balancingPoly n

/-- Recursive unfolding formula for `balancingPoly`. -/
theorem balancingPoly_def (n : ℕ) : balancingPoly n = match n with
    | 0 => 0 | 1 => 1 | n + 2 => 6 * Polynomial.X * balancingPoly (n + 1) - balancingPoly n := by
  cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Base value $B_0^*(X) = 0$. -/
@[simp, grind =] theorem balancingPoly_zero : balancingPoly 0 = 0 := rfl

/-- Base value $B_1^*(X) = 1$. -/
@[simp, grind =] theorem balancingPoly_one : balancingPoly 1 = 1 := rfl

/-- Recurrence step $B_{n+2}^*(X) = 6X B_{n+1}^*(X) - B_n^*(X)$. -/
@[simp, grind =] theorem balancingPoly_add_two (n : ℕ) :
    balancingPoly (n + 2) = 6 * Polynomial.X * balancingPoly (n + 1) - balancingPoly n := rfl

/-- Explicit value $B_2^*(X) = 6X$. -/
@[grind =] theorem balancingPoly_two : balancingPoly 2 = 6 * Polynomial.X := by
  change 6 * Polynomial.X * 1 - 0 = _; ring

/-- Explicit value $B_3^*(X) = 36X^2 - 1$. -/
@[grind =] theorem balancingPoly_three : balancingPoly 3 = 36 * Polynomial.X ^ 2 - 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, balancingPoly_add_two, balancingPoly_two, balancingPoly_one]
  ring

/-- The $n$-th Lucas-balancing polynomial $C_n(X) \in \mathbb{Q}[X]$: $C_0(X) = 1$, $C_1(X) = 3X$,
and $C_{n+2}(X) = 6X C_{n+1}(X) - C_n(X)$. -/
noncomputable def lucasBalancingPoly : ℕ → Polynomial ℚ
  | 0 => 1 | 1 => 3 * Polynomial.X
  | n + 2 => 6 * Polynomial.X * lucasBalancingPoly (n + 1) - lucasBalancingPoly n

/-- Recursive unfolding formula for `lucasBalancingPoly`. -/
theorem lucasBalancingPoly_def (n : ℕ) : lucasBalancingPoly n = match n with
    | 0 => 1 | 1 => 3 * Polynomial.X
    | n + 2 => 6 * Polynomial.X * lucasBalancingPoly (n + 1) - lucasBalancingPoly n := by
  cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Base value $C_0(X) = 1$. -/
@[simp, grind =] theorem lucasBalancingPoly_zero : lucasBalancingPoly 0 = 1 := rfl

/-- Base value $C_1(X) = 3X$. -/
@[simp, grind =] theorem lucasBalancingPoly_one : lucasBalancingPoly 1 = 3 * Polynomial.X := rfl

/-- Recurrence step $C_{n+2}(X) = 6X C_{n+1}(X) - C_n(X)$. -/
@[simp, grind =] theorem lucasBalancingPoly_add_two (n : ℕ) :
    lucasBalancingPoly (n + 2) =
      6 * Polynomial.X * lucasBalancingPoly (n + 1) - lucasBalancingPoly n := rfl

/-- Explicit value $C_2(X) = 18X^2 - 1$. -/
@[grind =] theorem lucasBalancingPoly_two :
    lucasBalancingPoly 2 = 18 * Polynomial.X ^ 2 - 1 := by
  change 6 * Polynomial.X * (3 * Polynomial.X) - 1 = _; ring

/-- Explicit value $C_3(X) = 108X^3 - 9X$. -/
@[grind =] theorem lucasBalancingPoly_three :
    lucasBalancingPoly 3 = 108 * Polynomial.X ^ 3 - 9 * Polynomial.X := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucasBalancingPoly_add_two, lucasBalancingPoly_two,
    lucasBalancingPoly_one]; ring

/-! ### Two-sided `ℤ`-indexed balancing and Lucas-balancing polynomials -/

/-- Two-sided extension of balancing polynomials to $\mathbb{Z}$ via $B_{-n}^*(X) = -B_n^*(X)$. -/
noncomputable def balancingPolyZ : ℤ → Polynomial ℚ
  | Int.ofNat n => balancingPoly n
  | Int.negSucc n => -balancingPoly (n + 1)

/-- Explicit constructor formula for `balancingPolyZ`. -/
theorem balancingPolyZ_def (n : ℤ) : balancingPolyZ n = match n with
    | Int.ofNat k => balancingPoly k | Int.negSucc k => -balancingPoly (k + 1) := by
  cases n <;> rfl

/-- On natural-number casts, `balancingPolyZ` agrees with `balancingPoly`. -/
@[simp, grind =] theorem balancingPolyZ_natCast (n : ℕ) : balancingPolyZ n = balancingPoly n := rfl

/-- Base value $B_0^*(X) = 0$ for `balancingPolyZ`. -/
@[simp, grind =] theorem balancingPolyZ_zero : balancingPolyZ 0 = 0 := rfl

/-- Base value $B_1^*(X) = 1$ for `balancingPolyZ`. -/
@[simp, grind =] theorem balancingPolyZ_one : balancingPolyZ 1 = 1 := rfl

/-- Reflection at negated natural indices: $B_{-n}^*(X) = -B_n^*(X)$. -/
theorem balancingPolyZ_neg_natCast (n : ℕ) : balancingPolyZ (-n) = -balancingPoly n := by
  cases n with | zero => simp | succ m => rfl

/-- Reflection symmetry for all integer indices: $B_{-n}^*(X) = -B_n^*(X)$. -/
@[simp, grind =] theorem balancingPolyZ_neg (n : ℤ) : balancingPolyZ (-n) = -balancingPolyZ n := by
  cases n with
  | ofNat k => exact balancingPolyZ_neg_natCast k
  | negSucc k => change balancingPoly (k + 1) = -(-balancingPoly (k + 1)); ring

/-- Two-sided recurrence $B_{n+2}^*(X) = 6X B_{n+1}^*(X) - B_n^*(X)$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem balancingPolyZ_add_two (n : ℤ) :
    balancingPolyZ (n + 2) = 6 * Polynomial.X * balancingPolyZ (n + 1) - balancingPolyZ n := by
  cases n with
  | ofNat k => exact balancingPoly_add_two k
  | negSucc m =>
    rcases m with _ | _ | k
    · change balancingPoly 1 = 6 * Polynomial.X * balancingPoly 0 - (-balancingPoly 1); simp
    · change balancingPoly 0 = 6 * Polynomial.X * (-balancingPoly 1) - (-balancingPoly 2); simp
    · rcases negSucc_add_two_casts k with ⟨h2, h1, h0⟩
      rw [h2, h1, h0, balancingPolyZ_neg_natCast, balancingPolyZ_neg_natCast,
        balancingPolyZ_neg_natCast, balancingPoly_add_two (k + 1)]; ring

/-- Shifted two-sided recurrence $B_{n+1}^*(X) = 6X B_n^*(X) - B_{n-1}^*(X)$ for
$n \in \mathbb{Z}$. -/
@[simp, grind =] theorem balancingPolyZ_add_one (n : ℤ) :
    balancingPolyZ (n + 1) = 6 * Polynomial.X * balancingPolyZ n - balancingPolyZ (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using balancingPolyZ_add_two (n - 1)

/-- Two-sided extension of Lucas-balancing polynomials to $\mathbb{Z}$ via
$C_{-n}(X) = C_n(X)$. -/
noncomputable def lucasBalancingPolyZ : ℤ → Polynomial ℚ
  | Int.ofNat n => lucasBalancingPoly n
  | Int.negSucc n => lucasBalancingPoly (n + 1)

/-- Explicit constructor formula for `lucasBalancingPolyZ`. -/
theorem lucasBalancingPolyZ_def (n : ℤ) : lucasBalancingPolyZ n = match n with
    | Int.ofNat k => lucasBalancingPoly k | Int.negSucc k => lucasBalancingPoly (k + 1) := by
  cases n <;> rfl

/-- On natural-number casts, `lucasBalancingPolyZ` agrees with `lucasBalancingPoly`. -/
@[simp, grind =] theorem lucasBalancingPolyZ_natCast (n : ℕ) :
    lucasBalancingPolyZ n = lucasBalancingPoly n := rfl

/-- Base value $C_0(X) = 1$ for `lucasBalancingPolyZ`. -/
@[simp, grind =] theorem lucasBalancingPolyZ_zero : lucasBalancingPolyZ 0 = 1 := rfl

/-- Base value $C_1(X) = 3X$ for `lucasBalancingPolyZ`. -/
@[simp, grind =] theorem lucasBalancingPolyZ_one : lucasBalancingPolyZ 1 = 3 * Polynomial.X := rfl

/-- Reflection at negated natural indices: $C_{-n}(X) = C_n(X)$. -/
theorem lucasBalancingPolyZ_neg_natCast (n : ℕ) :
    lucasBalancingPolyZ (-n) = lucasBalancingPoly n := by
  cases n with | zero => simp | succ m => rfl

/-- Even reflection symmetry for all integer indices: $C_{-n}(X) = C_n(X)$. -/
@[simp, grind =] theorem lucasBalancingPolyZ_neg (n : ℤ) :
    lucasBalancingPolyZ (-n) = lucasBalancingPolyZ n := by
  cases n with | ofNat k => exact lucasBalancingPolyZ_neg_natCast k | negSucc k => rfl

/-- Two-sided recurrence $C_{n+2}(X) = 6X C_{n+1}(X) - C_n(X)$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem lucasBalancingPolyZ_add_two (n : ℤ) :
    lucasBalancingPolyZ (n + 2) =
      6 * Polynomial.X * lucasBalancingPolyZ (n + 1) - lucasBalancingPolyZ n := by
  cases n with
  | ofNat k => exact lucasBalancingPoly_add_two k
  | negSucc m =>
    rcases m with _ | _ | k
    · change lucasBalancingPoly 1 = 6 * Polynomial.X * lucasBalancingPoly 0 - lucasBalancingPoly 1
      simp only [lucasBalancingPoly_one, lucasBalancingPoly_zero]; ring
    · change lucasBalancingPoly 0 = 6 * Polynomial.X * lucasBalancingPoly 1 - lucasBalancingPoly 2
      simp only [lucasBalancingPoly_zero, lucasBalancingPoly_one, lucasBalancingPoly_two]; ring
    · rcases negSucc_add_two_casts k with ⟨h2, h1, h0⟩
      rw [h2, h1, h0, lucasBalancingPolyZ_neg_natCast, lucasBalancingPolyZ_neg_natCast,
        lucasBalancingPolyZ_neg_natCast, lucasBalancingPoly_add_two (k + 1)]; ring

/-- Shifted two-sided recurrence $C_{n+1}(X) = 6X C_n(X) - C_{n-1}(X)$ for $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem lucasBalancingPolyZ_add_one (n : ℤ) :
    lucasBalancingPolyZ (n + 1) =
      6 * Polynomial.X * lucasBalancingPolyZ n - lucasBalancingPolyZ (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using
    lucasBalancingPolyZ_add_two (n - 1)

/-! ### Integer balancing and Lucas-balancing numbers -/

/-- The two-sided balancing number $B_n^* = B_n^*(1) \in \mathbb{Z}$ for $n \in \mathbb{Z}$. -/
def balancingNum : ℤ → ℤ
  | Int.ofNat n =>
    (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (0, 1) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) n).1
  | Int.negSucc n =>
    -(Nat.rec (motive := fun _ ↦ ℤ × ℤ) (0, 1) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) (n + 1)).1

private theorem balancingNum_nat_add_two (k : ℕ) : balancingNum ((k + 2 : ℕ) : ℤ) =
    6 * balancingNum ((k + 1 : ℕ) : ℤ) - balancingNum (k : ℤ) := rfl

/-- Explicit definition of `balancingNum` on integer constructors. -/
theorem balancingNum_def (n : ℤ) : balancingNum n = match n with
    | Int.ofNat k => (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (0, 1) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) k).1
    | Int.negSucc k =>
      -(Nat.rec (motive := fun _ ↦ ℤ × ℤ) (0, 1) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) (k + 1)).1 := by
  cases n <;> rfl

/-- Base value $B_0^* = 0$. -/
@[simp, grind =] theorem balancingNum_zero : balancingNum 0 = 0 := rfl

/-- Base value $B_1^* = 1$. -/
@[simp, grind =] theorem balancingNum_one : balancingNum 1 = 1 := rfl

/-- Explicit value $B_2^* = 6$. -/
@[simp, grind =] theorem balancingNum_two : balancingNum 2 = 6 := rfl

/-- Explicit value $B_3^* = 35$. -/
@[simp, grind =] theorem balancingNum_three : balancingNum 3 = 35 := rfl

/-- Negative-index reflection for balancing numbers: $B_{-n}^* = -B_n^*$. -/
@[simp, grind =] theorem balancingNum_neg (n : ℤ) : balancingNum (-n) = -balancingNum n := by
  cases n with
  | ofNat k => cases k with | zero => rfl | succ m => rfl
  | negSucc k => change balancingNum ((k + 1 : ℕ) : ℤ) = -(-balancingNum ((k + 1 : ℕ) : ℤ)); ring

/-- Two-sided recurrence $B_{n+2}^* = 6 B_{n+1}^* - B_n^*$ for `balancingNum`. -/
@[simp, grind =] theorem balancingNum_add_two (n : ℤ) :
    balancingNum (n + 2) = 6 * balancingNum (n + 1) - balancingNum n := by
  cases n with
  | ofNat k => exact balancingNum_nat_add_two k
  | negSucc m =>
    rcases m with _ | _ | k
    · decide
    · decide
    · rcases negSucc_add_two_casts k with ⟨h2, h1, h0⟩
      rw [h2, h1, h0, balancingNum_neg, balancingNum_neg, balancingNum_neg]
      have hk := balancingNum_nat_add_two (k + 1)
      rw [show ((k + 1 + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) from rfl,
        show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) from rfl] at hk; omega

/-- Shifted two-sided recurrence $B_{n+1}^* = 6 B_n^* - B_{n-1}^*$ for `balancingNum`. -/
@[simp, grind =] theorem balancingNum_add_one (n : ℤ) :
    balancingNum (n + 1) = 6 * balancingNum n - balancingNum (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using balancingNum_add_two (n - 1)

/-- The two-sided Lucas-balancing number $C_n = C_n(1) \in \mathbb{Z}$ for $n \in \mathbb{Z}$. -/
def lucasBalancingNum : ℤ → ℤ
  | Int.ofNat n =>
    (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (1, 3) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) n).1
  | Int.negSucc n =>
    (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (1, 3) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) (n + 1)).1

private theorem lucasBalancingNum_nat_add_two (k : ℕ) : lucasBalancingNum ((k + 2 : ℕ) : ℤ) =
    6 * lucasBalancingNum ((k + 1 : ℕ) : ℤ) - lucasBalancingNum (k : ℤ) := rfl

/-- Explicit definition of `lucasBalancingNum` on integer constructors. -/
theorem lucasBalancingNum_def (n : ℤ) : lucasBalancingNum n = match n with
    | Int.ofNat k => (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (1, 3) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) k).1
    | Int.negSucc k =>
      (Nat.rec (motive := fun _ ↦ ℤ × ℤ) (1, 3) (fun _ p ↦ (p.2, 6 * p.2 - p.1)) (k + 1)).1 := by
  cases n <;> rfl

/-- Base value $C_0 = 1$. -/
@[simp, grind =] theorem lucasBalancingNum_zero : lucasBalancingNum 0 = 1 := rfl

/-- Base value $C_1 = 3$. -/
@[simp, grind =] theorem lucasBalancingNum_one : lucasBalancingNum 1 = 3 := rfl

/-- Explicit value $C_2 = 17$. -/
@[simp, grind =] theorem lucasBalancingNum_two : lucasBalancingNum 2 = 17 := rfl

/-- Explicit value $C_3 = 99$. -/
@[simp, grind =] theorem lucasBalancingNum_three : lucasBalancingNum 3 = 99 := rfl

/-- Negative-index reflection for Lucas-balancing numbers: $C_{-n} = C_n$. -/
@[simp, grind =] theorem lucasBalancingNum_neg (n : ℤ) :
    lucasBalancingNum (-n) = lucasBalancingNum n := by
  cases n with | ofNat k => (cases k with | zero => rfl | succ m => rfl) | negSucc k => rfl

/-- Two-sided recurrence $C_{n+2} = 6 C_{n+1} - C_n$ for `lucasBalancingNum`. -/
@[simp, grind =] theorem lucasBalancingNum_add_two (n : ℤ) :
    lucasBalancingNum (n + 2) = 6 * lucasBalancingNum (n + 1) - lucasBalancingNum n := by
  cases n with
  | ofNat k => exact lucasBalancingNum_nat_add_two k
  | negSucc m =>
    rcases m with _ | _ | k
    · decide
    · decide
    · rcases negSucc_add_two_casts k with ⟨h2, h1, h0⟩
      rw [h2, h1, h0, lucasBalancingNum_neg, lucasBalancingNum_neg, lucasBalancingNum_neg]
      have hk := lucasBalancingNum_nat_add_two (k + 1)
      rw [show ((k + 1 + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) from rfl,
        show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) from rfl] at hk; omega

/-- Shifted two-sided recurrence $C_{n+1} = 6 C_n - C_{n-1}$ for `lucasBalancingNum`. -/
@[simp, grind =] theorem lucasBalancingNum_add_one (n : ℤ) :
    lucasBalancingNum (n + 1) = 6 * lucasBalancingNum n - lucasBalancingNum (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using
    lucasBalancingNum_add_two (n - 1)

/-- Evaluating `balancingPolyZ n` at `1` in any $\mathbb{Q}$-algebra `R` yields `balancingNum n`. -/
theorem aeval_one_balancingPolyZ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℤ) :
    Polynomial.aeval (1 : R) (balancingPolyZ n) = (balancingNum n : R) := by
  refine eq_of_twoSided_rec_one (6 : R) (fun k ↦ Polynomial.aeval (1 : R) (balancingPolyZ k))
    (fun k ↦ (balancingNum k : R)) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [balancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X,
      mul_one]
  · intro k; rw [balancingNum_add_two]; push_cast; ring

/-- Evaluating `lucasBalancingPolyZ n` at `1` in any $\mathbb{Q}$-algebra `R` yields
`lucasBalancingNum n`. -/
theorem aeval_one_lucasBalancingPolyZ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℤ) :
    Polynomial.aeval (1 : R) (lucasBalancingPolyZ n) = (lucasBalancingNum n : R) := by
  refine eq_of_twoSided_rec_one (6 : R) (fun k ↦ Polynomial.aeval (1 : R) (lucasBalancingPolyZ k))
    (fun k ↦ (lucasBalancingNum k : R)) ?_ ?_ (by simp) (by simp [map_ofNat]) n
  · intro k; rw [lucasBalancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat,
      Polynomial.aeval_X, mul_one]
  · intro k; rw [lucasBalancingNum_add_two]; push_cast; ring

/-! ### Bridges to `LinearRecurrence`, negation symmetry, companions, and `1/2` -/

/-- Evaluation of `balancingPoly n` at `x` in any $\mathbb{Q}$-algebra `R` matches
`LinearRecurrence.lucasU (6 * x) 1 n`. -/
theorem aeval_balancingPoly_eq_lucasU {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    Polynomial.aeval x (balancingPoly n) = LinearRecurrence.lucasU (6 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp | more k ih0 ih1 =>
    rw [balancingPoly_add_two, LinearRecurrence.lucasU_add_two, map_sub, map_mul, map_mul,
      map_ofNat, Polynomial.aeval_X, ih0, ih1, one_mul]

/-- Twice the evaluation of `lucasBalancingPoly n` at `x` in any $\mathbb{Q}$-algebra `R` matches
`LinearRecurrence.lucasV (6 * x) 1 n`. -/
theorem two_mul_aeval_lucasBalancingPoly_eq_lucasV {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (n : ℕ) :
    2 * Polynomial.aeval x (lucasBalancingPoly n) = LinearRecurrence.lucasV (6 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp [map_ofNat]; ring | more k ih0 ih1 =>
    rw [lucasBalancingPoly_add_two, LinearRecurrence.lucasV_add_two, map_sub, map_mul, map_mul,
      map_ofNat, Polynomial.aeval_X, ← ih0, ← ih1]; ring

/-- Evaluation of `balancingPolyZ n` at `x` in any field $\mathbb{Q}$-algebra `K` matches
`LinearRecurrence.lucasUZ (6 * x) 1 n`. -/
theorem aeval_balancingPolyZ_eq_lucasUZ {K : Type*} [Field K] [Algebra ℚ K] (x : K) (n : ℤ) :
    Polynomial.aeval x (balancingPolyZ n) = LinearRecurrence.lucasUZ (6 * x) 1 n := by
  refine eq_of_twoSided_rec_one (6 * x) (fun k ↦ Polynomial.aeval x (balancingPolyZ k))
    (LinearRecurrence.lucasUZ (6 * x) 1) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [balancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
  · intro k; rw [LinearRecurrence.lucasUZ_add_two one_ne_zero k, one_mul]

/-- Twice the evaluation of `lucasBalancingPolyZ n` at `x` in any field $\mathbb{Q}$-algebra `K`
matches `LinearRecurrence.lucasVZ (6 * x) 1 n`. -/
theorem two_mul_aeval_lucasBalancingPolyZ_eq_lucasVZ {K : Type*} [Field K] [Algebra ℚ K]
    (x : K) (n : ℤ) :
    2 * Polynomial.aeval x (lucasBalancingPolyZ n) = LinearRecurrence.lucasVZ (6 * x) 1 n := by
  refine eq_of_twoSided_rec_one (6 * x) (fun k ↦ 2 * Polynomial.aeval x (lucasBalancingPolyZ k))
    (LinearRecurrence.lucasVZ (6 * x) 1) ?_ ?_ (by simp) (by simp [map_ofNat]; ring) n
  · intro k; rw [lucasBalancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat,
      Polynomial.aeval_X]; ring
  · intro k; rw [LinearRecurrence.lucasVZ_add_two one_ne_zero k, one_mul]

/-- Polynomial negation symmetry: $B_n^*(-X) = (-1)^{n+1} B_n^*(X)$. -/
theorem balancingPoly_comp_neg_X (n : ℕ) :
    (balancingPoly n).comp (-Polynomial.X) = (-1) ^ (n + 1) * balancingPoly n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp | more k ih0 ih1 =>
    rw [balancingPoly_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, ih0, ih1, pow_succ (-1) (k + 1),
      pow_succ (-1) (k + 2)]; ring

/-- Evaluation negation symmetry for `balancingPoly`: $B_n^*(-x) = (-1)^{n+1} B_n^*(x)$. -/
theorem aeval_balancingPoly_neg {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval (-x) (balancingPoly n) =
      (-1) ^ (n + 1) * Polynomial.aeval x (balancingPoly n) := by
  simpa [Polynomial.aeval_comp] using congrArg (Polynomial.aeval x) (balancingPoly_comp_neg_X n)

/-- Two-sided polynomial negation symmetry for `balancingPolyZ`. -/
theorem balancingPolyZ_comp_neg_X (n : ℤ) :
    (balancingPolyZ n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ (n + 1)) * balancingPolyZ n := by
  refine eq_of_twoSided_rec_one (-6 * Polynomial.X)
    (fun k ↦ (balancingPolyZ k).comp (-Polynomial.X))
    (fun k ↦ Polynomial.C ((-1 : ℚ) ^ (k + 1)) * balancingPolyZ k) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [balancingPolyZ_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]; ring
  · intro k
    have h2 : (-1 : ℚ) ^ (k + 2 + 1) = (-1 : ℚ) ^ (k + 1) := by
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]; norm_num
    have h1 : (-1 : ℚ) ^ (k + 1 + 1) = -((-1 : ℚ) ^ (k + 1)) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]; ring
    rw [balancingPolyZ_add_two, h2, h1, map_neg]; ring

/-- Two-sided evaluation negation symmetry: $B_n^*(-x) = (-1)^{n+1} B_n^*(x)$ for
$n \in \mathbb{Z}$. -/
theorem aeval_balancingPolyZ_neg {K : Type*} [Field K] [Algebra ℚ K] (n : ℤ) (x : K) :
    Polynomial.aeval (-x) (balancingPolyZ n) =
      (-1 : K) ^ (n + 1) * Polynomial.aeval x (balancingPolyZ n) := by
  have h := congrArg (Polynomial.aeval x) (balancingPolyZ_comp_neg_X n)
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
    map_zpow₀, map_neg, map_one] at h; exact h

/-- Polynomial negation symmetry: $C_n(-X) = (-1)^n C_n(X)$. -/
theorem lucasBalancingPoly_comp_neg_X (n : ℕ) :
    (lucasBalancingPoly n).comp (-Polynomial.X) = (-1) ^ n * lucasBalancingPoly n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp | more k ih0 ih1 =>
    rw [lucasBalancingPoly_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, ih0, ih1, pow_succ (-1) k,
      pow_succ (-1) (k + 1)]; ring

/-- Evaluation negation symmetry for `lucasBalancingPoly`: $C_n(-x) = (-1)^n C_n(x)$. -/
theorem aeval_lucasBalancingPoly_neg {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval (-x) (lucasBalancingPoly n) =
      (-1) ^ n * Polynomial.aeval x (lucasBalancingPoly n) := by
  simpa [Polynomial.aeval_comp] using
    congrArg (Polynomial.aeval x) (lucasBalancingPoly_comp_neg_X n)

/-- Two-sided polynomial negation symmetry for `lucasBalancingPolyZ`. -/
theorem lucasBalancingPolyZ_comp_neg_X (n : ℤ) :
    (lucasBalancingPolyZ n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ n) * lucasBalancingPolyZ n := by
  refine eq_of_twoSided_rec_one (-6 * Polynomial.X)
    (fun k ↦ (lucasBalancingPolyZ k).comp (-Polynomial.X))
    (fun k ↦ Polynomial.C ((-1 : ℚ) ^ k) * lucasBalancingPolyZ k) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [lucasBalancingPolyZ_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]; ring
  · intro k
    have h2 : (-1 : ℚ) ^ (k + 2) = (-1 : ℚ) ^ k := by
      rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]; norm_num
    have h1 : (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]; ring
    rw [lucasBalancingPolyZ_add_two, h2, h1, map_neg]; ring

/-- Two-sided evaluation negation symmetry: $C_n(-x) = (-1)^n C_n(x)$ for $n \in \mathbb{Z}$. -/
theorem aeval_lucasBalancingPolyZ_neg {K : Type*} [Field K] [Algebra ℚ K] (n : ℤ) (x : K) :
    Polynomial.aeval (-x) (lucasBalancingPolyZ n) =
      (-1 : K) ^ n * Polynomial.aeval x (lucasBalancingPolyZ n) := by
  have h := congrArg (Polynomial.aeval x) (lucasBalancingPolyZ_comp_neg_X n)
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
    map_zpow₀, map_neg, map_one] at h; exact h

/-- Companion relation $C_n(X) = B_{n+1}^*(X) - 3X B_n^*(X)$ for all $n \in \mathbb{Z}$. -/
theorem lucasBalancingPolyZ_eq_sub (n : ℤ) :
    lucasBalancingPolyZ n = balancingPolyZ (n + 1) - 3 * Polynomial.X * balancingPolyZ n := by
  refine eq_of_twoSided_rec_one (6 * Polynomial.X) lucasBalancingPolyZ
    (fun k ↦ balancingPolyZ (k + 1) - 3 * Polynomial.X * balancingPolyZ k)
    lucasBalancingPolyZ_add_two (fun k ↦ ?_) (by simp) ?_ n
  · have h1 := balancingPolyZ_add_two (k + 1); have h0 := balancingPolyZ_add_two k
    rw [show k + 1 + 2 = k + 2 + 1 by ring, show k + 1 + 1 = k + 2 by ring] at h1
    rw [show k + 1 + 1 = k + 2 by ring]; linear_combination h1 - 3 * Polynomial.X * h0
  · simp only [lucasBalancingPolyZ_one, show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) from rfl,
      balancingPolyZ_natCast, balancingPoly_two, balancingPolyZ_one]; ring

/-- Companion relation $C_n(X) = B_{n+1}^*(X) - 3X B_n^*(X)$ for all $n \in \mathbb{N}$. -/
theorem lucasBalancingPoly_eq_sub (n : ℕ) :
    lucasBalancingPoly n = balancingPoly (n + 1) - 3 * Polynomial.X * balancingPoly n := by
  simpa only [← balancingPolyZ_natCast, ← lucasBalancingPolyZ_natCast, Nat.cast_add,
    Nat.cast_one] using lucasBalancingPolyZ_eq_sub n

/-- Evaluation form of $C_n(x) = B_{n+1}^*(x) - 3x B_n^*(x)$ in any $\mathbb{Q}$-algebra `R`. -/
theorem aeval_lucasBalancingPolyZ_eq_sub {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℤ) :
    Polynomial.aeval x (lucasBalancingPolyZ n) =
      Polynomial.aeval x (balancingPolyZ (n + 1)) -
        3 * x * Polynomial.aeval x (balancingPolyZ n) := by
  rw [lucasBalancingPolyZ_eq_sub n]; simp [map_ofNat]

/-- Companion relation $C_n(X) = 3X C_{n-1}(X) + (9X^2 - 1) B_{n-1}^*(X)$ for
$n \in \mathbb{Z}$. -/
theorem lucasBalancingPolyZ_eq_mul_add (n : ℤ) :
    lucasBalancingPolyZ n = 3 * Polynomial.X * lucasBalancingPolyZ (n - 1) +
        (9 * Polynomial.X ^ 2 - 1) * balancingPolyZ (n - 1) := by
  refine eq_of_twoSided_rec_one (6 * Polynomial.X) lucasBalancingPolyZ
    (fun k ↦ 3 * Polynomial.X * lucasBalancingPolyZ (k - 1) +
      (9 * Polynomial.X ^ 2 - 1) * balancingPolyZ (k - 1))
    lucasBalancingPolyZ_add_two (fun k ↦ ?_) ?_ (by simp) n
  · have hC := lucasBalancingPolyZ_add_two (k - 1); have hB := balancingPolyZ_add_two (k - 1)
    rw [show k - 1 + 2 = k + 2 - 1 by ring, show k - 1 + 1 = k + 1 - 1 by ring] at hC hB
    linear_combination 3 * Polynomial.X * hC + (9 * Polynomial.X ^ 2 - 1) * hB
  · rw [lucasBalancingPolyZ_zero, show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num,
      lucasBalancingPolyZ_neg_natCast, balancingPolyZ_neg_natCast, lucasBalancingPoly_one,
      balancingPoly_one]; ring

/-- Evaluation form of $C_n(x) = 3x C_{n-1}(x) + (9x^2 - 1) B_{n-1}^*(x)$ in any
$\mathbb{Q}$-algebra `R`. -/
theorem aeval_lucasBalancingPolyZ_eq_mul_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (n : ℤ) :
    Polynomial.aeval x (lucasBalancingPolyZ n) =
      3 * x * Polynomial.aeval x (lucasBalancingPolyZ (n - 1)) +
        (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ (n - 1)) := by
  rw [lucasBalancingPolyZ_eq_mul_add n]; simp [map_ofNat]

/-- Quadratic Pell-type identity $C_n(x)^2 - (9x^2 - 1) B_n^*(x)^2 = 1$ in any field
$\mathbb{Q}$-algebra `K`. -/
theorem aeval_lucasBalancingPolyZ_sq_sub {K : Type*} [Field K] [Algebra ℚ K] (x : K) (n : ℤ) :
    Polynomial.aeval x (lucasBalancingPolyZ n) ^ 2 -
      (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ n) ^ 2 = 1 := by
  have h := LinearRecurrence.lucasVZ_sq_sub_discriminant_mul_lucasUZ_sq (p := 6 * x)
    (q := (1 : K)) one_ne_zero n
  rw [← two_mul_aeval_lucasBalancingPolyZ_eq_lucasVZ x n,
    ← aeval_balancingPolyZ_eq_lucasUZ x n, one_zpow] at h
  have h4 : (4 : K) ≠ 0 := left_ne_zero_of_mul_eq_one (by
    simpa only [map_mul, map_div₀, map_ofNat, map_one] using
      congrArg (algebraMap ℚ K) (by norm_num : (4 : ℚ) * (1 / 4) = 1))
  apply mul_left_cancel₀ h4; linear_combination h

private lemma six_mul_half {K : Type*} [Field K] [Algebra ℚ K] : (6 : K) * (1 / 2 : K) = 3 := by
  simpa only [map_mul, map_div₀, map_ofNat, map_one] using
    congrArg (algebraMap ℚ K) (by norm_num : (6 : ℚ) * (1 / 2) = 3)

private lemma fib_two_mul_add_four (k : ℤ) :
    Int.fib (2 * (k + 2)) = 3 * Int.fib (2 * (k + 1)) - Int.fib (2 * k) := by
  have h1 := Int.fib_add_two (2 * k); have h2 := Int.fib_add_two (2 * k + 1)
  have h3 := Int.fib_add_two (2 * k + 2)
  rw [show 2 * (k + 2) = 2 * k + 2 + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
    show 2 * k + 2 + 1 = 2 * k + 1 + 2 by ring] at *
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h2; omega

private lemma lucas_two_mul_add_four (k : ℤ) :
    Int.lucas (2 * (k + 2)) = 3 * Int.lucas (2 * (k + 1)) - Int.lucas (2 * k) := by
  have h1 := Int.lucas_add_two (2 * k); have h2 := Int.lucas_add_two (2 * k + 1)
  have h3 := Int.lucas_add_two (2 * k + 2)
  rw [show 2 * (k + 2) = 2 * k + 2 + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
    show 2 * k + 2 + 1 = 2 * k + 1 + 2 by ring] at *
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h2; omega

/-- Evaluation at $x = 1/2$: $B_n^*(1/2) = F_{2n}$ in any field $\mathbb{Q}$-algebra `K`. -/
theorem aeval_half_balancingPolyZ {K : Type*} [Field K] [Algebra ℚ K] (n : ℤ) :
    Polynomial.aeval (1 / 2 : K) (balancingPolyZ n) = (Int.fib (2 * n) : K) := by
  refine eq_of_twoSided_rec_one (3 : K) (fun k ↦ Polynomial.aeval (1 / 2 : K) (balancingPolyZ k))
    (fun k ↦ (Int.fib (2 * k) : K)) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [balancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X,
      six_mul_half]
  · intro k; rw [fib_two_mul_add_four]; push_cast; ring

/-- Evaluation at $x = 1/2$ in $\mathbb{Q}$: $B_n^*(1/2) = F_{2n}$. -/
theorem aeval_half_balancingPolyZ_rat (n : ℤ) :
    Polynomial.aeval (1 / 2 : ℚ) (balancingPolyZ n) = (Int.fib (2 * n) : ℚ) :=
  aeval_half_balancingPolyZ n

/-- Evaluation at $x = 1/2$ in $\mathbb{C}$ for even indices: $B_{2k}^*(1/2) = F_{4k}$. -/
theorem aeval_half_balancingPoly_two_mul (k : ℕ) :
    Polynomial.aeval (1 / 2 : ℂ) (balancingPoly (2 * k)) = (Int.fib (4 * k) : ℂ) := by
  rw [← balancingPolyZ_natCast, aeval_half_balancingPolyZ,
    show (2 : ℤ) * ((2 * k : ℕ) : ℤ) = 4 * (k : ℤ) by push_cast; ring]

/-- Evaluation of $C_n(1/2)$: $2 C_n(1/2) = L_{2n}$ in any field $\mathbb{Q}$-algebra `K`. -/
theorem two_mul_aeval_half_lucasBalancingPolyZ {K : Type*} [Field K] [Algebra ℚ K] (n : ℤ) :
    2 * Polynomial.aeval (1 / 2 : K) (lucasBalancingPolyZ n) = (Int.lucas (2 * n) : K) := by
  refine eq_of_twoSided_rec_one (3 : K)
    (fun k ↦ 2 * Polynomial.aeval (1 / 2 : K) (lucasBalancingPolyZ k))
    (fun k ↦ (Int.lucas (2 * k) : K)) ?_ ?_ (by simp) ?_ n
  · intro k; rw [lucasBalancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat,
      Polynomial.aeval_X, six_mul_half]; ring
  · intro k; rw [lucas_two_mul_add_four]; push_cast; ring
  · rw [mul_one, Int.lucas_two]
    simp only [lucasBalancingPolyZ_one, map_mul, map_ofNat, Polynomial.aeval_X, Int.cast_ofNat]
    simpa only [map_mul, map_div₀, map_ofNat, map_one] using
      congrArg (algebraMap ℚ K) (by norm_num : (2 : ℚ) * (3 * (1 / 2)) = 3)

/-! ### Fibonacci and Lucas links and `Complex.sqrt` helpers -/

/-- The bilateral Lucas sequence `LinearRecurrence.lucasUZ 1 (-1)` coincides with `Int.fib` in any
field `K`. -/
theorem lucasUZ_one_neg_one_eq_fib {K : Type*} [Field K] (n : ℤ) :
    LinearRecurrence.lucasUZ (1 : K) (-1) n = (Int.fib n : K) := by
  refine eq_of_twoSided_rec_neg_one (1 : K) (LinearRecurrence.lucasUZ (1 : K) (-1))
    (fun k ↦ (Int.fib k : K)) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [LinearRecurrence.lucasUZ_add_two (by norm_num : (-1 : K) ≠ 0) k]; ring
  · intro k; rw [Int.fib_add_two k]; push_cast; ring

/-- The bilateral companion Lucas sequence `LinearRecurrence.lucasVZ 1 (-1)` coincides with
`Int.lucas` in any field `K`. -/
theorem lucasVZ_one_neg_one_eq_lucas {K : Type*} [Field K] (n : ℤ) :
    LinearRecurrence.lucasVZ (1 : K) (-1) n = (Int.lucas n : K) := by
  refine eq_of_twoSided_rec_neg_one (1 : K) (LinearRecurrence.lucasVZ (1 : K) (-1))
    (fun k ↦ (Int.lucas k : K)) ?_ ?_ (by simp) (by simp) n
  · intro k; rw [LinearRecurrence.lucasVZ_add_two (by norm_num : (-1 : K) ≠ 0) k]; ring
  · intro k; rw [Int.lucas_add_two k]; push_cast; ring

private lemma neg_one_zpow_two_mul (m : ℕ) : (-1 : ℂ) ^ (2 * (m : ℤ)) = 1 := by
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma neg_one_zpow_two_mul_add_one (m : ℕ) : (-1 : ℂ) ^ (2 * (m : ℤ) + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, zpow_one, one_mul]

private lemma neg_I_mul_I_mul (w : ℂ) : -Complex.I * (Complex.I * w) = w := by
  calc -Complex.I * (Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
    _ = w := by simp

private lemma I_zpow_mul_neg_I_zpow (k : ℤ) (a : ℂ) :
    Complex.I ^ k * ((-Complex.I) ^ k * a) = a := by
  have hpow : Complex.I ^ k * (-Complex.I) ^ k = 1 := by rw [← mul_zpow]; simp
  rw [← mul_assoc, hpow, one_mul]

/-- Fibonacci link at even Lucas arguments: for $m \ge 1$ and $n \in \mathbb{Z}$,
$B_n^*(L_{2m}/6) = F_{2mn} / F_{2m}$. -/
theorem aeval_lucas_two_mul_div_six_balancingPolyZ (m : ℕ) (hm : 1 ≤ m) (n : ℤ) :
    Polynomial.aeval ((Int.lucas (2 * m) : ℂ) / 6) (balancingPolyZ n) =
      (Int.fib (2 * m * n) : ℂ) / (Int.fib (2 * m) : ℂ) := by
  have hf_ne : (Int.fib (2 * m) : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero, ne_eq, Int.fib_eq_zero]; omega
  rw [aeval_balancingPolyZ_eq_lucasUZ,
    show 6 * ((Int.lucas (2 * m) : ℂ) / 6) = (Int.lucas (2 * m) : ℂ) by ring]
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ))
    (by norm_num) (2 * m : ℤ) n
  rw [lucasUZ_one_neg_one_eq_fib, lucasVZ_one_neg_one_eq_lucas, lucasUZ_one_neg_one_eq_fib,
    neg_one_zpow_two_mul] at hmul
  rw [eq_div_iff hf_ne, mul_comm]; exact hmul

/-- Lucas link at even Lucas arguments: for all $m \in \mathbb{N}$ and $n \in \mathbb{Z}$,
$C_n(L_{2m}/6) = L_{2mn} / 2$. -/
theorem aeval_lucas_two_mul_div_six_lucasBalancingPolyZ (m : ℕ) (n : ℤ) :
    Polynomial.aeval ((Int.lucas (2 * m) : ℂ) / 6) (lucasBalancingPolyZ n) =
      (Int.lucas (2 * m * n) : ℂ) / 2 := by
  have h2 := two_mul_aeval_lucasBalancingPolyZ_eq_lucasVZ ((Int.lucas (2 * m) : ℂ) / 6) n
  rw [show 6 * ((Int.lucas (2 * m) : ℂ) / 6) = (Int.lucas (2 * m) : ℂ) by ring] at h2
  have hmul := LinearRecurrence.lucasVZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ))
    (by norm_num) (2 * m : ℤ) n
  rw [lucasVZ_one_neg_one_eq_lucas, lucasVZ_one_neg_one_eq_lucas, neg_one_zpow_two_mul] at hmul
  rw [hmul] at h2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0), mul_comm]; exact h2

/-- Fibonacci link at odd imaginary Lucas arguments: for all $m \in \mathbb{N}$ and
$n \in \mathbb{Z}$, $B_n^*(i L_{2m+1}/6) = i^{n-1} F_{(2m+1)n} / F_{2m+1}$. -/
theorem aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ (m : ℕ) (n : ℤ) :
    Polynomial.aeval (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) (balancingPolyZ n) =
      Complex.I ^ (n - 1) * ((Int.fib ((2 * m + 1) * n) : ℂ) / (Int.fib (2 * m + 1) : ℂ)) := by
  have hf_ne : (Int.fib (2 * m + 1) : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero, ne_eq, Int.fib_eq_zero]; omega
  rw [aeval_balancingPolyZ_eq_lucasUZ,
    show 6 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) =
      Complex.I * (Int.lucas (2 * m + 1) : ℂ) by ring]
  have htwist := LinearRecurrence.lucasUZ_twist_sq_eq_neg_one (s := -Complex.I)
    (w := Complex.I * (Int.lucas (2 * m + 1) : ℂ)) (by simp) n
  rw [neg_I_mul_I_mul] at htwist
  have hmul := LinearRecurrence.lucasUZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ))
    (by norm_num) (2 * m + 1 : ℤ) n
  rw [lucasUZ_one_neg_one_eq_fib, lucasVZ_one_neg_one_eq_lucas, lucasUZ_one_neg_one_eq_fib,
    neg_one_zpow_two_mul_add_one] at hmul
  have hdiv : LinearRecurrence.lucasUZ (Int.lucas (2 * m + 1) : ℂ) (-1) n =
      (Int.fib ((2 * m + 1) * n) : ℂ) / (Int.fib (2 * m + 1) : ℂ) := by
    rw [eq_div_iff hf_ne, mul_comm]; exact hmul
  rw [← I_zpow_mul_neg_I_zpow (n - 1)
    (LinearRecurrence.lucasUZ (Complex.I * (Int.lucas (2 * m + 1) : ℂ)) 1 n), ← htwist, hdiv]

/-- Lucas link at odd imaginary Lucas arguments: for all $m \in \mathbb{N}$ and $n \in \mathbb{Z}$,
$C_n(i L_{2m+1}/6) = i^n L_{(2m+1)n} / 2$. -/
theorem aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ (m : ℕ) (n : ℤ) :
    Polynomial.aeval (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) (lucasBalancingPolyZ n) =
      Complex.I ^ n * ((Int.lucas ((2 * m + 1) * n) : ℂ) / 2) := by
  have h2 := two_mul_aeval_lucasBalancingPolyZ_eq_lucasVZ
    (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) n
  rw [show 6 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) =
    Complex.I * (Int.lucas (2 * m + 1) : ℂ) by ring] at h2
  have htwist := LinearRecurrence.lucasVZ_twist_sq_eq_neg_one (s := -Complex.I)
    (w := Complex.I * (Int.lucas (2 * m + 1) : ℂ)) (by simp) n
  rw [neg_I_mul_I_mul] at htwist
  have hmul := LinearRecurrence.lucasVZ_mul_eq (p := (1 : ℂ)) (q := (-1 : ℂ))
    (by norm_num) (2 * m + 1 : ℤ) n
  rw [lucasVZ_one_neg_one_eq_lucas, lucasVZ_one_neg_one_eq_lucas,
    neg_one_zpow_two_mul_add_one] at hmul
  have hVz : LinearRecurrence.lucasVZ (Complex.I * (Int.lucas (2 * m + 1) : ℂ)) 1 n =
      Complex.I ^ n * (Int.lucas ((2 * m + 1) * n) : ℂ) := by
    rw [← I_zpow_mul_neg_I_zpow n
      (LinearRecurrence.lucasVZ (Complex.I * (Int.lucas (2 * m + 1) : ℂ)) 1 n), ← htwist, hmul]
  rw [hVz] at h2; linear_combination (1 / 2 : ℂ) * h2

/-- Even-index specialization of `Int.lucas_sq_sub_five_mul_fib_sq`:
$L_{2m}^2 - 4 = 5 F_{2m}^2$. -/
theorem lucas_two_mul_sq_sub_four (m : ℕ) :
    Int.lucas (2 * m) ^ 2 - 4 = 5 * Int.fib (2 * m) ^ 2 := by
  have h := Int.lucas_sq_sub_five_mul_fib_sq (2 * m)
  have hnat : (2 * (m : ℤ)).natAbs = 2 * m := by
    rw [← Int.ofNat_inj, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
  rw [hnat, (even_two_mul m).neg_one_pow, mul_one] at h; omega

/-- Odd-index specialization of `Int.lucas_sq_sub_five_mul_fib_sq`:
$L_{2m+1}^2 + 4 = 5 F_{2m+1}^2$. -/
theorem lucas_two_mul_add_one_sq_add_four (m : ℕ) :
    Int.lucas (2 * m + 1) ^ 2 + 4 = 5 * Int.fib (2 * m + 1) ^ 2 := by
  have h := Int.lucas_sq_sub_five_mul_fib_sq (2 * m + 1)
  have hnat : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by
    rw [← Int.ofNat_inj, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
  rw [hnat, (odd_two_mul_add_one m).neg_one_pow] at h; omega

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2

private lemma complex_sqrt_ofReal_sq {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
  open ComplexOrder in
  have hnonneg : (0 : ℂ) ≤ ((r ^ 2 : ℝ) : ℂ) :=
    RCLike.nonneg_iff_exists_ofReal.mpr ⟨r ^ 2, sq_nonneg r, rfl⟩
  rw [Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re, Real.sqrt_sq hr]

private lemma complex_sqrt_neg_ofReal_sq {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (-((r ^ 2 : ℝ) : ℂ)) = Complex.I * (r : ℂ) := by
  open ComplexOrder in
  have hnonneg : (0 : ℂ) ≤ ((r ^ 2 : ℝ) : ℂ) :=
    RCLike.nonneg_iff_exists_ofReal.mpr ⟨r ^ 2, sq_nonneg r, rfl⟩
  rw [Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re,
    Real.sqrt_sq hr]

private lemma fib_nonneg_of_nonneg {k : ℤ} (hk : 0 ≤ k) : (0 : ℝ) ≤ Int.fib k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; rw [Int.fib_natCast]; exact Nat.cast_nonneg _

private lemma five_fib_sq_div_four_eq (k : ℤ) :
    5 * (Int.fib k : ℂ) ^ 2 / 4 = (((√5 * (Int.fib k : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by
  have h5 : ((√5 : ℝ) ^ 2 : ℂ) = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  push_cast; rw [div_pow, mul_pow, h5]; ring

/-- Simplification of $\sqrt{9x^2 - 1}$ at $x = L_{2m}/6$:
$\sqrt{9(L_{2m}/6)^2 - 1} = \sqrt{5} F_{2m} / 2$. -/
theorem sqrt_nine_mul_sq_sub_one_lucas_two_mul (m : ℕ) :
    Complex.sqrt (9 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 1) =
      (√5 : ℂ) * (Int.fib (2 * m) : ℂ) / 2 := by
  have hL : (Int.lucas (2 * m) : ℂ) ^ 2 - 4 = 5 * (Int.fib (2 * m) : ℂ) ^ 2 := by
    exact_mod_cast lucas_two_mul_sq_sub_four m
  have hF : (0 : ℝ) ≤ Int.fib (2 * (m : ℤ)) := fib_nonneg_of_nonneg (by omega)
  have hr : 0 ≤ √5 * (Int.fib (2 * m) : ℝ) / 2 := by positivity
  have hsq : 9 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 1 =
      (((√5 * (Int.fib (2 * m) : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by
    rw [show 9 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 1 = ((Int.lucas (2 * m) : ℂ) ^ 2 - 4) / 4
      by ring, hL]; exact five_fib_sq_div_four_eq (2 * m)
  rw [hsq, complex_sqrt_ofReal_sq hr]; push_cast; ring

/-- Simplification of $\sqrt{9x^2 - 1}$ at $x = i L_{2m+1}/6$:
$\sqrt{9(i L_{2m+1}/6)^2 - 1} = i \sqrt{5} F_{2m+1} / 2$. -/
theorem sqrt_nine_mul_sq_sub_one_I_mul_lucas_two_mul_add_one (m : ℕ) :
    Complex.sqrt (9 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 1) =
      Complex.I * (√5 : ℂ) * (Int.fib (2 * m + 1) : ℂ) / 2 := by
  have hL : (Int.lucas (2 * m + 1) : ℂ) ^ 2 + 4 = 5 * (Int.fib (2 * m + 1) : ℂ) ^ 2 := by
    exact_mod_cast lucas_two_mul_add_one_sq_add_four m
  have hF : (0 : ℝ) ≤ Int.fib (2 * (m : ℤ) + 1) := fib_nonneg_of_nonneg (by omega)
  have hr : 0 ≤ √5 * (Int.fib (2 * m + 1) : ℝ) / 2 := by positivity
  have hsq : 9 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 1 =
      -(((√5 * (Int.fib (2 * m + 1) : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by
    rw [show 9 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 1 =
        -((Int.lucas (2 * m + 1) : ℂ) ^ 2 + 4) / 4 by rw [mul_pow, div_pow, Complex.I_sq]; ring,
      hL, neg_div, five_fib_sq_div_four_eq]
  rw [hsq, complex_sqrt_neg_ofReal_sq hr]; push_cast; ring

/-- Simplification of $\sqrt{9x^2 - 1}$ at $x = 1/2$:
$\sqrt{9(1/2)^2 - 1} = \sqrt{5}/2$. -/
theorem sqrt_nine_mul_half_sq_sub_one :
    Complex.sqrt (9 * (1 / 2 : ℂ) ^ 2 - 1) = (√5 : ℂ) / 2 := by
  have h := sqrt_nine_mul_sq_sub_one_lucas_two_mul 1
  simp only [Nat.cast_one, mul_one, Int.lucas_two, Int.fib_two, Int.cast_ofNat] at h
  norm_num at h ⊢; exact h

/-! ### Formal `PowerSeries ℂ` exponential generating functions -/

/-- Formal EGF $b_1(x, Z) = \sum_{n=0}^\infty B_{2n+1}^*(x) Z^n / n!$. -/
noncomputable def balancingOddEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly (2 * n + 1)) / (n ! : ℂ)

/-- Unfolding formula for `balancingOddEGF`. -/
theorem balancingOddEGF_def (x : ℂ) : balancingOddEGF x =
    PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly (2 * n + 1)) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `balancingOddEGF`. -/
@[simp, grind =] theorem coeff_balancingOddEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (balancingOddEGF x) = Polynomial.aeval x (balancingPoly (2 * n + 1)) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `balancingOddEGF x` is $1$. -/
@[simp, grind =] theorem constantCoeff_balancingOddEGF (x : ℂ) :
    PowerSeries.constantCoeff (balancingOddEGF x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_balancingOddEGF]; simp

/-- Formal EGF $b_2(x, Z) = \sum_{n=0}^\infty B_{2n}^*(x) Z^n / n!$. -/
noncomputable def balancingEvenEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly (2 * n)) / (n ! : ℂ)

/-- Unfolding formula for `balancingEvenEGF`. -/
theorem balancingEvenEGF_def (x : ℂ) : balancingEvenEGF x =
    PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly (2 * n)) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `balancingEvenEGF`. -/
@[simp, grind =] theorem coeff_balancingEvenEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (balancingEvenEGF x) = Polynomial.aeval x (balancingPoly (2 * n)) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `balancingEvenEGF x` is $0$. -/
@[simp, grind =] theorem constantCoeff_balancingEvenEGF (x : ℂ) :
    PowerSeries.constantCoeff (balancingEvenEGF x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_balancingEvenEGF]; simp

/-- Formal EGF $c_1(x, Z) = \sum_{n=0}^\infty C_{2n+1}(x) Z^n / n!$. -/
noncomputable def lucasBalancingOddEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n + 1)) / (n ! : ℂ)

/-- Unfolding formula for `lucasBalancingOddEGF`. -/
theorem lucasBalancingOddEGF_def (x : ℂ) : lucasBalancingOddEGF x =
    PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n + 1)) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `lucasBalancingOddEGF`. -/
@[simp, grind =] theorem coeff_lucasBalancingOddEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (lucasBalancingOddEGF x) = Polynomial.aeval x (lucasBalancingPoly (2 * n + 1)) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `lucasBalancingOddEGF x` is $3x$. -/
@[simp, grind =] theorem constantCoeff_lucasBalancingOddEGF (x : ℂ) :
    PowerSeries.constantCoeff (lucasBalancingOddEGF x) = 3 * x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lucasBalancingOddEGF]; simp [map_ofNat]

/-- Formal EGF $c_2(x, Z) = \sum_{n=0}^\infty C_{2n}(x) Z^n / n!$. -/
noncomputable def lucasBalancingEvenEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n)) / (n ! : ℂ)

/-- Unfolding formula for `lucasBalancingEvenEGF`. -/
theorem lucasBalancingEvenEGF_def (x : ℂ) : lucasBalancingEvenEGF x =
    PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n)) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `lucasBalancingEvenEGF`. -/
@[simp, grind =] theorem coeff_lucasBalancingEvenEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (lucasBalancingEvenEGF x) = Polynomial.aeval x (lucasBalancingPoly (2 * n)) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `lucasBalancingEvenEGF x` is $1$. -/
@[simp, grind =] theorem constantCoeff_lucasBalancingEvenEGF (x : ℂ) :
    PowerSeries.constantCoeff (lucasBalancingEvenEGF x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lucasBalancingEvenEGF]; simp

/-- Formal EGF $b(x, Z) = \sum_{n=0}^\infty B_n^*(x) Z^n / n!$. -/
noncomputable def balancingEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly n) / (n ! : ℂ)

/-- Unfolding formula for `balancingEGF`. -/
theorem balancingEGF_def (x : ℂ) :
    balancingEGF x = PowerSeries.mk fun n ↦ Polynomial.aeval x (balancingPoly n) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `balancingEGF`. -/
@[simp, grind =] theorem coeff_balancingEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (balancingEGF x) = Polynomial.aeval x (balancingPoly n) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `balancingEGF x` is $0$. -/
@[simp, grind =] theorem constantCoeff_balancingEGF (x : ℂ) :
    PowerSeries.constantCoeff (balancingEGF x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_balancingEGF]; simp

/-- Formal EGF $c(x, Z) = \sum_{n=0}^\infty C_n(x) Z^n / n!$. -/
noncomputable def lucasBalancingEGF (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly n) / (n ! : ℂ)

/-- Unfolding formula for `lucasBalancingEGF`. -/
theorem lucasBalancingEGF_def (x : ℂ) : lucasBalancingEGF x =
    PowerSeries.mk fun n ↦ Polynomial.aeval x (lucasBalancingPoly n) / (n ! : ℂ) := rfl

/-- Coefficient extraction for `lucasBalancingEGF`. -/
@[simp, grind =] theorem coeff_lucasBalancingEGF (x : ℂ) (n : ℕ) : PowerSeries.coeff n
    (lucasBalancingEGF x) = Polynomial.aeval x (lucasBalancingPoly n) / (n ! : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `lucasBalancingEGF x` is $1$. -/
@[simp, grind =] theorem constantCoeff_lucasBalancingEGF (x : ℂ) :
    PowerSeries.constantCoeff (lucasBalancingEGF x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lucasBalancingEGF]; simp

/-! ### Binet formulas and formal `PowerSeries ℂ` EGF identities -/

private lemma two_mul_sq_mul_balancing_binet {x s : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) (n : ℕ) :
    2 * s * Polynomial.aeval x (balancingPoly n) = (3 * x + s) ^ n - (3 * x - s) ^ n := by
  have hsum : (3 * x + s) + (3 * x - s) = 6 * x := by ring
  have hprod : (3 * x + s) * (3 * x - s) = 1 := by linear_combination -hs
  have hdiff : (3 * x + s) - (3 * x - s) = 2 * s := by ring
  have hbinet := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (3 * x + s) (3 * x - s) n
  rw [hsum, hprod, hdiff, ← aeval_balancingPoly_eq_lucasU x n] at hbinet; exact hbinet

private lemma two_mul_lucasBalancing_binet {x s : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) (n : ℕ) :
    2 * Polynomial.aeval x (lucasBalancingPoly n) = (3 * x + s) ^ n + (3 * x - s) ^ n := by
  have hsum : (3 * x + s) + (3 * x - s) = 6 * x := by ring
  have hprod : (3 * x + s) * (3 * x - s) = 1 := by linear_combination -hs
  have hbinet := LinearRecurrence.lucasV_eq_add_pow (3 * x + s) (3 * x - s) n
  rw [hsum, hprod, ← two_mul_aeval_lucasBalancingPoly_eq_lucasV x n] at hbinet; exact hbinet

private lemma add_sq_eq_of_sq_eq {x s : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    (3 * x + s) ^ 2 = (18 * x ^ 2 - 1) + 6 * x * s := by linear_combination hs

private lemma sub_sq_eq_of_sq_eq {x s : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    (3 * x - s) ^ 2 = (18 * x ^ 2 - 1) - 6 * x * s := by linear_combination hs

private lemma rescale_C (b c : ℂ) :
    PowerSeries.rescale b (PowerSeries.C c) = PowerSeries.C c := by ext n; cases n <;> simp

private lemma rescale_evalNegHom (b : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.rescale b (PowerSeries.evalNegHom f) = PowerSeries.rescale (-b) f := by
  change PowerSeries.rescale b (PowerSeries.rescale (-1 : ℂ) f) = _
  rw [PowerSeries.rescale_rescale]; ring_nf

private lemma rescale_sinh (b : ℂ) : PowerSeries.rescale b (PowerSeries.sinh ℂ) =
    PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.rescale b (PowerSeries.exp ℂ) -
      PowerSeries.rescale (-b) (PowerSeries.exp ℂ)) := by
  rw [PowerSeries.sinh_def, map_mul, map_sub, rescale_C, rescale_evalNegHom]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]

private lemma rescale_cosh (b : ℂ) : PowerSeries.rescale b (PowerSeries.cosh ℂ) =
    PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.rescale b (PowerSeries.exp ℂ) +
      PowerSeries.rescale (-b) (PowerSeries.exp ℂ)) := by
  rw [PowerSeries.cosh_def, map_mul, map_add, rescale_C, rescale_evalNegHom]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]

private lemma coeff_rescale_exp_mul_sinh (a b : ℂ) (n : ℕ) : PowerSeries.coeff n
    (PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.rescale b (PowerSeries.sinh ℂ)) =
    ((a + b) ^ n - (a - b) ^ n) / (2 * (n ! : ℂ)) := by
  rw [rescale_sinh, mul_left_comm, mul_sub, PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.exp_mul_exp_eq_exp_add, ← sub_eq_add_neg, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast]; ring

private lemma coeff_rescale_exp_mul_cosh (a b : ℂ) (n : ℕ) : PowerSeries.coeff n
    (PowerSeries.rescale a (PowerSeries.exp ℂ) * PowerSeries.rescale b (PowerSeries.cosh ℂ)) =
    ((a + b) ^ n + (a - b) ^ n) / (2 * (n ! : ℂ)) := by
  rw [rescale_cosh, mul_left_comm, mul_add, PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.exp_mul_exp_eq_exp_add, ← sub_eq_add_neg, PowerSeries.coeff_C_mul, map_add,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast]; ring

private lemma natFact_ne_zero (n : ℕ) : (n ! : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma sqrt_nine_mul_sq_sub_one_ne_zero {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) :
    Complex.sqrt (9 * x ^ 2 - 1) ≠ 0 := by
  intro h0; have hsq := complex_sqrt_sq (9 * x ^ 2 - 1)
  rw [h0, zero_pow two_ne_zero] at hsq; exact hx (sub_eq_zero.mp hsq.symm)

private lemma powerSeries_div_sqrt_of_mul_eq {f g h : PowerSeries ℂ} {x : ℂ} (hx : 9 * x ^ 2 ≠ 1)
    (heq : PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * f = g * h) :
    f = PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ * g * h := by
  have hs_ne := sqrt_nine_mul_sq_sub_one_ne_zero hx
  calc f = PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ *
          (PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * f) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs_ne, map_one, one_mul]
    _ = PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ * g * h := by rw [heq, ← mul_assoc]

/-- Cleared-denominator formal EGF identity for $b(x, Z)$:
$\sqrt{9x^2-1}\, b(x, Z) = e^{3xZ} \sinh(\sqrt{9x^2-1}\, Z)$. -/
theorem C_sqrt_mul_balancingEGF (x : ℂ) :
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * balancingEGF x =
      PowerSeries.rescale (3 * x) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [PowerSeries.coeff_C_mul, coeff_balancingEGF, coeff_rescale_exp_mul_sinh]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_sq_mul_balancing_binet hs n

/-- Formal EGF identity for $b(x, Z)$ when $9x^2 \ne 1$. -/
theorem balancingEGF_eq {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) : balancingEGF x =
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ *
      PowerSeries.rescale (3 * x) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) :=
  powerSeries_div_sqrt_of_mul_eq hx (C_sqrt_mul_balancingEGF x)

/-- Exact formal EGF identity for $c(x, Z)$: $c(x, Z) = e^{3xZ} \cosh(\sqrt{9x^2-1}\, Z)$. -/
theorem lucasBalancingEGF_eq (x : ℂ) : lucasBalancingEGF x =
    PowerSeries.rescale (3 * x) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [coeff_lucasBalancingEGF, coeff_rescale_exp_mul_cosh]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_lucasBalancing_binet hs n

/-- Cleared-denominator formal EGF identity for $b_2(x, Z)$. -/
theorem C_sqrt_mul_balancingEvenEGF (x : ℂ) :
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * balancingEvenEGF x =
      PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [PowerSeries.coeff_C_mul, coeff_balancingEvenEGF, coeff_rescale_exp_mul_sinh,
    ← add_sq_eq_of_sq_eq hs, ← sub_sq_eq_of_sq_eq hs, ← pow_mul, ← pow_mul]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_sq_mul_balancing_binet hs (2 * n)

/-- Formal EGF identity for $b_2(x, Z)$ when $9x^2 \ne 1$. -/
theorem balancingEvenEGF_eq {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) : balancingEvenEGF x =
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ *
      PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) :=
  powerSeries_div_sqrt_of_mul_eq hx (C_sqrt_mul_balancingEvenEGF x)

/-- Exact formal EGF identity for $c_2(x, Z)$. -/
theorem lucasBalancingEvenEGF_eq (x : ℂ) : lucasBalancingEvenEGF x =
    PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [coeff_lucasBalancingEvenEGF, coeff_rescale_exp_mul_cosh,
    ← add_sq_eq_of_sq_eq hs, ← sub_sq_eq_of_sq_eq hs, ← pow_mul, ← pow_mul]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_lucasBalancing_binet hs (2 * n)

/-- Cleared-denominator formal EGF identity for $b_1(x, Z)$. -/
theorem C_sqrt_mul_balancingOddEGF (x : ℂ) :
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * balancingOddEGF x =
      PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        (PowerSeries.C (3 * x) *
          PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) +
          PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) *
            PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [PowerSeries.coeff_C_mul, coeff_balancingOddEGF, mul_add, map_add,
    mul_left_comm (PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ))
      (PowerSeries.C (3 * x)),
    mul_left_comm (PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ)) (PowerSeries.C s),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_rescale_exp_mul_sinh,
    coeff_rescale_exp_mul_cosh, ← add_sq_eq_of_sq_eq hs, ← sub_sq_eq_of_sq_eq hs,
    ← pow_mul, ← pow_mul]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_sq_mul_balancing_binet hs (2 * n + 1)

/-- Formal EGF identity for $b_1(x, Z)$ when $9x^2 \ne 1$. -/
theorem balancingOddEGF_eq {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) : balancingOddEGF x =
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1))⁻¹ *
      PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
      (PowerSeries.C (3 * x) *
        PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) +
        PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) *
          PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ)) :=
  powerSeries_div_sqrt_of_mul_eq hx (C_sqrt_mul_balancingOddEGF x)

/-- Exact formal EGF identity for $c_1(x, Z)$. -/
theorem lucasBalancingOddEGF_eq (x : ℂ) : lucasBalancingOddEGF x =
    PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
      (PowerSeries.C (3 * x) *
        PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ) +
        PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) *
          PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  ext n; rw [coeff_lucasBalancingOddEGF, mul_add, map_add,
    mul_left_comm (PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ))
      (PowerSeries.C (3 * x)),
    mul_left_comm (PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ)) (PowerSeries.C s),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_rescale_exp_mul_cosh,
    coeff_rescale_exp_mul_sinh, ← add_sq_eq_of_sq_eq hs, ← sub_sq_eq_of_sq_eq hs,
    ← pow_mul, ← pow_mul]
  field_simp [natFact_ne_zero n]; linear_combination two_mul_lucasBalancing_binet hs (2 * n + 1)

/-! ### Frontczak and Goubi Bernoulli–balancing sum identities -/

private lemma goubi_balancing_sum_zero {n : ℕ} {x : ℂ}
    (hs0 : Complex.sqrt (9 * x ^ 2 - 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1)) -
        Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ ((n : ℤ) - 1))) := by
  have hs := complex_sqrt_sq (9 * x ^ 2 - 1); rw [hs0, mul_zero, zero_mul, sub_zero]
  rw [hs0, zero_pow two_ne_zero] at hs
  have hsum_single : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      Polynomial.aeval x (balancingPoly k) * (0 : ℂ) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ)) =
      Polynomial.aeval x (balancingPoly n) := by
    rw [Finset.sum_eq_single n]; · simp
    · intro k hk hkn
      simp [zero_pow (by have := Finset.mem_range.mp hk; omega : n - k ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hα_sq : (3 * x) ^ 2 = 1 := by linear_combination -hs
  have hα_ne : 3 * x ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hα_sq; exact zero_ne_one hα_sq
  have hsol : (LinearRecurrence.orderTwo (2 * (3 * x)) ((3 * x) ^ 2)).IsSolution
      (fun k ↦ Polynomial.aeval x (balancingPoly k)) := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]; intro k
    rw [hα_sq, one_mul, show 2 * (3 * x) = 6 * x by ring, balancingPoly_add_two, map_sub,
      map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
  have hrep := LinearRecurrence.mul_eq_of_isSolution_orderTwo_sq hsol n
  simp only [balancingPoly_zero, balancingPoly_one, map_zero, map_one, mul_zero, sub_zero,
    mul_one] at hrep
  have hC : ∀ k : ℤ, Polynomial.aeval x (lucasBalancingPolyZ k) = (3 * x) ^ k := by
    refine eq_of_twoSided_rec_one (6 * x)
      (fun k ↦ Polynomial.aeval x (lucasBalancingPolyZ k)) (fun k ↦ (3 * x) ^ k)
      ?_ ?_ (by simp) (by simp [map_ofNat])
    · intro k; rw [lucasBalancingPolyZ_add_two, map_sub, map_mul, map_mul, map_ofNat,
        Polynomial.aeval_X]
    · intro k; rw [zpow_add₀ hα_ne k 2, zpow_add_one₀ hα_ne k, zpow_two, ← sq, hα_sq]
      linear_combination (-2 * (3 * x) ^ k) * hα_sq
  rw [hsum_single, hC ((n : ℤ) - 1)]; apply mul_left_cancel₀ hα_ne
  have hn : (3 * x) ^ n = (3 * x) ^ ((n : ℤ) - 1) * (3 * x) := by
    rw [← zpow_natCast]; nth_rw 1 [← sub_add_cancel (n : ℤ) 1]; rw [zpow_add_one₀ hα_ne]
  linear_combination hrep + (n : ℂ) * hn

/-- **Goubi's Bernoulli–balancing identity**: for all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$\sum_{k=0}^n \binom{n}{k} B_k^*(x) (2\sqrt{9x^2-1})^{n-k} B_{n-k} =
n (C_{n-1}(x) - \sqrt{9x^2-1} B_{n-1}^*(x))$. -/
theorem goubi_balancing_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1)) -
        Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ ((n : ℤ) - 1))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1)
  by_cases hs0 : s = 0
  · exact goubi_balancing_sum_zero hs0
  · have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs0
    let b := balancingEGF x; let c := lucasBalancingEGF x
    let B2s := PowerSeries.rescale (2 * s) (bernoulliPowerSeries ℂ)
    have h2sinh : PowerSeries.C (2 : ℂ) * PowerSeries.rescale s (PowerSeries.sinh ℂ) =
        PowerSeries.rescale (-s) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (2 * s) (PowerSeries.exp ℂ) - 1) := by
      rw [rescale_sinh, ← mul_assoc, ← map_mul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
        map_one, one_mul, _root_.mul_sub_one, PowerSeries.exp_mul_exp_eq_exp_add,
        show -s + 2 * s = s by ring]
    have hbern : B2s * (PowerSeries.rescale (2 * s) (PowerSeries.exp ℂ) - 1) =
        PowerSeries.C (2 * s) * PowerSeries.X := by
      simpa only [B2s, map_mul, map_sub, map_one, PowerSeries.rescale_X] using
        congrArg (PowerSeries.rescale (2 * s)) (bernoulliPowerSeries_mul_exp_sub_one ℂ)
    have hcosh_sub_sinh : PowerSeries.rescale s (PowerSeries.cosh ℂ) -
        PowerSeries.rescale s (PowerSeries.sinh ℂ) =
          PowerSeries.rescale (-s) (PowerSeries.exp ℂ) := by
      rw [rescale_cosh, rescale_sinh]; ext k; simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
      ring
    have hps : PowerSeries.C (2 * s) * (b * B2s) =
        PowerSeries.C (2 * s) * (PowerSeries.X * (c - PowerSeries.C s * b)) := by
      have hb := C_sqrt_mul_balancingEGF x; have hc := lucasBalancingEGF_eq x
      calc PowerSeries.C (2 * s) * (b * B2s)
          = PowerSeries.C 2 * (PowerSeries.C s * b) * B2s := by rw [map_mul]; ring
        _ = PowerSeries.rescale (3 * x) (PowerSeries.exp ℂ) *
              (PowerSeries.C 2 * PowerSeries.rescale s (PowerSeries.sinh ℂ)) * B2s := by
            rw [hb]; ring
        _ = PowerSeries.rescale (3 * x) (PowerSeries.exp ℂ) *
              PowerSeries.rescale (-s) (PowerSeries.exp ℂ) *
              (PowerSeries.C (2 * s) * PowerSeries.X) := by rw [h2sinh, ← hbern]; ring
        _ = PowerSeries.C (2 * s) * (PowerSeries.X * (c - PowerSeries.C s * b)) := by
            rw [← hcosh_sub_sinh, mul_sub, ← hc, ← hb]; ring
    have hcoeff := mul_left_cancel₀ h2s (by
      simpa only [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff n) hps)
    have hmul_fact := congrArg ((n ! : ℂ) * ·) hcoeff
    have hlhs : (n ! : ℂ) * PowerSeries.coeff n (b * B2s) = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) * (2 * s) ^ (n - k) *
          (_root_.bernoulli (n - k) : ℂ) := by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hchoose : (n.choose k : ℂ) = (n ! : ℂ) / ((k ! : ℂ) * ((n - k)! : ℂ)) := by
        field_simp [natFact_ne_zero k, natFact_ne_zero (n - k)]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)
      simp only [b, B2s, coeff_balancingEGF, PowerSeries.coeff_rescale, bernoulliPowerSeries,
        PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
        Rat.cast_natCast, hchoose]; field_simp [natFact_ne_zero k, natFact_ne_zero (n - k)]
    have hrhs : (n ! : ℂ) * PowerSeries.coeff n (PowerSeries.X * (c - PowerSeries.C s * b)) =
        (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1)) -
          s * Polynomial.aeval x (balancingPolyZ ((n : ℤ) - 1))) := by
      cases n with | zero => simp | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul, coeff_lucasBalancingEGF,
          coeff_balancingEGF, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
          lucasBalancingPolyZ_natCast, balancingPolyZ_natCast, Nat.factorial_succ]
        push_cast; field_simp [natFact_ne_zero m]
    rw [hlhs, hrhs] at hmul_fact; exact hmul_fact

/-- Splitting Goubi's sum into the even-parity Frontczak sum and the $k = n - 1$ term using
$B_{2m+1} = 0$ for $m \ge 1$. -/
theorem goubi_sum_eq_frontczak_sum_sub (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
          (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ)) -
        (n : ℂ) * Complex.sqrt (9 * x ^ 2 - 1) *
          Polynomial.aeval x (balancingPolyZ ((n : ℤ) - 1)) := by
  let f : ℕ → ℂ := fun k ↦ (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
    (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k ↦ n ≡ k [MOD 2]) f]
  cases n with
  | zero =>
    have h0 : (∑ k ∈ (Finset.range (0 + 1)).filter (fun k ↦ ¬(0 ≡ k [MOD 2])), f k) = 0 := by
      rw [Finset.sum_filter, show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
      simp [Nat.ModEq]
    rw [h0]; simp [f, Nat.ModEq]
  | succ m =>
    have hsingle : (∑ k ∈ (Finset.range (m + 1 + 1)).filter (fun k ↦ ¬(m + 1 ≡ k [MOD 2])), f k) =
        f m := by
      rw [Finset.sum_eq_single m]
      · intro k hk hkm; rw [Finset.mem_filter, Finset.mem_range] at hk
        have hle : k ≤ m + 1 := Nat.lt_succ_iff.mp hk.1
        have hodd : Odd (m + 1 - k) := by
          rw [Nat.odd_iff]; have : (m + 1) % 2 ≠ k % 2 := hk.2; omega
        simp [f, _root_.bernoulli_eq_zero_of_odd hodd (by have := Nat.odd_iff.mp hodd; omega)]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by change ¬((m + 1) % 2 = m % 2); omega⟩
    rw [hsingle]; simp only [f, show m + 1 - m = 1 from by omega, pow_one,
      Nat.choose_succ_self_right, _root_.bernoulli_one,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, balancingPolyZ_natCast]
    push_cast; ring

/-- **Frontczak's Bernoulli–balancing identity**: for all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$\sum_{k=0, n \equiv k \pmod 2}^n \binom{n}{k} B_k^*(x) (2\sqrt{9x^2-1})^{n-k} B_{n-k} =
n C_{n-1}(x)$. -/
theorem frontczak_balancing_sum_even (n : ℕ) (x : ℂ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (n : ℂ) * Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1)) := by
  have hg := goubi_balancing_sum n x
  rw [goubi_sum_eq_frontczak_sum_sub n x] at hg; linear_combination hg

/-- Equivalence between Frontczak's even-parity identity and Goubi's full-sum identity. -/
theorem goubi_balancing_sum_iff_frontczak_balancing_sum_even (n : ℕ) (x : ℂ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1)) -
        Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ ((n : ℤ) - 1)))) ↔
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : ℂ) * Polynomial.aeval x (balancingPoly k) *
        (2 * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) * (_root_.bernoulli (n - k) : ℂ) =
      (n : ℂ) * Polynomial.aeval x (lucasBalancingPolyZ ((n : ℤ) - 1))) := by
  rw [goubi_sum_eq_frontczak_sum_sub n x]
  constructor <;> intro h <;> linear_combination h

/-! ### Convergent complex analytic `HasSum` EGF identities (Lemma 1 & Theorem 11) -/

private lemma complex_exp_hasSum (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ n / (n ! : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp w

private lemma complex_exp_mul_sinh_eq (a b : ℂ) :
    Complex.exp a * Complex.sinh b = (Complex.exp (a + b) - Complex.exp (a - b)) / 2 := by
  rw [Complex.sinh, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]; ring

private lemma complex_exp_mul_cosh_eq (a b : ℂ) :
    Complex.exp a * Complex.cosh b = (Complex.exp (a + b) + Complex.exp (a - b)) / 2 := by
  rw [Complex.cosh, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]; ring

private lemma hasSum_lin_sub_pow (c d a b z : ℂ) :
    HasSum (fun n : ℕ ↦ ((c * a ^ n - d * b ^ n) / 2) * z ^ n / (n ! : ℂ))
      ((c * Complex.exp (a * z) - d * Complex.exp (b * z)) / 2) := by
  refine ((((complex_exp_hasSum (a * z)).mul_left c).sub
    ((complex_exp_hasSum (b * z)).mul_left d)).div_const 2).congr_fun fun n ↦ ?_
  rw [mul_pow, mul_pow]; field_simp [natFact_ne_zero n]

private lemma hasSum_lin_add_pow (c d a b z : ℂ) :
    HasSum (fun n : ℕ ↦ ((c * a ^ n + d * b ^ n) / 2) * z ^ n / (n ! : ℂ))
      ((c * Complex.exp (a * z) + d * Complex.exp (b * z)) / 2) := by
  refine ((((complex_exp_hasSum (a * z)).mul_left c).add
    ((complex_exp_hasSum (b * z)).mul_left d)).div_const 2).congr_fun fun n ↦ ?_
  rw [mul_pow, mul_pow]; field_simp [natFact_ne_zero n]

private lemma hasSum_exp_mul_sinh {u v z a b : ℂ} (ha : a = u + v) (hb : b = u - v) :
    HasSum (fun n : ℕ ↦ ((a ^ n - b ^ n) / 2) * z ^ n / (n ! : ℂ))
      (Complex.exp (u * z) * Complex.sinh (v * z)) := by
  have h := hasSum_lin_sub_pow 1 1 a b z
  rw [ha, hb, show (u + v) * z = u * z + v * z by ring,
    show (u - v) * z = u * z - v * z by ring, one_mul, one_mul, ← complex_exp_mul_sinh_eq] at h
  simpa only [one_mul, ha, hb] using h

private lemma hasSum_exp_mul_cosh {u v z a b : ℂ} (ha : a = u + v) (hb : b = u - v) :
    HasSum (fun n : ℕ ↦ ((a ^ n + b ^ n) / 2) * z ^ n / (n ! : ℂ))
      (Complex.exp (u * z) * Complex.cosh (v * z)) := by
  have h := hasSum_lin_add_pow 1 1 a b z
  rw [ha, hb, show (u + v) * z = u * z + v * z by ring,
    show (u - v) * z = u * z - v * z by ring, one_mul, one_mul, ← complex_exp_mul_cosh_eq] at h
  simpa only [one_mul, ha, hb] using h

private lemma exp_sq_add_z {x s z : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    (18 * x ^ 2 - 1) * z + 6 * x * s * z = (3 * x + s) ^ 2 * z := by linear_combination -z * hs

private lemma exp_sq_sub_z {x s z : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    (18 * x ^ 2 - 1) * z - 6 * x * s * z = (3 * x - s) ^ 2 * z := by linear_combination -z * hs

private lemma hasSum_exp_sq_lin_sub {x s z : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    HasSum (fun n : ℕ ↦
      (((3 * x + s) * ((3 * x + s) ^ 2) ^ n - (3 * x - s) * ((3 * x - s) ^ 2) ^ n) / 2) *
        z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.sinh (6 * x * s * z) + s * Complex.cosh (6 * x * s * z))) := by
  let α : ℂ := 3 * x + s; let β : ℂ := 3 * x - s
  have hlim : (α * Complex.exp (α ^ 2 * z) - β * Complex.exp (β ^ 2 * z)) / 2 =
      Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.sinh (6 * x * s * z) + s * Complex.cosh (6 * x * s * z)) := by
    rw [mul_add, mul_left_comm (Complex.exp _) (3 * x), mul_left_comm (Complex.exp _) s,
      complex_exp_mul_sinh_eq, complex_exp_mul_cosh_eq, exp_sq_add_z hs, exp_sq_sub_z hs]
    dsimp [α, β]; ring
  rw [← hlim]; exact hasSum_lin_sub_pow α β (α ^ 2) (β ^ 2) z

private lemma hasSum_exp_sq_lin_add {x s z : ℂ} (hs : s ^ 2 = 9 * x ^ 2 - 1) :
    HasSum (fun n : ℕ ↦
      (((3 * x + s) * ((3 * x + s) ^ 2) ^ n + (3 * x - s) * ((3 * x - s) ^ 2) ^ n) / 2) *
        z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.cosh (6 * x * s * z) + s * Complex.sinh (6 * x * s * z))) := by
  let α : ℂ := 3 * x + s; let β : ℂ := 3 * x - s
  have hlim : (α * Complex.exp (α ^ 2 * z) + β * Complex.exp (β ^ 2 * z)) / 2 =
      Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.cosh (6 * x * s * z) + s * Complex.sinh (6 * x * s * z)) := by
    rw [mul_add, mul_left_comm (Complex.exp _) (3 * x), mul_left_comm (Complex.exp _) s,
      complex_exp_mul_cosh_eq, complex_exp_mul_sinh_eq, exp_sq_add_z hs, exp_sq_sub_z hs]
    dsimp [α, β]; ring
  rw [← hlim]; exact hasSum_lin_add_pow α β (α ^ 2) (β ^ 2) z

private lemma hasSum_div_sqrt {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) {z : ℂ} {f : ℕ → ℂ} {L E : ℂ}
    (h : HasSum (fun n ↦ Complex.sqrt (9 * x ^ 2 - 1) * f n * z ^ n / (n ! : ℂ)) (E * L)) :
    HasSum (fun n ↦ f n * z ^ n / (n ! : ℂ)) (E / Complex.sqrt (9 * x ^ 2 - 1) * L) := by
  have hs_ne := sqrt_nine_mul_sq_sub_one_ne_zero hx
  rw [div_mul_eq_mul_div]; refine (h.div_const (Complex.sqrt (9 * x ^ 2 - 1))).congr_fun fun n ↦ ?_
  field_simp [hs_ne, natFact_ne_zero n]

/-- Cleared-denominator analytic EGF for $b_2(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_sqrt_mul_balancingEvenEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Complex.sqrt (9 * x ^ 2 - 1) *
        Polynomial.aeval x (balancingPoly (2 * n)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        Complex.sinh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_mul_sinh (u := 18 * x ^ 2 - 1) (v := 6 * x * s) (z := z)
    (add_sq_eq_of_sq_eq hs) (sub_sq_eq_of_sq_eq hs)).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0), ← pow_mul, ← pow_mul]
  linear_combination two_mul_sq_mul_balancing_binet hs (2 * n)

/-- Analytic EGF for $b_2(x, z)$ under $9x^2 \ne 1$. -/
theorem hasSum_balancingEvenEGF {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (balancingPoly (2 * n)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) / Complex.sqrt (9 * x ^ 2 - 1) *
        Complex.sinh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z)) :=
  hasSum_div_sqrt hx (hasSum_sqrt_mul_balancingEvenEGF x z)

/-- Analytic EGF for $c_2(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_lucasBalancingEvenEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        Complex.cosh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_mul_cosh (u := 18 * x ^ 2 - 1) (v := 6 * x * s) (z := z)
    (add_sq_eq_of_sq_eq hs) (sub_sq_eq_of_sq_eq hs)).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0), ← pow_mul, ← pow_mul]
  linear_combination two_mul_lucasBalancing_binet hs (2 * n)

/-- Cleared-denominator analytic EGF for $b_1(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_sqrt_mul_balancingOddEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Complex.sqrt (9 * x ^ 2 - 1) *
        Polynomial.aeval x (balancingPoly (2 * n + 1)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.sinh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z) +
          Complex.sqrt (9 * x ^ 2 - 1) *
            Complex.cosh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_sq_lin_sub hs).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0), ← pow_mul, ← pow_mul,
    ← _root_.pow_succ', ← _root_.pow_succ']
  linear_combination two_mul_sq_mul_balancing_binet hs (2 * n + 1)

/-- Analytic EGF for $b_1(x, z)$ under $9x^2 \ne 1$. -/
theorem hasSum_balancingOddEGF {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (balancingPoly (2 * n + 1)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) / Complex.sqrt (9 * x ^ 2 - 1) *
        (3 * x * Complex.sinh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z) +
          Complex.sqrt (9 * x ^ 2 - 1) *
            Complex.cosh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z))) :=
  hasSum_div_sqrt hx (hasSum_sqrt_mul_balancingOddEGF x z)

/-- Analytic EGF for $c_1(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_lucasBalancingOddEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (lucasBalancingPoly (2 * n + 1)) * z ^ n / (n ! : ℂ))
      (Complex.exp ((18 * x ^ 2 - 1) * z) *
        (3 * x * Complex.cosh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z) +
          Complex.sqrt (9 * x ^ 2 - 1) *
            Complex.sinh (6 * x * Complex.sqrt (9 * x ^ 2 - 1) * z))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_sq_lin_add hs).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0), ← pow_mul, ← pow_mul,
    ← _root_.pow_succ', ← _root_.pow_succ']
  linear_combination two_mul_lucasBalancing_binet hs (2 * n + 1)

/-- Cleared-denominator analytic EGF for $b(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_sqrt_mul_balancingEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦
      Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPoly n) * z ^ n / (n ! : ℂ))
      (Complex.exp (3 * x * z) * Complex.sinh (Complex.sqrt (9 * x ^ 2 - 1) * z)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_mul_sinh (u := 3 * x) (v := s) (z := z) rfl rfl).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0)]
  linear_combination two_mul_sq_mul_balancing_binet hs n

/-- Analytic EGF for $b(x, z)$ under $9x^2 \ne 1$. -/
theorem hasSum_balancingEGF {x : ℂ} (hx : 9 * x ^ 2 ≠ 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (balancingPoly n) * z ^ n / (n ! : ℂ))
      (Complex.exp (3 * x * z) / Complex.sqrt (9 * x ^ 2 - 1) *
        Complex.sinh (Complex.sqrt (9 * x ^ 2 - 1) * z)) :=
  hasSum_div_sqrt hx (hasSum_sqrt_mul_balancingEGF x z)

/-- Analytic EGF for $c(x, z)$ valid for all $x, z \in \mathbb{C}$. -/
theorem hasSum_lucasBalancingEGF (x z : ℂ) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (lucasBalancingPoly n) * z ^ n / (n ! : ℂ))
      (Complex.exp (3 * x * z) * Complex.cosh (Complex.sqrt (9 * x ^ 2 - 1) * z)) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  refine (hasSum_exp_mul_cosh (u := 3 * x) (v := s) (z := z) rfl rfl).congr_fun fun n ↦ ?_
  congr 2; rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0)]
  linear_combination two_mul_lucasBalancing_binet hs n

end Papers.arxiv_2007_14618
