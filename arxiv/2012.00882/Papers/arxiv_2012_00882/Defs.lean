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

public import PaperLib.Data.Nat.Hyperfactorial
public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import Mathlib.Data.Rat.Floor

import TauCeti.Data.Nat.Factorial.SuperFactorial

/-!
# Figurate Numbers, Generalized Superfactorials, Generalized Hyperfactorials, and Factorial Patterns

This module formalizes Sections 2–5 of Vignesh Raman's *The Generalized Superfactorial,
Hyperfactorial and Primorial Functions* (`arXiv:2012.00882v1`), building on Mathlib's
`Nat.superFactorial` and `PaperLib.Data.Nat.Hyperfactorial`'s `Nat.hyperfactorial` inside
`namespace Papers.«arxiv-2012.00882»`:

1. **Regular `r`-polytopic (figurate / `r`-simplex) numbers**: `polytopicNumber r n =
   (n + r - 1).choose r`, basic evaluations, positivity for `1 ≤ n`, and the hockey-stick
   summation recurrence `polytopicNumber_succ_eq_sum`.
2. **Superfactorial and hyperfactorial identities**: the refactorization formula
   `superFactorial_eq_prod_Icc_pow` and the falling-factorial / factorial-division product
   formulas `hyperfactorial_eq_prod_Icc_descFactorial` and
   `hyperfactorial_eq_prod_Icc_factorial_div`.
3. **Generalized superfactorial (`sf^{(n)}(x)`)**: recursive definition `genSuperFactorial`,
   base/boundary identities, positivity, and both product forms of the explicit figurate-exponent
   formula (`genSuperFactorial_eq_prod_sub_add_pow_polytopicNumber` and
   `genSuperFactorial_eq_prod_pow_polytopicNumber`).
4. **Generalized hyperfactorial (`H^{(n)}(x)`)**: recursive definition `genHyperfactorial`,
   base/boundary identities, positivity, and the explicit figurate-exponent formula
   (`genHyperfactorial_eq_prod_pow_mul_polytopicNumber` and
   `genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber`).
5. **Visual factorial patterns (`M(x)` and `N(x)`)**: explicit definitions
   `outerFactorialPattern` and `innerFactorialPattern`, rational floor/ceiling bridges,
   exact row-product decompositions, and concrete benchmark evaluations.

## Main declarations

* `polytopicNumber`: the `n`-th regular `r`-polytopic number `(n + r - 1).choose r`, with
  `polytopicNumber_def`, `polytopicNumber_zero_left`, `polytopicNumber_zero_right`,
  `polytopicNumber_one_right`, `polytopicNumber_one_left`, `polytopicNumber_two_left`,
  `two_mul_polytopicNumber_two`, `polytopicNumber_pos`, and
  `polytopicNumber_succ_eq_sum`.
* `superFactorial_eq_prod_Icc_pow`, `factorial_sub_dvd_factorial`,
  `hyperfactorial_eq_prod_Icc_descFactorial`, `hyperfactorial_eq_prod_Icc_factorial_div`:
  Section 2 superfactorial refactorization and hyperfactorial permutation-product identities.
* `genSuperFactorial`: `n`-th degree generalized superfactorial `sf^{(n)}(x)`, with
  `genSuperFactorial_zero`, `genSuperFactorial_succ`, `genSuperFactorial_zero_right`,
  `genSuperFactorial_one_right`, `genSuperFactorial_succ_right`,
  `genSuperFactorial_one_left`, `genSuperFactorial_pos`, `genSuperFactorial_ne_zero`,
  `genSuperFactorial_eq_prod_sub_add_pow_polytopicNumber`, and
  `genSuperFactorial_eq_prod_pow_polytopicNumber`.
* `genHyperfactorial`: `n`-th degree generalized hyperfactorial `H^{(n)}(x)`, with
  `genHyperfactorial_zero`, `genHyperfactorial_succ`, `genHyperfactorial_one_left`,
  `genHyperfactorial_zero_right`, `genHyperfactorial_one_right`,
  `genHyperfactorial_succ_right`, `genHyperfactorial_pos`,
  `genHyperfactorial_ne_zero`, `genHyperfactorial_eq_prod_pow_mul_polytopicNumber`, and
  `genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber`.
* `outerFactorialPattern`, `innerFactorialPattern`: the two complementary factorial
  product patterns `M(x)` and `N(x)`, with `factorial_half_add_dvd_factorial`,
  `factorial_dvd_factorial_sub`, rational ceiling/floor bridges, row-product identities
  (`outerFactorialPattern_eq_row_prod`, `innerFactorialPattern_eq_row_prod`), and
  benchmark checks at small arguments.

## Source correspondence

* `AIOS.tex` (`arXiv:2012.00882v1`):
  * Section 2.1 (Eq. (2.1) & refactorization) — `superFactorial_eq_prod_Icc_pow`
  * Section 2.2 (Eq. (2.2) & ${}^n P_k$ product) — `factorial_sub_dvd_factorial`,
    `hyperfactorial_eq_prod_Icc_descFactorial`, `hyperfactorial_eq_prod_Icc_factorial_div`
  * Section 2.3 (Eqs. (2.3)–(2.4), `\label{eq:main}`) — `polytopicNumber` and
    `polytopicNumber_succ_eq_sum`
  * Section 3 (Definition 3.1 Eq. (3.1), Theorem 3.2) — `genSuperFactorial`,
    `genSuperFactorial_one_left`, `genSuperFactorial_eq_prod_sub_add_pow_polytopicNumber`,
    `genSuperFactorial_eq_prod_pow_polytopicNumber`
  * Section 4 (Definition 4.1 Eq. (4.1), Theorem 4.2) — `genHyperfactorial`,
    `genHyperfactorial_one_left`, `genHyperfactorial_eq_prod_pow_mul_polytopicNumber`,
    `genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber`
  * Section 5 (Items 1–8 and explicit formulas for `M(x)` and `N(x)`) —
    `outerFactorialPattern`, `outerFactorialPattern_eq_rat_ceil_floor`,
    `outerFactorialPattern_eq_row_prod`, `innerFactorialPattern`,
    `innerFactorialPattern_eq_prod_Icc_rat_ceil`, `innerFactorialPattern_eq_row_prod`,
    and the benchmark evaluations
-/

public section

namespace Papers.arxiv_2012_00882

open Nat

/-! ### Private combinatorial helpers -/

private lemma prod_Icc_id_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = n ! := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private lemma prod_Icc_sub_factorial_eq {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Finset.Icc 1 n, (n - k)! = superFactorial (n - 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_reflect (fun k ↦ k !) 1 (le_refl (n + 1))]
  have h1 : n + 1 - (n + 1) = 0 := by omega
  have h2 : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [h1, h2, Nat.Ico_zero_eq_range, prod_range_succ_factorial]

private lemma prod_Icc_prod_Icc_pow (x : ℕ) (f : ℕ → ℕ → ℕ) :
    (∏ y ∈ Finset.Icc 1 x, ∏ k ∈ Finset.Icc 1 y, k ^ f k (y - k + 1)) =
      ∏ k ∈ Finset.Icc 1 x, k ^ (∑ y ∈ Finset.Icc k x, f k (y - k + 1)) := by
  have hswap :
      (∏ a ∈ (Finset.Icc 1 x).sigma fun y ↦ Finset.Icc 1 y, a.2 ^ f a.2 (a.1 - a.2 + 1)) =
        ∏ b ∈ (Finset.Icc 1 x).sigma fun k ↦ Finset.Icc k x, b.1 ^ f b.1 (b.2 - b.1 + 1) := by
    refine Finset.prod_nbij' (fun a ↦ ⟨a.2, a.1⟩) (fun b ↦ ⟨b.2, b.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_Icc] at ha ⊢
      omega
    · intro b hb
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hb ⊢
      omega
    · intro a _; rfl
    · intro b _; rfl
    · intro a _; rfl
  rw [Finset.prod_sigma', hswap, ← Finset.prod_sigma' (Finset.Icc 1 x) (fun k ↦ Finset.Icc k x)
    (fun k y ↦ k ^ f k (y - k + 1))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]

private lemma prod_Icc_eq_factorial_div {a n : ℕ} (ha : a ≤ n) :
    ∏ j ∈ Finset.Icc (a + 1) n, j = n ! / a ! := by
  apply Nat.eq_div_of_mul_eq_right (factorial_ne_zero a)
  induction n, ha using le_induction with
  | base =>
    have hIcc : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.prod_empty, mul_one]
  | succ n han ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih, factorial_succ, mul_comm (n + 1)]

/-! ### 1. Regular `r`-polytopic (figurate) numbers -/

/-- The `n`-th regular `r`-polytopic (figurate / `r`-simplex) number
`P_r(n) = Nat.choose (n + r - 1) r`. For `r = 0`, `polytopicNumber 0 n = 1`;
for `r ≥ 1`, `polytopicNumber r 0 = 0`. -/
def polytopicNumber (r n : ℕ) : ℕ :=
  (n + r - 1).choose r

/-- Definitional unfolding of `polytopicNumber`. -/
theorem polytopicNumber_def (r n : ℕ) :
    polytopicNumber r n = (n + r - 1).choose r := by
  rfl

/-- Zero-dimensional polytopic numbers equal `1` for every `n`. -/
@[simp, grind =]
theorem polytopicNumber_zero_left (n : ℕ) : polytopicNumber 0 n = 1 := by
  simp [polytopicNumber]

/-- For `1 ≤ r`, the `0`-th `r`-polytopic number equals `0`. -/
@[simp, grind =]
theorem polytopicNumber_zero_right {r : ℕ} (hr : 1 ≤ r) : polytopicNumber r 0 = 0 := by
  rw [polytopicNumber]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- The `1`-st `r`-polytopic number equals `1` for every `r`. -/
@[simp, grind =]
theorem polytopicNumber_one_right (r : ℕ) : polytopicNumber r 1 = 1 := by
  simp [polytopicNumber]

/-- For `1 ≤ n`, the `n`-th `1`-polytopic number equals `n`. -/
theorem polytopicNumber_one_left {n : ℕ} (hn : 1 ≤ n) : polytopicNumber 1 n = n := by
  rw [polytopicNumber, show n + 1 - 1 = n by omega, choose_one_right]

/-- Twice the `n`-th triangular (`2`-polytopic) number equals `n * (n + 1)`. -/
theorem two_mul_polytopicNumber_two (n : ℕ) : 2 * polytopicNumber 2 n = n * (n + 1) := by
  rcases n with _ | n
  · simp [polytopicNumber]
  · rw [polytopicNumber, show n + 1 + 2 - 1 = n + 2 by omega, choose_two_right,
      show n + 2 - 1 = n + 1 by omega]
    have hdvd : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(n + 2) * m, by rw [hm]; ring⟩
      · exact ⟨(m + 1) * (n + 1), by rw [show n + 2 = 2 * (m + 1) by omega]; ring⟩
    rw [Nat.mul_div_cancel' hdvd]
    ring

/-- The `n`-th triangular (`2`-polytopic) number equals `n * (n + 1) / 2`. -/
theorem polytopicNumber_two_left (n : ℕ) : polytopicNumber 2 n = n * (n + 1) / 2 := by
  rw [← two_mul_polytopicNumber_two n, Nat.mul_div_cancel_left _ two_pos]

/-- For `1 ≤ n`, every `r`-polytopic number `polytopicNumber r n` is positive. -/
theorem polytopicNumber_pos {r n : ℕ} (hn : 1 ≤ n) : 0 < polytopicNumber r n := by
  rw [polytopicNumber]
  exact choose_pos (by omega)

/-- Stepping recurrence in the second argument:
`polytopicNumber (r + 1) (k + 1) = polytopicNumber (r + 1) k + polytopicNumber r (k + 1)`. -/
theorem polytopicNumber_succ_right (r k : ℕ) :
    polytopicNumber (r + 1) (k + 1) = polytopicNumber (r + 1) k + polytopicNumber r (k + 1) := by
  rcases k with _ | k
  · simp [polytopicNumber]
  · simp only [polytopicNumber, show k + 1 + (r + 1) - 1 = k + r + 1 by omega,
      show k + 1 + 1 + (r + 1) - 1 = k + r + 2 by omega,
      show k + 1 + 1 + r - 1 = k + r + 1 by omega]
    rw [choose_succ_succ' (k + r + 1) r, add_comm]

/-- Hockey-stick summation identity for polytopic numbers:
`polytopicNumber (r + 1) k = ∑ i ∈ Finset.Icc 1 k, polytopicNumber r i`. -/
theorem polytopicNumber_succ_eq_sum (r k : ℕ) :
    polytopicNumber (r + 1) k = ∑ i ∈ Finset.Icc 1 k, polytopicNumber r i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, polytopicNumber_succ_right]

private lemma sum_Icc_polytopicNumber_sub_add_one {r k x : ℕ} (hk : k ≤ x) :
    (∑ y ∈ Finset.Icc k x, polytopicNumber r (y - k + 1)) =
      polytopicNumber (r + 1) (x - k + 1) := by
  rw [polytopicNumber_succ_eq_sum]
  refine Finset.sum_nbij' (fun y ↦ y - k + 1) (fun i ↦ k + i - 1) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_Icc] at hy ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro y hy
    simp only [Finset.mem_Icc] at hy
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro _ _; rfl

/-! ### 2. Superfactorial refactorization and hyperfactorial permutation product -/

/-- Superfactorial refactorization identity:
`superFactorial n = ∏ k ∈ Finset.Icc 1 n, k ^ (n - k + 1)`. -/
theorem superFactorial_eq_prod_Icc_pow (n : ℕ) :
    superFactorial n = ∏ k ∈ Finset.Icc 1 n, k ^ (n - k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [superFactorial_succ, ih, ← prod_Icc_id_eq_factorial (n + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      show n + 1 - (n + 1) + 1 = 1 by omega, pow_one, mul_comm (∏ k ∈ Finset.Icc 1 n, k) (n + 1),
      mul_assoc, mul_comm (n + 1), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show n + 1 - k + 1 = (n - k + 1) + 1 by omega, ← pow_succ']

/-- For all `n k : ℕ`, `(n - k)!` divides `n !`. -/
theorem factorial_sub_dvd_factorial (n k : ℕ) : (n - k)! ∣ n ! :=
  factorial_dvd_factorial (sub_le n k)

/-- Hyperfactorial as a product of falling factorials (permutations):
`hyperfactorial n = ∏ k ∈ Finset.Icc 1 n, n.descFactorial k`. -/
theorem hyperfactorial_eq_prod_Icc_descFactorial (n : ℕ) :
    hyperfactorial n = ∏ k ∈ Finset.Icc 1 n, n.descFactorial k := by
  rcases n with _ | n
  · simp
  · have hn : 1 ≤ n + 1 := by omega
    apply Nat.mul_left_cancel (superFactorial_pos (n + 1 - 1))
    rw [superFactorial_sub_one_mul_hyperfactorial hn, ← prod_Icc_sub_factorial_eq hn,
      ← Finset.prod_mul_distrib]
    have hprod :
        ∏ k ∈ Finset.Icc 1 (n + 1), ((n + 1 - k)! * (n + 1).descFactorial k) =
          ((n + 1)!) ^ (n + 1) := by
      calc
        ∏ k ∈ Finset.Icc 1 (n + 1), ((n + 1 - k)! * (n + 1).descFactorial k)
          = ∏ _k ∈ Finset.Icc 1 (n + 1), (n + 1)! := by
              refine Finset.prod_congr rfl fun k hk ↦ ?_
              exact factorial_mul_descFactorial (Finset.mem_Icc.mp hk).2
        _ = ((n + 1)!) ^ (n + 1) := by
              rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    exact hprod.symm

/-- Hyperfactorial as a product of factorial quotients `n ! / (n - k)!`. -/
theorem hyperfactorial_eq_prod_Icc_factorial_div (n : ℕ) :
    hyperfactorial n = ∏ k ∈ Finset.Icc 1 n, n ! / (n - k)! := by
  rw [hyperfactorial_eq_prod_Icc_descFactorial]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  exact descFactorial_eq_div (Finset.mem_Icc.mp hk).2

/-! ### 3. The generalized superfactorial function -/

/-- The `n`-th degree generalized superfactorial `sf^{(n)}(x)`, defined recursively by
`genSuperFactorial 0 x = x !` and
`genSuperFactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genSuperFactorial n k`. -/
def genSuperFactorial : ℕ → ℕ → ℕ
  | 0, x => x !
  | n + 1, x => ∏ k ∈ Finset.Icc 1 x, genSuperFactorial n k

/-- Base degree of the generalized superfactorial: `genSuperFactorial 0 x = x !`. -/
@[simp, grind =]
theorem genSuperFactorial_zero (x : ℕ) : genSuperFactorial 0 x = x ! := by
  rfl

/-- Recursive step of the generalized superfactorial:
`genSuperFactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genSuperFactorial n k`. -/
theorem genSuperFactorial_succ (n x : ℕ) :
    genSuperFactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genSuperFactorial n k := by
  rfl

/-- `genSuperFactorial n 0 = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem genSuperFactorial_zero_right (n : ℕ) : genSuperFactorial n 0 = 1 := by
  cases n <;> simp [genSuperFactorial]

/-- `genSuperFactorial n 1 = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem genSuperFactorial_one_right (n : ℕ) : genSuperFactorial n 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [genSuperFactorial_succ, ih]

/-- Recurrence in the argument `x` for positive degrees:
`genSuperFactorial (n + 1) (x + 1) = genSuperFactorial (n + 1) x * genSuperFactorial n (x + 1)`. -/
theorem genSuperFactorial_succ_right (n x : ℕ) :
    genSuperFactorial (n + 1) (x + 1) =
      genSuperFactorial (n + 1) x * genSuperFactorial n (x + 1) := by
  rw [genSuperFactorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ x + 1),
    genSuperFactorial_succ]

/-- The first-degree generalized superfactorial coincides with `Nat.superFactorial`. -/
@[simp, grind =]
theorem genSuperFactorial_one_left (x : ℕ) :
    genSuperFactorial 1 x = superFactorial x := by
  rw [genSuperFactorial_succ]
  simp [prod_Icc_factorial]

/-- Every generalized superfactorial is strictly positive. -/
theorem genSuperFactorial_pos (n x : ℕ) : 0 < genSuperFactorial n x := by
  induction n generalizing x with
  | zero => exact factorial_pos x
  | succ n ih =>
    rw [genSuperFactorial_succ]
    exact Finset.prod_pos fun k _ ↦ ih k

/-- Every generalized superfactorial is nonzero. -/
theorem genSuperFactorial_ne_zero (n x : ℕ) : genSuperFactorial n x ≠ 0 :=
  (genSuperFactorial_pos n x).ne'

/-- Explicit figurate-exponent product formula for `genSuperFactorial n x`
(reversed index order):
`genSuperFactorial n x = ∏ k ∈ Finset.Icc 1 x, k ^ polytopicNumber n (x - k + 1)`. -/
theorem genSuperFactorial_eq_prod_pow_polytopicNumber (n x : ℕ) :
    genSuperFactorial n x = ∏ k ∈ Finset.Icc 1 x, k ^ polytopicNumber n (x - k + 1) := by
  induction n generalizing x with
  | zero =>
    simp only [genSuperFactorial_zero, polytopicNumber_zero_left, pow_one]
    exact (prod_Icc_id_eq_factorial x).symm
  | succ n ih =>
    rw [genSuperFactorial_succ]
    calc
      ∏ y ∈ Finset.Icc 1 x, genSuperFactorial n y
        = ∏ y ∈ Finset.Icc 1 x, ∏ k ∈ Finset.Icc 1 y, k ^ polytopicNumber n (y - k + 1) := by
            refine Finset.prod_congr rfl fun y _ ↦ ih y
      _ = ∏ k ∈ Finset.Icc 1 x,
            k ^ (∑ y ∈ Finset.Icc k x, polytopicNumber n (y - k + 1)) :=
            prod_Icc_prod_Icc_pow x fun _ m ↦ polytopicNumber n m
      _ = ∏ k ∈ Finset.Icc 1 x, k ^ polytopicNumber (n + 1) (x - k + 1) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [sum_Icc_polytopicNumber_sub_add_one (Finset.mem_Icc.mp hk).2]

/-- Explicit figurate-exponent product formula for `genSuperFactorial n x`
(descending base order):
`genSuperFactorial n x = ∏ k ∈ Finset.Icc 1 x, (x - k + 1) ^ polytopicNumber n k`. -/
theorem genSuperFactorial_eq_prod_sub_add_pow_polytopicNumber (n x : ℕ) :
    genSuperFactorial n x = ∏ k ∈ Finset.Icc 1 x, (x - k + 1) ^ polytopicNumber n k := by
  rw [genSuperFactorial_eq_prod_pow_polytopicNumber]
  refine Finset.prod_nbij' (fun k ↦ x - k + 1) (fun k ↦ x - k + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k hk
    obtain ⟨hk1, hkx⟩ := Finset.mem_Icc.mp hk
    rw [show x - (x - k + 1) + 1 = k by omega]

/-! ### 4. The generalized hyperfactorial function -/

/-- The `n`-th degree generalized hyperfactorial `H^{(n)}(x)`, defined recursively by
`genHyperfactorial 0 x = x ^ x` and
`genHyperfactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genHyperfactorial n k`. -/
def genHyperfactorial : ℕ → ℕ → ℕ
  | 0, x => x ^ x
  | n + 1, x => ∏ k ∈ Finset.Icc 1 x, genHyperfactorial n k

/-- Base degree of the generalized hyperfactorial: `genHyperfactorial 0 x = x ^ x`. -/
@[simp, grind =]
theorem genHyperfactorial_zero (x : ℕ) : genHyperfactorial 0 x = x ^ x := by
  rfl

/-- Recursive step of the generalized hyperfactorial:
`genHyperfactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genHyperfactorial n k`. -/
theorem genHyperfactorial_succ (n x : ℕ) :
    genHyperfactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genHyperfactorial n k := by
  rfl

/-- The first-degree generalized hyperfactorial coincides with `Nat.hyperfactorial`. -/
@[simp, grind =]
theorem genHyperfactorial_one_left (x : ℕ) :
    genHyperfactorial 1 x = hyperfactorial x := by
  rw [genHyperfactorial_succ]
  simp [prod_Icc_pow_self]

/-- `genHyperfactorial n 0 = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem genHyperfactorial_zero_right (n : ℕ) : genHyperfactorial n 0 = 1 := by
  cases n <;> simp [genHyperfactorial]

/-- `genHyperfactorial n 1 = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem genHyperfactorial_one_right (n : ℕ) : genHyperfactorial n 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [genHyperfactorial_succ, ih]

/-- Recurrence in the argument `x` for positive degrees:
`genHyperfactorial (n + 1) (x + 1) = genHyperfactorial (n + 1) x * genHyperfactorial n (x + 1)`. -/
theorem genHyperfactorial_succ_right (n x : ℕ) :
    genHyperfactorial (n + 1) (x + 1) =
      genHyperfactorial (n + 1) x * genHyperfactorial n (x + 1) := by
  rw [genHyperfactorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ x + 1),
    genHyperfactorial_succ]

/-- Every generalized hyperfactorial is strictly positive. -/
theorem genHyperfactorial_pos (n x : ℕ) : 0 < genHyperfactorial n x := by
  induction n generalizing x with
  | zero =>
    rw [genHyperfactorial_zero]
    rcases x with _ | x
    · simp
    · exact Nat.pow_pos (succ_pos x)
  | succ n ih =>
    rw [genHyperfactorial_succ]
    exact Finset.prod_pos fun k _ ↦ ih k

/-- Every generalized hyperfactorial is nonzero. -/
theorem genHyperfactorial_ne_zero (n x : ℕ) : genHyperfactorial n x ≠ 0 :=
  (genHyperfactorial_pos n x).ne'

/-- Explicit figurate-exponent product formula for `genHyperfactorial (n + 1) x`:
`genHyperfactorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, k ^ (k * polytopicNumber n (x - k + 1))`. -/
theorem genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber (n x : ℕ) :
    genHyperfactorial (n + 1) x =
      ∏ k ∈ Finset.Icc 1 x, k ^ (k * polytopicNumber n (x - k + 1)) := by
  induction n generalizing x with
  | zero =>
    rw [genHyperfactorial_one_left, ← prod_Icc_pow_self]
    simp only [polytopicNumber_zero_left, mul_one]
  | succ n ih =>
    rw [genHyperfactorial_succ]
    calc
      ∏ y ∈ Finset.Icc 1 x, genHyperfactorial (n + 1) y
        = ∏ y ∈ Finset.Icc 1 x,
            ∏ k ∈ Finset.Icc 1 y, k ^ (k * polytopicNumber n (y - k + 1)) := by
            refine Finset.prod_congr rfl fun y _ ↦ ih y
      _ = ∏ k ∈ Finset.Icc 1 x,
            k ^ (∑ y ∈ Finset.Icc k x, k * polytopicNumber n (y - k + 1)) :=
            prod_Icc_prod_Icc_pow x fun k m ↦ k * polytopicNumber n m
      _ = ∏ k ∈ Finset.Icc 1 x, k ^ (k * polytopicNumber (n + 1) (x - k + 1)) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [← Finset.mul_sum,
              sum_Icc_polytopicNumber_sub_add_one (Finset.mem_Icc.mp hk).2]

/-- Explicit figurate-exponent product formula for `genHyperfactorial n x` (`1 ≤ n`):
`genHyperfactorial n x = ∏ k ∈ Finset.Icc 1 x, k ^ (k * polytopicNumber (n - 1) (x - k + 1))`. -/
theorem genHyperfactorial_eq_prod_pow_mul_polytopicNumber {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    genHyperfactorial n x =
      ∏ k ∈ Finset.Icc 1 x, k ^ (k * polytopicNumber (n - 1) (x - k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber m x

/-! ### 5. Complementary factorial product patterns `M(x)` and `N(x)` -/

private lemma nat_ceil_rat_div_two (x : ℕ) : ⌈(x : ℚ) / 2⌉₊ = (x + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hle : (x : ℚ) ≤ 2 * (((x + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : x ≤ 2 * ((x + 1) / 2))
    linarith
  · have hle : (x : ℚ) ≤ 2 * (⌈(x : ℚ) / 2⌉₊ : ℚ) := by
      linarith [Nat.le_ceil ((x : ℚ) / 2)]
    have hnat : x ≤ 2 * ⌈(x : ℚ) / 2⌉₊ := by exact_mod_cast hle
    omega

private lemma nat_floor_rat_div_two (x : ℕ) : ⌊(x : ℚ) / 2⌋₊ = x / 2 := by
  simpa using Rat.natFloor_natCast_div_natCast x 2

/-- The outer factorial product pattern `M(x)`:
`x ! * ∏ k ∈ Finset.Icc 1 ((x + 1) / 2 - 1), (x ! / (x / 2 + k)!) * ((x + 1) / 2 - k)!`. -/
def outerFactorialPattern (x : ℕ) : ℕ :=
  x ! * ∏ k ∈ Finset.Icc 1 ((x + 1) / 2 - 1), (x ! / (x / 2 + k)!) * ((x + 1) / 2 - k)!

/-- Definitional unfolding of `outerFactorialPattern`. -/
theorem outerFactorialPattern_def (x : ℕ) :
    outerFactorialPattern x =
      x ! * ∏ k ∈ Finset.Icc 1 ((x + 1) / 2 - 1), (x ! / (x / 2 + k)!) * ((x + 1) / 2 - k)! := by
  rfl

/-- `outerFactorialPattern 0 = 1`. -/
@[simp, grind =]
theorem outerFactorialPattern_zero : outerFactorialPattern 0 = 1 := by
  simp [outerFactorialPattern]

/-- `outerFactorialPattern 1 = 1`. -/
@[simp, grind =]
theorem outerFactorialPattern_one : outerFactorialPattern 1 = 1 := by
  simp [outerFactorialPattern]

/-- For `k ≤ (x + 1) / 2 - 1`, `(x / 2 + k)!` divides `x !`. -/
theorem factorial_half_add_dvd_factorial {x k : ℕ} (hk : k ≤ (x + 1) / 2 - 1) :
    (x / 2 + k)! ∣ x ! :=
  factorial_dvd_factorial (by omega)

/-- Every `outerFactorialPattern x` is strictly positive. -/
theorem outerFactorialPattern_pos (x : ℕ) : 0 < outerFactorialPattern x := by
  rw [outerFactorialPattern]
  refine Nat.mul_pos (factorial_pos x) (Finset.prod_pos fun k hk ↦ ?_)
  have hk_le : k ≤ (x + 1) / 2 - 1 := (Finset.mem_Icc.mp hk).2
  refine Nat.mul_pos (Nat.div_pos (factorial_le (by omega)) (factorial_pos _)) (factorial_pos _)

/-- Rational ceiling/floor bridge for `outerFactorialPattern`:
`outerFactorialPattern x = x ! * ∏ k ∈ Finset.Icc 1 (⌈(x : ℚ) / 2⌉₊ - 1),
  (x ! / (⌊(x : ℚ) / 2⌋₊ + k)!) * (⌈(x : ℚ) / 2⌉₊ - k)!`. -/
theorem outerFactorialPattern_eq_rat_ceil_floor (x : ℕ) :
    outerFactorialPattern x =
      x ! * ∏ k ∈ Finset.Icc 1 (⌈(x : ℚ) / 2⌉₊ - 1),
        (x ! / (⌊(x : ℚ) / 2⌋₊ + k)!) * (⌈(x : ℚ) / 2⌉₊ - k)! := by
  simp only [nat_ceil_rat_div_two, nat_floor_rat_div_two, outerFactorialPattern_def]

/-- Row-product expansion of `outerFactorialPattern x` for `1 ≤ x`:
the top row is `∏ j ∈ Icc 1 x, j`, and each subsequent row `k` multiplies the left prefix
`∏ j ∈ Icc 1 ((x + 1) / 2 - k), j` and right suffix `∏ j ∈ Icc (x / 2 + k + 1) x, j`. -/
theorem outerFactorialPattern_eq_row_prod {x : ℕ} (hx : 1 ≤ x) :
    outerFactorialPattern x =
      (∏ j ∈ Finset.Icc 1 x, j) *
        ∏ k ∈ Finset.Icc 1 ((x + 1) / 2 - 1),
          (∏ j ∈ Finset.Icc 1 ((x + 1) / 2 - k), j) * (∏ j ∈ Finset.Icc (x / 2 + k + 1) x, j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [outerFactorialPattern_def, prod_Icc_id_eq_factorial]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ (m + 1 + 1) / 2 - 1 := (Finset.mem_Icc.mp hk).2
  rw [prod_Icc_id_eq_factorial, prod_Icc_eq_factorial_div (by omega : (m + 1) / 2 + k ≤ m + 1),
    mul_comm]

/-- The inner factorial product pattern `N(x)`:
`∏ k ∈ Finset.range ((x + 1) / 2), (x - k)! / k !`. -/
def innerFactorialPattern (x : ℕ) : ℕ :=
  ∏ k ∈ Finset.range ((x + 1) / 2), (x - k)! / k !

/-- Definitional unfolding of `innerFactorialPattern`. -/
theorem innerFactorialPattern_def (x : ℕ) :
    innerFactorialPattern x = ∏ k ∈ Finset.range ((x + 1) / 2), (x - k)! / k ! := by
  rfl

/-- `innerFactorialPattern 0 = 1`. -/
@[simp, grind =]
theorem innerFactorialPattern_zero : innerFactorialPattern 0 = 1 := by
  simp [innerFactorialPattern]

/-- `innerFactorialPattern 1 = 1`. -/
@[simp, grind =]
theorem innerFactorialPattern_one : innerFactorialPattern 1 = 1 := by
  simp [innerFactorialPattern]

/-- For `k < (x + 1) / 2`, `k !` divides `(x - k)!`. -/
theorem factorial_dvd_factorial_sub {x k : ℕ} (hk : k < (x + 1) / 2) : k ! ∣ (x - k)! :=
  factorial_dvd_factorial (by omega)

/-- Every `innerFactorialPattern x` is strictly positive. -/
theorem innerFactorialPattern_pos (x : ℕ) : 0 < innerFactorialPattern x := by
  rw [innerFactorialPattern]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk_lt : k < (x + 1) / 2 := Finset.mem_range.mp hk
  exact Nat.div_pos (factorial_le (by omega)) (factorial_pos k)

/-- Rational ceiling `Icc 0 (⌈(x : ℚ) / 2⌉₊ - 1)` bridge for `innerFactorialPattern` (`1 ≤ x`):
`innerFactorialPattern x = ∏ k ∈ Finset.Icc 0 (⌈(x : ℚ) / 2⌉₊ - 1), (x - k)! / k !`. -/
theorem innerFactorialPattern_eq_prod_Icc_rat_ceil {x : ℕ} (hx : 1 ≤ x) :
    innerFactorialPattern x =
      ∏ k ∈ Finset.Icc 0 (⌈(x : ℚ) / 2⌉₊ - 1), (x - k)! / k ! := by
  rw [innerFactorialPattern_def, nat_ceil_rat_div_two, ← Finset.Ico_add_one_right_eq_Icc,
    Nat.Ico_zero_eq_range]
  congr 2
  omega

/-- Row-product expansion of `innerFactorialPattern x`:
row `k` multiplies the integers in `Finset.Icc (k + 1) (x - k)`. -/
theorem innerFactorialPattern_eq_row_prod (x : ℕ) :
    innerFactorialPattern x =
      ∏ k ∈ Finset.range ((x + 1) / 2), ∏ j ∈ Finset.Icc (k + 1) (x - k), j := by
  rw [innerFactorialPattern_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < (x + 1) / 2 := Finset.mem_range.mp hk
  exact (prod_Icc_eq_factorial_div (by omega : k ≤ x - k)).symm

/-! ### 6. Concrete benchmark evaluations for visual patterns -/

/-- Visual pattern evaluation at `x = 5` for `genSuperFactorial 1`. -/
theorem genSuperFactorial_one_five : genSuperFactorial 1 5 = 34560 := by
  rw [genSuperFactorial_one_left, superFactorial_succ, superFactorial_succ, superFactorial_succ,
    superFactorial_two]
  norm_num [factorial]

/-- Visual pattern evaluation at `x = 5` for `genHyperfactorial 1`. -/
theorem genHyperfactorial_one_five : genHyperfactorial 1 5 = 86400000 := by
  rw [genHyperfactorial_one_left, hyperfactorial_succ, hyperfactorial_succ, hyperfactorial_succ,
    hyperfactorial_two]
  norm_num

/-- Visual pattern evaluation at `x = 5` for `genSuperFactorial 2`. -/
theorem genSuperFactorial_two_five : genSuperFactorial 2 5 = 238878720 := by
  rw [genSuperFactorial_eq_prod_pow_polytopicNumber]
  decide

/-- Visual pattern evaluation at `x = 5` for `genHyperfactorial 2`. -/
theorem genHyperfactorial_two_five : genHyperfactorial 2 5 = 1031956070400000 := by
  rw [genHyperfactorial_succ_eq_prod_pow_mul_polytopicNumber]
  decide

/-- Visual pattern evaluation at `x = 8` for `outerFactorialPattern`. -/
theorem outerFactorialPattern_eight : outerFactorialPattern 8 = 72831467520 := by
  rw [outerFactorialPattern_eq_row_prod (by omega)]
  decide

/-- Visual pattern evaluation at `x = 9` for `outerFactorialPattern`. -/
theorem outerFactorialPattern_nine : outerFactorialPattern 9 = 103215007814123520 := by
  rw [outerFactorialPattern_eq_row_prod (by omega)]
  decide

/-- Visual pattern evaluation at `x = 7` for `innerFactorialPattern`. -/
theorem innerFactorialPattern_seven : innerFactorialPattern 7 = 870912000 := by
  rw [innerFactorialPattern_eq_row_prod]
  decide

/-- Visual pattern evaluation at `x = 6` for `innerFactorialPattern`. -/
theorem innerFactorialPattern_six : innerFactorialPattern 6 = 1036800 := by
  rw [innerFactorialPattern_eq_row_prod]
  decide

end Papers.arxiv_2012_00882
