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

public import Papers.arxiv_2007_14618.Balancing

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bernoulli–Balancing and Fibonacci–Bernoulli Polynomial Relations

Formalization of Section 2 ("New Bernoulli-balancing relations") of Robert Frontczak and Taras Goy,
*More Fibonacci-Bernoulli relations with and without balancing polynomials* (`arXiv:2007.14618v1`).

## Main declarations and source correspondence

* Theorem 2 / Eq. (5) (`bernoulli_balancing_even_sum`), Corollaries 3–4
  (`bernoulli_balancingNum_even_sum`, `bernoulli_fib_two_mul_sum`; Eq. (6)), Frontczak (2019)
  eq. (22) (`bernoulli_fib_two_mul_sum_one`), and Remark 5 / Eq. (7)
  (`bernoulli_two_mul_balancing_even_sum`).
* Theorem 6 / Eq. (8) (`bernoulliPoly_balancing_even_sum`), Corollary 7 / Eq. (9)
  (`bernoulli_fib_four_mul_half_sum`), and `x = -1/2` remarks
  (`bernoulli_fib_four_mul_neg_half_sum`, `choose_sub_fib_four_mul_sum`,
  `choose_mul_fib_four_mul_sum`).
* Theorem 8 / Eq. (11) (`bernoulli_two_mul_lucasBalancing_even_sum`), Remark 9 / Eq. (12)
  companion-difference identities (`bernoulli_two_mul_balancing_even_sum_eq_diff`,
  `bernoulli_two_mul_lucasBalancing_even_sum_eq_diff`), and Corollary 10
  (`bernoulli_two_mul_lucas_two_mul_sum`, `bernoulli_two_mul_lucas_two_mul_sum_one`,
  `bernoulli_two_mul_lucas_four_mul_sum_two`).
* Theorem 11 / Eqs. (13)–(14) (`bernoulli_two_mul_balancing_sum`,
  `bernoulli_two_mul_lucasBalancing_sum`), published-sign counterexamples
  (`not_forall_bernoulli_fib_sum_published_sign`,
  `not_forall_bernoulli_lucas_sum_published_sign`), and amended Corollary 12
  (`bernoulli_two_mul_fib_sum`, `bernoulli_two_mul_lucas_sum`).

## Formalization notes

* Corollary 12: the published factor `(-1)^{nj}` fails for odd `j ≥ 1`, `n ≥ 1` (at `n = 1, j = 1`,
  LHS `1, 0` vs RHS `-1, -2`); proved not to hold universally and repaired with `(-1)^{(n-1)j}`.
-/

@[expose] public section

namespace Papers.arxiv_2007_14618

open Finset

/-! ### Auxiliary power series, Fibonacci, and Bernoulli helpers -/

private lemma natFact_ne_zero (n : ℕ) : (Nat.factorial n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma choose_cast_complex {n k : ℕ} (hkn : k ≤ n) : (n.choose k : ℂ) =
    (Nat.factorial n : ℂ) / ((Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ)) := by
  field_simp [natFact_ne_zero k, natFact_ne_zero (n - k)]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2

private lemma powerSeries_rescale_X (c : ℂ) :
    PowerSeries.rescale c PowerSeries.X = PowerSeries.C c * PowerSeries.X := by
  ext n; cases n <;> simp

private lemma rescale_C (b c : ℂ) : PowerSeries.rescale b (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp

private lemma rescale_evalNegHom_exp (b : ℂ) :
    PowerSeries.rescale b (PowerSeries.evalNegHom (PowerSeries.exp ℂ)) =
      PowerSeries.rescale (-b) (PowerSeries.exp ℂ) := by
  change PowerSeries.rescale b (PowerSeries.rescale (-1 : ℂ) _) = _
  rw [PowerSeries.rescale_rescale]; ring_nf

private lemma rescale_sinh (b : ℂ) : PowerSeries.rescale b (PowerSeries.sinh ℂ) =
    PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.rescale b (PowerSeries.exp ℂ) -
      PowerSeries.rescale (-b) (PowerSeries.exp ℂ)) := by
  rw [PowerSeries.sinh_def, map_mul, map_sub, rescale_C, rescale_evalNegHom_exp]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]

private lemma rescale_cosh (b : ℂ) : PowerSeries.rescale b (PowerSeries.cosh ℂ) =
    PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.rescale b (PowerSeries.exp ℂ) +
      PowerSeries.rescale (-b) (PowerSeries.exp ℂ)) := by
  rw [PowerSeries.cosh_def, map_mul, map_add, rescale_C, rescale_evalNegHom_exp]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]

private lemma two_mul_rescale_sinh (w : ℂ) :
    PowerSeries.C (2 : ℂ) * PowerSeries.rescale w (PowerSeries.sinh ℂ) = PowerSeries.rescale (-w)
      (PowerSeries.exp ℂ) * (PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ) - 1) := by
  rw [rescale_sinh, ← mul_assoc, ← map_mul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
    map_one, one_mul, _root_.mul_sub_one, PowerSeries.exp_mul_exp_eq_exp_add, show -w + 2 * w = w
      by ring]

private lemma cosh_sub_sinh_rescale (w : ℂ) : PowerSeries.rescale w (PowerSeries.cosh ℂ) -
    PowerSeries.rescale w (PowerSeries.sinh ℂ) = PowerSeries.rescale (-w) (PowerSeries.exp ℂ) := by
  rw [rescale_cosh, rescale_sinh]; ext k; simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
  ring

private lemma bernoulliPowerSeries_rescale_mul_exp_sub_one (a : ℂ) :
    PowerSeries.rescale a (bernoulliPowerSeries ℂ) * (PowerSeries.rescale a (PowerSeries.exp ℂ) - 1)
      = PowerSeries.C a * PowerSeries.X := by
  simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X] using
    congrArg (PowerSeries.rescale a) (bernoulliPowerSeries_mul_exp_sub_one ℂ)

private lemma coeff_bernoulliPowerSeries_rescale (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.rescale a (bernoulliPowerSeries ℂ)) =
      a ^ k * (_root_.bernoulli k : ℂ) / (Nat.factorial k : ℂ) := by
  simp only [PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_natCast]; ring

private lemma coeff_two_mul_sub_even_sum {n : ℕ} (f : ℕ → ℂ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℂ) * f (n - k)) =
      ∑ m ∈ range (n + 1), (n.choose m : ℂ) * f m := by
  rw [← sum_range_reflect (fun m ↦ (n.choose m : ℂ) * f m) (n + 1)]; exact sum_congr rfl fun k hk
    ↦ by rw [Nat.add_sub_cancel, Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private lemma sum_range_split_even_one_bernoulli (n : ℕ) (a : ℂ) (g : ℕ → ℂ) :
    (∑ m ∈ range (n + 1), (n.choose m : ℂ) * a ^ m * (_root_.bernoulli m : ℂ) * g (n - m)) =
      (∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * (a ^ 2) ^ k *
          (_root_.bernoulli (2 * k) : ℂ) * g (n - 2 * k)) -
        if 1 ≤ n then (n : ℂ) * a / 2 * g (n - 1) else 0 := by
  let h : ℕ → ℂ := fun m ↦ (n.choose m : ℂ) * a ^ m * (_root_.bernoulli m : ℂ) * g (n - m)
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) Even h]
  have hev : (∑ m ∈ (range (n + 1)).filter Even, h m) = ∑ k ∈ range (n / 2 + 1),
      (n.choose (2 * k) : ℂ) * (a ^ 2) ^ k * (_root_.bernoulli (2 * k) : ℂ) * g (n - 2 * k) :=
    sum_bij (fun m _ ↦ m / 2)
      (fun _ hm ↦ mem_range.mpr (by have := mem_range.mp (mem_filter.mp hm).1; omega))
      (fun _ hm₁ _ hm₂ _ ↦ by
        rcases (mem_filter.mp hm₁).2 with ⟨_, rfl⟩
        rcases (mem_filter.mp hm₂).2 with ⟨_, rfl⟩; omega)
      (fun k hk ↦ ⟨2 * k, mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hk; omega),
        even_two_mul k⟩, by omega⟩)
      (fun _ hm ↦ by rcases (mem_filter.mp hm).2 with ⟨k, rfl⟩; simp only [h,
        show k + k = 2 * k by omega, show 2 * k / 2 = k by omega, pow_mul])
  have hodd : (∑ m ∈ (range (n + 1)).filter (fun m ↦ ¬Even m), h m) =
      -(if 1 ≤ n then (n : ℂ) * a / 2 * g (n - 1) else 0) := by
    cases n with
    | zero => rw [show (range 1).filter (fun m ↦ ¬Even m) = ∅ from by decide]; simp
    | succ r =>
      rw [sum_eq_single 1 (fun m hm _ ↦ by
          have hmod := Nat.not_even_iff_odd.mp (mem_filter.mp hm).2
          have hm1' : 1 < m := by rcases Nat.eq_zero_or_pos m with rfl | _
                                  · exact absurd Even.zero (mem_filter.mp hm).2
                                  · omega
          simp [h, _root_.bernoulli_eq_zero_of_odd hmod hm1'])
        (fun hnot ↦ absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩) hnot),
        ite_eq_left (by omega : 1 ≤ r + 1)]
      simp only [h, Nat.choose_one_right, pow_one, _root_.bernoulli_one, Nat.add_sub_cancel]
      push_cast; ring
  rw [hev, hodd, sub_eq_add_neg]

private lemma aeval_ratCast {K : Type*} [Field K] [CharZero K] (q : ℚ) (P : Polynomial ℚ) :
    Polynomial.aeval (q : K) P = ((P.eval q : ℚ) : K) := by
  rw [← eq_ratCast (algebraMap ℚ K) q, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    eq_ratCast]

private lemma aeval_bernoulli_half_rat {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    Polynomial.aeval (1 / 2 : K) (Polynomial.bernoulli k) =
      ((2 : K) ^ (1 - (k : ℤ)) - 1) * (_root_.bernoulli k : K) := by
  have h := Polynomial.aeval_bernoulli_half (R := K) k
  rw [show algebraMap ℚ K (1 / 2 : ℚ) = (1 / 2 : K) by simp] at h; rw [h]
  simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_one, eq_ratCast]
  rw [show (2 : K) / (2 : K) ^ k = (2 : K) ^ (1 - (k : ℤ)) by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]]

private lemma aeval_bernoulli_neg_half_real (k : ℕ) :
    Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.bernoulli k) = ((2 : ℝ) ^ (1 - (k : ℤ)) - 1) *
      (_root_.bernoulli k : ℝ) + (k : ℝ) * (-1 : ℝ) ^ k * (2 : ℝ) ^ (1 - (k : ℤ)) := by
  have hadd := congrArg (Rat.cast (K := ℝ)) (Polynomial.bernoulli_eval_one_add k (-1 / 2 : ℚ))
  rw [show (1 + (-1 / 2 : ℚ) : ℚ) = 1 / 2 by norm_num] at hadd
  have hh : ∀ q : ℚ, (((Polynomial.bernoulli k).eval q : ℚ) : ℝ) =
      Polynomial.aeval (q : ℝ) (Polynomial.bernoulli k) := fun q ↦ by rw [aeval_ratCast]
  push_cast at hadd; rw [hh (1 / 2), hh (-1 / 2)] at hadd
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] at hadd
  rw [aeval_bernoulli_half_rat] at hadd
  rw [show Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.bernoulli k) = ((2 : ℝ) ^ (1 - (k : ℤ)) - 1) *
      (_root_.bernoulli k : ℝ) - (k : ℝ) * (-1 / 2 : ℝ) ^ (k - 1) by linarith]
  cases k with | zero => simp | succ m =>
    rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast,
      show (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ by ring, mul_pow, pow_succ (-1 : ℝ) m, inv_pow,
      Nat.add_sub_cancel]; push_cast; ring

private lemma neg_one_zpow_mul_even {j : ℕ} (hj : Even j) (n : ℤ) :
    (-1 : ℂ) ^ (n * (j : ℤ)) = 1 := by
  rcases hj with ⟨m, rfl⟩
  rw [show n * ((m + m : ℕ) : ℤ) = 2 * (n * m) by push_cast; ring, zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma fib_two_mul_cast (k : ℤ) : (Int.fib (2 * k) : ℂ) =
    (Int.fib k : ℂ) * (Int.lucas k : ℂ) := by exact_mod_cast Int.fib_two_mul_eq_fib_mul_lucas k

private lemma fib_int_ne_zero {k : ℤ} (hk : k ≠ 0) : (Int.fib k : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero, ne_eq, Int.fib_eq_zero]; exact hk

private lemma lucas_int_ne_zero (k : ℤ) : (Int.lucas k : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero]; exact Int.lucas_ne_zero k

private lemma aeval_lucasBalancingPoly_of_sq_one {x : ℂ} (hsq : (3 * x) ^ 2 = 1) (k : ℕ) :
    Polynomial.aeval x (lucasBalancingPoly k) = (3 * x) ^ k := by
  induction k with | zero => simp | succ r ih =>
    have hC := aeval_lucasBalancingPolyZ_eq_mul_add x (r + 1 : ℕ)
    rw [show 9 * x ^ 2 - 1 = 0 by linear_combination hsq, zero_mul, add_zero,
      lucasBalancingPolyZ_natCast] at hC
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, lucasBalancingPolyZ_natCast, ih,
      pow_succ'] using hC

private lemma aeval_balancingPoly_of_sq_one {x : ℂ} (hsq : (3 * x) ^ 2 = 1) (k : ℕ) :
    Polynomial.aeval x (balancingPoly k) = (k : ℂ) * (3 * x) ^ (k - 1) := by
  induction k with | zero => simp | succ r ih =>
    have hC := aeval_lucasBalancingPolyZ_eq_sub x (r : ℕ)
    rw [← Nat.cast_one, ← Nat.cast_add, balancingPolyZ_natCast, balancingPolyZ_natCast,
      lucasBalancingPolyZ_natCast, aeval_lucasBalancingPoly_of_sq_one hsq r] at hC
    rw [show Polynomial.aeval x (balancingPoly (r + 1)) = 3 * x *
      Polynomial.aeval x (balancingPoly r) + (3 * x) ^ r by linear_combination -hC, ih]
    cases r with | zero => simp | succ q =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ']; ring

/-! ### Theorem 2, Corollaries 3–4, and Remark 5 (Eq. (7)) -/

private lemma bernoulli_balancing_even_sum_zero {n : ℕ} {x : ℂ}
    (hs0 : Complex.sqrt (9 * x ^ 2 - 1) = 0) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (12 * x * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) *
        (_root_.bernoulli (n - k) : ℂ) * Polynomial.aeval x (balancingPoly (2 * k)) =
      6 * x * (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ (2 * (n : ℤ) - 2)) -
        Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ (2 * (n : ℤ) - 2))) := by
  have hs := complex_sqrt_sq (9 * x ^ 2 - 1); rw [hs0, zero_pow two_ne_zero] at hs
  have hsq : (3 * x) ^ 2 = 1 := by linear_combination -hs
  rw [hs0, mul_zero, zero_mul, sub_zero, sum_eq_single n (fun k hk _ ↦ by
    simp [zero_pow (by have := mem_range.mp hk; omega : n - k ≠ 0)])
    (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hnot)]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    _root_.bernoulli_zero, Rat.cast_one, aeval_balancingPoly_of_sq_one hsq]
  cases n with | zero => simp | succ m =>
    rw [show 2 * ((m + 1 : ℕ) : ℤ) - 2 = ((2 * m : ℕ) : ℤ) by omega, lucasBalancingPolyZ_natCast,
      aeval_lucasBalancingPoly_of_sq_one hsq, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      pow_succ', pow_mul, hsq, one_pow, mul_one]; push_cast; ring

/-- For all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} \bigl(12 x \sqrt{9x^2 - 1}\bigr)^{n-k} B_{n-k} B_{2k}^*(x)
  = 6 x n \bigl(C_{2n-2}(x) - \sqrt{9x^2 - 1}\, B_{2n-2}^*(x)\bigr).
$$ -/
theorem bernoulli_balancing_even_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (12 * x * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) *
        (_root_.bernoulli (n - k) : ℂ) * Polynomial.aeval x (balancingPoly (2 * k)) =
      6 * x * (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ (2 * (n : ℤ) - 2)) -
        Complex.sqrt (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ (2 * (n : ℤ) - 2))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1)
  by_cases hs0 : s = 0
  · exact bernoulli_balancing_even_sum_zero hs0
  · set w : ℂ := 6 * x * s; let b₂ := balancingEvenEGF x; let c₂ := lucasBalancingEvenEGF x
    let B2w := PowerSeries.rescale (2 * w) (bernoulliPowerSeries ℂ)
    have hps : PowerSeries.C (2 * s) * (b₂ * B2w) = PowerSeries.C (2 * s) *
        (PowerSeries.C (6 * x) * PowerSeries.X * (c₂ - PowerSeries.C s * b₂)) := by
      calc PowerSeries.C (2 * s) * (b₂ * B2w) = PowerSeries.C 2 * (PowerSeries.C s * b₂) * B2w :=
            by rw [map_mul]; ring
        _ = PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) * PowerSeries.rescale (-w)
              (PowerSeries.exp ℂ) * (B2w * (PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ) - 1))
            := by rw [C_sqrt_mul_balancingEvenEGF x, show 6 * x * Complex.sqrt (9 * x ^ 2 - 1) = w
              from rfl, mul_left_comm (PowerSeries.C 2), two_mul_rescale_sinh w]; ring
        _ = PowerSeries.C (2 * w) * PowerSeries.X * (PowerSeries.rescale (18 * x ^ 2 - 1)
              (PowerSeries.exp ℂ) * (PowerSeries.rescale w (PowerSeries.cosh ℂ) -
                PowerSeries.rescale w (PowerSeries.sinh ℂ))) := by
            rw [bernoulliPowerSeries_rescale_mul_exp_sub_one (2 * w), cosh_sub_sinh_rescale w]; ring
        _ = _ := by
            dsimp only [b₂, c₂]; rw [mul_sub, ← lucasBalancingEvenEGF_eq x,
              ← C_sqrt_mul_balancingEvenEGF x, show Complex.sqrt (9 * x ^ 2 - 1) = s from rfl,
              show 2 * w = 2 * s * (6 * x) by dsimp [w]; ring, map_mul]; ring
    have hcoeff := mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) (by
      simpa only [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff n) hps)
    have hmul_fact := congrArg ((Nat.factorial n : ℂ) * ·) hcoeff
    calc _ = (Nat.factorial n : ℂ) * PowerSeries.coeff n (b₂ * B2w) := by
          rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          exact sum_congr rfl fun k hk ↦ by
            simp only [b₂, B2w, coeff_balancingEvenEGF, coeff_bernoulliPowerSeries_rescale,
              choose_cast_complex (mem_range_succ_iff.mp hk), show 2 * w = 12 * x * s by
                dsimp [w]; ring]; field_simp [natFact_ne_zero k, natFact_ne_zero (n - k)]
      _ = _ := hmul_fact
      _ = _ := by cases n with | zero => simp [mul_assoc] | succ m =>
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub,
            PowerSeries.coeff_C_mul, coeff_lucasBalancingEvenEGF, coeff_balancingEvenEGF,
            show 2 * ((m + 1 : ℕ) : ℤ) - 2 = ((2 * m : ℕ) : ℤ) by omega,
            lucasBalancingPolyZ_natCast, balancingPolyZ_natCast, Nat.factorial_succ]
          push_cast; field_simp [natFact_ne_zero m]

/-- For all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} (24\sqrt{2})^{n-k} B_{2k}^* B_{n-k}
  = 6 n \bigl(C_{2n-2} - 2\sqrt{2} B_{2n-2}^*\bigr).
$$ -/
theorem bernoulli_balancingNum_even_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (24 * √2) ^ (n - k) *
        (balancingNum (2 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      6 * (n : ℝ) * ((lucasBalancingNum (2 * (n : ℤ) - 2) : ℝ) -
        2 * √2 * (balancingNum (2 * (n : ℤ) - 2) : ℝ)) := by
  apply Complex.ofReal_injective; have h := bernoulli_balancing_even_sum n 1
  have hsq : Complex.sqrt (9 * (1 : ℂ) ^ 2 - 1) = ((2 * √2 : ℝ) : ℂ) := by
    have h8 : 9 * (1 : ℂ) ^ 2 - 1 = (((2 * √2) ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, show ((√2 : ℝ) ^ 2 : ℂ) = 2 by
        exact_mod_cast Real.sq_sqrt (by norm_num)]; norm_num
    open ComplexOrder in
    have h0 : (0 : ℂ) ≤ (((2 * √2) ^ 2 : ℝ) : ℂ) :=
      RCLike.nonneg_iff_exists_ofReal.mpr ⟨(2 * √2) ^ 2, sq_nonneg _, rfl⟩
    rw [h8, Complex.sqrt_of_nonneg h0, Complex.ofReal_re, Real.sqrt_sq (by positivity)]
  rw [hsq] at h
  simp only [mul_one, ← balancingPolyZ_natCast, aeval_one_balancingPolyZ,
    aeval_one_lucasBalancingPolyZ] at h
  push_cast at h ⊢; rw [← h]; exact sum_congr rfl fun _ _ ↦ by
    rw [show (12 : ℂ) * ((2 : ℂ) * (√2 : ℂ)) = 24 * (√2 : ℂ) by ring]; ring

/-- For all $n \in \mathbb{N}$ and $j \ge 1$,
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5} F_{2j})^{n-k} F_{2kj} B_{n-k}
  = \frac{n}{2} F_{2j} \bigl(L_{2j(n-1)} - \sqrt{5} F_{2j(n-1)}\bigr).
$$ -/
theorem bernoulli_fib_two_mul_sum (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (√5 * (Int.fib (2 * j) : ℝ)) ^ (n - k) *
        (Int.fib (2 * k * j) : ℝ) * (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) / 2 * (Int.fib (2 * j) : ℝ) * ((Int.lucas (2 * j * ((n : ℤ) - 1)) : ℝ) -
        √5 * (Int.fib (2 * j * ((n : ℤ) - 1)) : ℝ)) := by
  apply Complex.ofReal_injective; push_cast
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by omega]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hf_ne : (Int.fib (2 * (m : ℤ)) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
    have h := congrArg ((Int.fib (2 * (m : ℤ)) : ℂ) * ·)
      (bernoulli_balancing_even_sum n ((Int.lucas (2 * m) : ℂ) / 6))
    rw [Finset.mul_sum, sqrt_nine_mul_sq_sub_one_lucas_two_mul] at h
    have hdup : 12 * ((Int.lucas (2 * m) : ℂ) / 6) * ((√5 : ℂ) * (Int.fib (2 * m) : ℂ) / 2) =
        (√5 : ℂ) * (Int.fib (2 * (2 * m : ℤ)) : ℂ) := by
      rw [fib_two_mul_cast (2 * (m : ℤ))]; ring
    calc _ = _ := sum_congr rfl fun k _ ↦ by
          rw [← balancingPolyZ_natCast, aeval_lucas_two_mul_div_six_balancingPolyZ m hm,
            show (2 : ℤ) * (m : ℤ) * ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) * (2 * (m : ℤ)) by
              push_cast; ring, hdup]; field_simp [hf_ne]
      _ = _ := h
      _ = _ := by
          rw [aeval_lucas_two_mul_div_six_lucasBalancingPolyZ,
            aeval_lucas_two_mul_div_six_balancingPolyZ m hm, show 2 * (m : ℤ) * (2 * (n : ℤ) - 2) =
              2 * (2 * (m : ℤ)) * ((n : ℤ) - 1) by ring, ← (fib_two_mul_cast (2 * (m : ℤ))).symm]
          field_simp [hf_ne]
  · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hf_ne : (Int.fib (2 * (m : ℤ) + 1) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
    have h := congrArg ((Int.fib (2 * (m : ℤ) + 1) : ℂ) * ·)
      (bernoulli_balancing_even_sum n (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)))
    rw [Finset.mul_sum, sqrt_nine_mul_sq_sub_one_I_mul_lucas_two_mul_add_one] at h
    have hdup : 12 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) *
        (Complex.I * (√5 : ℂ) * (Int.fib (2 * m + 1) : ℂ) / 2) =
        (-1 : ℂ) * ((√5 : ℂ) * (Int.fib (2 * (2 * (m : ℤ) + 1)) : ℂ)) := by
      rw [fib_two_mul_cast (2 * (m : ℤ) + 1)]
      linear_combination (√5 : ℂ) * (Int.lucas (2 * m + 1) : ℂ) *
        (Int.fib (2 * m + 1) : ℂ) * Complex.I_sq
    apply mul_left_cancel₀ (zpow_ne_zero (2 * (n : ℤ) - 1) Complex.I_ne_zero)
    calc _ = _ := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun k hk ↦ by
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [← balancingPolyZ_natCast, aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ,
              show (2 * (m : ℤ) + 1) * ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) * (2 * (m : ℤ) + 1) by
                push_cast; ring, hdup]
            have hIp : (-1 : ℂ) ^ (n - k) * Complex.I ^ (2 * (k : ℤ) - 1) =
                Complex.I ^ (2 * (n : ℤ) - 1) := by
              rw [show (-1 : ℂ) ^ (n - k) = Complex.I ^ (2 * ((n - k : ℕ) : ℤ)) by
                rw [zpow_mul, zpow_natCast, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp [sq]],
                ← zpow_add₀ Complex.I_ne_zero]; congr 1; omega
            rw [← hIp, mul_pow (-1 : ℂ), mul_pow]; push_cast at hf_ne ⊢; field_simp [hf_ne]
      _ = _ := h
      _ = _ := by
          rw [aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ,
            aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ, show (2 * (m : ℤ) + 1) *
              (2 * (n : ℤ) - 2) = 2 * (2 * (m : ℤ) + 1) * ((n : ℤ) - 1) by ring]
          have hI1 : Complex.I ^ (2 * (n : ℤ) - 2) = Complex.I ^ (2 * (n : ℤ) - 1) * Complex.I⁻¹ :=
            by rw [← zpow_sub_one₀ Complex.I_ne_zero]; congr 1; omega
          have hI2 : Complex.I ^ (2 * (n : ℤ) - 2 - 1) = Complex.I ^ (2 * (n : ℤ) - 1) / (-1 : ℂ) :=
            by rw [← Complex.I_sq, ← zpow_natCast, ← zpow_sub₀ Complex.I_ne_zero]; congr 1; omega
          rw [hI1, hI2, ← (fib_two_mul_cast (2 * (m : ℤ) + 1)).symm]
          field_simp [hf_ne, Complex.I_ne_zero]; simp only [Complex.I_sq]; ring

/-- For all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} (\sqrt{5})^{n-k} F_{2k} B_{n-k}
  = \frac{n}{2} \bigl(L_{2n-2} - \sqrt{5} F_{2n-2}\bigr).
$$ -/
theorem bernoulli_fib_two_mul_sum_one (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (√5) ^ (n - k) * (Int.fib (2 * k) : ℝ) *
        (_root_.bernoulli (n - k) : ℝ) =
      (n : ℝ) / 2 * ((Int.lucas (2 * (n : ℤ) - 2) : ℝ) -
        √5 * (Int.fib (2 * (n : ℤ) - 2) : ℝ)) := by
  have h := bernoulli_fib_two_mul_sum n (j := 1) le_rfl
  simpa only [Nat.cast_one, mul_one, show (2 : ℤ) * 1 = 2 by norm_num, Int.fib_two,
    Int.cast_one, one_mul, show (2 : ℤ) * ((n : ℤ) - 1) = 2 * (n : ℤ) - 2 by ring] using h

/-- Reindexing the even-index Bernoulli–balancing sum via $B_{2m+1} = 0$ for $m \ge 1$ and
$B_1 = -1/2$ gives, for all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \bigl(144 x^2 (9x^2 - 1)\bigr)^k B_{2k}
    B_{2(n-2k)}^*(x)
  = 6 n x C_{2(n-1)}(x).
$$ -/
theorem bernoulli_two_mul_balancing_even_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * (144 * x ^ 2 * (9 * x ^ 2 - 1)) ^ k *
        (_root_.bernoulli (2 * k) : ℂ) * Polynomial.aeval x (balancingPoly (2 * (n - 2 * k))) =
      6 * (n : ℂ) * x * Polynomial.aeval x (lucasBalancingPolyZ (2 * ((n : ℤ) - 1))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  have h1 := bernoulli_balancing_even_sum n x
  have hLHS : (∑ k ∈ range (n + 1), (n.choose k : ℂ) * (12 * x * s) ^ (n - k) *
        (_root_.bernoulli (n - k) : ℂ) * Polynomial.aeval x (balancingPoly (2 * k))) =
      ∑ m ∈ range (n + 1), (n.choose m : ℂ) * (12 * x * s) ^ m *
        (_root_.bernoulli m : ℂ) * Polynomial.aeval x (balancingPoly (2 * (n - m))) := by
    simp only [mul_assoc]
    rw [← coeff_two_mul_sub_even_sum (n := n) (fun m ↦ (12 * (x * s)) ^ m *
      ((_root_.bernoulli m : ℂ) * Polynomial.aeval x (balancingPoly (2 * (n - m)))))]
    exact sum_congr rfl fun k hk ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [hLHS, sum_range_split_even_one_bernoulli n (12 * x * s) (fun m ↦ Polynomial.aeval x
      (balancingPoly (2 * m))), show (12 * x * s) ^ 2 = 144 * x ^ 2 * (9 * x ^ 2 - 1) by
      calc (12 * x * s) ^ 2 = 144 * x ^ 2 * s ^ 2 := by ring
        _ = _ := by rw [hs]] at h1
  cases n with | zero => simp at h1 ⊢ | succ r =>
    rw [ite_eq_left (by omega : 1 ≤ r + 1), Nat.add_sub_cancel,
      show 2 * ((r + 1 : ℕ) : ℤ) - 2 = ((2 * r : ℕ) : ℤ) by omega, balancingPolyZ_natCast] at h1
    rw [show 2 * (((r + 1 : ℕ) : ℤ) - 1) = ((2 * r : ℕ) : ℤ) by omega]
    have h12 : (12 : ℂ) * x * s / 2 = 6 * x * s := by ring
    change _ = _ at h1
    linear_combination h1 + ((r + 1 : ℕ) : ℂ) * (Polynomial.aeval x) (balancingPoly (2 * r)) * h12

/-! ### Theorem 6, Corollary 7, and `x = -1/2` remark identities -/

private lemma bernoulliPoly_balancing_even_sum_zero {n : ℕ} {x : ℂ}
    (hs0 : Complex.sqrt (9 * x ^ 2 - 1) = 0) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (12 * x * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) *
        Polynomial.aeval x (balancingPoly (2 * k)) *
        Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      6 * (n : ℂ) * x *
        (18 * x ^ 2 - 1 + 6 * x * (2 * x - 1) * Complex.sqrt (9 * x ^ 2 - 1)) ^ ((n : ℤ) - 1) := by
  have hs := complex_sqrt_sq (9 * x ^ 2 - 1); rw [hs0, zero_pow two_ne_zero] at hs
  have hsq : (3 * x) ^ 2 = 1 := by linear_combination -hs
  rw [hs0, mul_zero, mul_zero, add_zero, show 18 * x ^ 2 - 1 = 1 by linear_combination 2 * hs.symm,
    one_zpow, mul_one, sum_eq_single n (fun k hk _ ↦ by
      simp [zero_pow (by have := mem_range.mp hk; omega : n - k ≠ 0)])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hnot)]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
    Polynomial.bernoulli_zero, map_one, mul_one, aeval_balancingPoly_of_sq_one hsq]
  cases n with | zero => simp | succ m =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ', pow_mul, hsq, one_pow, mul_one]
    push_cast; ring

/-- For all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^n \binom{n}{k} \bigl(12 x \sqrt{9x^2 - 1}\bigr)^{n-k} B_{2k}^*(x) B_{n-k}(x)
  = 6 n x \bigl(18x^2 - 1 + 6 x (2x - 1) \sqrt{9x^2 - 1}\bigr)^{n - 1}.
$$ -/
theorem bernoulliPoly_balancing_even_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (12 * x * Complex.sqrt (9 * x ^ 2 - 1)) ^ (n - k) *
        Polynomial.aeval x (balancingPoly (2 * k)) *
        Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      6 * (n : ℂ) * x *
        (18 * x ^ 2 - 1 + 6 * x * (2 * x - 1) * Complex.sqrt (9 * x ^ 2 - 1)) ^ ((n : ℤ) - 1) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1)
  by_cases hs0 : s = 0
  · exact bernoulliPoly_balancing_even_sum_zero hs0
  · set w : ℂ := 6 * x * s; set d : ℂ := 18 * x ^ 2 - 1 + 6 * x * (2 * x - 1) * s
    let b₂ := balancingEvenEGF x
    let BP2w := PowerSeries.rescale (2 * w) (PowerSeries.bernoulliPoly x)
    have hBP_eq : BP2w = PowerSeries.rescale (2 * w) (bernoulliPowerSeries ℂ) *
        PowerSeries.rescale (2 * w * x) (PowerSeries.exp ℂ) := by
      dsimp only [BP2w]; rw [PowerSeries.bernoulliPoly_eq_mul_exp, map_mul,
        PowerSeries.rescale_rescale, mul_comm x (2 * w)]
    have hps : PowerSeries.C (2 * s) * (b₂ * BP2w) = PowerSeries.C (2 * s) *
        (PowerSeries.C (6 * x) * PowerSeries.X * PowerSeries.rescale d (PowerSeries.exp ℂ)) := by
      have hd : (18 * x ^ 2 - 1) + (-w + 2 * w * x) = d := by dsimp [w, d]; ring
      calc PowerSeries.C (2 * s) * (b₂ * BP2w) = PowerSeries.C 2 * (PowerSeries.C s * b₂) * BP2w :=
            by rw [map_mul]; ring
        _ = PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) * (PowerSeries.rescale (-w)
              (PowerSeries.exp ℂ) * PowerSeries.rescale (2 * w * x) (PowerSeries.exp ℂ)) *
              (PowerSeries.rescale (2 * w) (bernoulliPowerSeries ℂ) * (PowerSeries.rescale (2 * w)
                (PowerSeries.exp ℂ) - 1)) := by
            dsimp only [b₂]; rw [C_sqrt_mul_balancingEvenEGF x, show 6 * x *
              Complex.sqrt (9 * x ^ 2 - 1) = w from rfl, hBP_eq, mul_left_comm (PowerSeries.C 2),
              two_mul_rescale_sinh w]; ring
        _ = PowerSeries.C (2 * w) * PowerSeries.X * PowerSeries.rescale d (PowerSeries.exp ℂ) := by
            rw [bernoulliPowerSeries_rescale_mul_exp_sub_one (2 * w),
              PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add, hd]; ring
        _ = _ := by rw [show 2 * w = 2 * s * (6 * x) by dsimp [w]; ring, map_mul]; ring
    have hcoeff := mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) (by
      simpa only [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff n) hps)
    have hmul_fact := congrArg ((Nat.factorial n : ℂ) * ·) hcoeff
    calc _ = (Nat.factorial n : ℂ) * PowerSeries.coeff n (b₂ * BP2w) := by
          rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          exact sum_congr rfl fun k hk ↦ by
            simp only [b₂, BP2w, coeff_balancingEvenEGF, PowerSeries.coeff_rescale,
              PowerSeries.coeff_bernoulliPoly, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
              Rat.cast_div, Rat.cast_one, Rat.cast_natCast, choose_cast_complex
                (mem_range_succ_iff.mp hk), show 2 * w = 12 * x * s by dsimp [w]; ring]
            field_simp [natFact_ne_zero k, natFact_ne_zero (n - k)]
      _ = _ := hmul_fact
      _ = _ := by cases n with | zero => simp | succ m =>
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_rescale, PowerSeries.coeff_exp, show (((m + 1 : ℕ) : ℤ) - 1) =
              (m : ℤ) by omega, zpow_natCast, Nat.factorial_succ]
          simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
            Rat.cast_one, Rat.cast_natCast]; push_cast; field_simp [natFact_ne_zero m]

/-- For all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} (3\sqrt{5})^{n-k} \bigl(2^{1-(n-k)} - 1\bigr) F_{4k} B_{n-k}
  = 3 n \Bigl(\frac{7}{2}\Bigr)^{n-1}.
$$ -/
theorem bernoulli_fib_four_mul_half_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (3 * √5) ^ (n - k) *
        ((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (Int.fib (4 * k) : ℝ) *
        (_root_.bernoulli (n - k) : ℝ) =
      3 * (n : ℝ) * (7 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
  apply Complex.ofReal_injective; push_cast
  have h := bernoulliPoly_balancing_even_sum n (1 / 2)
  rw [sqrt_nine_mul_half_sq_sub_one] at h
  calc _ = _ := sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [aeval_half_balancingPoly_two_mul, aeval_bernoulli_half_rat,
          show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega,
          show 12 * (1 / 2 : ℂ) * ((√5 : ℂ) / 2) = 3 * (√5 : ℂ) by ring]; ring
    _ = _ := h
    _ = _ := by rw [show 18 * (1 / 2 : ℂ) ^ 2 - 1 +
        6 * (1 / 2 : ℂ) * (2 * (1 / 2 : ℂ) - 1) * ((√5 : ℂ) / 2) = (7 / 2 : ℂ) by ring]; ring

/-- Specialization at $x = -1/2$: for all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} (-3\sqrt{5})^{n-k} F_{4k}
    \bigl((2^{1-(n-k)} - 1) B_{n-k} + (n - k)(-1)^{n-k} 2^{1-(n-k)}\bigr)
  = 3 n \Bigl(\frac{7 + 6\sqrt{5}}{2}\Bigr)^{n-1}.
$$ -/
theorem bernoulli_fib_four_mul_neg_half_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-3 * √5) ^ (n - k) * (Int.fib (4 * k) : ℝ) *
        (((2 : ℝ) ^ (1 - ((n : ℤ) - k)) - 1) * (_root_.bernoulli (n - k) : ℝ) +
          ((n - k : ℕ) : ℝ) * (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ (1 - ((n : ℤ) - k))) =
      3 * (n : ℝ) * ((7 + 6 * √5) / 2) ^ ((n : ℤ) - 1) := by
  apply Complex.ofReal_injective; push_cast
  have h := bernoulliPoly_balancing_even_sum n (-1 / 2)
  rw [show 9 * (-1 / 2 : ℂ) ^ 2 - 1 = 9 * (1 / 2 : ℂ) ^ 2 - 1 by ring,
    sqrt_nine_mul_half_sq_sub_one] at h
  have hneg_h := congrArg (fun z : ℂ ↦ -z) h; rw [← Finset.sum_neg_distrib] at hneg_h
  calc _ = _ := sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hB : Polynomial.aeval (-1 / 2 : ℂ) (balancingPoly (2 * k)) = -(Int.fib (4 * k) : ℂ) :=
          by rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, aeval_balancingPoly_neg,
            aeval_half_balancingPoly_two_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
        have hP : Polynomial.aeval (-1 / 2 : ℂ) (Polynomial.bernoulli (n - k)) =
            ((2 : ℂ) ^ (1 - ((n : ℤ) - k)) - 1) * (_root_.bernoulli (n - k) : ℂ) +
              ((n - k : ℕ) : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ (1 - ((n : ℤ) - k)) := by
          have hr := congrArg Complex.ofReal (aeval_bernoulli_neg_half_real (n - k))
          rw [show (-1 / 2 : ℝ) = ((-1 / 2 : ℚ) : ℝ) by norm_num, aeval_ratCast] at hr
          rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℚ) : ℂ) by norm_num, aeval_ratCast]
          push_cast at hr ⊢; simpa [show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega] using hr
        rw [hB, hP, show 12 * (-1 / 2 : ℂ) * ((√5 : ℂ) / 2) = -3 * (√5 : ℂ) by ring]; ring
    _ = _ := hneg_h
    _ = _ := by rw [show 18 * (-1 / 2 : ℂ) ^ 2 - 1 + 6 * (-1 / 2 : ℂ) *
        (2 * (-1 / 2 : ℂ) - 1) * ((√5 : ℂ) / 2) = (7 + 6 * (√5 : ℂ)) / 2 by ring]; ring

/-- Difference of the $x = -1/2$ and $x = 1/2$ specializations: for all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} (n - k) (3\sqrt{5})^{n-k} 2^{1-(n-k)} F_{4k}
  = 3 n \left(\Bigl(\frac{7 + 6\sqrt{5}}{2}\Bigr)^{n-1} - \Bigl(\frac{7}{2}\Bigr)^{n-1}\right).
$$ -/
theorem choose_sub_fib_four_mul_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * (3 * √5) ^ (n - k) *
        (2 : ℝ) ^ (1 - ((n : ℤ) - k)) * (Int.fib (4 * k) : ℝ) =
      3 * (n : ℝ) * (((7 + 6 * √5) / 2) ^ ((n : ℤ) - 1) - (7 / 2 : ℝ) ^ ((n : ℤ) - 1)) := by
  have hkill : ∀ m : ℕ, (-1 : ℝ) ^ m * ((2 : ℝ) ^ (1 - (m : ℤ)) - 1) * (_root_.bernoulli m : ℝ) =
      ((2 : ℝ) ^ (1 - (m : ℤ)) - 1) * (_root_.bernoulli m : ℝ) := fun m ↦ by
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, one_mul]
    · rcases eq_or_ne m 1 with rfl | hm1; · norm_num
      have hgt : 1 < m := by rcases Nat.eq_zero_or_pos m with rfl | _
                             · exact absurd Even.zero (Nat.not_even_iff_odd.mpr hm)
                             · omega
      simp [_root_.bernoulli_eq_zero_of_odd hm hgt]
  have hsplit : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (3 * √5) ^ (n - k) * ((2 : ℝ) ^ (1 -
        ((n : ℤ) - k)) - 1) * (Int.fib (4 * k) : ℝ) * (_root_.bernoulli (n - k) : ℝ)) +
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * (3 * √5) ^ (n - k) *
        (2 : ℝ) ^ (1 - ((n : ℤ) - k)) * (Int.fib (4 * k) : ℝ) =
      3 * (n : ℝ) * ((7 + 6 * √5) / 2) ^ ((n : ℤ) - 1) := by
    rw [← sum_add_distrib, ← bernoulli_fib_four_mul_neg_half_sum n]; exact sum_congr rfl fun k hk ↦
      by have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
         rw [show (-3 * √5 : ℝ) ^ (n - k) = (-1 : ℝ) ^ (n - k) * (3 * √5) ^ (n - k) by
           rw [← mul_pow]; ring_nf]
         have hkill_k := hkill (n - k)
         rw [show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega] at hkill_k
         have hsq : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by rw [← mul_pow]; norm_num
         linear_combination -(n.choose k : ℝ) * (3 * √5) ^ (n - k) * (Int.fib (4 * k) : ℝ) *
           hkill_k - (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * (3 * √5) ^ (n - k) *
             (2 : ℝ) ^ (1 - ((n : ℤ) - k)) * (Int.fib (4 * k) : ℝ) * hsq
  rw [bernoulli_fib_four_mul_half_sum n] at hsplit; linear_combination hsplit

/-- Reindexed form of the weighted $F_{4(n-k)}$ binomial sum: for all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^n \binom{n}{k} k \Bigl(\frac{3\sqrt{5}}{2}\Bigr)^k F_{4(n-k)}
  = \frac{3 n}{2^n} \bigl((7 + 6\sqrt{5})^{n-1} - 7^{n-1}\bigr).
$$ -/
theorem choose_mul_fib_four_mul_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (k : ℝ) * (3 * √5 / 2) ^ k *
        (Int.fib (4 * (n - k)) : ℝ) =
      3 * (n : ℝ) / (2 : ℝ) ^ n *
        ((7 + 6 * √5) ^ ((n : ℤ) - 1) - (7 : ℝ) ^ ((n : ℤ) - 1)) := by
  have hLHS : 2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (k : ℝ) * (3 * √5 / 2) ^ k *
      (Int.fib (4 * (n - k)) : ℝ) =
      3 * (n : ℝ) * (((7 + 6 * √5) / 2) ^ ((n : ℤ) - 1) - (7 / 2 : ℝ) ^ ((n : ℤ) - 1)) := by
    rw [Finset.mul_sum, ← sum_range_reflect (fun k ↦ 2 * ((n.choose k : ℝ) * (k : ℝ) *
        (3 * √5 / 2) ^ k * (Int.fib (4 * (n - k)) : ℝ))) (n + 1), ← choose_sub_fib_four_mul_sum n]
    exact sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.add_sub_cancel, Nat.choose_symm hkn, show (n : ℤ) - ((n - k : ℕ) : ℤ) = (k : ℤ) by
        omega, show (1 : ℤ) - ((n : ℤ) - k) = 1 - ((n - k : ℕ) : ℤ) by omega, show (2 : ℝ) ^
        (1 - ((n - k : ℕ) : ℤ)) = 2 / (2 : ℝ) ^ (n - k) by rw [zpow_sub₀ two_ne_zero, zpow_one,
          zpow_natCast], div_pow]; ring
  cases n with | zero => simp at hLHS ⊢ | succ m =>
    have hpow : ∀ a : ℝ, (a / 2) ^ (((m + 1 : ℕ) : ℤ) - 1) =
        2 * a ^ (((m + 1 : ℕ) : ℤ) - 1) / (2 : ℝ) ^ (m + 1) := fun a ↦ by
      simp only [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast, div_pow,
        pow_succ (2 : ℝ) m]; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
    rw [hpow (7 + 6 * √5), hpow 7] at hLHS; linear_combination (1 / 2 : ℝ) * hLHS

/-! ### Theorem 8, Remark 9 (Eq. (12)), and Corollary 10 -/

private lemma factorial_mul_coeff_mul_of_odd_zero (n : ℕ) (f g : PowerSeries ℂ)
    (hodd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) g = 0) :
    (Nat.factorial n : ℂ) * PowerSeries.coeff n (f * g) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) *
        ((Nat.factorial (2 * k) : ℂ) * PowerSeries.coeff (2 * k) g) *
        ((Nat.factorial (n - 2 * k) : ℂ) * PowerSeries.coeff (n - 2 * k) f) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]; dsimp only
  have h1 : (∑ x ∈ range (n + 1), (Nat.factorial n : ℂ) *
      (PowerSeries.coeff x f * PowerSeries.coeff (n - x) g)) = ∑ m ∈ range (n + 1),
      (Nat.factorial n : ℂ) * (PowerSeries.coeff (n - m) f * PowerSeries.coeff m g) := by
    rw [← sum_range_reflect (fun m ↦ (Nat.factorial n : ℂ) *
      (PowerSeries.coeff (n - m) f * PowerSeries.coeff m g)) (n + 1)]
    exact sum_congr rfl fun k hk ↦ by
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [h1, ← sum_filter_add_sum_filter_not (range (n + 1)) Even]
  have hodd_sum : (∑ m ∈ (range (n + 1)).filter (fun m ↦ ¬Even m),
      (Nat.factorial n : ℂ) * (PowerSeries.coeff (n - m) f * PowerSeries.coeff m g)) = 0 :=
    sum_eq_zero fun m hm ↦ by
      rcases Nat.not_even_iff_odd.mp (mem_filter.mp hm).2 with ⟨k, rfl⟩
      rw [hodd k, mul_zero, mul_zero]
  rw [hodd_sum, add_zero]; exact sum_bij (fun m _ ↦ m / 2)
    (fun _ hm ↦ mem_range.mpr (by have := mem_range.mp (mem_filter.mp hm).1; omega))
    (fun _ hm₁ _ hm₂ _ ↦ by
      rcases (mem_filter.mp hm₁).2 with ⟨_, rfl⟩
      rcases (mem_filter.mp hm₂).2 with ⟨_, rfl⟩; omega)
    (fun k hk ↦ ⟨2 * k, mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hk; omega),
      even_two_mul k⟩, by omega⟩)
    (fun _ hm ↦ by
      rcases mem_filter.mp hm with ⟨hmr, k, rfl⟩
      have h2k : 2 * k ≤ n := by rw [mem_range] at hmr; omega
      rw [show k + k = 2 * k by omega, show 2 * k / 2 = k by omega, choose_cast_complex h2k]
      field_simp [natFact_ne_zero (2 * k), natFact_ne_zero (n - 2 * k)])

private lemma coeff_rescale_neg_X_mul_rescaledBernoulli_two_mul (w : ℂ) (k : ℕ) :
    PowerSeries.coeff (2 * k)
        (PowerSeries.rescale w (-PowerSeries.X * PowerSeries.rescaledBernoulli ℂ)) =
      ((4 : ℂ) ^ k - 1) * (4 * w ^ 2) ^ k * (_root_.bernoulli (2 * k) : ℂ) /
        (Nat.factorial (2 * k) : ℂ) := by
  rw [PowerSeries.coeff_rescale]; cases k with | zero => simp | succ r =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, neg_mul, map_neg,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescaledBernoulli_two_mul_add_one]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    have hw : w ^ (2 * (r + 1)) * (4 : ℂ) ^ (r + 1) = (4 * w ^ 2) ^ (r + 1) := by
      rw [pow_mul, mul_comm (4 : ℂ) (w ^ 2), mul_pow]
    rw [show (2 * r + 1) + 1 = 2 * (r + 1) by omega,
      show (16 : ℂ) ^ (r + 1) = (4 : ℂ) ^ (r + 1) * (4 : ℂ) ^ (r + 1) by rw [← mul_pow]; norm_num]
    linear_combination -(_root_.bernoulli (2 * (r + 1)) : ℂ) * ((4 : ℂ) ^ (r + 1) - 1) /
      (Nat.factorial (2 * (r + 1)) : ℂ) * hw

private lemma coeff_rescale_neg_X_mul_rescaledBernoulli_odd (w : ℂ) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (PowerSeries.rescale w
      (-PowerSeries.X * PowerSeries.rescaledBernoulli ℂ)) = 0 := by
  rw [PowerSeries.coeff_rescale, neg_mul, map_neg, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_rescaledBernoulli_two_mul, neg_zero, mul_zero]

private lemma cosh_mul_neg_X_mul_rescaledBernoulli :
    PowerSeries.cosh ℂ * (-PowerSeries.X * PowerSeries.rescaledBernoulli ℂ) =
      PowerSeries.X * PowerSeries.sinh ℂ := by
  rw [mul_left_comm, PowerSeries.cosh_mul_rescaledBernoulli]; ring

/-- For all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1) \bigl(144 x^2 (9x^2 - 1)\bigr)^k
    B_{2k} C_{2(n - 2k)}(x)
  = 6 n x (9x^2 - 1) B_{2(n - 1)}^*(x).
$$ -/
theorem bernoulli_two_mul_lucasBalancing_even_sum (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * ((4 : ℂ) ^ k - 1) *
        (144 * x ^ 2 * (9 * x ^ 2 - 1)) ^ k * (_root_.bernoulli (2 * k) : ℂ) *
        Polynomial.aeval x (lucasBalancingPoly (2 * (n - 2 * k))) =
      6 * (n : ℂ) * x * (9 * x ^ 2 - 1) *
        Polynomial.aeval x (balancingPolyZ (2 * ((n : ℤ) - 1))) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); set w : ℂ := 6 * x * s
  have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  let c₂ := lucasBalancingEvenEGF x; let b₂ := balancingEvenEGF x
  let R := PowerSeries.rescale w (-PowerSeries.X * PowerSeries.rescaledBernoulli ℂ)
  have hps : c₂ * R = PowerSeries.C (6 * x * (9 * x ^ 2 - 1)) * PowerSeries.X * b₂ := by
    have hws : PowerSeries.C w * PowerSeries.C s = PowerSeries.C (6 * x * (9 * x ^ 2 - 1)) := by
      rw [← map_mul]; congr 1; calc w * s = 6 * x * s ^ 2 := by dsimp [w]; ring
        _ = _ := by rw [hs]
    calc c₂ * R = PowerSeries.C w * PowerSeries.X * (PowerSeries.rescale (18 * x ^ 2 - 1)
            (PowerSeries.exp ℂ) * PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1))
            (PowerSeries.sinh ℂ)) := by
          dsimp only [c₂, R]; rw [lucasBalancingEvenEGF_eq x, show 6 * x * s = w from rfl,
            mul_assoc, ← map_mul, cosh_mul_neg_X_mul_rescaledBernoulli, map_mul,
            powerSeries_rescale_X]; ring
      _ = PowerSeries.C w * PowerSeries.X * (PowerSeries.C s * b₂) := by
          rw [← C_sqrt_mul_balancingEvenEGF x]
      _ = _ := by rw [mul_assoc (PowerSeries.C w), mul_left_comm PowerSeries.X,
          ← mul_assoc (PowerSeries.C w), hws]; ring
  have hcoeff := congrArg (fun f ↦ (Nat.factorial n : ℂ) * PowerSeries.coeff n f) hps
  rw [factorial_mul_coeff_mul_of_odd_zero n c₂ R
    (coeff_rescale_neg_X_mul_rescaledBernoulli_odd w)] at hcoeff
  calc _ = ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) *
        ((Nat.factorial (2 * k) : ℂ) * PowerSeries.coeff (2 * k) R) *
        ((Nat.factorial (n - 2 * k) : ℂ) * PowerSeries.coeff (n - 2 * k) c₂) :=
        sum_congr rfl fun k _ ↦ by
          rw [coeff_rescale_neg_X_mul_rescaledBernoulli_two_mul, coeff_lucasBalancingEvenEGF,
            show 4 * w ^ 2 = 144 * x ^ 2 * (9 * x ^ 2 - 1) by
              calc 4 * w ^ 2 = 144 * x ^ 2 * s ^ 2 := by dsimp [w]; ring
                _ = _ := by rw [hs]]
          field_simp [natFact_ne_zero (2 * k), natFact_ne_zero (n - 2 * k)]
    _ = _ := hcoeff
    _ = _ := by cases n with | zero => simp | succ m =>
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          coeff_balancingEvenEGF, show 2 * (((m + 1 : ℕ) : ℤ) - 1) = ((2 * m : ℕ) : ℤ) by omega,
          balancingPolyZ_natCast, Nat.factorial_succ]; push_cast; field_simp [natFact_ne_zero m]

/-- Companion-difference form of the even-index Bernoulli–balancing identity: for all
$n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \bigl(144 x^2 (9x^2 - 1)\bigr)^k B_{2k}
    B_{2(n-2k)}^*(x)
  = 2 n \bigl(C_{2n - 1}(x) - (9x^2 - 1) B_{2(n - 1)}^*(x)\bigr).
$$ -/
theorem bernoulli_two_mul_balancing_even_sum_eq_diff (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * (144 * x ^ 2 * (9 * x ^ 2 - 1)) ^ k *
        (_root_.bernoulli (2 * k) : ℂ) * Polynomial.aeval x (balancingPoly (2 * (n - 2 * k))) =
      2 * (n : ℂ) * (Polynomial.aeval x (lucasBalancingPolyZ (2 * (n : ℤ) - 1)) -
        (9 * x ^ 2 - 1) * Polynomial.aeval x (balancingPolyZ (2 * ((n : ℤ) - 1)))) := by
  rw [bernoulli_two_mul_balancing_even_sum]; cases n with | zero => simp | succ m =>
    have hC := aeval_lucasBalancingPolyZ_eq_mul_add x (2 * ((m + 1 : ℕ) : ℤ) - 1)
    rw [show 2 * ((m + 1 : ℕ) : ℤ) - 1 - 1 = 2 * (((m + 1 : ℕ) : ℤ) - 1) by omega] at hC
    rw [hC]; ring

/-- Companion-difference form of the even-index Bernoulli–Lucas-balancing identity: for all
$n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1) \bigl(144 x^2 (9x^2 - 1)\bigr)^k
    B_{2k} C_{2(n - 2k)}(x)
  = 2 n (9x^2 - 1) \bigl(B_{2n - 1}^*(x) - C_{2(n - 1)}(x)\bigr).
$$ -/
theorem bernoulli_two_mul_lucasBalancing_even_sum_eq_diff (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * ((4 : ℂ) ^ k - 1) *
        (144 * x ^ 2 * (9 * x ^ 2 - 1)) ^ k * (_root_.bernoulli (2 * k) : ℂ) *
        Polynomial.aeval x (lucasBalancingPoly (2 * (n - 2 * k))) =
      2 * (n : ℂ) * (9 * x ^ 2 - 1) * (Polynomial.aeval x (balancingPolyZ (2 * (n : ℤ) - 1)) -
        Polynomial.aeval x (lucasBalancingPolyZ (2 * ((n : ℤ) - 1)))) := by
  rw [bernoulli_two_mul_lucasBalancing_even_sum]; cases n with | zero => simp | succ m =>
    have hC := aeval_lucasBalancingPolyZ_eq_sub x (2 * (((m + 1 : ℕ) : ℤ) - 1))
    rw [show 2 * (((m + 1 : ℕ) : ℤ) - 1) + 1 = 2 * ((m + 1 : ℕ) : ℤ) - 1 by omega] at hC
    rw [hC]; ring

private lemma even_lucas_param_sq (m : ℕ) :
    36 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 4 = 5 * (Int.fib (2 * (m : ℤ)) : ℂ) ^ 2 := by
  have hsq : (Int.lucas (2 * (m : ℤ)) : ℂ) ^ 2 - 4 = 5 * (Int.fib (2 * (m : ℤ)) : ℂ) ^ 2 := by
    exact_mod_cast lucas_two_mul_sq_sub_four m
  linear_combination hsq

private lemma odd_lucas_param_sq (m : ℕ) :
    36 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 4 =
      -(5 * (Int.fib (2 * (m : ℤ) + 1) : ℂ) ^ 2) := by
  have hsq : (Int.lucas (2 * (m : ℤ) + 1) : ℂ) ^ 2 + 4 =
      5 * (Int.fib (2 * (m : ℤ) + 1) : ℂ) ^ 2 := by
    exact_mod_cast lucas_two_mul_add_one_sq_add_four m
  rw [mul_pow, div_pow, Complex.I_sq]; linear_combination -hsq

private lemma cor4_twenty_mul (a : ℂ) (k : ℕ) :
    ((4 : ℂ) ^ k - 1) * (5 * a ^ 2) ^ k = ((20 : ℂ) ^ k - 5 ^ k) * a ^ (2 * k) := by
  rw [mul_pow, ← pow_mul a 2 k, mul_comm 2 k, sub_mul, one_mul, ← mul_assoc, ← mul_pow,
    show (4 : ℂ) * 5 = 20 by norm_num]; ring

/-- For all $n \in \mathbb{N}$ and $j \ge 1$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (20^k - 5^k) F_{2j}^{2k} B_{2k} L_{2j(n-2k)}
  = \frac{5 n}{2} F_{2j} F_{2j(n - 1)}.
$$ -/
theorem bernoulli_two_mul_lucas_two_mul_sum (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * ((20 : ℚ) ^ k - 5 ^ k) *
        (Int.fib (2 * j) : ℚ) ^ (2 * k) * _root_.bernoulli (2 * k) *
        (Int.lucas (2 * j * (n - 2 * k)) : ℚ) =
      5 * (n : ℚ) / 2 * (Int.fib (2 * j) : ℚ) * (Int.fib (2 * j * ((n : ℤ) - 1)) : ℚ) := by
  apply Rat.cast_injective (α := ℂ); push_cast
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by omega]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hf_ne : (Int.fib (2 * (m : ℤ)) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
    have hsq := even_lucas_param_sq m
    have h := congrArg (2 * ·)
      (bernoulli_two_mul_lucasBalancing_even_sum n ((Int.lucas (2 * m) : ℂ) / 6))
    rw [Finset.mul_sum] at h
    have hfac : 144 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 *
        (9 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 1) = 5 * (Int.fib (2 * (2 * m : ℤ)) : ℂ) ^ 2 := by
      rw [fib_two_mul_cast (2 * (m : ℤ))]
      linear_combination (Int.lucas (2 * (m : ℤ)) : ℂ) ^ 2 * hsq
    calc _ = _ := sum_congr rfl fun k hk ↦ by
          have hkn : 2 * k ≤ n := by have := mem_range.mp hk; omega
          rw [hfac, ← lucasBalancingPolyZ_natCast, aeval_lucas_two_mul_div_six_lucasBalancingPolyZ,
            show 2 * (m : ℤ) * ((2 * (n - 2 * k) : ℕ) : ℤ) =
              2 * (2 * (m : ℤ)) * ((n : ℤ) - 2 * k) by push_cast [hkn]; ring]
          linear_combination -(n.choose (2 * k) : ℂ) * (_root_.bernoulli (2 * k) : ℂ) *
            (Int.lucas (2 * (2 * m : ℤ) * ((n : ℤ) - 2 * k)) : ℂ) *
            cor4_twenty_mul (Int.fib (2 * (2 * m : ℤ)) : ℂ) k
      _ = _ := h
      _ = _ := by rw [aeval_lucas_two_mul_div_six_balancingPolyZ m hm,
          show 2 * (m : ℤ) * (2 * ((n : ℤ) - 1)) = 2 * (2 * (m : ℤ)) * ((n : ℤ) - 1) by ring,
          show 9 * ((Int.lucas (2 * m) : ℂ) / 6) ^ 2 - 1 =
            5 * (Int.fib (2 * (m : ℤ)) : ℂ) ^ 2 / 4 by linear_combination (1 / 4 : ℂ) * hsq,
          ← (fib_two_mul_cast (2 * (m : ℤ))).symm]; field_simp [hf_ne]; ring
  · have hf_ne : (Int.fib (2 * (m : ℤ) + 1) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
    have hsq := odd_lucas_param_sq m
    have h := congrArg (2 * ·)
      (bernoulli_two_mul_lucasBalancing_even_sum n (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)))
    rw [Finset.mul_sum] at h
    have hfac : 144 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 *
        (9 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 1) =
        5 * (Int.fib (2 * (2 * (m : ℤ) + 1)) : ℂ) ^ 2 := by
      rw [fib_two_mul_cast (2 * (m : ℤ) + 1)]
      have hIsq : (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 =
          -(Int.lucas (2 * m + 1) : ℂ) ^ 2 / 36 := by rw [mul_pow, div_pow, Complex.I_sq]; ring
      rw [hIsq] at hsq ⊢; linear_combination -(Int.lucas (2 * (m : ℤ) + 1) : ℂ) ^ 2 * hsq
    apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    calc _ = _ := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun k hk ↦ by
            have hkn : 2 * k ≤ n := by have := mem_range.mp hk; omega
            rw [hfac, ← lucasBalancingPolyZ_natCast,
              aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ,
              show (2 * (m : ℤ) + 1) * ((2 * (n - 2 * k) : ℕ) : ℤ) =
                2 * (2 * (m : ℤ) + 1) * ((n : ℤ) - 2 * k) by push_cast [hkn]; ring]
            have hIn : (Complex.I : ℂ) ^ ((2 * (n - 2 * k) : ℕ) : ℤ) = (-1 : ℂ) ^ n := by
              rw [zpow_natCast, pow_mul, Complex.I_sq]
              conv_rhs => rw [show n = (n - 2 * k) + 2 * k by omega, pow_add, pow_mul,
                neg_one_sq, one_pow, mul_one]
            rw [hIn]; push_cast
            linear_combination -(-1 : ℂ) ^ n * (n.choose (2 * k) : ℂ) *
              (_root_.bernoulli (2 * k) : ℂ) *
              (Int.lucas (2 * (2 * (m : ℤ) + 1) * ((n : ℤ) - 2 * k)) : ℂ) *
              cor4_twenty_mul (Int.fib (2 * (2 * (m : ℤ) + 1)) : ℂ) k
      _ = _ := h
      _ = _ := by
          rw [aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ,
            show (2 * (m : ℤ) + 1) * (2 * ((n : ℤ) - 1)) =
              2 * (2 * (m : ℤ) + 1) * ((n : ℤ) - 1) by ring,
            show 9 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) ^ 2 - 1 = -(5 *
              (Int.fib (2 * (m : ℤ) + 1) : ℂ) ^ 2 / 4) by linear_combination (1 / 4 : ℂ) * hsq,
            show 2 * ((n : ℤ) - 1) - 1 = 2 * (n : ℤ) - 3 by omega, zpow_sub₀ Complex.I_ne_zero,
            zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp [sq], zpow_natCast,
            show (Complex.I : ℂ) ^ (3 : ℤ) = -Complex.I by simp [pow_three]]
          have hdup := (fib_two_mul_cast (2 * (m : ℤ) + 1)).symm
          push_cast at hf_ne hdup ⊢; rw [← hdup]; field_simp [hf_ne, Complex.I_ne_zero]; ring

/-- For all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1) 5^k B_{2k} L_{2(n - 2k)}
  = \frac{5 n}{2} F_{2(n - 1)}.
$$ -/
theorem bernoulli_two_mul_lucas_two_mul_sum_one (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * ((4 : ℚ) ^ k - 1) * (5 : ℚ) ^ k *
        _root_.bernoulli (2 * k) * (Int.lucas (2 * (n - 2 * k)) : ℚ) =
      5 * (n : ℚ) / 2 * (Int.fib (2 * ((n : ℤ) - 1)) : ℚ) := by
  have h := bernoulli_two_mul_lucas_two_mul_sum n (j := 1) le_rfl
  simp only [Nat.cast_one, mul_one, show (2 : ℤ) * 1 = 2 by norm_num, Int.fib_two,
    Int.cast_one, one_pow, mul_one] at h
  rw [← h]; exact sum_congr rfl fun k _ ↦ by
    rw [show (20 : ℚ) ^ k - 5 ^ k = ((4 : ℚ) ^ k - 1) * (5 : ℚ) ^ k by
      rw [sub_mul, ← mul_pow]; norm_num]; ring

/-- For all $n \in \mathbb{N}$,
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1) 45^k B_{2k} L_{4(n - 2k)}
  = \frac{15 n}{2} F_{4(n - 1)}.
$$ -/
theorem bernoulli_two_mul_lucas_four_mul_sum_two (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * ((4 : ℚ) ^ k - 1) * (45 : ℚ) ^ k *
        _root_.bernoulli (2 * k) * (Int.lucas (4 * (n - 2 * k)) : ℚ) =
      15 * (n : ℚ) / 2 * (Int.fib (4 * ((n : ℤ) - 1)) : ℚ) := by
  have h := bernoulli_two_mul_lucas_two_mul_sum n (j := 2) (by decide)
  have hf4 : (Int.fib 4 : ℚ) = 3 := by decide
  simp only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num, hf4] at h
  have h45 : ∀ k : ℕ, ((20 : ℚ) ^ k - 5 ^ k) * (3 : ℚ) ^ (2 * k) =
      ((4 : ℚ) ^ k - 1) * (45 : ℚ) ^ k := fun k ↦ by
    rw [pow_mul (3 : ℚ) 2 k, show (3 : ℚ) ^ 2 = 9 by norm_num, sub_mul, ← mul_pow, ← mul_pow,
      sub_mul, ← mul_pow]; norm_num
  rw [show 15 * (n : ℚ) / 2 * (Int.fib (4 * ((n : ℤ) - 1)) : ℚ) =
    5 * (n : ℚ) / 2 * 3 * (Int.fib (4 * ((n : ℤ) - 1)) : ℚ) by ring, ← h]
  exact sum_congr rfl fun k _ ↦ by rw [mul_assoc _ ((4 : ℚ) ^ k - 1), ← h45 k]; ring

/-! ### Theorem 11 and Corollary 12 -/

private lemma C_sqrt_mul_rescale_balancingEGF (x : ℂ) :
    PowerSeries.C (Complex.sqrt (9 * x ^ 2 - 1)) * PowerSeries.rescale (6 * x) (balancingEGF x) =
      PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.sinh ℂ) := by
  simpa only [map_mul, rescale_C, PowerSeries.rescale_rescale, show 3 * x * (6 * x) = 18 * x ^ 2
    by ring, mul_comm (Complex.sqrt (9 * x ^ 2 - 1)) (6 * x)] using
    congrArg (PowerSeries.rescale (6 * x)) (C_sqrt_mul_balancingEGF x)

private lemma rescale_lucasBalancingEGF (x : ℂ) :
    PowerSeries.rescale (6 * x) (lucasBalancingEGF x) =
      PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (6 * x * Complex.sqrt (9 * x ^ 2 - 1)) (PowerSeries.cosh ℂ) := by
  simpa only [map_mul, PowerSeries.rescale_rescale, show 3 * x * (6 * x) = 18 * x ^ 2 by ring,
    mul_comm (Complex.sqrt (9 * x ^ 2 - 1)) (6 * x)] using
    congrArg (PowerSeries.rescale (6 * x)) (lucasBalancingEGF_eq x)

private lemma exp_mul_rescale_exp18 (x : ℂ) :
    PowerSeries.exp ℂ * PowerSeries.rescale (18 * x ^ 2 - 1) (PowerSeries.exp ℂ) =
      PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) := by
  have h := PowerSeries.exp_mul_exp_eq_exp_add (1 : ℂ) (18 * x ^ 2 - 1)
  rwa [PowerSeries.rescale_one, RingHom.id_apply, show 1 + (18 * x ^ 2 - 1) = 18 * x ^ 2 by ring]
    at h

private lemma factorial_mul_coeff_exp_mul (m : ℕ) (f : PowerSeries ℂ) :
    (Nat.factorial m : ℂ) * PowerSeries.coeff m (PowerSeries.exp ℂ * f) =
      ∑ k ∈ range (m + 1), (m.choose k : ℂ) * ((Nat.factorial k : ℂ) * PowerSeries.coeff k f) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]; dsimp only
  rw [← sum_range_reflect (fun k ↦ (m.choose k : ℂ) * ((Nat.factorial k : ℂ) *
    PowerSeries.coeff k f)) (m + 1)]
  exact sum_congr rfl fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.choose_symm hkm, PowerSeries.coeff_exp, choose_cast_complex hkm]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]; field_simp [natFact_ne_zero k, natFact_ne_zero (m - k)]

private lemma sum_range_mul_two_add_one (m : ℕ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (2 * (k : ℂ) + 1) = ((m : ℂ) + 1) * (2 : ℂ) ^ m := by
  have h2 : ∑ k ∈ range (m + 1), (m.choose k : ℂ) = (2 : ℂ) ^ m := by
    simpa [one_add_one_eq_two] using (add_pow (1 : ℂ) 1 m).symm
  have href : ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (k : ℂ) =
      ∑ k ∈ range (m + 1), (m.choose k : ℂ) * ((m - k : ℕ) : ℂ) := by
    rw [← sum_range_reflect (fun k ↦ (m.choose k : ℂ) * (k : ℂ)) (m + 1)]; exact sum_congr rfl
      fun k hk ↦ by rw [Nat.add_sub_cancel, Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  have hdouble : 2 * ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (k : ℂ) = (m : ℂ) * (2 : ℂ) ^ m := by
    rw [two_mul]; conv_lhs => rhs; rw [href]
    rw [← sum_add_distrib, show (∑ k ∈ range (m + 1), ((m.choose k : ℂ) * (k : ℂ) +
      (m.choose k : ℂ) * ((m - k : ℕ) : ℂ))) = ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (m : ℂ)
      from sum_congr rfl fun k hk ↦ by rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le
        (Nat.lt_succ_iff.mp (mem_range.mp hk))], ← Finset.sum_mul, h2, mul_comm]
  rw [show (∑ k ∈ range (m + 1), (m.choose k : ℂ) * (2 * (k : ℂ) + 1)) = 2 * (∑ k ∈ range (m + 1),
    (m.choose k : ℂ) * (k : ℂ)) + ∑ k ∈ range (m + 1), (m.choose k : ℂ) by
      rw [Finset.mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
    hdouble, h2]; ring

private lemma exp_mul_balancingOddEGF_sub (x : ℂ) :
    PowerSeries.exp ℂ * balancingOddEGF x -
        PowerSeries.C (3 * x) * PowerSeries.rescale (6 * x) (balancingEGF x) =
      PowerSeries.rescale (6 * x) (lucasBalancingEGF x) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); by_cases hs0 : s = 0
  · have hsq : (3 * x) ^ 2 = 1 := by
      have hs := complex_sqrt_sq (9 * x ^ 2 - 1); change s ^ 2 = _ at hs
      rw [hs0, zero_pow two_ne_zero] at hs; linear_combination -hs
    ext m; apply mul_left_cancel₀ (natFact_ne_zero m)
    rw [map_sub, mul_sub, factorial_mul_coeff_exp_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, coeff_balancingEGF, PowerSeries.coeff_rescale,
      coeff_lucasBalancingEGF, aeval_balancingPoly_of_sq_one hsq,
      aeval_lucasBalancingPoly_of_sq_one hsq]
    have hsum : (∑ k ∈ range (m + 1), (m.choose k : ℂ) * ((Nat.factorial k : ℂ) *
        PowerSeries.coeff k (balancingOddEGF x))) = ((m : ℂ) + 1) * (2 : ℂ) ^ m := by
      rw [← sum_range_mul_two_add_one m]; exact sum_congr rfl fun k _ ↦ by
        rw [coeff_balancingOddEGF, aeval_balancingPoly_of_sq_one hsq, show 2 * k + 1 - 1 = 2 * k
          by omega, pow_mul, hsq, one_pow, mul_one]; push_cast; field_simp [natFact_ne_zero k]
    have h6 : (6 * x) ^ m = (2 : ℂ) ^ m * (3 * x) ^ m := by rw [← mul_pow]; congr 1; ring
    have hrhs : (Nat.factorial m : ℂ) * ((6 * x) ^ m * ((3 * x) ^ m / (Nat.factorial m : ℂ))) =
        (2 : ℂ) ^ m := by rw [h6]; field_simp [natFact_ne_zero m]; rw [← pow_mul, mul_comm m 2,
      pow_mul, hsq, one_pow]
    rw [hsum, hrhs]; cases m with | zero => simp | succ r =>
      have hpow : (3 * x) * (3 * x) ^ (r + 1) * (3 * x) ^ r = ((3 * x) ^ 2) ^ (r + 1) := by
        rw [← pow_mul]; ring_nf
      rw [hsq, one_pow] at hpow; rw [Nat.add_sub_cancel, h6]
      field_simp [natFact_ne_zero (r + 1)]; push_cast; linear_combination -((r : ℂ) + 1) * hpow
  · ext n; apply mul_left_cancel₀ hs0
    have hps : PowerSeries.C s * (PowerSeries.exp ℂ * balancingOddEGF x -
        PowerSeries.C (3 * x) * PowerSeries.rescale (6 * x) (balancingEGF x)) =
        PowerSeries.C s * PowerSeries.rescale (6 * x) (lucasBalancingEGF x) := by
      rw [mul_sub, mul_left_comm (PowerSeries.C s) (PowerSeries.exp ℂ),
        mul_left_comm (PowerSeries.C s) (PowerSeries.C (3 * x)), C_sqrt_mul_balancingOddEGF x,
        C_sqrt_mul_rescale_balancingEGF x, ← mul_assoc (PowerSeries.exp ℂ),
        exp_mul_rescale_exp18 x, rescale_lucasBalancingEGF x]; ring
    simpa only [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff n) hps

private lemma exp_mul_lucasBalancingOddEGF_sub (x : ℂ) :
    PowerSeries.exp ℂ * lucasBalancingOddEGF x -
        PowerSeries.C (3 * x) * PowerSeries.rescale (6 * x) (lucasBalancingEGF x) =
      PowerSeries.C (9 * x ^ 2 - 1) * PowerSeries.rescale (6 * x) (balancingEGF x) := by
  set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
  calc _ = PowerSeries.C s * (PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (6 * x * s) (PowerSeries.sinh ℂ)) := by
        rw [lucasBalancingOddEGF_eq x, ← mul_assoc, exp_mul_rescale_exp18 x,
          rescale_lucasBalancingEGF x]; ring
    _ = PowerSeries.C s * (PowerSeries.C s * PowerSeries.rescale (6 * x) (balancingEGF x)) := by
        rw [← C_sqrt_mul_rescale_balancingEGF x]
    _ = _ := by rw [← mul_assoc, ← map_mul, ← sq, hs]

private lemma aeval_balancingPoly_zero_two_mul_add_one (k : ℕ) :
    Polynomial.aeval (0 : ℂ) (balancingPoly (2 * k + 1)) = (-1 : ℂ) ^ k := by
  induction k with | zero => simp | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, balancingPoly_add_two, map_sub,
      map_mul, map_mul, map_ofNat, Polynomial.aeval_X, mul_zero, zero_mul, zero_sub, ih,
      pow_succ]; ring

private lemma aeval_lucasBalancingPoly_zero_two_mul_add_one (k : ℕ) :
    Polynomial.aeval (0 : ℂ) (lucasBalancingPoly (2 * k + 1)) = 0 := by
  induction k with | zero => simp | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, lucasBalancingPoly_add_two, map_sub,
      map_mul, map_mul, map_ofNat, Polynomial.aeval_X, mul_zero, zero_mul, zero_sub, ih, neg_zero]

private lemma factorial_mul_coeff_X_mul_sub (x : ℂ) (m : ℕ) (oddEGF evenEGF : PowerSeries ℂ) :
    (Nat.factorial (m + 1) : ℂ) * PowerSeries.coeff (m + 1)
        (PowerSeries.C (6 * x) * PowerSeries.X * (PowerSeries.exp ℂ * oddEGF -
          PowerSeries.C (3 * x) * PowerSeries.rescale (6 * x) evenEGF)) =
      (6 * x) * (((m + 1 : ℕ) : ℂ) * (∑ k ∈ range (m + 1), (m.choose k : ℂ) *
            ((Nat.factorial k : ℂ) * PowerSeries.coeff k oddEGF)) - 3 * ((m + 1 : ℕ) : ℂ) * x *
          (6 * x) ^ m * ((Nat.factorial m : ℂ) * PowerSeries.coeff m evenEGF)) := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, Nat.factorial_succ]; push_cast
  rw [show ((m : ℂ) + 1) * (Nat.factorial m : ℂ) * (6 * x * (PowerSeries.coeff m
      (PowerSeries.exp ℂ * oddEGF) - 3 * x * ((6 * x) ^ m * PowerSeries.coeff m evenEGF))) =
    (6 * x) * (((m : ℂ) + 1) * ((Nat.factorial m : ℂ) * PowerSeries.coeff m (PowerSeries.exp ℂ *
      oddEGF)) - 3 * ((m : ℂ) + 1) * x * (6 * x) ^ m * ((Nat.factorial m : ℂ) *
      PowerSeries.coeff m evenEGF)) by ring, factorial_mul_coeff_exp_mul]

private lemma thm4_lhs_rescale_sum (m : ℕ) (x : ℂ) (e f : PowerSeries ℂ) (g h : ℕ → ℂ)
    (he : ∀ k : ℕ, PowerSeries.coeff (2 * k) e =
      (6 * x) ^ (2 * k) * g k / (Nat.factorial (2 * k) : ℂ))
    (hf : ∀ k : ℕ, PowerSeries.coeff k f = h k / (Nat.factorial k : ℂ)) :
    (6 * x) * ((6 * x) ^ m * ∑ k ∈ range ((m + 1) / 2 + 1),
        ((m + 1).choose (2 * k) : ℂ) * g k * h (m + 1 - 2 * k)) =
      ∑ k ∈ range ((m + 1) / 2 + 1), ((m + 1).choose (2 * k) : ℂ) * ((Nat.factorial (2 * k) : ℂ) *
        PowerSeries.coeff (2 * k) e) * ((Nat.factorial (m + 1 - 2 * k) : ℂ) *
        PowerSeries.coeff (m + 1 - 2 * k) (PowerSeries.rescale (6 * x) f)) := by
  rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun k hk ↦ by
    have hkm : 2 * k ≤ m + 1 := by have := mem_range.mp hk; omega
    rw [he, PowerSeries.coeff_rescale, hf]
    have hpow : (6 * x) ^ (2 * k) * (6 * x) ^ (m + 1 - 2 * k) = 6 * x * (6 * x) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hkm, pow_succ']
    field_simp [natFact_ne_zero (2 * k), natFact_ne_zero (m + 1 - 2 * k)]
    linear_combination -((m + 1).choose (2 * k) : ℂ) * g k * h (m + 1 - 2 * k) * hpow

private lemma thm4_rhs_eval (m : ℕ) (x : ℂ) (oddEGF evenEGF : PowerSeries ℂ) (g : ℕ → ℂ)
    (ho : ∀ k : ℕ, PowerSeries.coeff k oddEGF = g (2 * k + 1) / (Nat.factorial k : ℂ))
    (he : ∀ k : ℕ, PowerSeries.coeff k evenEGF = g k / (Nat.factorial k : ℂ)) :
    (6 * x) * (((m + 1 : ℕ) : ℂ) * (∑ k ∈ range (m + 1), (m.choose k : ℂ) *
          ((Nat.factorial k : ℂ) * PowerSeries.coeff k oddEGF)) -
        3 * ((m + 1 : ℕ) : ℂ) * x * (6 * x) ^ m * ((Nat.factorial m : ℂ) *
          PowerSeries.coeff m evenEGF)) = (6 * x) * (((m + 1 : ℕ) : ℂ) *
      (∑ k ∈ range (m + 1), (m.choose k : ℂ) * g (2 * k + 1)) - 3 * ((m + 1 : ℕ) : ℂ) * x *
        (6 * x) ^ m * g m) := by
  congr 1; simp_rw [ho, he]; congr 1
  · congr 1; exact sum_congr rfl fun k _ ↦ by field_simp [natFact_ne_zero k]
  · field_simp [natFact_ne_zero m]

/-- For all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  (6x)^{n-1} \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (36x^2 - 4)^k B_{2k} B_{n-2k}^*(x)
  = n \sum_{k=0}^{n-1} \binom{n-1}{k} B_{2k+1}^*(x) - 3 n x (6x)^{n-1} B_{n-1}^*(x).
$$ -/
theorem bernoulli_two_mul_balancing_sum (n : ℕ) (x : ℂ) :
    (6 * x) ^ (n - 1) * ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * (36 * x ^ 2 - 4) ^ k *
        (_root_.bernoulli (2 * k) : ℂ) * Polynomial.aeval x (balancingPoly (n - 2 * k)) =
      (n : ℂ) * (∑ k ∈ range n, ((n - 1).choose k : ℂ) * Polynomial.aeval x
          (balancingPoly (2 * k + 1))) -
        3 * (n : ℂ) * x * (6 * x) ^ (n - 1) * Polynomial.aeval x (balancingPoly (n - 1)) := by
  cases n with | zero => simp | succ m =>
    rw [Nat.succ_sub_one]; by_cases hx0 : x = 0
    · subst hx0; cases m with | zero => simp | succ r =>
        simp only [mul_zero, zero_pow (Nat.succ_ne_zero r), zero_mul, sub_zero]
        have hsum : (∑ k ∈ range (r + 2), ((r + 1).choose k : ℂ) *
            Polynomial.aeval (0 : ℂ) (balancingPoly (2 * k + 1))) = 0 := by
          calc _ = ∑ k ∈ range (r + 2), (-1 : ℂ) ^ k * (1 : ℂ) ^ (r + 1 - k) *
                ((r + 1).choose k : ℂ) := sum_congr rfl fun k _ ↦ by
                  rw [aeval_balancingPoly_zero_two_mul_add_one, one_pow, mul_one, mul_comm]
            _ = _ := by rw [← add_pow (-1 : ℂ) 1 (r + 1), neg_add_cancel,
                  zero_pow (Nat.succ_ne_zero r)]
        rw [hsum, mul_zero]
    · set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); set w : ℂ := 6 * x * s
      have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
      let A := PowerSeries.rescale (6 * x) (balancingEGF x)
      let C6 := PowerSeries.rescale (6 * x) (lucasBalancingEGF x)
      let E := PowerSeries.rescale (2 * w) (bernoulliPowerSeries ℂ) + PowerSeries.C w *
        PowerSeries.X
      have hAE : A * E = PowerSeries.C (6 * x) * PowerSeries.X *
          (PowerSeries.exp ℂ * balancingOddEGF x - PowerSeries.C (3 * x) * A) := by
        rw [exp_mul_balancingOddEGF_sub x]; by_cases hs0 : s = 0
        · have hsq : (3 * x) ^ 2 = 1 := by
            change s ^ 2 = _ at hs; rw [hs0, zero_pow two_ne_zero] at hs; linear_combination -hs
          have hE1 : E = 1 := by ext k; cases k with
            | zero => simp [E, w, hs0, ← PowerSeries.coeff_zero_eq_constantCoeff,
                bernoulliPowerSeries]
            | succ _ => simp [E, w, hs0]
          rw [hE1, mul_one]; ext k; cases k with | zero => simp [A] | succ r =>
            apply mul_left_cancel₀ (natFact_ne_zero (r + 1))
            rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
              PowerSeries.coeff_rescale, coeff_balancingEGF, PowerSeries.coeff_rescale,
              coeff_lucasBalancingEGF, aeval_balancingPoly_of_sq_one hsq,
              aeval_lucasBalancingPoly_of_sq_one hsq, Nat.add_sub_cancel, Nat.factorial_succ,
              pow_succ']; push_cast; field_simp [natFact_ne_zero r]
        · have h2w : PowerSeries.C (2 * w) * PowerSeries.X + PowerSeries.C w * PowerSeries.X *
              (PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ) - 1) = PowerSeries.C w *
                PowerSeries.X * (1 + PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ)) := by
            rw [map_mul, map_ofNat]; ring
          have hcosh2 : PowerSeries.C (2 : ℂ) * PowerSeries.rescale w (PowerSeries.cosh ℂ) =
              PowerSeries.rescale (-w) (PowerSeries.exp ℂ) *
                (1 + PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ)) := by
            rw [rescale_cosh, ← mul_assoc, ← map_mul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
              map_one, one_mul, mul_one_add, PowerSeries.exp_mul_exp_eq_exp_add,
              show -w + 2 * w = w by ring, add_comm]
          have h2s_eq : PowerSeries.C (2 * s) * (A * E) =
              PowerSeries.C (2 * s) * (PowerSeries.C (6 * x) * PowerSeries.X * C6) := by
            calc PowerSeries.C (2 * s) * (A * E) = PowerSeries.C 2 * (PowerSeries.C s * A) * E := by
                  rw [map_mul]; ring
              _ = PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) *
                    (PowerSeries.rescale (-w) (PowerSeries.exp ℂ) * ((PowerSeries.rescale (2 * w)
                      (PowerSeries.exp ℂ) - 1) * E)) := by
                  rw [show A = _ from rfl, C_sqrt_mul_rescale_balancingEGF x, show 6 * x *
                    Complex.sqrt (9 * x ^ 2 - 1) = w from rfl, mul_left_comm (PowerSeries.C 2),
                    mul_assoc (PowerSeries.rescale (18 * x ^ 2) _), two_mul_rescale_sinh w]; ring
              _ = PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) *
                    PowerSeries.rescale (-w) (PowerSeries.exp ℂ) * (PowerSeries.C (2 * w) *
                      PowerSeries.X + PowerSeries.C w * PowerSeries.X *
                        (PowerSeries.rescale (2 * w) (PowerSeries.exp ℂ) - 1)) := by
                  dsimp only [E]; rw [mul_add, mul_comm (_ - 1) (PowerSeries.rescale _ _),
                    bernoulliPowerSeries_rescale_mul_exp_sub_one (2 * w)]; ring
              _ = (PowerSeries.C 2 * PowerSeries.C w) * PowerSeries.X * C6 := by
                  dsimp only [C6]; rw [h2w, mul_left_comm _ (PowerSeries.C w * _), mul_assoc _
                    (PowerSeries.rescale (-w) _), ← hcosh2, rescale_lucasBalancingEGF x]; ring
              _ = _ := by
                  rw [show PowerSeries.C 2 * PowerSeries.C w = PowerSeries.C (2 * s) *
                    PowerSeries.C (6 * x) by rw [← map_mul, ← map_mul]; congr 1; dsimp [w]; ring]
                  ring
          ext k; apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0)
          simpa only [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff k) h2s_eq
      have hcoeff := congrArg (fun f ↦ (Nat.factorial (m + 1) : ℂ) * PowerSeries.coeff (m + 1) f)
        hAE
      have hoddE : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) E = 0 := fun k ↦ by
        simp only [E, map_add, coeff_bernoulliPowerSeries_rescale, mul_comm (PowerSeries.C w),
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        cases k with | zero => simp [_root_.bernoulli_one]; ring | succ r =>
          simp [_root_.bernoulli_eq_zero_of_odd (odd_two_mul_add_one (r + 1)) (by omega)]
      have hevE : ∀ k : ℕ, PowerSeries.coeff (2 * k) E = (6 * x) ^ (2 * k) *
          ((36 * x ^ 2 - 4) ^ k * (_root_.bernoulli (2 * k) : ℂ)) /
            (Nat.factorial (2 * k) : ℂ) := fun k ↦ by
        have hX0 : PowerSeries.coeff (2 * k) (PowerSeries.C w * PowerSeries.X) = 0 := by
          cases k with | zero => simp | succ r =>
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, mul_comm (PowerSeries.C w),
              PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]; simp
        rw [show E = _ from rfl, map_add, coeff_bernoulliPowerSeries_rescale, hX0, add_zero,
          show (2 * w) ^ (2 * k) = (6 * x) ^ (2 * k) * (36 * x ^ 2 - 4) ^ k by
            rw [pow_mul (2 * w) 2 k, show (2 * w) ^ 2 = (6 * x) ^ 2 * (4 * s ^ 2) by
              dsimp [w]; ring, hs, mul_pow, ← pow_mul]; congr 1; ring]; ring
      rw [factorial_mul_coeff_mul_of_odd_zero (m + 1) A E hoddE,
        factorial_mul_coeff_X_mul_sub] at hcoeff
      have hlhs := thm4_lhs_rescale_sum m x E (balancingEGF x)
        (fun k ↦ (36 * x ^ 2 - 4) ^ k * (_root_.bernoulli (2 * k) : ℂ))
        (fun k ↦ Polynomial.aeval x (balancingPoly k)) hevE (coeff_balancingEGF x)
      have hrhs := thm4_rhs_eval m x (balancingOddEGF x) (balancingEGF x)
        (fun k ↦ Polynomial.aeval x (balancingPoly k)) (coeff_balancingOddEGF x)
        (coeff_balancingEGF x)
      conv_lhs at hlhs => simp only [← mul_assoc]
      dsimp only [A] at hcoeff; rw [← hlhs, hrhs, mul_assoc (6 * x)] at hcoeff
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx0) hcoeff

/-- For all $n \in \mathbb{N}$ and $x \in \mathbb{C}$,
$$
  (6x)^{n-1} \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1)(36x^2 - 4)^k B_{2k}
    C_{n-2k}(x)
  = n \sum_{k=0}^{n-1} \binom{n-1}{k} C_{2k+1}(x) - 3 n x (6x)^{n-1} C_{n-1}(x).
$$ -/
theorem bernoulli_two_mul_lucasBalancing_sum (n : ℕ) (x : ℂ) :
    (6 * x) ^ (n - 1) * ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * ((4 : ℂ) ^ k - 1) *
        (36 * x ^ 2 - 4) ^ k * (_root_.bernoulli (2 * k) : ℂ) *
        Polynomial.aeval x (lucasBalancingPoly (n - 2 * k)) =
      (n : ℂ) * (∑ k ∈ range n, ((n - 1).choose k : ℂ) * Polynomial.aeval x
          (lucasBalancingPoly (2 * k + 1))) -
        3 * (n : ℂ) * x * (6 * x) ^ (n - 1) * Polynomial.aeval x (lucasBalancingPoly (n - 1)) := by
  cases n with | zero => simp | succ m =>
    rw [Nat.succ_sub_one]; by_cases hx0 : x = 0
    · subst hx0
      have hr0 : (∑ k ∈ range (m + 1), (m.choose k : ℂ) *
          Polynomial.aeval (0 : ℂ) (lucasBalancingPoly (2 * k + 1))) = 0 :=
        sum_eq_zero fun k _ ↦ by rw [aeval_lucasBalancingPoly_zero_two_mul_add_one, mul_zero]
      simp only [hr0, mul_zero, zero_mul, sub_zero]
      cases m with | zero => simp | succ r => rw [zero_pow (Nat.succ_ne_zero r), zero_mul]
    · set s : ℂ := Complex.sqrt (9 * x ^ 2 - 1); set w : ℂ := 6 * x * s
      have hs : s ^ 2 = 9 * x ^ 2 - 1 := complex_sqrt_sq _
      let C6 := PowerSeries.rescale (6 * x) (lucasBalancingEGF x)
      let R := PowerSeries.rescale w (-PowerSeries.X * PowerSeries.rescaledBernoulli ℂ)
      have hps : C6 * R = PowerSeries.C (6 * x) * PowerSeries.X *
          (PowerSeries.exp ℂ * lucasBalancingOddEGF x - PowerSeries.C (3 * x) * C6) := by
        rw [exp_mul_lucasBalancingOddEGF_sub x]
        have hws : PowerSeries.C w * PowerSeries.C s = PowerSeries.C (6 * x) *
            PowerSeries.C (9 * x ^ 2 - 1) := by
          rw [← map_mul, ← map_mul]; congr 1
          calc w * s = 6 * x * s ^ 2 := by dsimp [w]; ring
            _ = _ := by rw [hs]
        calc C6 * R = PowerSeries.rescale (18 * x ^ 2) (PowerSeries.exp ℂ) * PowerSeries.rescale w
                (PowerSeries.X * PowerSeries.sinh ℂ) := by
              dsimp only [C6, R]; rw [rescale_lucasBalancingEGF x, show 6 * x * s = w from rfl,
                mul_assoc, ← map_mul, cosh_mul_neg_X_mul_rescaledBernoulli]
          _ = PowerSeries.C w * PowerSeries.X * (PowerSeries.C s * PowerSeries.rescale (6 * x)
                (balancingEGF x)) := by
              rw [map_mul, powerSeries_rescale_X, C_sqrt_mul_rescale_balancingEGF x]; ring
          _ = _ := by
              rw [← mul_assoc _ (PowerSeries.C s), mul_right_comm _ PowerSeries.X, hws]; ring
      have hcoeff := congrArg (fun f ↦ (Nat.factorial (m + 1) : ℂ) * PowerSeries.coeff (m + 1) f)
        hps
      rw [factorial_mul_coeff_mul_of_odd_zero (m + 1) C6 R
        (coeff_rescale_neg_X_mul_rescaledBernoulli_odd w), factorial_mul_coeff_X_mul_sub] at hcoeff
      have hevR : ∀ k : ℕ, PowerSeries.coeff (2 * k) R = (6 * x) ^ (2 * k) *
          (((4 : ℂ) ^ k - 1) * (36 * x ^ 2 - 4) ^ k * (_root_.bernoulli (2 * k) : ℂ)) /
            (Nat.factorial (2 * k) : ℂ) := fun k ↦ by
        rw [show R = _ from rfl, coeff_rescale_neg_X_mul_rescaledBernoulli_two_mul,
          show 4 * w ^ 2 = (6 * x) ^ 2 * (36 * x ^ 2 - 4) by
            calc 4 * w ^ 2 = (6 * x) ^ 2 * (4 * s ^ 2) := by dsimp [w]; ring
              _ = _ := by rw [hs]; ring,
          mul_pow ((6 * x) ^ 2), ← pow_mul (6 * x) 2 k]; ring
      have hlhs := thm4_lhs_rescale_sum m x R (lucasBalancingEGF x)
        (fun k ↦ ((4 : ℂ) ^ k - 1) * (36 * x ^ 2 - 4) ^ k * (_root_.bernoulli (2 * k) : ℂ))
        (fun k ↦ Polynomial.aeval x (lucasBalancingPoly k)) hevR (coeff_lucasBalancingEGF x)
      have hrhs := thm4_rhs_eval m x (lucasBalancingOddEGF x) (lucasBalancingEGF x)
        (fun k ↦ Polynomial.aeval x (lucasBalancingPoly k)) (coeff_lucasBalancingOddEGF x)
        (coeff_lucasBalancingEGF x)
      conv_lhs at hlhs => simp only [← mul_assoc]
      dsimp only [C6] at hcoeff; rw [← hlhs, hrhs, mul_assoc (6 * x)] at hcoeff
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx0) hcoeff

private lemma neg_one_pow_mul_even (m k : ℕ) : (-1 : ℂ) ^ (k * (2 * m)) = 1 := by
  rw [mul_comm, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]

private lemma neg_one_pow_mul_odd (m k : ℕ) : (-1 : ℂ) ^ (k * (2 * m + 1)) = (-1 : ℂ) ^ k := by
  rw [mul_add, mul_one, pow_add, mul_comm k (2 * m), pow_mul, pow_mul, neg_one_sq, one_pow,
    one_pow, one_mul]

private lemma neg_one_zpow_mul_two (m : ℕ) (a : ℤ) : (-1 : ℂ) ^ (a * (2 * (m : ℤ))) = 1 := by
  rw [show a * (2 * (m : ℤ)) = 2 * (a * m) by ring, zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma neg_one_zpow_mul_odd (m : ℕ) (a : ℤ) :
    (-1 : ℂ) ^ (a * (2 * (m : ℤ) + 1)) = (-1 : ℂ) ^ a := by
  rw [show a * (2 * (m : ℤ) + 1) = 2 * (a * m) + a by ring, zpow_add₀ (by norm_num),
    zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]

private lemma I_pow_cor5_fib (r k : ℕ) (hkr : 2 * k ≤ r + 1) :
    Complex.I ^ r * (-1 : ℂ) ^ k * Complex.I ^ (((r + 1 - 2 * k : ℕ) : ℤ) - 1) =
      (-1 : ℂ) ^ r := by
  rw [← Complex.I_sq, ← pow_mul, ← zpow_natCast, ← zpow_natCast Complex.I (2 * k),
    ← zpow_add₀ Complex.I_ne_zero, ← zpow_add₀ Complex.I_ne_zero, show (r : ℤ) + (2 * k : ℕ) +
      (((r + 1 - 2 * k : ℕ) : ℤ) - 1) = ((2 * r : ℕ) : ℤ) by omega, zpow_natCast, pow_mul,
    Complex.I_sq]

private lemma I_pow_cor5_lucas (r k : ℕ) (hkr : 2 * k ≤ r + 1) :
    Complex.I ^ r * (-1 : ℂ) ^ k * Complex.I ^ (r + 1 - 2 * k) = Complex.I * (-1 : ℂ) ^ r := by
  rw [← Complex.I_sq, ← pow_mul, ← pow_add, ← pow_add, show r + 2 * k + (r + 1 - 2 * k) =
    1 + 2 * r by omega, pow_add, pow_one, pow_mul, Complex.I_sq]

/-- Counterexample showing that the sign factor $(-1)^{nj}$ in the odd-step Fibonacci–Bernoulli
binomial identity fails for odd $j \ge 1$ and $n \ge 1$ (at $n = 1, j = 1$, the left-hand side is
$1$ while the right-hand side with $(-1)^{nj}$ is $-1$). -/
theorem not_forall_bernoulli_fib_sum_published_sign :
    ¬ ∀ (n j : ℕ), 1 ≤ j →
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * (5 * (Int.fib j : ℚ) ^ 2) ^ k *
          (Int.fib (j * (n - 2 * k)) : ℚ) * _root_.bernoulli (2 * k) =
        (-1 : ℚ) ^ (n * j) * ((n : ℚ) / (Int.lucas j : ℚ) ^ ((n : ℤ) - 1)) *
          (∑ k ∈ range n, ((n - 1).choose k : ℚ) * (-1 : ℚ) ^ (k * j) *
            (Int.fib (j * (2 * k + 1)) : ℚ)) -
          (n : ℚ) / 2 * (Int.fib (j * ((n : ℤ) - 1)) : ℚ) * (Int.lucas j : ℚ) := by
  intro h; have h11 := h 1 1 le_rfl
  simp [show (1 / 2 + 1 : ℕ) = 1 by decide, Int.fib_one, Int.fib_zero, Int.lucas_one] at h11
  norm_num at h11

/-- Counterexample showing that the sign factor $(-1)^{nj}$ in the odd-step Lucas–Bernoulli
binomial identity fails for odd $j \ge 1$ and $n \ge 1$ (at $n = 1, j = 1$, the left-hand side is
$0$ while the right-hand side with $(-1)^{nj}$ is $-2$). -/
theorem not_forall_bernoulli_lucas_sum_published_sign :
    ¬ ∀ (n j : ℕ), 1 ≤ j →
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * ((4 : ℚ) ^ k - 1) *
          (5 * (Int.fib j : ℚ) ^ 2) ^ k * (Int.lucas (j * (n - 2 * k)) : ℚ) *
          _root_.bernoulli (2 * k) =
        (-1 : ℚ) ^ (n * j) * ((n : ℚ) / (Int.lucas j : ℚ) ^ ((n : ℤ) - 1)) *
          (∑ k ∈ range n, ((n - 1).choose k : ℚ) * (-1 : ℚ) ^ (k * j) *
            (Int.lucas (j * (2 * k + 1)) : ℚ)) -
          (n : ℚ) / 2 * (Int.lucas (j * ((n : ℤ) - 1)) : ℚ) * (Int.lucas j : ℚ) := by
  intro h; have h11 := h 1 1 le_rfl
  simp [show (1 / 2 + 1 : ℕ) = 1 by decide, Int.fib_one, Int.lucas_zero, Int.lucas_one] at h11
  norm_num at h11

private lemma cor5_odd_cancel (r : ℕ) {L : ℂ} (hL : L ≠ 0) (A : ℂ) :
    (-1 : ℂ) ^ r * L ^ r * ((-1 : ℂ) ^ r * (((r : ℂ) + 1) / L ^ r) * A) =
      ((r : ℂ) + 1) * A := by
  have hsq1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (((r : ℂ) + 1) * A * (L ^ r / L ^ r)) := by ring
    _ = _ := by rw [hsq1]; field_simp [hL]

/-- Repaired Fibonacci–Bernoulli binomial sum for all $n \in \mathbb{N}$ and $j \ge 1$:
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (5 F_j^2)^k F_{j(n-2k)} B_{2k}
  = (-1)^{(n-1)j} \frac{n}{L_j^{n-1}} \sum_{k=0}^{n-1} \binom{n-1}{k} (-1)^{kj} F_{j(2k+1)}
    - \frac{n}{2} F_{j(n-1)} L_j.
$$ -/
theorem bernoulli_two_mul_fib_sum (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * (5 * (Int.fib j : ℚ) ^ 2) ^ k *
        (Int.fib (j * (n - 2 * k)) : ℚ) * _root_.bernoulli (2 * k) =
      (-1 : ℚ) ^ (((n : ℤ) - 1) * j) * ((n : ℚ) / (Int.lucas j : ℚ) ^ ((n : ℤ) - 1)) *
        (∑ k ∈ range n, ((n - 1).choose k : ℚ) * (-1 : ℚ) ^ (k * j) *
          (Int.fib (j * (2 * k + 1)) : ℚ)) -
        (n : ℚ) / 2 * (Int.fib (j * ((n : ℤ) - 1)) : ℚ) * (Int.lucas j : ℚ) := by
  cases n with | zero => simp | succ r =>
    apply Rat.cast_injective (α := ℂ); rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [show m + m = 2 * m by omega]; push_cast; rw [show (((r : ℤ) + 1) - 1) = (r : ℤ) by ring]
      have hf : (Int.fib (2 * (m : ℤ)) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
      have hL : (Int.lucas (2 * (m : ℤ)) : ℂ) ≠ 0 := lucas_int_ne_zero (2 * m)
      have h := congrArg ((Int.fib (2 * (m : ℤ)) : ℂ) * ·)
        (bernoulli_two_mul_balancing_sum (r + 1) ((Int.lucas (2 * m) : ℂ) / 6))
      simp only [Nat.succ_sub_one, show 6 * ((Int.lucas (2 * m) : ℂ) / 6) =
        (Int.lucas (2 * m) : ℂ) by ring, even_lucas_param_sq m] at h
      apply mul_left_cancel₀ (pow_ne_zero r hL)
      have hr1 : ∑ k ∈ range (r + 1), (r.choose k : ℂ) * (-1 : ℂ) ^ (k * (2 * m)) *
          (Int.fib (2 * (m : ℤ) * (2 * (k : ℤ) + 1)) : ℂ) = (Int.fib (2 * (m : ℤ)) : ℂ) *
        ∑ k ∈ range (r + 1), (r.choose k : ℂ) * Polynomial.aeval ((Int.lucas (2 * m) : ℂ) / 6)
          (balancingPoly (2 * k + 1)) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ ↦ by
          rw [← balancingPolyZ_natCast, aeval_lucas_two_mul_div_six_balancingPolyZ m hm,
            neg_one_pow_mul_even, show 2 * (m : ℤ) * ((2 * k + 1 : ℕ) : ℤ) =
              2 * (m : ℤ) * (2 * (k : ℤ) + 1) by push_cast; ring]; field_simp [hf]
      calc _ = _ := by
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            exact sum_congr rfl fun k hk ↦ by
              have hkr : 2 * k ≤ r + 1 := by have := mem_range.mp hk; omega
              rw [← balancingPolyZ_natCast, aeval_lucas_two_mul_div_six_balancingPolyZ m hm, show
                2 * (m : ℤ) * ((r + 1 - 2 * k : ℕ) : ℤ) = 2 * (m : ℤ) *
                  ((r : ℤ) + 1 - 2 * (k : ℤ)) by push_cast [hkr]; ring]; field_simp [hf]
        _ = _ := h
        _ = _ := by
            rw [neg_one_zpow_mul_two m r, zpow_natCast, ← balancingPolyZ_natCast,
              aeval_lucas_two_mul_div_six_balancingPolyZ m hm, mul_sub]
            push_cast at hr1 ⊢; rw [hr1]; field_simp [hf, hL]; ring
    · push_cast; rw [show (((r : ℤ) + 1) - 1) = (r : ℤ) by ring]
      have hf : (Int.fib (2 * (m : ℤ) + 1) : ℂ) ≠ 0 := fib_int_ne_zero (by omega)
      have hL : (Int.lucas (2 * (m : ℤ) + 1) : ℂ) ≠ 0 := lucas_int_ne_zero (2 * m + 1)
      have h := congrArg ((Int.fib (2 * (m : ℤ) + 1) : ℂ) * ·)
        (bernoulli_two_mul_balancing_sum (r + 1) (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)))
      simp only [Nat.succ_sub_one, show 6 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) =
        Complex.I * (Int.lucas (2 * m + 1) : ℂ) by ring, odd_lucas_param_sq m] at h
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0))
        (pow_ne_zero r hL))
      have hr1 : ∑ k ∈ range (r + 1), (r.choose k : ℂ) * (-1 : ℂ) ^ (k * (2 * m + 1)) *
          (Int.fib ((2 * (m : ℤ) + 1) * (2 * (k : ℤ) + 1)) : ℂ) = (Int.fib (2 * (m : ℤ) + 1) : ℂ) *
        ∑ k ∈ range (r + 1), (r.choose k : ℂ) * Polynomial.aeval
          (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) (balancingPoly (2 * k + 1)) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ ↦ by
          rw [← balancingPolyZ_natCast, aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ,
            show ((2 * k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) by omega, zpow_mul, zpow_natCast,
            show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp [sq], neg_one_pow_mul_odd, show
              (2 * (m : ℤ) + 1) * ((2 * k + 1 : ℕ) : ℤ) = (2 * (m : ℤ) + 1) *
                (2 * (k : ℤ) + 1) by push_cast; ring]; field_simp [hf]
      have hI2 : Complex.I * Complex.I ^ r * Complex.I ^ ((r : ℤ) - 1) = (-1 : ℂ) ^ r := by
        rw [← zpow_natCast Complex.I r, ← zpow_one_add₀ Complex.I_ne_zero, ← zpow_add₀
          Complex.I_ne_zero, show 1 + (r : ℤ) + ((r : ℤ) - 1) = ((2 * r : ℕ) : ℤ) by omega,
          zpow_natCast, pow_mul, Complex.I_sq]
      calc _ = _ := by
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            exact sum_congr rfl fun k hk ↦ by
              have hkr : 2 * k ≤ r + 1 := by have := mem_range.mp hk; omega
              rw [← balancingPolyZ_natCast,
                aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ, mul_pow Complex.I,
                neg_pow (5 * _), ← I_pow_cor5_fib r k hkr, show (2 * (m : ℤ) + 1) *
                  ((r + 1 - 2 * k : ℕ) : ℤ) = (2 * (m : ℤ) + 1) * ((r : ℤ) + 1 - 2 * (k : ℤ)) by
                  push_cast [hkr]; ring]; field_simp [hf]
        _ = _ := h
        _ = _ := by
            rw [neg_one_zpow_mul_odd m r, zpow_natCast, ← balancingPolyZ_natCast,
              aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ]
            push_cast at hr1 ⊢; rw [mul_sub, mul_sub, zpow_natCast, cor5_odd_cancel r hL, hr1,
              ← hI2]; field_simp [hf, hL]; ring

/-- Repaired Lucas–Bernoulli binomial sum for all $n \in \mathbb{N}$ and $j \ge 1$:
$$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1)(5 F_j^2)^k L_{j(n-2k)} B_{2k}
  = (-1)^{(n-1)j} \frac{n}{L_j^{n-1}} \sum_{k=0}^{n-1} \binom{n-1}{k} (-1)^{kj} L_{j(2k+1)}
    - \frac{n}{2} L_{j(n-1)} L_j.
$$ -/
theorem bernoulli_two_mul_lucas_sum (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * ((4 : ℚ) ^ k - 1) *
        (5 * (Int.fib j : ℚ) ^ 2) ^ k * (Int.lucas (j * (n - 2 * k)) : ℚ) *
        _root_.bernoulli (2 * k) =
      (-1 : ℚ) ^ (((n : ℤ) - 1) * j) * ((n : ℚ) / (Int.lucas j : ℚ) ^ ((n : ℤ) - 1)) *
        (∑ k ∈ range n, ((n - 1).choose k : ℚ) * (-1 : ℚ) ^ (k * j) *
          (Int.lucas (j * (2 * k + 1)) : ℚ)) -
        (n : ℚ) / 2 * (Int.lucas (j * ((n : ℤ) - 1)) : ℚ) * (Int.lucas j : ℚ) := by
  cases n with | zero => simp | succ r =>
    apply Rat.cast_injective (α := ℂ); rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]; push_cast; rw [show (((r : ℤ) + 1) - 1) = (r : ℤ) by ring]
      have hL : (Int.lucas (2 * (m : ℤ)) : ℂ) ≠ 0 := lucas_int_ne_zero (2 * m)
      have h := congrArg ((2 : ℂ) * ·)
        (bernoulli_two_mul_lucasBalancing_sum (r + 1) ((Int.lucas (2 * m) : ℂ) / 6))
      simp only [Nat.succ_sub_one, show 6 * ((Int.lucas (2 * m) : ℂ) / 6) =
        (Int.lucas (2 * m) : ℂ) by ring, even_lucas_param_sq m] at h
      apply mul_left_cancel₀ (pow_ne_zero r hL)
      have hr1 : ∑ k ∈ range (r + 1), (r.choose k : ℂ) * (-1 : ℂ) ^ (k * (2 * m)) *
          (Int.lucas (2 * (m : ℤ) * (2 * (k : ℤ) + 1)) : ℂ) = (2 : ℂ) * ∑ k ∈ range (r + 1),
        (r.choose k : ℂ) * Polynomial.aeval ((Int.lucas (2 * m) : ℂ) / 6)
          (lucasBalancingPoly (2 * k + 1)) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ ↦ by
          rw [← lucasBalancingPolyZ_natCast, aeval_lucas_two_mul_div_six_lucasBalancingPolyZ,
            neg_one_pow_mul_even, show 2 * (m : ℤ) * ((2 * k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) *
              (2 * (k : ℤ) + 1) by push_cast; ring]; ring
      calc _ = _ := by
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            exact sum_congr rfl fun k hk ↦ by
              have hkr : 2 * k ≤ r + 1 := by have := mem_range.mp hk; omega
              rw [← lucasBalancingPolyZ_natCast, aeval_lucas_two_mul_div_six_lucasBalancingPolyZ,
                show 2 * (m : ℤ) * ((r + 1 - 2 * k : ℕ) : ℤ) = 2 * (m : ℤ) *
                  ((r : ℤ) + 1 - 2 * (k : ℤ)) by push_cast [hkr]; ring]; ring
        _ = _ := h
        _ = _ := by
            rw [neg_one_zpow_mul_two m r, zpow_natCast, ← lucasBalancingPolyZ_natCast,
              aeval_lucas_two_mul_div_six_lucasBalancingPolyZ]
            push_cast at hr1 ⊢; rw [mul_sub, hr1]; field_simp [hL]; ring
    · push_cast; rw [show (((r : ℤ) + 1) - 1) = (r : ℤ) by ring]
      have hL : (Int.lucas (2 * (m : ℤ) + 1) : ℂ) ≠ 0 := lucas_int_ne_zero (2 * m + 1)
      have h := congrArg ((2 : ℂ) * ·)
        (bernoulli_two_mul_lucasBalancing_sum (r + 1) (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)))
      simp only [Nat.succ_sub_one, show 6 * (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ)) =
        Complex.I * (Int.lucas (2 * m + 1) : ℂ) by ring, odd_lucas_param_sq m] at h
      apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
        (mul_ne_zero (pow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0)) (pow_ne_zero r hL)))
      have hr1 : Complex.I * ∑ k ∈ range (r + 1), (r.choose k : ℂ) *
          (-1 : ℂ) ^ (k * (2 * m + 1)) * (Int.lucas ((2 * (m : ℤ) + 1) *
            (2 * (k : ℤ) + 1)) : ℂ) = (2 : ℂ) * ∑ k ∈ range (r + 1), (r.choose k : ℂ) *
          Polynomial.aeval (Complex.I / 6 * (Int.lucas (2 * m + 1) : ℂ))
            (lucasBalancingPoly (2 * k + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun k _ ↦ by
          rw [← lucasBalancingPolyZ_natCast,
            aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ, zpow_natCast, pow_add,
            pow_mul Complex.I 2 k, Complex.I_sq, pow_one, neg_one_pow_mul_odd, show
              (2 * (m : ℤ) + 1) * ((2 * k + 1 : ℕ) : ℤ) = (2 * (m : ℤ) + 1) *
                (2 * (k : ℤ) + 1) by push_cast; ring]; ring
      have hI2 : Complex.I * Complex.I ^ r * Complex.I ^ r = Complex.I * (-1 : ℂ) ^ r := by
        rw [mul_assoc Complex.I, ← pow_add, ← two_mul, pow_mul, Complex.I_sq]
      calc _ = _ := by
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            exact sum_congr rfl fun k hk ↦ by
              have hkr : 2 * k ≤ r + 1 := by have := mem_range.mp hk; omega
              rw [← lucasBalancingPolyZ_natCast,
                aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ, mul_pow Complex.I,
                neg_pow (5 * _), zpow_natCast, ← mul_assoc Complex.I ((-1 : ℂ) ^ r),
                ← I_pow_cor5_lucas r k hkr, show (2 * (m : ℤ) + 1) * ((r + 1 - 2 * k : ℕ) : ℤ) =
                  (2 * (m : ℤ) + 1) * ((r : ℤ) + 1 - 2 * (k : ℤ)) by push_cast [hkr]; ring]; ring
        _ = _ := h
        _ = _ := by
            rw [neg_one_zpow_mul_odd m r, zpow_natCast, ← lucasBalancingPolyZ_natCast,
              aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ, zpow_natCast]
            push_cast at hr1 ⊢; rw [mul_sub, mul_sub, zpow_natCast, mul_assoc Complex.I,
              cor5_odd_cancel r hL, mul_left_comm Complex.I ((r : ℂ) + 1), hr1,
              ← mul_assoc Complex.I ((-1 : ℂ) ^ r), ← hI2]; ring

end Papers.arxiv_2007_14618
