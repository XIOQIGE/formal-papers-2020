module
/- Source paper attribution (adapted work):
   Author: Yilmaz Simsek.
   Title: "Construction of a generalization of the Leibnitz numbers and their properties".
   Source: arXiv:2011.13701v1, https://arxiv.org/abs/2011.13701v1
   (Adv. Stud. Contemp. Math. (Kyungshang), Vol. 31, No. 1, 2021).
   Copyright © 2020 Yilmaz Simsek.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified from
   the mathematical statements and proofs of the source paper.
   Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
   original author or licensor. -/

public import Papers.arxiv_2011_13701.Defs

/-!
# Combinatorial Identities Linking Leibnitz, Daehee, and Changhee Numbers

This module formalizes Section 2 of Yilmaz Simsek, *Construction of a generalization of the
Leibnitz numbers and their properties* (`arXiv:2011.13701v1`), establishing the polynomial,
combinatorial, formal power-series, and convergent real generating-series identities relating the
Leibnitz numbers $\boldsymbol{l}(n, k)$, the Leibnitz polynomials $L_n(t)$, inverse binomial sums,
the Daehee numbers $D_n$, the Changhee numbers $Ch_n$, and Simsek's numbers $Y_n(\lambda)$.

## Main declarations

- **Daehee generating relation and polynomial identities**:
  - `leibnizGenFun_eq_daehee`, `tsum_leibnizPolyEval_eq_daehee`,
    `one_add_pow_mul_leibnizPolyEval_eq_daehee`,
    `sum_leibnizNumber_mul_pow_eq_daehee`, `sum_leibnizNumber_mul_pow_eq_daehee_rat`,
    `sum_leibnizNumber_mul_pow_eq_inv_succ`, `sum_leibnizNumber_mul_pow_eq_inv_succ_rat`.
- **Reflected polynomial and generating-series identities**:
  - `printed_rev_inv_succ_counterexample_zero`, `printed_rev_inv_succ_counterexample_one`,
    `not_forall_printed_rev_inv_succ_real`, `rev_inv_succ_rhs_eq_inv_succ_rhs`,
    `sum_leibnizNumber_mul_pow_eq_rev_inv_succ`, `sum_leibnizNumber_mul_pow_eq_rev_inv_succ_rat`,
    `summable_sum_rev_inv_succ_mul_pow`, `tsum_sum_leibnizNumber_eq_tsum_rev_inv_succ`,
    `printed_tsum_rev_inv_succ_counterexample`, `not_forall_printed_tsum_rev_inv_succ`.
- **Row-sum and inverse-binomial identities**:
  - `sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow`,
    `sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow_rat`,
    `sum_pow_div_succ_mul_choose_eq`, `sum_pow_div_succ_mul_choose_eq_rat`,
    `sum_inv_succ_mul_choose_eq_sum_two_zpow`, `sum_inv_succ_mul_choose_eq_sum_two_zpow_rat`,
    `sum_two_zpow_div_succ_eq_sum_inv_succ_mul_two_pow`, `sum_leibnizNumber_eq_sum_two_zpow`.
- **Changhee and $Y_n(-1)$ inverse-binomial identities**:
  - `printed_inv_changhee_counterexample_one`, `not_forall_printed_inv_changhee`,
    `printed_inv_simsekY_counterexample_one`, `not_forall_printed_inv_simsekY`,
    `sum_inv_succ_mul_choose_eq_sum_changhee`, `sum_inv_succ_mul_choose_eq_sum_changhee_rat`,
    `sum_inv_succ_mul_choose_eq_neg_sum_simsekY`, `sum_inv_succ_mul_choose_eq_neg_sum_simsekY_rat`.
- **Row-sum generating equation, two-term recurrence, and Cauchy product**:
  - `leibnizRowSumSeries`, `leibnizRowSumSeries_def`,
    `coeff_leibnizRowSumSeries`, `constantCoeff_leibnizRowSumSeries`,
    `map_leibnizRowSumSeries`, `map_evalRingHom_one_leibnizGenSeries`,
    `rescale_neg_one_daehee_eq`,
    `daeheeGen_neg_eq_one_sub_half_mul_leibnizGenFun_one`,
    `tsum_daeheeNumber_neg_eq_one_sub_half_mul_tsum`,
    `sum_leibnizNumber_sub_half_pred_eq_daehee`, `sum_leibnizNumber_sub_half_pred_eq_daehee_rat`,
    `sum_leibnizNumber_sub_half_pred_eq_inv_succ`,
    `sum_leibnizNumber_sub_half_pred_eq_inv_succ_rat`,
    `sum_leibnizNumber_sub_half_pred_counterexample_zero`,
    `summable_pow_div_succ`, `summable_pow_div_two_pow`,
    `summable_sum_two_zpow_div_succ_mul_pow`,
    `mul_tsum_pow_div_succ_eq_tsum_two_zpow`,
    `tsum_sum_leibnizNumber_mul_pow_eq_mul_tsum`,
    `tsum_sum_leibnizNumber_mul_pow_eq_tsum_two_zpow`.

## Source correspondence

- Theorem 2.3 (Equation (15)) and the Section 2 Daehee generating-function equation (Equation (16)):
  `leibnizGenFun_eq_daehee`, `tsum_leibnizPolyEval_eq_daehee`,
  `one_add_pow_mul_leibnizPolyEval_eq_daehee`,
  `sum_leibnizNumber_mul_pow_eq_daehee`, `sum_leibnizNumber_mul_pow_eq_daehee_rat`.
- Corollary 2.4 (Equation (17)): `sum_leibnizNumber_mul_pow_eq_inv_succ`,
  `sum_leibnizNumber_mul_pow_eq_inv_succ_rat`.
- Theorem 2.1 (Equation (13)) and Equation (12) (with the equivalence remark after
  Corollary 2.4): `printed_rev_inv_succ_counterexample_zero`,
  `printed_rev_inv_succ_counterexample_one`, `not_forall_printed_rev_inv_succ_real`,
  `rev_inv_succ_rhs_eq_inv_succ_rhs`, `sum_leibnizNumber_mul_pow_eq_rev_inv_succ`,
  `sum_leibnizNumber_mul_pow_eq_rev_inv_succ_rat`,
  `summable_sum_rev_inv_succ_mul_pow`, `tsum_sum_leibnizNumber_eq_tsum_rev_inv_succ`,
  `printed_tsum_rev_inv_succ_counterexample`, `not_forall_printed_tsum_rev_inv_succ`.
- Corollary 2.2 (Equation (14)): `sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow`,
  `sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow_rat`.
- Corollary 2.5 (Equation (18)): `sum_pow_div_succ_mul_choose_eq`,
  `sum_pow_div_succ_mul_choose_eq_rat`.
- Corollary 2.6 (Equation (19)) and the subsequent equivalence remark:
  `sum_inv_succ_mul_choose_eq_sum_two_zpow`, `sum_inv_succ_mul_choose_eq_sum_two_zpow_rat`,
  `sum_two_zpow_div_succ_eq_sum_inv_succ_mul_two_pow`, `sum_leibnizNumber_eq_sum_two_zpow`.
- Theorem 2.7 (Equation (20)) and Corollary 2.8 ($Y_{n-j}(-1)$):
  `printed_inv_changhee_counterexample_one`, `not_forall_printed_inv_changhee`,
  `printed_inv_simsekY_counterexample_one`, `not_forall_printed_inv_simsekY`,
  `sum_inv_succ_mul_choose_eq_sum_changhee`, `sum_inv_succ_mul_choose_eq_sum_changhee_rat`,
  `sum_inv_succ_mul_choose_eq_neg_sum_simsekY`, `sum_inv_succ_mul_choose_eq_neg_sum_simsekY_rat`.
- Equation (22), Theorem 2.9 (Equation (21)), Theorem 2.10, and Remark 1:
  `leibnizRowSumSeries`, `map_evalRingHom_one_leibnizGenSeries`,
  `rescale_neg_one_daehee_eq`,
  `daeheeGen_neg_eq_one_sub_half_mul_leibnizGenFun_one`,
  `tsum_daeheeNumber_neg_eq_one_sub_half_mul_tsum`,
  `sum_leibnizNumber_sub_half_pred_eq_daehee`, `sum_leibnizNumber_sub_half_pred_eq_inv_succ`,
  `tsum_sum_leibnizNumber_mul_pow_eq_mul_tsum`,
  `tsum_sum_leibnizNumber_mul_pow_eq_tsum_two_zpow`.

## Formalization notes

Statement discrepancies and implicit domain guards in Section 2 of `arXiv:2011.13701v1`
(see also `README.md`):
- **Exponent shift in Equation (12) and Theorem 2.1 (Equation (13))**: The printed factor
  $(1 + t^{n - k})$ omits $+ 1$ in the exponent. As noted after Corollary 2.4 (Equation (17)) in
  the source text, Theorem 2.1 is obtained from Corollary 2.4 via the index reflection $j = n - k$,
  which carries $(1 + t^{j + 1})$ to $(1 + t^{n - k + 1})$. At $t = 2$, the printed formula
  disagrees
  with the left-hand side already at $n = 0$ ($1 \neq 2 / 3$,
  `printed_rev_inv_succ_counterexample_zero`) and $n = 1$ ($3 / 2 \neq 17 / 18$,
  `printed_rev_inv_succ_counterexample_one`); at $t = 1$ both factors equal $2$, so Corollary 2.2
  (Equation (14)) holds as printed. Both counterexamples and the repaired identity
  `sum_leibnizNumber_mul_pow_eq_rev_inv_succ` are formalized below.
- **Inverted Changhee and $Y_{n-j}(-1)$ factors in Theorem 2.7 (Equation (20)) and Corollary 2.8**:
  Substituting $Ch_{n - j} = (-1)^{n - j} (n - j)! / 2^{n - j}$ into $2^{j - n} = (2^{n - j})^{-1}$
  in Corollary 2.6 (Equation (19)) yields $(-1)^{n - j} Ch_{n - j} / ((j + 1)(n - j)!)$, whereas
  the printed display inverts $2^{j - n}$ to $2^{n - j}$ and writes
  $(-1)^{n - j} (n - j)! / ((j + 1) Ch_{n - j})$ (and similarly places $Y_{n - j}(-1)$ in the
  denominator in Corollary 2.8). At $n = 1$, the left-hand side equals $1$ while both printed
  right-hand sides equal $5 / 2$ (`printed_inv_changhee_counterexample_one`,
  `printed_inv_simsekY_counterexample_one`). Both the counterexamples and the repaired identities
  `sum_inv_succ_mul_choose_eq_sum_changhee` and `sum_inv_succ_mul_choose_eq_neg_sum_simsekY` are
  formalized below.
- **Domain guards**: Division by $1 + t$ in Theorem 2.1 (Equation (13)), Theorem 2.3 (Equation
  (15)),
  Corollary 2.4 (Equation (17)), and Corollary 2.5 (Equation (18)) requires $1 + t \neq 0$ (whereas
  `one_add_pow_mul_leibnizPolyEval_eq_daehee` gives the cleared-denominator polynomial identity
  valid for all $t$, including $t = -1$). In Theorem 2.9 (Equation (21)) and Theorem 2.10, the
  source convention $\mathbb{N} = \{1, 2, \ldots\}$ corresponds to `1 ≤ n`
  (`sum_leibnizNumber_sub_half_pred_counterexample_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2011_13701

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Daehee generating relation and polynomial identities -/

section DaeheeIdentities

/-- Real analytic functional equation expressing $\mathcal{G}_l(t, u)$ in terms of the Daehee
exponential generating series at $-u$ and $-u t$ whenever $\lvert u \rvert < 1$,
$\lvert u t \rvert < 1$, $u \neq 0$, and $1 + t - u t \neq 0$. -/
theorem leibnizGenFun_eq_daehee {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hu0 : u ≠ 0) (hden : 1 + t - u * t ≠ 0) :
    leibnizGenFun t u =
      ((∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ))) +
        t * (∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u * t) ^ n / (n.factorial : ℝ)))) /
      (1 + t - u * t) := by
  have hnu : |-u| < 1 := by rwa [abs_neg]
  have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
  have hd1 := Real.tsum_daeheeNumber_div_factorial hnu hnu0
  have hlog1 : Real.log (1 - u) =
      -u * ∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ)) := by
    have h1 : 1 + -u = 1 - u := by ring
    rw [h1, div_eq_iff hnu0] at hd1
    linarith
  have hlog2 : Real.log (1 - u * t) =
      -u * (t * ∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u * t) ^ n / (n.factorial : ℝ))) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hnut : |-u * t| < 1 := by rw [neg_mul, abs_neg]; exact hut
      have hnut0 : -u * t ≠ 0 := mul_ne_zero hnu0 ht0
      have hd2 := Real.tsum_daeheeNumber_div_factorial hnut hnut0
      have h2 : 1 + -u * t = 1 - u * t := by ring
      rw [h2, div_eq_iff hnut0] at hd2
      linear_combination hd2
  have hfac : (1 - u) * (1 - t * u) - 1 = -u * (1 + t - u * t) := by ring
  have hdenL : (1 - u) * (1 - t * u) - 1 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hnu0 hden
  rw [leibnizGenFun_def, div_eq_div_iff hdenL hden, hlog1, hlog2, hfac]; ring

/-- Convergent real ordinary generating series of the Leibnitz polynomials expressed in terms of
the Daehee exponential generating series whenever $\lvert u \rvert < 1$, $\lvert u t \rvert < 1$,
$u \neq 0$, and $1 + t - u t \neq 0$. -/
theorem tsum_leibnizPolyEval_eq_daehee {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hu0 : u ≠ 0) (hden : 1 + t - u * t ≠ 0) :
    (∑' n : ℕ, leibnizPolyEval n t * u ^ n) =
      ((∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ))) +
        t * (∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u * t) ^ n / (n.factorial : ℝ)))) /
      (1 + t - u * t) := by
  have hne : (1 - u) * (1 - t * u) ≠ 1 := by
    intro heq
    have hmul : (-u) * (1 + t - u * t) = 0 := by linarith
    exact mul_ne_zero (neg_ne_zero.mpr hu0) hden hmul
  rw [← tsum_leibnizPolyEval_mul_pow hu hut hne,
    leibnizGenFun_eq_daehee hu hut hu0 hden]

/-- Cleared-denominator polynomial identity
$(1 + t)^{n + 1} L_n(t) = \sum_{j=0}^{n} (-1)^j \frac{D_j}{j!} t^{n - j} (1 + t)^j (1 + t^{j + 1})$
valid for all $t \in R$ in any commutative $\mathbb{Q}$-algebra ring $R$. -/
theorem one_add_pow_mul_leibnizPolyEval_eq_daehee {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) :
    (1 + t) ^ (n + 1) * leibnizPolyEval n t =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : R) ^ j * algebraMap ℚ R (daeheeNumber j / (j.factorial : ℚ)) *
          t ^ (n - j) * (1 + t) ^ j * (1 + t ^ (j + 1)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]; simp
  | succ m ih =>
    have hstep : (1 + t) ^ (m + 2) * leibnizPolyEval (m + 1) t =
        t * ((1 + t) ^ (m + 1) * leibnizPolyEval m t) +
          (1 + t) ^ (m + 1) * (algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) * (1 + t ^ (m + 2))) := by
      have hrec := one_add_mul_leibnizPolyEval_succ_sub m t
      linear_combination (1 + t) ^ (m + 1) * hrec
    rw [hstep, ih, Finset.mul_sum, Finset.sum_range_succ _ (m + 1)]
    refine congrArg₂ (HAdd.hAdd : R → R → R) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, pow_succ t (m - j)]; ring
    · rw [daeheeNumber_div_factorial, Nat.sub_self, pow_zero]
      have hq : ((-1 : ℚ) ^ (m + 1) / ((m + 1 : ℕ) + 1 : ℚ)) =
          (-1 : ℚ) ^ (m + 1) * (1 / ((m + 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hq, map_mul, map_pow, map_neg, map_one]
      have hsign : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
        rw [← mul_pow]; simp
      linear_combination
        algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) * (1 + t) ^ (m + 1) * (1 + t ^ (m + 2)) *
          hsign.symm

/-- Representation of the Leibnitz polynomial sum $\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k$ in
terms of the Daehee numbers $D_j$ over any characteristic-zero field $K$ for $1 + t \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_daehee {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {t : K} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * ((daeheeNumber j : K) / (j.factorial : K)) *
          (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
  have hpow : (1 + t) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ht
  have hpoly := one_add_pow_mul_leibnizPolyEval_eq_daehee (R := K) n t
  rw [leibnizPolyEval_eq_sum] at hpoly
  have hlhs : ∑ k ∈ Finset.range (n + 1), algebraMap ℚ K (leibnizNumber n k) * t ^ k =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [eq_ratCast]
  rw [hlhs] at hpoly
  have hrhs_mul : (1 + t) ^ (n + 1) * (1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * ((daeheeNumber j : K) / (j.factorial : K)) *
          (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1))) =
      (1 + t) ^ n * ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * ((daeheeNumber j : K) / (j.factorial : K)) *
          (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
    rw [pow_succ (1 + t) n, mul_assoc ((1 + t) ^ n), ← mul_assoc (1 + t),
      mul_one_div_cancel ht, one_mul]
  rw [← mul_right_inj' hpow, hpoly, hrhs_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : (1 + t) ^ n = (1 + t) ^ (n - j) * (1 + t) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hdiv : (1 + t) ^ (n - j) * (t / (1 + t)) ^ (n - j) = t ^ (n - j) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (n - j) ht)]
  rw [eq_ratCast, Rat.cast_div, Rat.cast_natCast, hsplit]
  linear_combination
    (-1 : K) ^ j * ((daeheeNumber j : K) / (j.factorial : K)) * (1 + t) ^ j *
      (1 + t ^ (j + 1)) * hdiv.symm

/-- Rational specialization of `sum_leibnizNumber_mul_pow_eq_daehee` for $1 + t \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_daehee_rat (n : ℕ) {t : ℚ} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k * t ^ k =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (daeheeNumber j / (j.factorial : ℚ)) *
          (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
  simpa using sum_leibnizNumber_mul_pow_eq_daehee (K := ℚ) n ht

/-- Harmonic-power representation
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k = \frac{1}{1 + t} \sum_{j=0}^{n} \frac{1}{j + 1}
\left(\frac{t}{1 + t}\right)^{n - j} (1 + t^{j + 1})$ over any characteristic-zero field $K$ for
$1 + t \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_inv_succ {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {t : K} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (1 / ((j + 1 : ℕ) : K)) * (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
  rw [sum_leibnizNumber_mul_pow_eq_daehee n ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : ((daeheeNumber j : K) / (j.factorial : K)) =
      (-1 : K) ^ j / ((j + 1 : ℕ) : K) := by
    have hq := congrArg (algebraMap ℚ K) (daeheeNumber_div_factorial j)
    simpa [eq_ratCast] using hq
  have hsign : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by rw [← mul_pow]; simp
  rw [hd, mul_div_assoc', hsign]

/-- Rational specialization of `sum_leibnizNumber_mul_pow_eq_inv_succ` for $1 + t \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_inv_succ_rat (n : ℕ) {t : ℚ} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k * t ^ k =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (1 / ((j + 1 : ℕ) : ℚ)) * (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
  simpa using sum_leibnizNumber_mul_pow_eq_inv_succ (K := ℚ) n ht

end DaeheeIdentities

/-! ### Reflected polynomial identity, counterexamples to the unshifted exponent, and series form -/

section ReflectedIdentity

/-- At $n = 0$ and $t = 2 > 0$ (with $t + 1 = 3 \neq 0$), $\sum_{k=0}^{0} \boldsymbol{l}(0, k) 2^k
= 1$, whereas the unshifted sum $\frac{1}{t + 1} \sum_{k=0}^{0} \frac{1}{0 - k + 1}
\left(\frac{t}{t + 1}\right)^k (1 + t^{0 - k})$ evaluates to $\frac{2}{3} \neq 1$. -/
theorem printed_rev_inv_succ_counterexample_zero :
    (∑ k ∈ Finset.range (0 + 1), leibnizNumber 0 k * (2 : ℚ) ^ k) = 1 ∧
      (1 / ((2 : ℚ) + 1) * ∑ k ∈ Finset.range (0 + 1),
        (1 / ((0 - k + 1 : ℕ) : ℚ)) * ((2 : ℚ) / ((2 : ℚ) + 1)) ^ k *
          (1 + (2 : ℚ) ^ (0 - k))) = 2 / 3 ∧
      (∑ k ∈ Finset.range (0 + 1), leibnizNumber 0 k * (2 : ℚ) ^ k) ≠
        1 / ((2 : ℚ) + 1) * ∑ k ∈ Finset.range (0 + 1),
          (1 / ((0 - k + 1 : ℕ) : ℚ)) * ((2 : ℚ) / ((2 : ℚ) + 1)) ^ k *
            (1 + (2 : ℚ) ^ (0 - k)) := by
  rw [Finset.sum_range_one, Finset.sum_range_one, leibnizNumber_zero_zero]; norm_num

/-- At $n = 1$ and $t = 2 > 0$ (with $t + 1 = 3 \neq 0$), $\sum_{k=0}^{1} \boldsymbol{l}(1, k) 2^k
= \frac{3}{2}$, whereas the unshifted sum $\frac{1}{t + 1} \sum_{k=0}^{1} \frac{1}{1 - k + 1}
\left(\frac{t}{t + 1}\right)^k (1 + t^{1 - k})$ evaluates to $\frac{17}{18} \neq \frac{3}{2}$. -/
theorem printed_rev_inv_succ_counterexample_one :
    (∑ k ∈ Finset.range (1 + 1), leibnizNumber 1 k * (2 : ℚ) ^ k) = 3 / 2 ∧
      (1 / ((2 : ℚ) + 1) * ∑ k ∈ Finset.range (1 + 1),
        (1 / ((1 - k + 1 : ℕ) : ℚ)) * ((2 : ℚ) / ((2 : ℚ) + 1)) ^ k *
          (1 + (2 : ℚ) ^ (1 - k))) = 17 / 18 ∧
      (∑ k ∈ Finset.range (1 + 1), leibnizNumber 1 k * (2 : ℚ) ^ k) ≠
        1 / ((2 : ℚ) + 1) * ∑ k ∈ Finset.range (1 + 1),
          (1 / ((1 - k + 1 : ℕ) : ℚ)) * ((2 : ℚ) / ((2 : ℚ) + 1)) ^ k *
            (1 + (2 : ℚ) ^ (1 - k)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    leibnizNumber_one_zero, leibnizNumber_one_one]; norm_num

/-- Refutation over $\mathbb{R}$ of the unshifted $(1 + t^{n - k})$ variant of the reflected
harmonic-power sum even under $t + 1 \neq 0$. -/
theorem not_forall_printed_rev_inv_succ_real :
    ¬ ∀ (n : ℕ) (t : ℝ), t + 1 ≠ 0 →
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k =
        1 / (t + 1) * ∑ k ∈ Finset.range (n + 1),
          (1 / ((n - k + 1 : ℕ) : ℝ)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k)) := by
  intro hall
  have h0 := hall 0 2 (by norm_num)
  rw [Finset.sum_range_one, Finset.sum_range_one, leibnizNumber_zero_zero] at h0
  norm_num at h0

/-- Index-reflection equivalence ($j = n - k$) between the repaired reflected sum and the forward
harmonic-power sum over any field $K$. -/
theorem rev_inv_succ_rhs_eq_inv_succ_rhs {K : Type*} [Field K] (n : ℕ) (t : K) :
    1 / (t + 1) * ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k + 1 : ℕ) : K)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k + 1)) =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        (1 / ((j + 1 : ℕ) : K)) * (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1)) := by
  rw [add_comm t 1]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun j ↦ (1 / ((j + 1 : ℕ) : K)) * (t / (1 + t)) ^ (n - j) * (1 + t ^ (j + 1))) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hkn]

/-- Reflected harmonic-power identity
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k = \frac{1}{t + 1} \sum_{k=0}^{n} \frac{1}{n - k + 1}
\left(\frac{t}{t + 1}\right)^k (1 + t^{n - k + 1})$ over any characteristic-zero field $K$ for
$t + 1 \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_rev_inv_succ {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {t : K} (ht : t + 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k =
      1 / (t + 1) * ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k + 1 : ℕ) : K)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k + 1)) := by
  rw [rev_inv_succ_rhs_eq_inv_succ_rhs]
  exact sum_leibnizNumber_mul_pow_eq_inv_succ n (by rwa [add_comm])

/-- Rational specialization of `sum_leibnizNumber_mul_pow_eq_rev_inv_succ` for $t + 1 \neq 0$. -/
theorem sum_leibnizNumber_mul_pow_eq_rev_inv_succ_rat (n : ℕ) {t : ℚ} (ht : t + 1 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k * t ^ k =
      1 / (t + 1) * ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k + 1 : ℕ) : ℚ)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k + 1)) := by
  simpa using sum_leibnizNumber_mul_pow_eq_rev_inv_succ (K := ℚ) n ht

/-- Summability of the reflected harmonic-power generating series whenever $\lvert u \rvert < 1$,
$\lvert u t \rvert < 1$, and $t + 1 \neq 0$. -/
theorem summable_sum_rev_inv_succ_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (ht : t + 1 ≠ 0) :
    Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (1 / ((n - k + 1 : ℕ) : ℝ)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k + 1)) * u ^ n) := by
  refine ((summable_leibnizPolyEval_mul_pow hu hut).mul_left (t + 1)).congr fun n ↦ ?_
  rw [leibnizPolyEval_eq_sum]
  have hlhs : ∑ k ∈ Finset.range (n + 1), algebraMap ℚ ℝ (leibnizNumber n k) * t ^ k =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [eq_ratCast]
  rw [hlhs, sum_leibnizNumber_mul_pow_eq_rev_inv_succ n ht, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel ht, one_mul, Finset.sum_mul]

/-- Convergent real double-series identity
$\sum_{n=0}^{\infty} \sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k u^n = \frac{1}{t + 1}
\sum_{n=0}^{\infty} \sum_{k=0}^{n} \frac{1}{n - k + 1} \left(\frac{t}{t + 1}\right)^k
(1 + t^{n - k + 1}) u^n$ for $\lvert u \rvert < 1$, $\lvert u t \rvert < 1$, and $t + 1 \neq 0$. -/
theorem tsum_sum_leibnizNumber_eq_tsum_rev_inv_succ {t u : ℝ} (hu : |u| < 1)
    (hut : |u * t| < 1) (ht : t + 1 ≠ 0) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k * u ^ n) =
      1 / (t + 1) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k + 1 : ℕ) : ℝ)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k + 1)) * u ^ n := by
  have hsum := (summable_sum_rev_inv_succ_mul_pow hu hut ht).hasSum.mul_left (1 / (t + 1))
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq
  rw [← Finset.sum_mul, sum_leibnizNumber_mul_pow_eq_rev_inv_succ n ht, mul_assoc, Finset.sum_mul]

/-- Active interior double-series counterexample at $(t, u) = (2, 1 / 4)$ (with $u \neq 0$,
$\lvert u \rvert < 1$, $\lvert u t \rvert < 1$, $t + 1 \neq 0$, and $(1 - u)(1 - t u) \neq 1$):
both series converge, yet replacing $(1 + t^{n - k + 1})$ by $(1 + t^{n - k})$ strictly lowers the
right-hand side. -/
theorem printed_tsum_rev_inv_succ_counterexample :
    (1 / 4 : ℝ) ≠ 0 ∧ |(1 / 4 : ℝ)| < 1 ∧ |(1 / 4 : ℝ) * 2| < 1 ∧ (2 : ℝ) + 1 ≠ 0 ∧
      (1 - (1 / 4 : ℝ)) * (1 - 2 * (1 / 4 : ℝ)) ≠ 1 ∧
      Summable (fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ n) ∧
      Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k + 1 : ℕ) : ℝ)) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ k * (1 + (2 : ℝ) ^ (n - k)) *
          (1 / 4 : ℝ) ^ n) ∧
      (∑' n : ℕ,
        ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ n) ≠
        1 / ((2 : ℝ) + 1) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (1 / ((n - k + 1 : ℕ) : ℝ)) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ k *
            (1 + (2 : ℝ) ^ (n - k)) * (1 / 4 : ℝ) ^ n := by
  let f : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    (1 / ((n - k + 1 : ℕ) : ℝ)) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ k * (1 + (2 : ℝ) ^ (n - k)) *
      (1 / 4 : ℝ) ^ n
  let g : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    (1 / ((n - k + 1 : ℕ) : ℝ)) * ((2 : ℝ) / ((2 : ℝ) + 1)) ^ k * (1 + (2 : ℝ) ^ (n - k + 1)) *
      (1 / 4 : ℝ) ^ n
  have hlhs : Summable (fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ n) :=
    (hasSum_sum_leibnizNumber_mul_pow (t := (2 : ℝ)) (u := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)).summable
  have hg : Summable g :=
    summable_sum_rev_inv_succ_mul_pow (t := (2 : ℝ)) (u := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ Finset.sum_nonneg fun k _ ↦ by positivity
  have hle : ∀ n : ℕ, f n ≤ g n := fun n ↦ Finset.sum_le_sum fun k _ ↦ by
    have hpow : (2 : ℝ) ^ (n - k) ≤ (2 : ℝ) ^ (n - k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    gcongr
  have hf : Summable f := hg.of_nonneg_of_le hf_nonneg hle
  have htail : ∑' n : ℕ, f (n + 1) ≤ ∑' n : ℕ, g (n + 1) :=
    ((summable_nat_add_iff 1).mpr hf).tsum_le_tsum (fun n ↦ hle (n + 1))
      ((summable_nat_add_iff 1).mpr hg)
  have hf0 : f 0 = 2 := by dsimp [f]; norm_num
  have hg0 : g 0 = 3 := by dsimp [g]; norm_num
  have hlt : 1 / ((2 : ℝ) + 1) * ∑' n : ℕ, f n < 1 / ((2 : ℝ) + 1) * ∑' n : ℕ, g n := by
    linarith [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add]
  have heq := tsum_sum_leibnizNumber_eq_tsum_rev_inv_succ (t := (2 : ℝ)) (u := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hlhs, hf, ?_⟩
  change _ ≠ 1 / ((2 : ℝ) + 1) * ∑' n : ℕ, f n
  rw [heq]; exact hlt.ne'

/-- Refutation over $\mathbb{R}$ of the unshifted $(1 + t^{n - k})$ double-series identity under
all active-domain guards $u \neq 0$, $\lvert u \rvert < 1$, $\lvert u t \rvert < 1$,
$t + 1 \neq 0$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem not_forall_printed_tsum_rev_inv_succ :
    ¬ ∀ (t u : ℝ), u ≠ 0 → |u| < 1 → |u * t| < 1 → t + 1 ≠ 0 → (1 - u) * (1 - t * u) ≠ 1 →
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k * u ^ n) =
        1 / (t + 1) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (1 / ((n - k + 1 : ℕ) : ℝ)) * (t / (t + 1)) ^ k * (1 + t ^ (n - k)) * u ^ n := by
  intro hall
  obtain ⟨hu0, hu, hut, ht, hden, _, _, hne⟩ := printed_tsum_rev_inv_succ_counterexample
  exact hne (hall 2 (1 / 4) hu0 hu hut ht hden)

end ReflectedIdentity

/-! ### Row-sum and inverse-binomial identities -/

section InverseBinomialIdentities

/-- Row-sum identity
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) = \sum_{k=0}^{n} \frac{1}{(n - k + 1) 2^k}$ over any
characteristic-zero field $K$. -/
theorem sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) =
      ∑ k ∈ Finset.range (n + 1), 1 / (((n - k + 1 : ℕ) : K) * (2 : K) ^ k) := by
  have h1 := sum_leibnizNumber_mul_pow_eq_rev_inv_succ (K := K) n
    (t := (1 : K)) (by norm_num)
  simp only [one_pow, mul_one, one_add_one_eq_two, div_pow] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k h2
  have hn1 : ((n - k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [h2, h2k, hn1]

/-- Rational specialization of `sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow`. -/
theorem sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k =
      ∑ k ∈ Finset.range (n + 1), 1 / (((n - k + 1 : ℕ) : ℚ) * (2 : ℚ) ^ k) := by
  simpa using sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow (K := ℚ) n

/-- Inverse-binomial polynomial identity
$\sum_{k=0}^{n} \frac{t^k}{(n + 1)\binom{n}{k}} = \frac{1}{1 + t} \sum_{j=0}^{n}
\frac{1 + t^{j + 1}}{j + 1} \left(\frac{t}{1 + t}\right)^{n - j}$ over any characteristic-zero
field $K$ for $1 + t \neq 0$. -/
theorem sum_pow_div_succ_mul_choose_eq {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {t : K} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), t ^ k / (((n + 1 : ℕ) : K) * (n.choose k : K)) =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        ((1 + t ^ (j + 1)) / ((j + 1 : ℕ) : K)) * (t / (1 + t)) ^ (n - j) := by
  have hlhs : ∑ k ∈ Finset.range (n + 1), t ^ k / (((n + 1 : ℕ) : K) * (n.choose k : K)) =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) * t ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [leibnizNumber_def]
    push_cast; ring
  rw [hlhs, sum_leibnizNumber_mul_pow_eq_inv_succ n ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rational specialization of `sum_pow_div_succ_mul_choose_eq` for $1 + t \neq 0$. -/
theorem sum_pow_div_succ_mul_choose_eq_rat (n : ℕ) {t : ℚ} (ht : 1 + t ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), t ^ k / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      1 / (1 + t) * ∑ j ∈ Finset.range (n + 1),
        ((1 + t ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) * (t / (1 + t)) ^ (n - j) := by
  simpa using sum_pow_div_succ_mul_choose_eq (K := ℚ) n ht

/-- Inverse-binomial row sum
$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = \sum_{j=0}^{n} \frac{2^{j - n}}{j + 1}$ over any
characteristic-zero field $K$. -/
theorem sum_inv_succ_mul_choose_eq_sum_two_zpow {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : K) * (n.choose k : K)) =
      ∑ j ∈ Finset.range (n + 1), (2 : K) ^ ((j : ℤ) - (n : ℤ)) / ((j + 1 : ℕ) : K) := by
  have h1 := sum_pow_div_succ_mul_choose_eq (K := K) n (t := (1 : K)) (by norm_num)
  simp only [one_pow, one_add_one_eq_two, div_pow] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hz : ((j : ℤ) - (n : ℤ)) = -((n - j : ℕ) : ℤ) := by omega
  rw [hz, zpow_neg, zpow_natCast]
  have h2pow : (2 : K) ^ (n - j) ≠ 0 := pow_ne_zero (n - j) h2
  have hj1 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp [h2, h2pow, hj1]

/-- Rational specialization of `sum_inv_succ_mul_choose_eq_sum_two_zpow`. -/
theorem sum_inv_succ_mul_choose_eq_sum_two_zpow_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (2 : ℚ) ^ ((j : ℤ) - (n : ℤ)) / ((j + 1 : ℕ) : ℚ) := by
  simpa using sum_inv_succ_mul_choose_eq_sum_two_zpow (K := ℚ) n

/-- Index-reflection equivalence ($j = n - k$) between $\sum_{j=0}^{n} \frac{2^{j - n}}{j + 1}$
and $\sum_{k=0}^{n} \frac{1}{(n - k + 1) 2^k}$ over any field $K$. -/
theorem sum_two_zpow_div_succ_eq_sum_inv_succ_mul_two_pow {K : Type*} [Field K] (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 : K) ^ ((j : ℤ) - (n : ℤ)) / ((j + 1 : ℕ) : K) =
      ∑ k ∈ Finset.range (n + 1), 1 / (((n - k + 1 : ℕ) : K) * (2 : K) ^ k) := by
  rw [← Finset.sum_range_reflect
    (fun j ↦ (2 : K) ^ ((j : ℤ) - (n : ℤ)) / ((j + 1 : ℕ) : K)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hz : (((n - k : ℕ) : ℤ) - (n : ℤ)) = -(k : ℤ) := by omega
  simp only [Nat.add_sub_cancel]
  rw [hz, zpow_neg, zpow_natCast, inv_eq_one_div, div_div, mul_comm ((2 : K) ^ k)]

/-- Forward dyadic-harmonic representation
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) = \sum_{j=0}^{n} \frac{2^{j - n}}{j + 1}$ over any
characteristic-zero field $K$, combining the definition of `leibnizNumber` with
`sum_inv_succ_mul_choose_eq_sum_two_zpow` (equivalently
`sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow` and
`sum_two_zpow_div_succ_eq_sum_inv_succ_mul_two_pow`). -/
theorem sum_leibnizNumber_eq_sum_two_zpow {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) =
      ∑ j ∈ Finset.range (n + 1), (2 : K) ^ ((j : ℤ) - (n : ℤ)) / ((j + 1 : ℕ) : K) := by
  rw [sum_leibnizNumber_eq_sum_inv_succ_mul_two_pow,
    sum_two_zpow_div_succ_eq_sum_inv_succ_mul_two_pow]

end InverseBinomialIdentities

/-! ### Changhee and $Y_{n-j}(-1)$ inverse-binomial identities and counterexamples -/

section ChangheeAndSimsekYIdentities

/-- At $n = 1$, $\sum_{k=0}^{1} \frac{1}{(1 + 1)\binom{1}{k}} = 1$, whereas the inverted-Changhee
sum $\sum_{j=0}^{1} \frac{(-1)^{1 - j} (1 - j)!}{(j + 1) Ch_{1 - j}}$ evaluates to
$\frac{5}{2} \neq 1$. -/
theorem printed_inv_changhee_counterexample_one :
    (∑ k ∈ Finset.range (1 + 1), 1 / (((1 + 1 : ℕ) : ℚ) * ((1 : ℕ).choose k : ℚ))) = 1 ∧
      (∑ j ∈ Finset.range (1 + 1),
        (-1 : ℚ) ^ (1 - j) * ((1 - j).factorial : ℚ) /
          (((j + 1 : ℕ) : ℚ) * changheeNumber (1 - j))) = 5 / 2 ∧
      (∑ k ∈ Finset.range (1 + 1), 1 / (((1 + 1 : ℕ) : ℚ) * ((1 : ℕ).choose k : ℚ))) ≠
        ∑ j ∈ Finset.range (1 + 1),
          (-1 : ℚ) ^ (1 - j) * ((1 - j).factorial : ℚ) /
            (((j + 1 : ℕ) : ℚ) * changheeNumber (1 - j)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [changheeNumber_zero, changheeNumber_one]

/-- Refutation over $\mathbb{R}$ of the inverted-Changhee display placing $Ch_{n - j}$ in the
denominator and $(n - j)!$ in the numerator. -/
theorem not_forall_printed_inv_changhee :
    ¬ ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * ((n - j).factorial : ℝ) /
            (((j + 1 : ℕ) : ℝ) * (changheeNumber (n - j) : ℝ)) := by
  intro hall
  have h1 := hall 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one] at h1
  norm_num [changheeNumber_zero, changheeNumber_one] at h1

/-- At $n = 1$, $\sum_{k=0}^{1} \frac{1}{(1 + 1)\binom{1}{k}} = 1$, whereas the inverted
$Y_{1 - j}(-1)$ sum $-\sum_{j=0}^{1} \frac{(1 - j)!}{(j + 1) Y_{1 - j}(-1)}$ evaluates to
$\frac{5}{2} \neq 1$. -/
theorem printed_inv_simsekY_counterexample_one :
    (∑ k ∈ Finset.range (1 + 1), 1 / (((1 + 1 : ℕ) : ℚ) * ((1 : ℕ).choose k : ℚ))) = 1 ∧
      (-∑ j ∈ Finset.range (1 + 1),
        ((1 - j).factorial : ℚ) /
          (((j + 1 : ℕ) : ℚ) * simsekYNumber (1 - j) (-1 : ℚ))) = 5 / 2 ∧
      (∑ k ∈ Finset.range (1 + 1), 1 / (((1 + 1 : ℕ) : ℚ) * ((1 : ℕ).choose k : ℚ))) ≠
        -∑ j ∈ Finset.range (1 + 1),
          ((1 - j).factorial : ℚ) /
            (((j + 1 : ℕ) : ℚ) * simsekYNumber (1 - j) (-1 : ℚ)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [simsekYNumber_zero, simsekYNumber_one]

/-- Refutation over $\mathbb{R}$ of the inverted $Y_{n - j}(-1)$ display placing $Y_{n - j}(-1)$ in
the denominator and $(n - j)!$ in the numerator. -/
theorem not_forall_printed_inv_simsekY :
    ¬ ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
        -∑ j ∈ Finset.range (n + 1),
          ((n - j).factorial : ℝ) /
            (((j + 1 : ℕ) : ℝ) * simsekYNumber (n - j) (-1 : ℝ)) := by
  intro hall
  have h1 := hall 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one] at h1
  norm_num [simsekYNumber_zero, simsekYNumber_one] at h1

/-- Changhee representation of the inverse-binomial row sum:
$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = \sum_{j=0}^{n}
\frac{(-1)^{n - j} Ch_{n - j}}{(j + 1)(n - j)!}$ over any characteristic-zero field $K$. -/
theorem sum_inv_succ_mul_choose_eq_sum_changhee {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : K) * (n.choose k : K)) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - j) * (changheeNumber (n - j) : K) /
          (((j + 1 : ℕ) : K) * ((n - j).factorial : K)) := by
  rw [sum_inv_succ_mul_choose_eq_sum_two_zpow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hz : ((j : ℤ) - (n : ℤ)) = -((n - j : ℕ) : ℤ) := by omega
  rw [hz, zpow_neg, zpow_natCast, changheeNumber_eq]
  push_cast
  have hfac : (((n - j).factorial : K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hj1 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have h2pow : (2 : K) ^ (n - j) ≠ 0 := pow_ne_zero (n - j) two_ne_zero
  have hsign : (-1 : K) ^ (n - j) * (-1 : K) ^ (n - j) = 1 := by rw [← mul_pow]; simp
  have hnum : (-1 : K) ^ (n - j) *
      ((-1 : K) ^ (n - j) * ((n - j).factorial : K) / (2 : K) ^ (n - j)) =
      ((n - j).factorial : K) / (2 : K) ^ (n - j) := by
    rw [← mul_div_assoc, ← mul_assoc, hsign, one_mul]
  rw [hnum]
  field_simp [hfac, hj1, h2pow]

/-- Rational specialization of `sum_inv_succ_mul_choose_eq_sum_changhee`. -/
theorem sum_inv_succ_mul_choose_eq_sum_changhee_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * changheeNumber (n - j) /
          (((j + 1 : ℕ) : ℚ) * ((n - j).factorial : ℚ)) := by
  simpa using sum_inv_succ_mul_choose_eq_sum_changhee (K := ℚ) n

/-- Representation of the inverse-binomial row sum via Simsek's numbers $Y_{n - j}(-1)$:
$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = -\sum_{j=0}^{n}
\frac{Y_{n - j}(-1)}{(j + 1)(n - j)!}$ over any characteristic-zero field $K$. -/
theorem sum_inv_succ_mul_choose_eq_neg_sum_simsekY {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : K) * (n.choose k : K)) =
      -∑ j ∈ Finset.range (n + 1),
        simsekYNumber (n - j) (-1 : K) /
          (((j + 1 : ℕ) : K) * ((n - j).factorial : K)) := by
  rw [sum_inv_succ_mul_choose_eq_sum_changhee, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hch := changheeNumber_eq_neg_one_pow_mul_simsekYNumber (K := K) (n - j)
  rw [eq_ratCast] at hch
  rw [hch, pow_succ (-1 : K) (n - j)]
  have hsign : (-1 : K) ^ (n - j) * (-1 : K) ^ (n - j) = 1 := by rw [← mul_pow]; simp
  rw [← neg_div]
  congr 1
  linear_combination simsekYNumber (n - j) (-1 : K) * (-1 : K) * hsign

/-- Rational specialization of `sum_inv_succ_mul_choose_eq_neg_sum_simsekY`. -/
theorem sum_inv_succ_mul_choose_eq_neg_sum_simsekY_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      -∑ j ∈ Finset.range (n + 1),
        simsekYNumber (n - j) (-1 : ℚ) /
          (((j + 1 : ℕ) : ℚ) * ((n - j).factorial : ℚ)) := by
  simpa using sum_inv_succ_mul_choose_eq_neg_sum_simsekY (K := ℚ) n

end ChangheeAndSimsekYIdentities

/-! ### Row-sum formal power series, harmonic difference identity, and Cauchy product -/

section LeibnizRowSumSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal ordinary generating power series
$\mathcal{G}_l(1, X) = \sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \boldsymbol{l}(n, k)\right) X^n
\in R\llbracket X \rrbracket$ of the Leibnitz row sums over a commutative $\mathbb{Q}$-algebra $R$.
-/
noncomputable def leibnizRowSumSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (∑ k ∈ Finset.range (n + 1), leibnizNumber n k)

variable {R}

/-- Unfolding identity for `leibnizRowSumSeries`. -/
theorem leibnizRowSumSeries_def :
    leibnizRowSumSeries R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (∑ k ∈ Finset.range (n + 1), leibnizNumber n k) := rfl

@[simp, grind =]
theorem coeff_leibnizRowSumSeries (n : ℕ) :
    PowerSeries.coeff n (leibnizRowSumSeries R) =
      algebraMap ℚ R (∑ k ∈ Finset.range (n + 1), leibnizNumber n k) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_leibnizRowSumSeries :
    PowerSeries.constantCoeff (leibnizRowSumSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_leibnizRowSumSeries,
    Finset.sum_range_one, leibnizNumber_zero_zero, map_one]

@[simp]
theorem map_leibnizRowSumSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (leibnizRowSumSeries R) = leibnizRowSumSeries S := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [RingHom.map_rat_algebraMap]

/-- Evaluating the polynomial variable $X \mapsto 1$ in `leibnizGenSeries R` recovers
`leibnizRowSumSeries R`. -/
@[simp]
theorem map_evalRingHom_one_leibnizGenSeries :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (leibnizGenSeries R) =
      leibnizRowSumSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_leibnizGenSeries, coeff_leibnizRowSumSeries,
    Polynomial.coe_evalRingHom, Polynomial.eval_map_algebraMap]
  simp [leibnizPoly_def]

/-- Formal generating functional equation $\mathcal{G}_D(-X) = \left(1 - \frac{1}{2} X\right)
\mathcal{G}_l(1, X)$ in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra
ring $R$. -/
theorem rescale_neg_one_daehee_eq :
    PowerSeries.rescale (-1 : R) (PowerSeries.daehee R) =
      (1 - PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X) * leibnizRowSumSeries R := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero =>
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_daehee, sub_mul, one_mul, map_sub,
      mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul, sub_zero,
      coeff_leibnizRowSumSeries, Finset.sum_range_one, leibnizNumber_zero_zero]
    simp
  | succ n =>
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_daehee, daeheeNumber_div_factorial, sub_mul,
      one_mul, map_sub, mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_leibnizRowSumSeries,
      coeff_leibnizRowSumSeries]
    have hrec := congrArg (Polynomial.eval 1) (one_add_X_mul_leibnizPoly_succ_sub n)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, eval_leibnizPoly_one,
      one_pow, one_mul] at hrec
    have h1 : (∑ k ∈ Finset.range (n + 2), leibnizNumber (n + 1) k) -
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n + 1), leibnizNumber n k =
        1 / ((n + 2 : ℕ) : ℚ) := by
      linarith
    have hmap := congrArg (algebraMap ℚ R) h1
    simp only [map_sub, map_mul] at hmap
    have hd : (-1 : R) ^ (n + 1) *
        algebraMap ℚ R ((-1 : ℚ) ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℚ)) =
        algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ)) := by
      have hq : ((-1 : ℚ) ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℚ)) =
          (-1 : ℚ) ^ (n + 1) * (1 / ((n + 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hq, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
      simp
    rw [hd, ← hmap]

end LeibnizRowSumSeries

section RowSumRecurrenceAndCauchy

/-- Real analytic functional equation $\frac{\log(1 - u)}{-u} = \left(1 - \frac{u}{2}\right)
\mathcal{G}_l(1, u)$ for $\lvert u \rvert < 1$ and $u \neq 0$. -/
theorem daeheeGen_neg_eq_one_sub_half_mul_leibnizGenFun_one {u : ℝ} (hu : |u| < 1)
    (hu0 : u ≠ 0) :
    Real.log (1 - u) / (-u) = (1 - u / 2) * leibnizGenFun 1 u := by
  rw [leibnizGenFun_def]
  have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
  have h2sub : 2 - u ≠ 0 := by linarith [(abs_lt.mp hu).2]
  have hden : (1 - u) * (1 - 1 * u) - 1 = (-u) * (2 - u) := by ring
  have hhalf : 1 - u / 2 = (2 - u) / 2 := by ring
  rw [mul_one, hden, hhalf]
  field_simp [hnu0, h2sub]; ring

/-- Convergent real series form of $\mathcal{G}_D(-u) = \left(1 - \frac{u}{2}\right)
\mathcal{G}_l(1, u)$ valid across the entire open unit disk $\lvert u \rvert < 1$ (including
$u = 0$). -/
theorem tsum_daeheeNumber_neg_eq_one_sub_half_mul_tsum {u : ℝ} (hu : |u| < 1) :
    (∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ))) =
      (1 - u / 2) * ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * u ^ n := by
  by_cases hu0 : u = 0
  · subst hu0
    have hl : (∑' n : ℕ, (daeheeNumber n : ℝ) * ((-0 : ℝ) ^ n / (n.factorial : ℝ))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    have hr : (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * (0 : ℝ) ^ n) =
        1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    rw [hl, hr]; norm_num
  · have hnu : |-u| < 1 := by rwa [abs_neg]
    have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
    have hd := Real.tsum_daeheeNumber_div_factorial hnu hnu0
    have h1 : 1 + -u = 1 - u := by ring
    rw [h1] at hd
    have hden : (1 - u) * (1 - 1 * u) ≠ 1 := by
      intro heq
      have hfac : u * (u - 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hu2
      · exact hu0 rfl
      · linarith [(abs_lt.mp hu).2]
    have hl := tsum_leibnizPolyEval_mul_pow (t := (1 : ℝ)) hu (by simpa using hu) hden
    have hl' : (∑' n : ℕ, leibnizPolyEval n (1 : ℝ) * u ^ n) =
        ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * u ^ n := by
      refine tsum_congr fun n ↦ ?_
      rw [leibnizPolyEval_one]
      rfl
    rw [← hd, daeheeGen_neg_eq_one_sub_half_mul_leibnizGenFun_one hu hu0, hl, hl']

/-- Two-term Leibnitz row-sum identity in terms of the Daehee numbers: for $1 \le n$,
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) - \frac{1}{2} \sum_{k=0}^{n - 1} \boldsymbol{l}(n - 1, k) =
\frac{(-1)^n}{n!} D_n$ over any characteristic-zero field $K$. -/
theorem sum_leibnizNumber_sub_half_pred_eq_daehee {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) -
        (1 / 2 : K) * ∑ k ∈ Finset.range (n - 1 + 1), (leibnizNumber (n - 1) k : K) =
      (-1 : K) ^ n / (n.factorial : K) * (daeheeNumber n : K) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hfe := congrArg (PowerSeries.coeff (m + 1)) (rescale_neg_one_daehee_eq (R := K))
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_daehee, sub_mul, one_mul, map_sub,
    mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, coeff_leibnizRowSumSeries,
    coeff_leibnizRowSumSeries] at hfe
  simp only [Nat.add_sub_cancel, eq_ratCast, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat] at hfe ⊢
  rw [← hfe]; ring

/-- Rational specialization of `sum_leibnizNumber_sub_half_pred_eq_daehee` for $1 \le n$. -/
theorem sum_leibnizNumber_sub_half_pred_eq_daehee_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k -
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n - 1 + 1), leibnizNumber (n - 1) k =
      (-1 : ℚ) ^ n / (n.factorial : ℚ) * daeheeNumber n := by
  simpa using sum_leibnizNumber_sub_half_pred_eq_daehee (K := ℚ) hn

/-- Two-term harmonic row-sum identity: for $1 \le n$,
$\sum_{k=0}^{n} \boldsymbol{l}(n, k) - \frac{1}{2} \sum_{k=0}^{n - 1} \boldsymbol{l}(n - 1, k) =
\frac{1}{n + 1}$ over any characteristic-zero field $K$. -/
theorem sum_leibnizNumber_sub_half_pred_eq_inv_succ {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : K) -
        (1 / 2 : K) * ∑ k ∈ Finset.range (n - 1 + 1), (leibnizNumber (n - 1) k : K) =
      1 / ((n + 1 : ℕ) : K) := by
  rw [sum_leibnizNumber_sub_half_pred_eq_daehee hn]
  have hd : ((daeheeNumber n : K) / (n.factorial : K)) =
      (-1 : K) ^ n / ((n + 1 : ℕ) : K) := by
    have hq := congrArg (algebraMap ℚ K) (daeheeNumber_div_factorial n)
    simpa [eq_ratCast] using hq
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; simp
  calc
    (-1 : K) ^ n / (n.factorial : K) * (daeheeNumber n : K)
      = (-1 : K) ^ n * ((daeheeNumber n : K) / (n.factorial : K)) := by ring
    _ = (-1 : K) ^ n * ((-1 : K) ^ n / ((n + 1 : ℕ) : K)) := by rw [hd]
    _ = 1 / ((n + 1 : ℕ) : K) := by rw [mul_div_assoc', hsign]

/-- Rational specialization of `sum_leibnizNumber_sub_half_pred_eq_inv_succ` for $1 \le n$. -/
theorem sum_leibnizNumber_sub_half_pred_eq_inv_succ_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k -
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n - 1 + 1), leibnizNumber (n - 1) k =
      1 / ((n + 1 : ℕ) : ℚ) := by
  simpa using sum_leibnizNumber_sub_half_pred_eq_inv_succ (K := ℚ) hn

/-- Sharpness witness for `1 ≤ n` in `sum_leibnizNumber_sub_half_pred_eq_daehee` and
`sum_leibnizNumber_sub_half_pred_eq_inv_succ`: at $n = 0$, truncated subtraction $0 - 1 = 0$
yields $\frac{1}{2}$ on the left-hand side while both $\frac{(-1)^0}{0!} D_0$ and $\frac{1}{0 + 1}$
equal $1$. -/
theorem sum_leibnizNumber_sub_half_pred_counterexample_zero :
    (∑ k ∈ Finset.range (0 + 1), leibnizNumber 0 k -
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (0 - 1 + 1), leibnizNumber (0 - 1) k) = 1 / 2 ∧
    (-1 : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ) * daeheeNumber 0 = 1 ∧
    (1 / ((0 + 1 : ℕ) : ℚ)) = 1 := by
  rw [show 0 - 1 = 0 from rfl, Finset.sum_range_one, leibnizNumber_zero_zero,
    Nat.factorial_zero, daeheeNumber_zero]; norm_num

/-- Absolute summability of $\sum_{n=0}^{\infty} \frac{u^n}{n + 1}$ on $\lvert u \rvert < 1$. -/
theorem summable_pow_div_succ {u : ℝ} (hu : |u| < 1) :
    Summable (fun n : ℕ ↦ u ^ n / ((n + 1 : ℕ) : ℝ)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) hu) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  have hn1 : (1 : ℝ) ≤ |((n + 1 : ℕ) : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_pos n
  exact div_le_self (pow_nonneg (abs_nonneg u) n) hn1

/-- Absolute summability of $\sum_{n=0}^{\infty} \frac{u^n}{2^n}$ on $\lvert u \rvert < 1$. -/
theorem summable_pow_div_two_pow {u : ℝ} (hu : |u| < 1) :
    Summable (fun n : ℕ ↦ u ^ n / (2 : ℝ) ^ n) := by
  have hu2 : |u / 2| < 1 := by rw [abs_div, Nat.abs_ofNat]; linarith
  exact (summable_geometric_of_abs_lt_one hu2).congr fun n ↦ div_pow u 2 n

/-- Summability of $\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \frac{2^{k - n}}{k + 1}\right) u^n$
on $\lvert u \rvert < 1$. -/
theorem summable_sum_two_zpow_div_succ_mul_pow {u : ℝ} (hu : |u| < 1) :
    Summable (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / ((k + 1 : ℕ) : ℝ)) *
        u ^ n) := by
  refine (summable_leibnizPolyEval_mul_pow (t := (1 : ℝ)) hu (by simpa using hu)).congr fun n ↦ ?_
  rw [leibnizPolyEval_one]
  congr 1
  have hlhs : ∑ k ∈ Finset.range (n + 1), algebraMap ℚ ℝ (leibnizNumber n k) =
      ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [eq_ratCast]
  rw [hlhs, sum_leibnizNumber_eq_sum_two_zpow]

/-- Cauchy-product identity
$\left(\sum_{n=0}^{\infty} \frac{u^n}{n + 1}\right)
\left(\sum_{n=0}^{\infty} \frac{u^n}{2^n}\right) =
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \frac{2^{k - n}}{k + 1}\right) u^n$ for all
$\lvert u \rvert < 1$. -/
theorem mul_tsum_pow_div_succ_eq_tsum_two_zpow {u : ℝ} (hu : |u| < 1) :
    (∑' n : ℕ, u ^ n / ((n + 1 : ℕ) : ℝ)) * (∑' n : ℕ, u ^ n / (2 : ℝ) ^ n) =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / ((k + 1 : ℕ) : ℝ)) *
          u ^ n := by
  have hf_norm : Summable (fun n : ℕ ↦ ‖u ^ n / ((n + 1 : ℕ) : ℝ)‖) := by
    refine (summable_pow_div_succ (u := |u|) (by rwa [abs_abs])).congr fun n ↦ ?_
    have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn0]
  have hg_norm : Summable (fun n : ℕ ↦ ‖u ^ n / (2 : ℝ) ^ n‖) := by
    refine (summable_pow_div_two_pow (u := |u|) (by rwa [abs_abs])).congr fun n ↦ ?_
    have h20 : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg h20]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hu_split : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hz : ((k : ℤ) - (n : ℤ)) = -((n - k : ℕ) : ℤ) := by omega
  rw [hz, zpow_neg, zpow_natCast, hu_split]
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) two_ne_zero
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [h2pow, hk1]

/-- Factorization $\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \boldsymbol{l}(n, k)\right) u^n =
\left(\sum_{n=0}^{\infty} \frac{u^n}{n + 1}\right) \left(\sum_{n=0}^{\infty} \frac{u^n}{2^n}\right)$
for all $\lvert u \rvert < 1$, derived from the Daehee functional equation on the unit disk. -/
theorem tsum_sum_leibnizNumber_mul_pow_eq_mul_tsum {u : ℝ} (hu : |u| < 1) :
    (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * u ^ n) =
      (∑' n : ℕ, u ^ n / ((n + 1 : ℕ) : ℝ)) * (∑' n : ℕ, u ^ n / (2 : ℝ) ^ n) := by
  have hfe := tsum_daeheeNumber_neg_eq_one_sub_half_mul_tsum hu
  have hu2 : 1 - u / 2 ≠ 0 := by linarith [(abs_lt.mp hu).2]
  have hd_eq : (∑' n : ℕ, (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ))) =
      ∑' n : ℕ, u ^ n / ((n + 1 : ℕ) : ℝ) := by
    refine tsum_congr fun n ↦ ?_
    have hq := congrArg (algebraMap ℚ ℝ) (daeheeNumber_div_factorial n)
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast] at hq
    have h1 : (daeheeNumber n : ℝ) * ((-u) ^ n / (n.factorial : ℝ)) =
        ((daeheeNumber n : ℝ) / (n.factorial : ℝ)) * (-u) ^ n := by ring
    have h2 : (-1 : ℝ) ^ n * (-u) ^ n = u ^ n := by rw [← mul_pow]; ring
    rw [h1, hq, div_mul_eq_mul_div, h2, Nat.cast_add, Nat.cast_one]
  have hgeo_eq : (1 - u / 2)⁻¹ = ∑' n : ℕ, u ^ n / (2 : ℝ) ^ n := by
    have hu2_lt : |u / 2| < 1 := by rw [abs_div, Nat.abs_ofNat]; linarith
    rw [← tsum_geometric_of_abs_lt_one hu2_lt]
    exact tsum_congr fun n ↦ div_pow u 2 n
  rw [hd_eq] at hfe
  rw [← hgeo_eq, hfe, mul_comm _ (1 - u / 2)⁻¹, ← mul_assoc, inv_mul_cancel₀ hu2, one_mul]

/-- Cauchy-product series representation
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \boldsymbol{l}(n, k)\right) u^n =
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \frac{2^{k - n}}{k + 1}\right) u^n$ for all
$\lvert u \rvert < 1$. -/
theorem tsum_sum_leibnizNumber_mul_pow_eq_tsum_two_zpow {u : ℝ} (hu : |u| < 1) :
    (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * u ^ n) =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / ((k + 1 : ℕ) : ℝ)) *
          u ^ n := by
  rw [tsum_sum_leibnizNumber_mul_pow_eq_mul_tsum hu,
    mul_tsum_pow_div_succ_eq_tsum_two_zpow hu]

end RowSumRecurrenceAndCauchy

end Papers.arxiv_2011_13701
