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

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.ChangheePolynomial

/-!
# Leibnitz Numbers, Generating Series, and Simsek's $Y_n(\lambda)$ Numbers

This module formalizes the foundational definitions, recurrence relations, combinatorial
identities, formal power-series equations, and convergent real generating functions of Section 1.2
of Yilmaz Simsek, *Construction of a generalization of the Leibnitz numbers and their properties*
(`arXiv:2011.13701v1`).

## Main declarations

- **Leibnitz numbers**:
  - `leibnizNumber`, `leibnizNumber_def`, `leibnizNumber_zero_right`, `leibnizNumber_self`,
    `leibnizNumber_zero_zero`, `leibnizNumber_one_zero`, `leibnizNumber_one_one`,
    `leibnizNumber_two_one`, `leibnizNumber_symm`, `leibnizNumber_eq_zero_of_lt`,
    `leibnizNumber_pos`, `leibnizNumber_ne_zero`, `leibnizNumber_nonneg`,
    `leibnizNumber_le_inv_succ`, `leibnizNumber_le_one`, `leibnizNumber_succ_succ`,
    `leibnizNumber_recurrence`, `leibnizNumber_succ_add_succ`, `leibnizNumber_eq_alternating_sum`,
    `leibnizNumber_eq_alternating_sum_sub`.
- **Leibnitz polynomials and generating series**:
  - `leibnizPoly`, `leibnizPoly_def`, `coeff_leibnizPoly`,
    `leibnizPoly_zero`, `leibnizPoly_one`, `leibnizPoly_ne_zero`,
    `natDegree_leibnizPoly`, `degree_leibnizPoly`, `eval_leibnizPoly_zero`,
    `eval_leibnizPoly_one`, `one_add_X_mul_leibnizPoly_succ_sub`.
  - `leibnizPolyEval`, `leibnizPolyEval_def`, `leibnizPolyEval_eq_sum`,
    `leibnizPolyEval_zero_left`, `leibnizPolyEval_zero`, `leibnizPolyEval_one`,
    `leibnizPolyEval_rat`, `one_add_mul_leibnizPolyEval_succ_sub`, `sum_leibnizNumber_le_one`.
  - `leibnizGenSeries`, `leibnizGenSeries_def`, `coeff_leibnizGenSeries`,
    `constantCoeff_leibnizGenSeries`, `map_leibnizGenSeries`,
    `one_add_X_sub_X_mul_leibnizGenSeries`,
    `one_sub_X_mul_one_sub_C_X_mul_X_sub_one_mul_leibnizGenSeries`.
  - `leibnizGenFun`, `leibnizGenFun_def`, `abs_leibnizPolyEval_mul_pow_le`,
    `summable_leibnizPolyEval_mul_pow`, `mul_tsum_leibnizPolyEval_mul_pow`,
    `hasSum_leibnizPolyEval_mul_pow`, `tsum_leibnizPolyEval_mul_pow`,
    `hasSum_sum_leibnizNumber_mul_pow`, `tsum_sum_leibnizNumber_mul_pow`.
- **Daehee, Changhee, and Simsek's $Y_n(\lambda)$ numbers**:
  - Re-exported Daehee and Changhee infrastructure (`daeheeNumber`, `PowerSeries.daehee`,
    `Real.hasSum_daeheeNumber_div_factorial`, `changheeNumber`, `changheeNumber_eq`,
    `PowerSeries.changheePoly`, `changheeGenFun`) together with the full-disk specialization
    `hasSum_changheeNumber_div_factorial`, `tsum_changheeNumber_div_factorial` on
    $\lvert u \rvert < 2$.
  - `simsekYNumber`, `simsekYNumber_def`, `simsekYNumber_zero`, `simsekYNumber_one`,
    `simsekYNumber_eq_zero_of_eq_one`, `simsekYNumber_div_factorial`, `simsekYSeries`,
    `simsekYSeries_def`, `coeff_simsekYSeries`, `constantCoeff_simsekYSeries`,
    `C_sub_one_add_C_sq_mul_X_mul_simsekYSeries`,
    `hasSum_simsekYNumber_div_factorial`, `tsum_simsekYNumber_div_factorial`,
    `changheeNumber_eq_neg_one_pow_mul_simsekYNumber`,
    `changheeNumber_eq_neg_one_pow_mul_simsekYNumber_rat`,
    `changheeNumber_eq_neg_one_pow_mul_simsekYNumber_real`, `simsekYNumber_neg_one`.
  - Concrete active-domain and guard-sharpness witnesses:
    `hasSum_leibnizPolyEval_half_third`,
    `exists_leibnizGenFun_removable_singularity`,
    `hasSum_simsekYNumber_neg_one_half`, `hasSum_simsekYNumber_two_fifth`.

## Source correspondence

- Equation (1): `leibnizNumber`, `leibnizNumber_def`, `leibnizNumber_symm`,
  `leibnizNumber_pos`, `leibnizNumber_le_one`, `leibnizNumber_eq_zero_of_lt`.
- Equations (2)–(3) and Section 1.2 polynomial evaluations:
  `leibnizPoly`, `leibnizPolyEval`, `natDegree_leibnizPoly`,
  `degree_leibnizPoly`, `eval_leibnizPoly_zero`, `eval_leibnizPoly_one`,
  `leibnizPolyEval_zero`, `leibnizPolyEval_one`, `one_add_X_mul_leibnizPoly_succ_sub`,
  `one_add_mul_leibnizPolyEval_succ_sub`, `leibnizGenSeries`,
  `one_add_X_sub_X_mul_leibnizGenSeries`,
  `one_sub_X_mul_one_sub_C_X_mul_X_sub_one_mul_leibnizGenSeries`, `leibnizGenFun`,
  `summable_leibnizPolyEval_mul_pow`, `mul_tsum_leibnizPolyEval_mul_pow`,
  `hasSum_leibnizPolyEval_mul_pow`, `tsum_leibnizPolyEval_mul_pow`,
  `hasSum_sum_leibnizNumber_mul_pow`, `tsum_sum_leibnizNumber_mul_pow`.
- Equation (4) and Section 1.2 recurrence relations:
  `leibnizNumber_zero_right`, `leibnizNumber_recurrence`, `leibnizNumber_succ_succ`,
  `leibnizNumber_succ_add_succ`, `leibnizNumber_eq_alternating_sum`,
  `leibnizNumber_eq_alternating_sum_sub`.
- Equations (5)–(8):
  `daeheeNumber`, `daeheeNumber_def`, `PowerSeries.daehee`,
  `Real.hasSum_daeheeNumber_div_factorial`, `changheeNumber`, `changheeNumber_eq`,
  `hasSum_changheeNumber_div_factorial`, `tsum_changheeNumber_div_factorial`.
- Equations (9)–(11):
  `simsekYNumber`, `simsekYNumber_def`, `simsekYNumber_div_factorial`, `simsekYSeries`,
  `C_sub_one_add_C_sq_mul_X_mul_simsekYSeries`,
  `hasSum_simsekYNumber_div_factorial`, `tsum_simsekYNumber_div_factorial`,
  `changheeNumber_eq_neg_one_pow_mul_simsekYNumber`, `simsekYNumber_neg_one`.

## Formalization notes

Formalization notes on implicit analytic domain conditions in Section 1.2 (see also `README.md`):
- In Equation (2), real convergence of $\sum_{n=0}^{\infty} L_n(t) u^n$ to
  $\frac{\log(1 - u) + \log(1 - u t)}{(1 - u)(1 - t u) - 1}$ requires $\lvert u t \rvert < 1$ in
  addition to $\lvert u \rvert < 1$, and division by $(1 - u)(1 - t u) - 1$ requires
  $(1 - u)(1 - t u) \neq 1$ (see `exists_leibnizGenFun_removable_singularity` for both $u = 0$
  and an interior point $(t', u') = (-2/3, -1/2)$). Both the cleared-denominator identity
  (`mul_tsum_leibnizPolyEval_mul_pow`) and the quotient identity
  (`hasSum_leibnizPolyEval_mul_pow`) are provided.
- In Equations (5), (7), and (9), the real exponential generating series converge for
  $u \in (-1, 1) \setminus \{0\}$, $\lvert u \rvert < 2$, and $\lambda \neq 1$ with
  $\lvert \frac{\lambda^2}{\lambda - 1} u \rvert < 1$, respectively.
-/

@[expose] public section

namespace Papers.arxiv_2011_13701

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Leibnitz numbers -/

section LeibnizNumbers

/-- The Leibnitz number $\boldsymbol{l}(n, k) = \frac{1}{(n + 1) \binom{n}{k}} \in \mathbb{Q}$.
For $k > n$, $\binom{n}{k} = 0$ and division in $\mathbb{Q}$ yields $0$. -/
def leibnizNumber (n k : ℕ) : ℚ :=
  1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ))

/-- Unfolding identity for `leibnizNumber`. -/
theorem leibnizNumber_def (n k : ℕ) :
    leibnizNumber n k = 1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) := rfl

/-- Boundary value $\boldsymbol{l}(n, 0) = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem leibnizNumber_zero_right (n : ℕ) :
    leibnizNumber n 0 = 1 / ((n + 1 : ℕ) : ℚ) := by simp [leibnizNumber_def]

@[simp, grind =]
theorem leibnizNumber_self (n : ℕ) :
    leibnizNumber n n = 1 / ((n + 1 : ℕ) : ℚ) := by simp [leibnizNumber_def]

/-- Base value $\boldsymbol{l}(0, 0) = 1$. -/
theorem leibnizNumber_zero_zero : leibnizNumber 0 0 = 1 := by norm_num [leibnizNumber_def]

/-- Small evaluation $\boldsymbol{l}(1, 0) = 1 / 2$. -/
theorem leibnizNumber_one_zero : leibnizNumber 1 0 = 1 / 2 := by norm_num [leibnizNumber_def]

/-- Small evaluation $\boldsymbol{l}(1, 1) = 1 / 2$. -/
theorem leibnizNumber_one_one : leibnizNumber 1 1 = 1 / 2 := by norm_num [leibnizNumber_def]

/-- Small evaluation $\boldsymbol{l}(2, 1) = 1 / 6$. -/
theorem leibnizNumber_two_one : leibnizNumber 2 1 = 1 / 6 := by norm_num [leibnizNumber_def]

/-- Symmetry $\boldsymbol{l}(n, n - k) = \boldsymbol{l}(n, k)$ for $k \le n$. -/
theorem leibnizNumber_symm {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber n (n - k) = leibnizNumber n k := by
  rw [leibnizNumber_def, leibnizNumber_def, Nat.choose_symm hk]

/-- Above the main diagonal ($n < k$), `leibnizNumber n k` vanishes. -/
theorem leibnizNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    leibnizNumber n k = 0 := by
  rw [leibnizNumber_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero, div_zero]

/-- Strict positivity $\boldsymbol{l}(n, k) > 0$ for $0 \le k \le n$. -/
theorem leibnizNumber_pos {n k : ℕ} (hk : k ≤ n) : 0 < leibnizNumber n k := by
  rw [leibnizNumber_def]
  have hpos : (0 : ℚ) < (n.choose k : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  positivity

/-- Non-vanishing $\boldsymbol{l}(n, k) \neq 0$ for $0 \le k \le n$. -/
theorem leibnizNumber_ne_zero {n k : ℕ} (hk : k ≤ n) : leibnizNumber n k ≠ 0 :=
  (leibnizNumber_pos hk).ne'

/-- Non-negativity $\boldsymbol{l}(n, k) \ge 0$ for all $n, k \in \mathbb{N}$. -/
theorem leibnizNumber_nonneg (n k : ℕ) : 0 ≤ leibnizNumber n k := by
  rw [leibnizNumber_def]
  positivity

/-- Row bound $\boldsymbol{l}(n, k) \le \frac{1}{n + 1}$ for all $n, k \in \mathbb{N}$. -/
theorem leibnizNumber_le_inv_succ (n k : ℕ) :
    leibnizNumber n k ≤ 1 / ((n + 1 : ℕ) : ℚ) := by
  rcases le_or_gt k n with hk | hgt
  · rw [leibnizNumber_def]
    have hc : (1 : ℚ) ≤ (n.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hk
    have hn : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    exact one_div_le_one_div_of_le hn (le_mul_of_one_le_right hn.le hc)
  · rw [leibnizNumber_eq_zero_of_lt hgt]
    positivity

/-- Uniform upper bound $\boldsymbol{l}(n, k) \le 1$ for all $n, k \in \mathbb{N}$. -/
theorem leibnizNumber_le_one (n k : ℕ) : leibnizNumber n k ≤ 1 := by
  refine (leibnizNumber_le_inv_succ n k).trans ?_
  have hn : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  simpa using one_div_le_one_div_of_le zero_lt_one hn

/-- Shifted multiplicative recurrence
$\boldsymbol{l}(n + 1, k + 1) = \frac{k + 1}{n + 2} \boldsymbol{l}(n, k)$ for all
$n, k \in \mathbb{N}$. -/
theorem leibnizNumber_succ_succ (n k : ℕ) :
    leibnizNumber (n + 1) (k + 1) =
      ((k + 1 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ) * leibnizNumber n k := by
  rcases le_or_gt k n with hk | hgt
  · rw [leibnizNumber_def, leibnizNumber_def]
    have hch : (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
        (((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have hc1 : ((n.choose k : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hc2 : (((n + 1).choose (k + 1) : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.succ_le_succ hk)).ne'
    have hn1 : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hn2 : (((n + 2 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hk1 : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    field_simp [hc1, hc2, hn1, hn2, hk1]
    linarith
  · rw [leibnizNumber_eq_zero_of_lt (Nat.succ_lt_succ hgt),
      leibnizNumber_eq_zero_of_lt hgt, mul_zero]

/-- Multiplicative recurrence $\boldsymbol{l}(n, k) = \frac{k}{n + 1} \boldsymbol{l}(n - 1, k - 1)$
for $1 \le k \le n$. -/
theorem leibnizNumber_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    leibnizNumber n k = (k : ℚ) / ((n + 1 : ℕ) : ℚ) * leibnizNumber (n - 1) (k - 1) := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (hk1.trans hkn)
  have hn2 : n - 1 + 2 = n + 1 := by omega
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have h := leibnizNumber_succ_succ (n - 1) (k - 1)
  rwa [hn, hn2, hk] at h

/-- Harmonic-triangle Pascal identity
$\boldsymbol{l}(n + 1, k + 1) + \boldsymbol{l}(n + 1, k) = \boldsymbol{l}(n, k)$ for $k \le n$. -/
theorem leibnizNumber_succ_add_succ {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber (n + 1) (k + 1) + leibnizNumber (n + 1) k = leibnizNumber n k := by
  have hsym : leibnizNumber (n + 1) k = leibnizNumber (n + 1) ((n - k) + 1) := by
    rw [← leibnizNumber_symm (Nat.le_succ_of_le hk)]
    congr 1
    omega
  rw [leibnizNumber_succ_succ n k, hsym, leibnizNumber_succ_succ n (n - k),
    leibnizNumber_symm hk, ← add_mul]
  have hsum : (((k + 1 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ) +
      ((n - k + 1 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ)) = 1 := by
    rw [← add_div, ← Nat.cast_add, show (k + 1) + (n - k + 1) = n + 2 by omega]
    exact div_self (by positivity)
  rw [hsum, one_mul]

/-- Finite alternating binomial-harmonic representation
$\boldsymbol{l}(n, k) = \sum_{v=0}^{k} (-1)^{k - v} \frac{1}{n - v + 1} \binom{k}{v}$ for
$k \le n$. -/
theorem leibnizNumber_eq_alternating_sum {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber n k =
      ∑ v ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - v) * (1 / ((n - v + 1 : ℕ) : ℚ)) * (k.choose v : ℚ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hk
    have hrec : leibnizNumber (m + 1) (k + 1) =
        leibnizNumber m k - leibnizNumber (m + 1) k := by
      linarith [leibnizNumber_succ_add_succ hkm]
    have ih1 : leibnizNumber m k =
        (∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - v) * (1 / ((m - v + 1 : ℕ) : ℚ)) * (k.choose v : ℚ)) +
        (1 / ((m - k + 1 : ℕ) : ℚ)) := by
      rw [ih hkm, Finset.sum_range_succ _ k, Nat.sub_self, pow_zero, one_mul, Nat.choose_self,
        Nat.cast_one, mul_one]
    have ih2 : leibnizNumber (m + 1) k =
        (∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - (v + 1)) * (1 / ((m - v + 1 : ℕ) : ℚ)) *
            (k.choose (v + 1) : ℚ)) +
        (-1 : ℚ) ^ k * (1 / ((m + 2 : ℕ) : ℚ)) := by
      rw [ih (Nat.le_add_right_of_le hkm), Finset.sum_range_succ' _ k]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one]
    have hrhs :
        ∑ v ∈ Finset.range (k + 2),
          (-1 : ℚ) ^ (k + 1 - v) * (1 / ((m + 1 - v + 1 : ℕ) : ℚ)) * ((k + 1).choose v : ℚ) =
        (∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - v) * (1 / ((m - v + 1 : ℕ) : ℚ)) *
            ((k.choose v : ℚ) + (k.choose (v + 1) : ℚ))) +
        (-1 : ℚ) ^ (k + 1) * (1 / ((m + 2 : ℕ) : ℚ)) +
        (1 / ((m - k + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ k]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.sub_self, pow_zero, one_mul, Nat.choose_self]
      have hmid :
          ∑ x ∈ Finset.range k,
              (-1 : ℚ) ^ (k - x) * (1 / ((m - x + 1 : ℕ) : ℚ)) * ((k + 1).choose (x + 1) : ℚ) =
            ∑ v ∈ Finset.range k,
              (-1 : ℚ) ^ (k - v) * (1 / ((m - v + 1 : ℕ) : ℚ)) *
                ((k.choose v : ℚ) + (k.choose (v + 1) : ℚ)) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Nat.choose_succ_succ k v, Nat.cast_add (k.choose v)]
      rw [hmid]
    have hcomb :
        (∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - v) * (1 / ((m - v + 1 : ℕ) : ℚ)) * (k.choose v : ℚ)) -
        (∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - (v + 1)) * (1 / ((m - v + 1 : ℕ) : ℚ)) *
            (k.choose (v + 1) : ℚ)) =
        ∑ v ∈ Finset.range k,
          (-1 : ℚ) ^ (k - v) * (1 / ((m - v + 1 : ℕ) : ℚ)) *
            ((k.choose v : ℚ) + (k.choose (v + 1) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt : v < k := Finset.mem_range.mp hv
      have hpow : (-1 : ℚ) ^ (k - v) = -((-1 : ℚ) ^ (k - (v + 1))) := by
        rw [show k - v = (k - (v + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow]; ring
    have hpow0 : -((-1 : ℚ) ^ k * (1 / ((m + 2 : ℕ) : ℚ))) =
        (-1 : ℚ) ^ (k + 1) * (1 / ((m + 2 : ℕ) : ℚ)) := by
      rw [pow_succ]; ring
    rw [hrec, ih1, ih2, hrhs]
    linarith

/-- Reflected alternating sum
$\boldsymbol{l}(n, k) = \sum_{v=0}^{n - k} (-1)^{n - k - v} \frac{1}{n - v + 1} \binom{n - k}{v}$
for $k \le n$. -/
theorem leibnizNumber_eq_alternating_sum_sub {n k : ℕ} (hk : k ≤ n) :
    leibnizNumber n k =
      ∑ v ∈ Finset.range (n - k + 1),
        (-1 : ℚ) ^ (n - k - v) * (1 / ((n - v + 1 : ℕ) : ℚ)) * ((n - k).choose v : ℚ) := by
  rw [← leibnizNumber_symm hk]
  exact leibnizNumber_eq_alternating_sum (Nat.sub_le n k)

end LeibnizNumbers

/-! ### Leibnitz polynomials and formal ordinary generating series -/

section LeibnizPolynomials

/-- The $n$-th Leibnitz polynomial
$L_n(X) = \sum_{k=0}^{n} \boldsymbol{l}(n, k) X^k \in \mathbb{Q}[X]$. -/
noncomputable def leibnizPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (leibnizNumber n k) * Polynomial.X ^ k

/-- Unfolding identity for `leibnizPoly`. -/
theorem leibnizPoly_def (n : ℕ) :
    leibnizPoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (leibnizNumber n k) * Polynomial.X ^ k := rfl

@[simp, grind =]
theorem coeff_leibnizPoly (n k : ℕ) :
    (leibnizPoly n).coeff k = leibnizNumber n k := by
  rw [leibnizPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (leibnizNumber_eq_zero_of_lt (by omega)).symm

/-- Degree-$0$ Leibnitz polynomial $L_0(X) = 1$. -/
theorem leibnizPoly_zero : leibnizPoly 0 = 1 := by
  rw [leibnizPoly_def, Finset.sum_range_one]
  simp

/-- Degree-$1$ Leibnitz polynomial $L_1(X) = \frac{1}{2} + \frac{1}{2} X$. -/
theorem leibnizPoly_one :
    leibnizPoly 1 = Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
  rw [leibnizPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Every Leibnitz polynomial $L_n(X)$ is nonzero. -/
theorem leibnizPoly_ne_zero (n : ℕ) : leibnizPoly n ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff n) h
  simp only [coeff_leibnizPoly, coeff_zero] at hc
  exact leibnizNumber_ne_zero le_rfl hc

/-- Degree of the $n$-th Leibnitz polynomial: `(leibnizPoly n).natDegree = n`. -/
@[simp]
theorem natDegree_leibnizPoly (n : ℕ) : (leibnizPoly n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_leibnizPoly]
    exact leibnizNumber_eq_zero_of_lt hm
  · rw [coeff_leibnizPoly]
    exact leibnizNumber_ne_zero le_rfl

/-- Polynomial degree of $L_n(X)$: `(leibnizPoly n).degree = n`. -/
@[simp]
theorem degree_leibnizPoly (n : ℕ) : (leibnizPoly n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (leibnizPoly_ne_zero n), natDegree_leibnizPoly]

/-- Constant-term evaluation $L_n(0) = \frac{1}{n + 1}$ in $\mathbb{Q}$. -/
@[simp]
theorem eval_leibnizPoly_zero (n : ℕ) :
    (leibnizPoly n).eval 0 = 1 / ((n + 1 : ℕ) : ℚ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_leibnizPoly, leibnizNumber_zero_right]

/-- Evaluation at $1$ yields the row sum $L_n(1) = \sum_{k=0}^{n} \boldsymbol{l}(n, k)$. -/
theorem eval_leibnizPoly_one (n : ℕ) :
    (leibnizPoly n).eval 1 = ∑ k ∈ Finset.range (n + 1), leibnizNumber n k := by
  simp [leibnizPoly_def, Polynomial.eval_finsetSum]

/-- Fundamental two-term polynomial recurrence
$(1 + X) L_{n + 1}(X) - X L_n(X) = \frac{1}{n + 2} (1 + X^{n + 2})$ in $\mathbb{Q}[X]$. -/
theorem one_add_X_mul_leibnizPoly_succ_sub (n : ℕ) :
    (1 + Polynomial.X) * leibnizPoly (n + 1) - Polynomial.X * leibnizPoly n =
      Polynomial.C (1 / ((n + 2 : ℕ) : ℚ)) * (1 + Polynomial.X ^ (n + 2)) := by
  ext k
  cases k with
  | zero =>
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero,
      coeff_X_mul_zero, sub_zero, coeff_leibnizPoly, leibnizNumber_zero_right,
      coeff_C_mul, coeff_add, coeff_one, ite_eq_left rfl, coeff_X_pow]
    have hne : (0 : ℕ) ≠ n + 2 := by omega
    rw [ite_eq_right hne, add_zero, mul_one]
  | succ m =>
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_mul,
      coeff_leibnizPoly, coeff_leibnizPoly, coeff_leibnizPoly,
      coeff_C_mul, coeff_add, coeff_one, coeff_X_pow]
    rcases lt_trichotomy m (n + 1) with hlt | rfl | hgt
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hne : m + 1 ≠ n + 2 := by omega
      have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [leibnizNumber_succ_add_succ hmn, sub_self, ite_eq_right hne0, ite_eq_right hne,
        add_zero, mul_zero]
    · have hne0 : n + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [leibnizNumber_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), leibnizNumber_self,
        leibnizNumber_eq_zero_of_lt (Nat.lt_succ_self n), zero_add, sub_zero, ite_eq_right hne0,
        ite_eq_left rfl, zero_add, mul_one]
    · have hne : m + 1 ≠ n + 2 := by omega
      have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hgt1 : n + 1 < m + 1 := by omega
      rw [leibnizNumber_eq_zero_of_lt hgt1, leibnizNumber_eq_zero_of_lt hgt,
        leibnizNumber_eq_zero_of_lt (Nat.lt_trans (Nat.lt_succ_self n) hgt), add_zero, sub_zero,
        ite_eq_right hne0, ite_eq_right hne, add_zero, mul_zero]

/-- Evaluation $L_n(t)$ of the $n$-th Leibnitz polynomial at $t \in R$ in a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def leibnizPolyEval {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) (t : R) : R :=
  Polynomial.aeval t (leibnizPoly n)

/-- Unfolding identity for `leibnizPolyEval`. -/
theorem leibnizPolyEval_def {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) (t : R) :
    leibnizPolyEval n t = Polynomial.aeval t (leibnizPoly n) := rfl

/-- Explicit monomial sum $L_n(t) = \sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem leibnizPolyEval_eq_sum {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) (t : R) :
    leibnizPolyEval n t =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (leibnizNumber n k) * t ^ k := by
  simp [leibnizPolyEval_def, leibnizPoly_def]

@[simp, grind =]
theorem leibnizPolyEval_zero_left {R : Type*} [CommSemiring R] [Algebra ℚ R] (t : R) :
    leibnizPolyEval 0 t = 1 := by
  rw [leibnizPolyEval_def, leibnizPoly_zero, map_one]

/-- Evaluation at $t = 0$: $L_n(0) = \frac{1}{n + 1}$ in a commutative $\mathbb{Q}$-algebra. -/
@[simp, grind =]
theorem leibnizPolyEval_zero {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) :
    leibnizPolyEval n (0 : R) = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) := by
  rw [leibnizPolyEval_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    eval_leibnizPoly_zero]

/-- Evaluation of $L_n(t)$ at $t = 1$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem leibnizPolyEval_one {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) :
    leibnizPolyEval n (1 : R) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (leibnizNumber n k) := by
  simp [leibnizPolyEval_eq_sum]

@[simp]
theorem leibnizPolyEval_rat (n : ℕ) (q : ℚ) :
    leibnizPolyEval n q = (leibnizPoly n).eval q := by simp [leibnizPolyEval_def]

/-- Evaluated two-term recurrence
$(1 + t) L_{n + 1}(t) - t L_n(t) = \frac{1}{n + 2} (1 + t^{n + 2})$ in any commutative
$\mathbb{Q}$-algebra ring $R$. -/
theorem one_add_mul_leibnizPolyEval_succ_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) :
    (1 + t) * leibnizPolyEval (n + 1) t - t * leibnizPolyEval n t =
      algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ)) * (1 + t ^ (n + 2)) := by
  have h := congrArg (Polynomial.aeval t) (one_add_X_mul_leibnizPoly_succ_sub n)
  simpa [leibnizPolyEval_def] using h

/-- Row sum upper bound $\sum_{k=0}^{n} \boldsymbol{l}(n, k) \le 1$ for all $n \in \mathbb{N}$. -/
theorem sum_leibnizNumber_le_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k ≤ 1 := by
  calc
    ∑ k ∈ Finset.range (n + 1), leibnizNumber n k
      ≤ ∑ _k ∈ Finset.range (n + 1), (1 / ((n + 1 : ℕ) : ℚ)) :=
        Finset.sum_le_sum fun k _ ↦ leibnizNumber_le_inv_succ n k
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one_div_cancel (by positivity)]

end LeibnizPolynomials

section LeibnizGenSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal ordinary generating power series
$\mathcal{G}_l(X, U) = \sum_{n=0}^{\infty} L_n(X) U^n \in R[X]\llbracket U \rrbracket$
of the Leibnitz polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def leibnizGenSeries : PowerSeries R[X] :=
  PowerSeries.mk fun n ↦ (leibnizPoly n).map (algebraMap ℚ R)

variable {R}

/-- Unfolding identity for `leibnizGenSeries`. -/
theorem leibnizGenSeries_def :
    leibnizGenSeries R = PowerSeries.mk fun n ↦ (leibnizPoly n).map (algebraMap ℚ R) := rfl

@[simp, grind =]
theorem coeff_leibnizGenSeries (n : ℕ) :
    PowerSeries.coeff n (leibnizGenSeries R) = (leibnizPoly n).map (algebraMap ℚ R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_leibnizGenSeries :
    PowerSeries.constantCoeff (leibnizGenSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_leibnizGenSeries, leibnizPoly_zero,
    Polynomial.map_one]

@[simp]
theorem map_leibnizGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (leibnizGenSeries R) = leibnizGenSeries S := by
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  refine PowerSeries.ext fun n ↦ ?_
  simp [Polynomial.map_map, hcomp]

/-- Formal generating functional equation connecting `leibnizGenSeries R` to
`PowerSeries.daehee` in $R[X]\llbracket U \rrbracket$:
$((1 + X) - X U) \mathcal{G}_l(X, U) = D(-U) + X D(-X U)$. -/
theorem one_add_X_sub_X_mul_leibnizGenSeries :
    (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C Polynomial.X * PowerSeries.X) *
        leibnizGenSeries R =
      PowerSeries.rescale (-1 : R[X]) (PowerSeries.daehee R[X]) +
        PowerSeries.C Polynomial.X *
          PowerSeries.rescale (-Polynomial.X : R[X]) (PowerSeries.daehee R[X]) := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero =>
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.C Polynomial.X) PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul,
      sub_zero, coeff_leibnizGenSeries, leibnizPoly_zero, Polynomial.map_one, map_add,
      PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_daehee]
    simp
  | succ n =>
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.C Polynomial.X) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, coeff_leibnizGenSeries, coeff_leibnizGenSeries, map_add,
      PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_daehee, daeheeNumber_div_factorial]
    have hrec := congrArg (Polynomial.map (algebraMap ℚ R))
      (one_add_X_mul_leibnizPoly_succ_sub n)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow] at hrec
    rw [hrec]
    have halg : (algebraMap ℚ R[X] ((-1 : ℚ) ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℚ))) =
        (-1 : R[X]) ^ (n + 1) * Polynomial.C (algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ))) := by
      have hq : ((-1 : ℚ) ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℚ)) =
          (-1 : ℚ) ^ (n + 1) * (1 / ((n + 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hq, map_mul, map_pow, map_neg, map_one, Polynomial.algebraMap_apply]
    rw [halg]
    have hsign1 : (-1 : R[X]) ^ (n + 1) * ((-1 : R[X]) ^ (n + 1) *
        Polynomial.C (algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ)))) =
        Polynomial.C (algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ))) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hsign2 : Polynomial.X * ((-Polynomial.X : R[X]) ^ (n + 1) *
        ((-1 : R[X]) ^ (n + 1) * Polynomial.C (algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ))))) =
        Polynomial.C (algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ))) * Polynomial.X ^ (n + 2) := by
      have hx : (-Polynomial.X : R[X]) ^ (n + 1) * (-1 : R[X]) ^ (n + 1) =
          Polynomial.X ^ (n + 1) := by
        rw [← mul_pow, mul_neg_one, neg_neg]
      rw [← mul_assoc ((-Polynomial.X : R[X]) ^ (n + 1)), hx]
      ring
    rw [hsign1, hsign2]
    ring

/-- Formal logarithmic generating identity in $R[X]\llbracket U \rrbracket$:
$((1 - U)(1 - X U) - 1) \mathcal{G}_l(X, U) = \log(1 - U) + \log(1 - X U)$. -/
theorem one_sub_X_mul_one_sub_C_X_mul_X_sub_one_mul_leibnizGenSeries :
    ((1 - PowerSeries.X) * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) - 1) *
        leibnizGenSeries R =
      PowerSeries.rescale (-1 : R[X]) (PowerSeries.log R[X]) +
        PowerSeries.rescale (-Polynomial.X : R[X]) (PowerSeries.log R[X]) := by
  have hfac : ((1 - PowerSeries.X : PowerSeries R[X]) *
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X) - 1) =
      -PowerSeries.X *
        (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C Polynomial.X * PowerSeries.X) := by
    rw [map_add, map_one]; ring
  rw [hfac, mul_assoc, one_add_X_sub_X_mul_leibnizGenSeries, mul_add]
  have hlog1 : -PowerSeries.X * PowerSeries.rescale (-1 : R[X]) (PowerSeries.daehee R[X]) =
      PowerSeries.rescale (-1 : R[X]) (PowerSeries.log R[X]) := by
    rw [← PowerSeries.X_mul_daehee_eq_log, map_mul, PowerSeries.rescale_X, map_neg, map_one]
    ring
  have hlog2 : -PowerSeries.X * (PowerSeries.C Polynomial.X *
        PowerSeries.rescale (-Polynomial.X : R[X]) (PowerSeries.daehee R[X])) =
      PowerSeries.rescale (-Polynomial.X : R[X]) (PowerSeries.log R[X]) := by
    rw [← PowerSeries.X_mul_daehee_eq_log, map_mul, PowerSeries.rescale_X, map_neg]
    ring
  rw [hlog1, hlog2]

end LeibnizGenSeries

/-! ### Convergent real generating function of the Leibnitz polynomials -/

section AnalyticLeibniz

/-- The real two-variable generating function
$\mathcal{G}_l(t, u) = \frac{\log(1 - u) + \log(1 - u t)}{(1 - u)(1 - t u) - 1}$ of the Leibnitz
numbers and polynomials. -/
noncomputable def leibnizGenFun (t u : ℝ) : ℝ :=
  (Real.log (1 - u) + Real.log (1 - u * t)) / ((1 - u) * (1 - t * u) - 1)

/-- Unfolding identity for `leibnizGenFun`. -/
theorem leibnizGenFun_def (t u : ℝ) :
    leibnizGenFun t u =
      (Real.log (1 - u) + Real.log (1 - u * t)) / ((1 - u) * (1 - t * u) - 1) := rfl

/-- Geometric termwise bound
$\lvert L_n(t) u^n \rvert \le \max(\lvert u \rvert, \lvert u t \rvert)^n$ for all
$t, u \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem abs_leibnizPolyEval_mul_pow_le (n : ℕ) (t u : ℝ) :
    |leibnizPolyEval n t * u ^ n| ≤ max |u| |u * t| ^ n := by
  let r : ℝ := max |u| |u * t|
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg u) (le_max_left _ _)
  rw [leibnizPolyEval_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 1), |algebraMap ℚ ℝ (leibnizNumber n k) * t ^ k * u ^ n|
      ≤ ∑ k ∈ Finset.range (n + 1), ((leibnizNumber n k : ℝ) * r ^ n) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hl_nonneg : 0 ≤ (leibnizNumber n k : ℝ) :=
          Rat.cast_nonneg.mpr (leibnizNumber_nonneg n k)
        have hu_split : u ^ n = u ^ k * u ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        have hr_split : r ^ n = r ^ k * r ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        have hpow_eq : |t ^ k * u ^ n| = |u * t| ^ k * |u| ^ (n - k) := by
          rw [hu_split, ← mul_assoc (t ^ k), ← mul_pow, mul_comm t u, abs_mul, abs_pow, abs_pow]
        have hpow_le : |t ^ k * u ^ n| ≤ r ^ n := by
          rw [hpow_eq, hr_split]
          exact mul_le_mul
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) k)
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) (n - k))
            (pow_nonneg (abs_nonneg _) _) (pow_nonneg hr_nonneg _)
        rw [eq_ratCast, mul_assoc, abs_mul, abs_of_nonneg hl_nonneg]
        exact mul_le_mul_of_nonneg_left hpow_le hl_nonneg
    _ = (∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ)) * r ^ n := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * r ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_nonneg n)
        exact_mod_cast sum_leibnizNumber_le_one n
    _ = r ^ n := one_mul _

/-- Summability of $\sum_{n=0}^{\infty} L_n(t) u^n$ whenever $\lvert u \rvert < 1$ and
$\lvert u t \rvert < 1$. -/
theorem summable_leibnizPolyEval_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1) :
    Summable (fun n : ℕ ↦ leibnizPolyEval n t * u ^ n) := by
  have hr_lt : max |u| |u * t| < 1 := max_lt hu hut
  have hr_nonneg : 0 ≤ max |u| |u * t| := le_trans (abs_nonneg u) (le_max_left _ _)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr_nonneg hr_lt) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_leibnizPolyEval_mul_pow_le n t u

/-- Cleared-denominator real generating identity
$((1 - u)(1 - t u) - 1) \sum_{n=0}^{\infty} L_n(t) u^n = \log(1 - u) + \log(1 - u t)$
for all $\lvert u \rvert < 1$ and $\lvert u t \rvert < 1$. -/
theorem mul_tsum_leibnizPolyEval_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1) :
    ((1 - u) * (1 - t * u) - 1) * ∑' n : ℕ, leibnizPolyEval n t * u ^ n =
      Real.log (1 - u) + Real.log (1 - u * t) := by
  set S : ℝ := ∑' n : ℕ, leibnizPolyEval n t * u ^ n
  have hS : HasSum (fun n : ℕ ↦ leibnizPolyEval n t * u ^ n) S :=
    (summable_leibnizPolyEval_mul_pow hu hut).hasSum
  have hshift : HasSum (fun n : ℕ ↦ leibnizPolyEval (n + 1) t * u ^ (n + 1)) (S - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hS
    simpa [Finset.sum_range_one] using h1
  have hdiff : HasSum
      (fun n : ℕ ↦ ((1 + t) * leibnizPolyEval (n + 1) t - t * leibnizPolyEval n t) * u ^ (n + 1))
      ((1 + t) * (S - 1) - t * u * S) := by
    refine ((hshift.mul_left (1 + t)).sub (hS.mul_left (t * u))).congr_fun fun n ↦ ?_
    rw [pow_succ]; ring
  have hdiff_eq : HasSum
      (fun n : ℕ ↦ (u ^ (n + 2) / ((n + 2 : ℕ) : ℝ) +
        (u * t) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))
      ((-u) * ((1 + t) * (S - 1) - t * u * S) * (-1)) := by
    refine ((hdiff.mul_left (-u)).mul_right (-1)).congr_fun fun n ↦ ?_
    rw [one_add_mul_leibnizPolyEval_succ_sub n t, eq_ratCast]
    push_cast
    rw [mul_pow u t (n + 2)]
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hn2]
    ring
  have hlog_u := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hu)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlog_u
  have hlog_ut := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hut)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlog_ut
  have hlog_sum : HasSum
      (fun n : ℕ ↦ (u ^ (n + 2) / ((n + 2 : ℕ) : ℝ) +
        (u * t) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))
      ((-Real.log (1 - u) - u) + (-Real.log (1 - u * t) - u * t)) := by
    refine (hlog_u.add hlog_ut).congr_fun fun n ↦ ?_
    push_cast; ring
  have heq := hdiff_eq.unique hlog_sum
  linarith [show ((1 - u) * (1 - t * u) - 1) * S = -u * ((1 + t) * S - t * u * S) by ring]

/-- Convergent real ordinary generating series of the Leibnitz polynomials:
$\sum_{n=0}^{\infty} L_n(t) u^n = \frac{\log(1 - u) + \log(1 - u t)}{(1 - u)(1 - t u) - 1}$
whenever $\lvert u \rvert < 1$, $\lvert u t \rvert < 1$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem hasSum_leibnizPolyEval_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hden : (1 - u) * (1 - t * u) ≠ 1) :
    HasSum (fun n : ℕ ↦ leibnizPolyEval n t * u ^ n) (leibnizGenFun t u) := by
  have hsum := (summable_leibnizPolyEval_mul_pow hu hut).hasSum
  have hmul := mul_tsum_leibnizPolyEval_mul_pow hu hut
  have hsub : (1 - u) * (1 - t * u) - 1 ≠ 0 := sub_ne_zero.mpr hden
  have hval : (∑' n : ℕ, leibnizPolyEval n t * u ^ n) = leibnizGenFun t u := by
    rw [leibnizGenFun_def, eq_div_iff hsub, mul_comm]
    exact hmul
  rwa [hval] at hsum

/-- `tsum` evaluation of the real Leibnitz generating function whenever $\lvert u \rvert < 1$,
$\lvert u t \rvert < 1$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem tsum_leibnizPolyEval_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hden : (1 - u) * (1 - t * u) ≠ 1) :
    leibnizGenFun t u = ∑' n : ℕ, leibnizPolyEval n t * u ^ n :=
  (hasSum_leibnizPolyEval_mul_pow hu hut hden).tsum_eq.symm

/-- Expanded double-sum form
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k u^n\right) = \mathcal{G}_l(t, u)$
for $\lvert u \rvert < 1$, $\lvert u t \rvert < 1$, and $(1 - u)(1 - t u) \neq 1$. -/
theorem hasSum_sum_leibnizNumber_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hden : (1 - u) * (1 - t * u) ≠ 1) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k * u ^ n)
      (leibnizGenFun t u) := by
  refine (hasSum_leibnizPolyEval_mul_pow hu hut hden).congr_fun fun n ↦ ?_
  rw [leibnizPolyEval_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [eq_ratCast]

/-- `tsum` form of the expanded double-sum generating identity for the Leibnitz numbers. -/
theorem tsum_sum_leibnizNumber_mul_pow {t u : ℝ} (hu : |u| < 1) (hut : |u * t| < 1)
    (hden : (1 - u) * (1 - t * u) ≠ 1) :
    leibnizGenFun t u =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (leibnizNumber n k : ℝ) * t ^ k * u ^ n :=
  (hasSum_sum_leibnizNumber_mul_pow hu hut hden).tsum_eq.symm

end AnalyticLeibniz

/-! ### Changhee exponential generating series at $x = 0$ and Simsek's $Y_n(\lambda)$ numbers -/

section ChangheeReal

/-- Convergent real exponential generating series of the Changhee numbers on $\lvert u \rvert < 2$:
$\sum_{n=0}^{\infty} Ch_n \frac{u^n}{n!} = \frac{2}{2 + u}$. -/
theorem hasSum_changheeNumber_div_factorial {u : ℝ} (hu : |u| < 2) :
    HasSum (fun n : ℕ ↦ (changheeNumber n : ℝ) * (u ^ n / (n.factorial : ℝ)))
      (2 / (2 + u)) := by
  have hr : |-u / 2| < 1 := by
    rw [abs_div, abs_neg, Nat.abs_ofNat]
    linarith
  have hgeo := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 : ℝ)
  have hval : 1 * (1 - (-u / 2))⁻¹ = 2 / (2 + u) := by
    have hden : 2 + u ≠ 0 := by linarith [(abs_lt.mp hu).1]
    have hden2 : 1 - (-u / 2) ≠ 0 := by linarith [(abs_lt.mp hu).1]
    field_simp [hden, hden2]
    ring
  rw [hval] at hgeo
  refine hgeo.congr_fun fun n ↦ ?_
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [one_mul, changheeNumber_eq]
  push_cast
  have h1 : (-1 : ℝ) ^ n * (n.factorial : ℝ) / 2 ^ n * (u ^ n / (n.factorial : ℝ)) =
      (-1 : ℝ) ^ n * u ^ n / 2 ^ n := by field_simp [hn]
  rw [h1, ← mul_pow, ← div_pow]
  congr 1
  ring

/-- `tsum` form $\frac{2}{2 + u} = \sum_{n=0}^{\infty} Ch_n \frac{u^n}{n!}$ for
$\lvert u \rvert < 2$. -/
theorem tsum_changheeNumber_div_factorial {u : ℝ} (hu : |u| < 2) :
    2 / (2 + u) = ∑' n : ℕ, (changheeNumber n : ℝ) * (u ^ n / (n.factorial : ℝ)) :=
  (hasSum_changheeNumber_div_factorial hu).tsum_eq.symm

end ChangheeReal

section SimsekYNumbers

/-- Simsek's rational function sequence
$Y_n(\lambda) = (-1)^n \frac{2 n!}{\lambda - 1} \left(\frac{\lambda^2}{\lambda - 1}\right)^n$
over a field $K$. -/
def simsekYNumber {K : Type*} [Field K] (n : ℕ) (lam : K) : K :=
  (-1 : K) ^ n * (2 * (n.factorial : K) / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n

/-- Unfolding identity for `simsekYNumber`. -/
theorem simsekYNumber_def {K : Type*} [Field K] (n : ℕ) (lam : K) :
    simsekYNumber n lam =
      (-1 : K) ^ n * (2 * (n.factorial : K) / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n := rfl

@[simp, grind =] theorem simsekYNumber_zero {K : Type*} [Field K] (lam : K) :
    simsekYNumber 0 lam = 2 / (lam - 1) := by simp [simsekYNumber_def]

/-- Degree-$1$ evaluation $Y_1(\lambda) = -\frac{2 \lambda^2}{(\lambda - 1)^2}$ over any
field $K$. -/
theorem simsekYNumber_one {K : Type*} [Field K] (lam : K) :
    simsekYNumber 1 lam = -(2 * lam ^ 2 / (lam - 1) ^ 2) := by
  rw [simsekYNumber_def, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    neg_one_mul, neg_mul]
  congr 1; rw [div_mul_div_comm, ← sq (lam - 1)]

@[simp, grind =]
theorem simsekYNumber_eq_zero_of_eq_one {K : Type*} [Field K] (n : ℕ) :
    simsekYNumber n (1 : K) = 0 := by simp [simsekYNumber_def]

/-- Divided exponential coefficient
$\frac{Y_n(\lambda)}{n!} = (-1)^n \frac{2}{\lambda - 1}
\left(\frac{\lambda^2}{\lambda - 1}\right)^n$ over any characteristic-zero field $K$. -/
theorem simsekYNumber_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) (lam : K) :
    simsekYNumber n lam / (n.factorial : K) =
      (-1 : K) ^ n * (2 / (lam - 1)) * (lam ^ 2 / (lam - 1)) ^ n := by
  rw [simsekYNumber_def]
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  by_cases hlam : lam - 1 = 0
  · simp [hlam]
  · field_simp [hn, hlam]

/-- Bridge identity $Ch_n = (-1)^{n + 1} Y_n(-1)$ over any characteristic-zero field $K$. -/
theorem changheeNumber_eq_neg_one_pow_mul_simsekYNumber {K : Type*} [Field K] [CharZero K]
    (n : ℕ) :
    algebraMap ℚ K (changheeNumber n) = (-1 : K) ^ (n + 1) * simsekYNumber n (-1 : K) := by
  rw [changheeNumber_eq, simsekYNumber_def]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hm2 : (-1 - 1 : K) = -2 := by ring
  rw [hm2]
  have hdiv1 : (2 * (n.factorial : K) / (-2 : K)) = -(n.factorial : K) := by field_simp [h2]
  have hdiv2 : ((-1 : K) ^ 2 / (-2 : K)) = (-1 : K) / (2 : K) := by field_simp [h2]
  rw [hdiv1, hdiv2, div_pow]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast]
  have h1 : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; simp
  rw [pow_succ, mul_div_assoc', mul_div_assoc']
  congr 1
  linear_combination -(n.factorial : K) * (-1 : K) ^ n * h1

/-- Rational specialization $Ch_n = (-1)^{n + 1} Y_n(-1)$ in $\mathbb{Q}$. -/
theorem changheeNumber_eq_neg_one_pow_mul_simsekYNumber_rat (n : ℕ) :
    changheeNumber n = (-1 : ℚ) ^ (n + 1) * simsekYNumber n (-1 : ℚ) := by
  simpa using changheeNumber_eq_neg_one_pow_mul_simsekYNumber (K := ℚ) n

/-- Real specialization $Ch_n = (-1)^{n + 1} Y_n(-1)$ in $\mathbb{R}$. -/
theorem changheeNumber_eq_neg_one_pow_mul_simsekYNumber_real (n : ℕ) :
    (changheeNumber n : ℝ) = (-1 : ℝ) ^ (n + 1) * simsekYNumber n (-1 : ℝ) := by
  simpa using changheeNumber_eq_neg_one_pow_mul_simsekYNumber (K := ℝ) n

/-- Closed form $Y_n(-1) = -\frac{n!}{2^n} = (-1)^{n + 1} Ch_n$ over any characteristic-zero
field $K$. -/
theorem simsekYNumber_neg_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    simsekYNumber n (-1 : K) = (-1 : K) ^ (n + 1) * algebraMap ℚ K (changheeNumber n) := by
  rw [changheeNumber_eq_neg_one_pow_mul_simsekYNumber, ← mul_assoc, ← mul_pow]
  simp

end SimsekYNumbers

section SimsekYSeries

/-- Formal exponential generating series
$\mathcal{G}_Y(X, \lambda) = \sum_{n=0}^{\infty} Y_n(\lambda) \frac{X^n}{n!}
\in K\llbracket X \rrbracket$ over a field $K$. -/
noncomputable def simsekYSeries {K : Type*} [Field K] (lam : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ simsekYNumber n lam / (n.factorial : K)

/-- Unfolding identity for `simsekYSeries`. -/
theorem simsekYSeries_def {K : Type*} [Field K] (lam : K) :
    simsekYSeries lam = PowerSeries.mk fun n ↦ simsekYNumber n lam / (n.factorial : K) := rfl

@[simp, grind =]
theorem coeff_simsekYSeries {K : Type*} [Field K] (lam : K) (n : ℕ) :
    PowerSeries.coeff n (simsekYSeries lam) = simsekYNumber n lam / (n.factorial : K) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_simsekYSeries {K : Type*} [Field K] (lam : K) :
    PowerSeries.constantCoeff (simsekYSeries lam) = 2 / (lam - 1) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_simsekYSeries]; simp

/-- Formal exponential generating functional equation
$((\lambda - 1) + \lambda^2 X) \mathcal{G}_Y(X, \lambda) = 2$ in $K\llbracket X \rrbracket$
for $\lambda \neq 1$ over any characteristic-zero field $K$. -/
theorem C_sub_one_add_C_sq_mul_X_mul_simsekYSeries {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 1) :
    (PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X) * simsekYSeries lam =
      PowerSeries.C 2 := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [add_mul, map_add, PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.C (lam ^ 2)) PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul,
      add_zero, coeff_simsekYSeries, Nat.factorial_zero, Nat.cast_one, div_one,
      simsekYNumber_zero, PowerSeries.coeff_zero_C, mul_div_cancel₀ _ hsub]
  | succ m =>
    rw [add_mul, map_add, PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.C (lam ^ 2)) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, coeff_simsekYSeries, coeff_simsekYSeries,
      simsekYNumber_div_factorial, simsekYNumber_div_factorial, PowerSeries.coeff_C]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [pow_succ (-1 : K) m, pow_succ (lam ^ 2 / (lam - 1)) m]
    field_simp [hsub]
    ring

end SimsekYSeries

section SimsekYRealAndWitnesses

/-- Convergent real exponential generating series of $Y_n(\lambda)$:
$\sum_{n=0}^{\infty} Y_n(\lambda) \frac{u^n}{n!} = \frac{2}{\lambda(1 + \lambda u) - 1}$
whenever $\lambda \neq 1$ and $\lvert \frac{\lambda^2}{\lambda - 1} u \rvert < 1$. -/
theorem hasSum_simsekYNumber_div_factorial {lam u : ℝ} (hlam : lam ≠ 1)
    (hu : |lam ^ 2 / (lam - 1) * u| < 1) :
    HasSum (fun n : ℕ ↦ simsekYNumber n lam * (u ^ n / (n.factorial : ℝ)))
      (2 / (lam * (1 + lam * u) - 1)) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hr : |-(lam ^ 2 / (lam - 1) * u)| < 1 := by rwa [abs_neg]
  have hgeo := (hasSum_geometric_of_abs_lt_one hr).mul_left (2 / (lam - 1))
  have hmul : (lam - 1) * (1 - -(lam ^ 2 / (lam - 1) * u)) = lam * (1 + lam * u) - 1 := by
    field_simp [hsub]; ring
  have hval : 2 / (lam - 1) * (1 - -(lam ^ 2 / (lam - 1) * u))⁻¹ =
      2 / (lam * (1 + lam * u) - 1) := by
    rw [← one_div, div_mul_div_comm, mul_one, hmul]
  rw [hval] at hgeo
  refine hgeo.congr_fun fun n ↦ ?_
  have hterm : simsekYNumber n lam * (u ^ n / (n.factorial : ℝ)) =
      (simsekYNumber n lam / (n.factorial : ℝ)) * u ^ n := by ring
  have hpow : (-(lam ^ 2 / (lam - 1) * u)) ^ n =
      (-1 : ℝ) ^ n * (lam ^ 2 / (lam - 1)) ^ n * u ^ n := by
    rw [neg_pow, mul_pow]; ring
  rw [hterm, simsekYNumber_div_factorial, hpow]
  ring

/-- `tsum` evaluation
$\frac{2}{\lambda(1 + \lambda u) - 1} = \sum_{n=0}^{\infty} Y_n(\lambda) \frac{u^n}{n!}$
whenever $\lambda \neq 1$ and $\lvert \frac{\lambda^2}{\lambda - 1} u \rvert < 1$. -/
theorem tsum_simsekYNumber_div_factorial {lam u : ℝ} (hlam : lam ≠ 1)
    (hu : |lam ^ 2 / (lam - 1) * u| < 1) :
    2 / (lam * (1 + lam * u) - 1) =
      ∑' n : ℕ, simsekYNumber n lam * (u ^ n / (n.factorial : ℝ)) :=
  (hasSum_simsekYNumber_div_factorial hlam hu).tsum_eq.symm

/-! ### Intended-domain witnesses and hypothesis-sharpness checks -/

/-- Concrete active-domain witness for `hasSum_leibnizPolyEval_mul_pow` at
$(t, u) = (1/2, 1/3)$: $\sum_{n=0}^{\infty} L_n(1/2) (1/3)^n =
-\frac{9}{4}\left(\log\frac{2}{3} + \log\frac{5}{6}\right)$. -/
theorem hasSum_leibnizPolyEval_half_third :
    HasSum (fun n : ℕ ↦ leibnizPolyEval n (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n)
      (-(9 / 4 : ℝ) * (Real.log (2 / 3) + Real.log (5 / 6))) := by
  have h := hasSum_leibnizPolyEval_mul_pow (t := (1 / 2 : ℝ)) (u := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hval : leibnizGenFun (1 / 2 : ℝ) (1 / 3 : ℝ) =
      -(9 / 4 : ℝ) * (Real.log (2 / 3) + Real.log (5 / 6)) := by
    rw [leibnizGenFun_def]; norm_num; ring
  rwa [hval] at h

/-- Guard-sharpness witness for `hden : (1 - u) * (1 - t * u) ≠ 1` in
`hasSum_leibnizPolyEval_mul_pow`: at $(t, u) = (1/2, 0)$, both $\lvert u \rvert < 1$ and
$\lvert u t \rvert < 1$ hold, yet $(1 - u)(1 - t u) = 1$, so `leibnizGenFun t u = 0` by
division by zero whereas $\sum_{n=0}^{\infty} L_n(1/2)\, 0^n = 1$; moreover, $(t', u') =
(-2/3, -1/2)$ exhibits a nonzero interior point $u' \neq 0$ with $\lvert u' \rvert < 1$,
$\lvert u' t' \rvert < 1$, and $(1 - u')(1 - t' u') = 1$. -/
theorem exists_leibnizGenFun_removable_singularity :
    (∃ t u : ℝ, |u| < 1 ∧ |u * t| < 1 ∧ (1 - u) * (1 - t * u) = 1 ∧
      leibnizGenFun t u = 0 ∧ (∑' n : ℕ, leibnizPolyEval n t * u ^ n) = 1) ∧
    (∃ t' u' : ℝ, u' ≠ 0 ∧ |u'| < 1 ∧ |u' * t'| < 1 ∧ (1 - u') * (1 - t' * u') = 1) := by
  refine ⟨⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨-2 / 3, -1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · rw [leibnizGenFun_def]; norm_num
  · rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]

/-- Active-domain witness for `hasSum_simsekYNumber_div_factorial` at $\lambda = -1$,
$u = 1/2$: $\sum_{n=0}^{\infty} Y_n(-1) \frac{(1/2)^n}{n!} = -\frac{4}{3}$. -/
theorem hasSum_simsekYNumber_neg_one_half :
    HasSum (fun n : ℕ ↦ simsekYNumber n (-1 : ℝ) * ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ)))
      (-(4 / 3 : ℝ)) := by
  have h := hasSum_simsekYNumber_div_factorial (lam := (-1 : ℝ)) (u := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Active-domain witness for `hasSum_simsekYNumber_div_factorial` at $\lambda = 2$,
$u = 1/5$: $\sum_{n=0}^{\infty} Y_n(2) \frac{(1/5)^n}{n!} = \frac{10}{9}$. -/
theorem hasSum_simsekYNumber_two_fifth :
    HasSum (fun n : ℕ ↦ simsekYNumber n (2 : ℝ) * ((1 / 5 : ℝ) ^ n / (n.factorial : ℝ)))
      (10 / 9 : ℝ) := by
  have h := hasSum_simsekYNumber_div_factorial (lam := (2 : ℝ)) (u := (1 / 5 : ℝ))
    (by norm_num) (by norm_num)
  norm_num at h; exact h

end SimsekYRealAndWitnesses

end Papers.arxiv_2011_13701
