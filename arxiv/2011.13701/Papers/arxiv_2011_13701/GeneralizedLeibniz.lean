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

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2011_13701.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Leibnitz Numbers, Shifted Beta Integrals, and Modified Bernstein Bases

This module formalizes Sections 3 and 4 of Yilmaz Simsek, *Construction of a generalization of the
Leibnitz numbers and their properties* (`arXiv:2011.13701v1`), under standard Lean axioms. It
covers the shifted complex and real Euler Beta integrals on $[a, b]$, the modified Bernstein basis
functions $B_k^n(x; a, b)$ (`Polynomial.intervalBernstein`), the double-sum definition and
closed-form algebraic evaluation of the generalized Leibnitz numbers $\mathcal{L}(n, k; a, b)$, the
specialization recovering the alternating binomial-harmonic sum for $\boldsymbol{l}(n, k)$, and all
symbolic and rational values tabulated by the Mathematica implementation in Section 4.

## Main declarations

- **Shifted Euler Beta integrals and integer-parameter bridge**:
  - `intervalIntegrable_sub_cpow_mul_sub_cpow`,
    `integral_sub_cpow_mul_sub_cpow_eq_betaIntegral`,
    `integral_sub_cpow_mul_sub_cpow_eq_Gamma`.
  - `intervalIntegrable_sub_rpow_mul_sub_rpow`,
    `integral_sub_rpow_mul_sub_rpow_eq_beta`.
  - `beta_nat_succ_eq_leibnizNumber`.
- **Modified Bernstein basis functions $B_k^n(x; a, b)$ (`Polynomial.intervalBernstein`)**:
  - `intervalBernstein_eq_choose_mul_pow`, `intervalBernstein_symm`.
- **Generalized Leibnitz numbers $\mathcal{L}(n, k; a, b)$**:
  - `generalizedLeibniz`, `generalizedLeibniz_def`, `generalizedLeibniz_eq_zero_of_lt`,
    `ringHom_map_generalizedLeibniz`, `algHom_map_generalizedLeibniz`,
    `generalizedLeibniz_of_le`, `generalizedLeibniz_self_param`.
  - `generalizedLeibniz_eq_sub_pow_mul_leibnizNumber`, `generalizedLeibniz_zero_one`,
    `generalizedLeibniz_zero_right`, `generalizedLeibniz_self`,
    `generalizedLeibniz_succ_one`, `generalizedLeibniz_symm`, `generalizedLeibniz_swap`,
    `generalizedLeibniz_pos`.
  - `integral_sub_pow_mul_sub_pow_eq_generalizedLeibniz`,
    `generalizedLeibniz_eq_sub_pow_mul_beta`,
    `integral_intervalBernstein_eq_generalizedLeibniz`,
    `integral_intervalBernstein_eq_sub_div_succ`.
  - `printed_glnum_counterexample`, `printed_intervalBernstein_integral_counterexample`.
- **Alternating binomial-harmonic specialization and Section 4 tables**:
  - `inv_succ_mul_choose_eq_alternating_sum_sub`.
  - `generalizedLeibniz_zero_one_idx`, `generalizedLeibniz_one_one`,
    `generalizedLeibniz_two_one`, `generalizedLeibniz_three_one`,
    `generalizedLeibniz_four_one`.
  - `generalizedLeibniz_zero_two`, `generalizedLeibniz_one_two`,
    `generalizedLeibniz_two_two`, `generalizedLeibniz_three_two`,
    `generalizedLeibniz_four_two`.
  - `generalizedLeibniz_zero_zero`, `generalizedLeibniz_one_zero`,
    `generalizedLeibniz_two_zero`, `generalizedLeibniz_three_zero`.
  - `generalizedLeibniz_eight_zero_zero_one`, `generalizedLeibniz_eight_one_zero_one`,
    `generalizedLeibniz_eight_two_zero_one`, `generalizedLeibniz_eight_three_zero_one`,
    `generalizedLeibniz_eight_four_zero_one`, `generalizedLeibniz_six_three_zero_one`,
    `generalizedLeibniz_four_seven_zero_one`.

## Source correspondence

- Equation (23) and Section 3 Beta-function preliminaries:
  `intervalIntegrable_sub_cpow_mul_sub_cpow`,
  `integral_sub_cpow_mul_sub_cpow_eq_betaIntegral`,
  `integral_sub_cpow_mul_sub_cpow_eq_Gamma`,
  `intervalIntegrable_sub_rpow_mul_sub_rpow`,
  `integral_sub_rpow_mul_sub_rpow_eq_beta`,
  `beta_nat_succ_eq_leibnizNumber`.
- Section 3 modified Bernstein basis $B_k^n(x; a, b)$ and integral formulas (Equation (24)):
  `Polynomial.intervalBernstein`, `intervalBernstein_eq_choose_mul_pow`,
  `intervalBernstein_symm`, `Polynomial.sum_intervalBernstein`,
  `Polynomial.intervalBernstein_nonneg`, `Polynomial.intervalBernstein_pos`,
  `integral_sub_pow_mul_sub_pow_eq_generalizedLeibniz`,
  `generalizedLeibniz_eq_sub_pow_mul_beta`,
  `integral_intervalBernstein_eq_generalizedLeibniz`,
  `integral_intervalBernstein_eq_sub_div_succ`,
  `printed_glnum_counterexample`, `printed_intervalBernstein_integral_counterexample`.
- Definition 3.1 (Equation (25)) and Implementation 1:
  `generalizedLeibniz`, `generalizedLeibniz_def`, `generalizedLeibniz_of_le`,
  `generalizedLeibniz_eq_zero_of_lt`, `generalizedLeibniz_eq_sub_pow_mul_leibnizNumber`.
- Section 3 Remark 2 and Section 4 specialization $a = 0, b = 1$:
  `generalizedLeibniz_zero_one`, `inv_succ_mul_choose_eq_alternating_sum_sub`.
- Tables 1–4:
  `generalizedLeibniz_zero_one_idx`, `generalizedLeibniz_one_one`,
  `generalizedLeibniz_two_one`, `generalizedLeibniz_three_one`,
  `generalizedLeibniz_four_one`, `generalizedLeibniz_zero_two`,
  `generalizedLeibniz_one_two`, `generalizedLeibniz_two_two`,
  `generalizedLeibniz_three_two`, `generalizedLeibniz_four_two`,
  `generalizedLeibniz_zero_zero`, `generalizedLeibniz_one_zero`,
  `generalizedLeibniz_two_zero`, `generalizedLeibniz_three_zero`,
  `generalizedLeibniz_eight_zero_zero_one`, `generalizedLeibniz_eight_one_zero_one`,
  `generalizedLeibniz_eight_two_zero_one`, `generalizedLeibniz_eight_three_zero_one`,
  `generalizedLeibniz_eight_four_zero_one`, `generalizedLeibniz_six_three_zero_one`,
  `generalizedLeibniz_four_seven_zero_one`.

## Formalization notes

Statement discrepancy and formalization notes in Sections 3 and 4 (see also `README.md`):
- **Scaling factor $(b - a)^{-n}$ in Section 3 (Equation (24))**: Because
  $B_k^n(x; a, b) = \binom{n}{k} (b - a)^{-n} (x - a)^k (b - x)^{n - k}$, expanding and
  integrating $(x - a)^k (b - x)^{n - k}$ over $[a, b]$ produces the double sum defining
  $\mathcal{L}(n, k; a, b)$ (Definition 3.1, Equation (25)), which equals
  $(b - a)^{n + 1} B(k + 1, n - k + 1) = (b - a)^{n + 1} \boldsymbol{l}(n, k)$. In the unnumbered
  integral display preceding Equation (24), the denominator $(b - a)^n$ of $B_k^n(x; a, b)$ is
  omitted on the right-hand side, and consequently Equation (24) writes
  $(b - a) B(k + 1, n - k + 1)$ in place of $(b - a)^{n + 1} B(k + 1, n - k + 1)$. The two
  expressions agree whenever $b - a = 1$ (including $a = 0, b = 1$) or $n = 0$, whereas for
  $(a, b, n, k) = (1, 3, 1, 0)$ they differ by $(b - a)^1 = 2$
  (`printed_glnum_counterexample`, `printed_intervalBernstein_integral_counterexample`). Both the
  exact identities (`generalizedLeibniz_eq_sub_pow_mul_beta`,
  `integral_intervalBernstein_eq_generalizedLeibniz`,
  `integral_intervalBernstein_eq_sub_div_succ`) and the Section 4 Mathematica values (which
  evaluate Equation (25) directly to $(b - a)^{n + 1} \boldsymbol{l}(n, k)$) are proved here.
- **Upper summation bound for $k > n$**: Definition 3.1 (Equation (25)) is stated for
  $0 \le k \le n$, while Section 4 (Implementation 1 and Tables 1–4) evaluates
  `Sum[..., {v, 0, n - k}]` at pairs with $k > n$, where Mathematica's inner range is empty and
  returns $0$. Indexing the inner sum of `generalizedLeibniz` over `Finset.range (n + 1 - k)`
  matches `Finset.range (n - k + 1)` for all $k \le n$ and yields the empty sum $0$ for all
  $k > n$.
-/

@[expose] public section

namespace Papers.arxiv_2011_13701

open Finset MeasureTheory Polynomial Set

/-! ### Shifted Euler Beta integrals and integer-parameter bridge -/

section ShiftedBetaIntegral

/-- Interval integrability of the shifted complex Euler Beta integrand
$(x - a)^{\alpha - 1} (b - x)^{\beta - 1}$ on $[a, b]$ for $\mathrm{Re}(\alpha) > 0$,
$\mathrm{Re}(\beta) > 0$, and $a \le b$. -/
theorem intervalIntegrable_sub_cpow_mul_sub_cpow {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable
      (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ (α - 1) * ((b - x : ℝ) : ℂ) ^ (β - 1))
      volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · set L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hscaled : IntervalIntegrable
        (fun y : ℝ ↦ ((y / L : ℝ) : ℂ) ^ (α - 1) * (1 - ((y / L : ℝ) : ℂ)) ^ (β - 1))
        volume 0 L := by
      have h := (Complex.betaIntegral_convergent hα hβ).comp_mul_right (c := L⁻¹)
      simpa [div_eq_mul_inv, hL.ne'] using h
    have hshifted : IntervalIntegrable
        (fun x : ℝ ↦ (((x - a) / L : ℝ) : ℂ) ^ (α - 1) *
          (1 - (((x - a) / L : ℝ) : ℂ)) ^ (β - 1))
        volume a b := by
      have h := hscaled.comp_sub_right a
      simpa [L] using h
    refine (hshifted.const_mul (((L : ℂ) ^ (α - 1)) * ((L : ℂ) ^ (β - 1)))).congr fun x hx ↦ ?_
    rw [uIoc_of_le hlt.le] at hx
    have hxa : 0 ≤ (x - a) / L := div_nonneg (sub_nonneg.mpr hx.1.le) hL.le
    have hbx : 0 ≤ 1 - (x - a) / L :=
      sub_nonneg.mpr ((div_le_one hL).mpr (sub_le_sub_right hx.2 a))
    rw [mul_mul_mul_comm, ← Complex.mul_cpow_ofReal_nonneg hL.le hxa,
      show (1 : ℂ) - (((x - a) / L : ℝ) : ℂ) = ((1 - (x - a) / L : ℝ) : ℂ) by push_cast; ring,
      ← Complex.mul_cpow_ofReal_nonneg hL.le hbx]
    congr 1
    · congr 1
      push_cast
      exact mul_div_cancel₀ _ hL_ne
    · congr 1
      push_cast
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hL_ne]
      dsimp [L]
      push_cast
      ring

/-- Shifted complex Euler Beta integral on $[a, b]$ for $a < b$:
$\int_a^b (x - a)^{\alpha - 1} (b - x)^{\beta - 1}\,dx = (b - a)^{\alpha + \beta - 1}
B(\alpha, \beta)$. -/
theorem integral_sub_cpow_mul_sub_cpow_eq_betaIntegral {a b : ℝ} (hab : a < b)
    (α β : ℂ) :
    ∫ x : ℝ in a..b, ((x - a : ℝ) : ℂ) ^ (α - 1) * ((b - x : ℝ) : ℂ) ^ (β - 1) =
      ((b - a : ℝ) : ℂ) ^ (α + β - 1) * Complex.betaIntegral α β := by
  have hshift := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
    (fun y : ℝ ↦ (y : ℂ) ^ (α - 1) * (((b - a : ℝ) : ℂ) - (y : ℂ)) ^ (β - 1)) a
  rw [sub_self, Complex.betaIntegral_scaled α β (sub_pos.mpr hab)] at hshift
  refine Eq.trans ?_ hshift
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2
  push_cast
  ring

/-- Shifted complex Euler Beta integral evaluated in terms of `Complex.Gamma` when
$\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\beta) > 0$, and $a < b$. -/
theorem integral_sub_cpow_mul_sub_cpow_eq_Gamma {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ in a..b, ((x - a : ℝ) : ℂ) ^ (α - 1) * ((b - x : ℝ) : ℂ) ^ (β - 1) =
      ((b - a : ℝ) : ℂ) ^ (α + β - 1) *
        (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) := by
  rw [integral_sub_cpow_mul_sub_cpow_eq_betaIntegral hab α β,
    Complex.betaIntegral_eq_Gamma_mul_div α β hα hβ]

/-- Interval integrability of the shifted real Euler Beta integrand
$(x - a)^{\alpha - 1} (b - x)^{\beta - 1}$ on $[a, b]$ for $\alpha > 0$, $\beta > 0$, and
$a \le b$. -/
theorem intervalIntegrable_sub_rpow_mul_sub_rpow {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (α - 1) * (b - x) ^ (β - 1)) volume a b := by
  refine (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := a) (q := b)
    (α := α - 1) (β := β - 1) (by linarith) (by linarith)).congr fun x hx ↦ ?_
  rw [uIoc_of_le hab] at hx
  rw [abs_of_pos (sub_pos.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]

/-- Shifted real Euler Beta integral on $[a, b]$ for $\alpha > 0$, $\beta > 0$, and $a < b$:
$\int_a^b (x - a)^{\alpha - 1} (b - x)^{\beta - 1}\,dx = (b - a)^{\alpha + \beta - 1}
B(\alpha, \beta)$. -/
theorem integral_sub_rpow_mul_sub_rpow_eq_beta {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ in a..b, (x - a) ^ (α - 1) * (b - x) ^ (β - 1) =
      (b - a) ^ (α + β - 1) * ProbabilityTheory.beta α β := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hshift : ∫ x : ℝ in a..b, (x - a) ^ (α - 1) * (b - x) ^ (β - 1) =
      ∫ y : ℝ in 0..L, y ^ (α - 1) * (L - y) ^ (β - 1) := by
    rw [← sub_self a, ← show b - a = L from rfl,
      ← intervalIntegral.integral_comp_sub_right
        (fun y : ℝ ↦ y ^ (α - 1) * (L - y) ^ (β - 1)) a]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [L]
    congr 2
    ring
  have hpow : L ^ (α + β - 1) = L * (L ^ (α - 1) * L ^ (β - 1)) := by
    rw [show α + β - 1 = 1 + (α - 1) + (β - 1) by ring, Real.rpow_add hL, Real.rpow_add hL,
      Real.rpow_one, mul_assoc]
  have h01 : (∫ t : ℝ in (0 : ℝ)..1,
      (L ^ (α - 1) * L ^ (β - 1)) * (t ^ (α - 1) * (1 - t) ^ (β - 1))) =
      ∫ t : ℝ in (0 / L)..(L / L),
        (L ^ (α - 1) * L ^ (β - 1)) * (t ^ (α - 1) * (1 - t) ^ (β - 1)) := by
    rw [zero_div, div_self hL.ne']
  rw [hshift, ← TauCeti.integral_rpow_mul_one_sub_rpow hα hβ, hpow, mul_assoc,
    ← intervalIntegral.integral_const_mul, h01, ← smul_eq_mul,
    ← intervalIntegral.integral_comp_div _ hL.ne',
    intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← Real.mul_rpow hL.le (div_pos hy.1 hL).le, mul_div_cancel₀ _ hL.ne']
  · rw [← Real.mul_rpow hL.le (sub_nonneg.mpr ((div_le_one hL).mpr hy.2)), mul_sub, mul_one,
      mul_div_cancel₀ _ hL.ne']

/-- At positive integer arguments $(k + 1, n - k + 1)$ with $k \le n$, Euler's real Beta function
evaluates to the Leibnitz number $\boldsymbol{l}(n, k) = \frac{1}{(n + 1)\binom{n}{k}}$. -/
theorem beta_nat_succ_eq_leibnizNumber {n k : ℕ} (hk : k ≤ n) :
    ProbabilityTheory.beta ((k + 1 : ℕ) : ℝ) ((n - k + 1 : ℕ) : ℝ) =
      (leibnizNumber n k : ℝ) := by
  rw [ProbabilityTheory.beta, leibnizNumber_def]
  have hsum : (((k + 1 : ℕ) : ℝ) + ((n - k + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show (k + 1) + (n - k + 1) = (n + 1) + 1 by omega)
  have h1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  have h2 : (((n - k + 1 : ℕ) : ℝ)) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsum, h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hch : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hfac : ((n + 1).factorial : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← hch]
    ring
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp [hk_ne, hnk_ne, hch_ne, hn_ne]

end ShiftedBetaIntegral

/-! ### Modified Bernstein basis functions $B_k^n(x; a, b)$ -/

section ModifiedBernstein

/-- Factored-ratio expansion of the modified Bernstein basis function
`Polynomial.intervalBernstein a b n k x` for $a < b$:
$B_k^n(x; a, b) = \binom{n}{k} \left(\frac{x - a}{b - a}\right)^k
\left(\frac{b - x}{b - a}\right)^{n - k}$. -/
theorem intervalBernstein_eq_choose_mul_pow {a b : ℝ} (hab : a < b) (n k : ℕ) (x : ℝ) :
    intervalBernstein a b n k x =
      (n.choose k : ℝ) * ((x - a) / (b - a)) ^ k * ((b - x) / (b - a)) ^ (n - k) := by
  rw [intervalBernstein_apply hab, div_pow, div_pow]
  rcases le_or_gt k n with hk | hlt
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hpow : (b - a) ^ k * (b - a) ^ (n - k) = (b - a) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    field_simp [hba]
    rw [← hpow]
    ring
  · rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Endpoint-reflection symmetry $B_{n - k}^n(x; a, b) = B_k^n(a + b - x; a, b)$ for $a < b$
and $k \le n$. -/
theorem intervalBernstein_symm {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    intervalBernstein a b n (n - k) x = intervalBernstein a b n k (a + b - x) := by
  rw [intervalBernstein_eq_choose_mul_pow hab, intervalBernstein_eq_choose_mul_pow hab,
    Nat.choose_symm hk, Nat.sub_sub_self hk,
    show a + b - x - a = b - x by ring, show b - (a + b - x) = x - a by ring]
  ring

end ModifiedBernstein

/-! ### Generalized Leibnitz numbers $\mathcal{L}(n, k; a, b)$ and polynomial antiderivatives -/

section GeneralizedLeibniz

/-- The generalized Leibnitz number $\mathcal{L}(n, k; a, b)$ over a commutative
$\mathbb{Q}$-algebra $R$, defined by
$$\sum_{j=0}^{k} \sum_{v=0}^{n - k} (-1)^{n - j - v} \binom{k}{j} \binom{n - k}{v}
  \frac{a^{k - j} b^{n + j - k + 1} - a^{n - v + 1} b^v}{n + j - k - v + 1}$$
for $k \le n$, and $0$ (via the empty inner range `Finset.range (n + 1 - k)`) for $k > n$. -/
def generalizedLeibniz {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (a b : R) : R :=
  ∑ j ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (n + 1 - k),
    (-1 : R) ^ (n - j - v) * (k.choose j : R) * ((n - k).choose v : R) *
      algebraMap ℚ R (1 / ((n + j - k - v + 1 : ℕ) : ℚ)) *
      (a ^ (k - j) * b ^ (n + j - k + 1) - a ^ (n - v + 1) * b ^ v)

/-- Unfolding identity for `generalizedLeibniz`. -/
theorem generalizedLeibniz_def {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (a b : R) :
    generalizedLeibniz n k a b =
      ∑ j ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (n + 1 - k),
        (-1 : R) ^ (n - j - v) * (k.choose j : R) * ((n - k).choose v : R) *
          algebraMap ℚ R (1 / ((n + j - k - v + 1 : ℕ) : ℚ)) *
          (a ^ (k - j) * b ^ (n + j - k + 1) - a ^ (n - v + 1) * b ^ v) := rfl

/-- Above the main diagonal ($n < k$), `generalizedLeibniz n k a b` vanishes. -/
@[simp, grind =]
theorem generalizedLeibniz_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (h : n < k) (a b : R) :
    generalizedLeibniz n k a b = 0 := by
  rw [generalizedLeibniz_def, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h)]
  simp

/-- Any ring homomorphism between commutative $\mathbb{Q}$-algebras preserves
`generalizedLeibniz`. -/
theorem ringHom_map_generalizedLeibniz {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (n k : ℕ) (a b : R) :
    f (generalizedLeibniz n k a b) = generalizedLeibniz n k (f a) (f b) := by
  rw [generalizedLeibniz_def, generalizedLeibniz_def]
  simp [RingHom.map_rat_algebraMap]

/-- Any $\mathbb{Q}$-algebra homomorphism preserves `generalizedLeibniz`. -/
theorem algHom_map_generalizedLeibniz {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (n k : ℕ) (a b : R) :
    f (generalizedLeibniz n k a b) = generalizedLeibniz n k (f a) (f b) :=
  ringHom_map_generalizedLeibniz f.toRingHom n k a b

/-- Over a characteristic-zero field $K$ with $k \le n$, `generalizedLeibniz` equals the explicit
quotient double sum over $0 \le j \le k$ and $0 \le v \le n - k$. -/
theorem generalizedLeibniz_of_le {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n)
    (a b : K) :
    generalizedLeibniz n k a b =
      ∑ j ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (n - k + 1),
        (-1 : K) ^ (n - j - v) * (k.choose j : K) * ((n - k).choose v : K) *
          ((a ^ (k - j) * b ^ (n + j - k + 1) - a ^ (n - v + 1) * b ^ v) /
            ((n + j - k - v + 1 : ℕ) : K)) := by
  rw [generalizedLeibniz_def, show n + 1 - k = n - k + 1 by omega]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [map_div₀, map_one, map_natCast]
  ring

@[simp, grind =]
theorem generalizedLeibniz_self_param {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (a : R) :
    generalizedLeibniz n k a a = 0 := by
  rw [generalizedLeibniz_def]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hv_lt : v < n + 1 - k := Finset.mem_range.mp hv
  have hexp : (k - j) + (n + j - k + 1) = (n - v + 1) + v := by omega
  rw [← pow_add, ← pow_add, hexp, sub_self, mul_zero]

/-! #### Private polynomial antiderivative over commutative $\mathbb{Q}$-algebras -/

private noncomputable def polyInt {R : Type*} [CommRing R] [Algebra ℚ R] : R[X] →ₗ[R] R[X] where
  toFun p := p.sum fun m c ↦ C (c * algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) * X ^ (m + 1)
  map_add' p q := by
    rw [sum_add_index] <;>
      simp only [add_mul, forall_const, map_add, zero_mul, map_zero]
  map_smul' r p := by
    dsimp
    rw [sum_smul_index] <;>
      simp only [mul_sum, ← C_mul', mul_assoc, map_mul, forall_const, zero_mul, map_zero, sum]

private lemma polyInt_C_mul_X_pow {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (m : ℕ) :
    polyInt (C c * X ^ m) =
      C (c * algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) * X ^ (m + 1) := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial m c).sum
      (fun k d ↦ C (d * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) * X ^ (k + 1)) = _
  rw [sum_monomial_index]
  simp

private lemma coeff_polyInt_succ {R : Type*} [CommRing R] [Algebra ℚ R] (p : R[X]) (m : ℕ) :
    (polyInt p).coeff (m + 1) = p.coeff m * algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) := by
  change (p.sum fun k c ↦
      C (c * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) * X ^ (k + 1)).coeff (m + 1) = _
  rw [sum_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have h_inj : ∀ k ∈ p.support, (m + 1 = k + 1 ↔ m = k) := fun _ _ ↦ Nat.succ_inj
  have hsum : (∑ k ∈ p.support,
      if m + 1 = k + 1 then p.coeff k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) else 0) =
      ∑ k ∈ p.support,
        if m = k then p.coeff k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by simp only [h_inj k hk]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, zero_mul]

private lemma derivative_polyInt {R : Type*} [CommRing R] [Algebra ℚ R] (p : R[X]) :
    derivative (polyInt p) = p := by
  ext m
  rw [coeff_derivative, coeff_polyInt_succ, mul_assoc]
  have hq : algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
      one_div_mul_cancel (by positivity), map_one]
  rw [← Nat.cast_add_one, hq, mul_one]

private lemma eq_C_of_derivative_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {p : R[X]} (hp : derivative p = 0) :
    p = C (p.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    have hc : p.coeff (m + 1) * ((m + 1 : ℕ) : R) = 0 := by
      have h0 := congrArg (fun q : R[X] ↦ q.coeff m) hp
      simpa [coeff_derivative, Nat.cast_add_one] using h0
    have hinv : ((m + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
        mul_one_div_cancel (by positivity), map_one]
    have hm : p.coeff (m + 1) = 0 := by
      calc p.coeff (m + 1)
          = p.coeff (m + 1) * (((m + 1 : ℕ) : R) *
              algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) := by rw [hinv, mul_one]
        _ = (p.coeff (m + 1) * ((m + 1 : ℕ) : R)) *
              algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) := by ring
        _ = 0 := by rw [hc, zero_mul]
    simp [hm]

private noncomputable def defInt {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    R[X] →ₗ[R] R where
  toFun p := (polyInt p).eval b - (polyInt p).eval a
  map_add' p q := by simp only [map_add, eval_add]; ring
  map_smul' r p := by
    dsimp
    rw [LinearMap.map_smul, ← C_mul', eval_mul, eval_C, eval_mul, eval_C]
    ring

private lemma defInt_derivative {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) (F : R[X]) :
    defInt a b (derivative F) = F.eval b - F.eval a := by
  have hdiff : derivative (polyInt (derivative F) - F) = 0 := by
    rw [map_sub, derivative_polyInt, sub_self]
  have hconst := eq_C_of_derivative_eq_zero hdiff
  have hb := congrArg (eval b) hconst
  have ha := congrArg (eval a) hconst
  simp only [eval_sub, eval_C] at hb ha
  change (polyInt (derivative F)).eval b - (polyInt (derivative F)).eval a = F.eval b - F.eval a
  linear_combination hb - ha

private lemma defInt_C_mul_X_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b c : R) (m : ℕ) :
    defInt a b (C c * X ^ m) =
      c * algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) * (b ^ (m + 1) - a ^ (m + 1)) := by
  change (polyInt (C c * X ^ m)).eval b - (polyInt (C c * X ^ m)).eval a = _
  rw [polyInt_C_mul_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

private lemma defInt_sub_pow_mul_sub_pow_eq_generalizedLeibniz
    {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ} (hk : k ≤ n) (a b : R) :
    defInt a b ((X - C a) ^ k * (C b - X) ^ (n - k)) = generalizedLeibniz n k a b := by
  have hp1 : (X - C a : R[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        C ((-1 : R) ^ (k - j) * (k.choose j : R) * a ^ (k - j)) * X ^ j := by
    rw [sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_pow, ← C_eq_natCast, neg_pow a (k - j)]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  have hp2 : (C b - X : R[X]) ^ (n - k) =
      ∑ v ∈ Finset.range (n - k + 1),
        C ((-1 : R) ^ (n - k - v) * ((n - k).choose v : R) * b ^ v) * X ^ (n - k - v) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← C_pow, ← C_eq_natCast, neg_pow (X : R[X]) (n - k - v)]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hp1, hp2, Finset.sum_mul, map_sum, generalizedLeibniz_def,
    show n + 1 - k = n - k + 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hv_le : v ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hmul :
      (C ((-1 : R) ^ (k - j) * (k.choose j : R) * a ^ (k - j)) * X ^ j) *
        (C ((-1 : R) ^ (n - k - v) * ((n - k).choose v : R) * b ^ v) * X ^ (n - k - v)) =
      C ((-1 : R) ^ (n - j - v) * (k.choose j : R) * ((n - k).choose v : R) *
          (a ^ (k - j) * b ^ v)) * X ^ (n + j - k - v) := by
    have h1 : (-1 : R) ^ (k - j) * (-1 : R) ^ (n - k - v) = (-1 : R) ^ (n - j - v) := by
      rw [← pow_add, show (k - j) + (n - k - v) = n - j - v by omega]
    have h2 : (X : R[X]) ^ j * X ^ (n - k - v) = X ^ (n + j - k - v) := by
      rw [← pow_add, show j + (n - k - v) = n + j - k - v by omega]
    rw [← h1, ← h2]; simp only [map_mul]; ring
  rw [hmul, defInt_C_mul_X_pow]
  have hb_exp : b ^ v * b ^ (n + j - k - v + 1) = b ^ (n + j - k + 1) := by
    rw [← pow_add, show v + (n + j - k - v + 1) = n + j - k + 1 by omega]
  have ha_exp : a ^ (k - j) * a ^ (n + j - k - v + 1) = a ^ (n - v + 1) := by
    rw [← pow_add, show (k - j) + (n + j - k - v + 1) = n - v + 1 by omega]
  rw [← hb_exp, ← ha_exp]; ring

private lemma defInt_sub_pow_mul_sub_pow_eq_leibnizNumber
    {R : Type*} [CommRing R] [Algebra ℚ R] (k m : ℕ) (a b : R) :
    defInt a b ((X - C a) ^ k * (C b - X) ^ m) =
      (b - a) ^ (k + m + 1) * algebraMap ℚ R (leibnizNumber (k + m) k) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, one_mul, zero_add, leibnizNumber_zero_right]
    let F : R[X] := -C (algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) * (C b - X) ^ (m + 1)
    have hderiv : derivative F = (C b - X) ^ m := by
      dsimp [F]
      rw [neg_mul, map_neg, derivative_C_mul, derivative_pow, derivative_sub, derivative_C,
        derivative_X, zero_sub, Nat.add_sub_cancel]
      have hq : C (algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) * C ((m + 1 : ℕ) : R) = 1 := by
        rw [← C_mul, ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
          one_div_mul_cancel (by positivity), map_one, map_one]
      linear_combination (C b - X) ^ m * hq
    rw [← hderiv, defInt_derivative]
    dsimp [F]
    simp only [eval_mul, eval_neg, eval_C, eval_pow, eval_sub, eval_X, sub_self,
      zero_pow (Nat.succ_ne_zero m), mul_zero, zero_sub]
    ring
  | succ k ih =>
    let G : R[X] := (X - C a) ^ (k + 1) * (C b - X) ^ (m + 1)
    have hG_deriv : derivative G =
        ((k + 1 : ℕ) : R) • ((X - C a) ^ k * (C b - X) ^ (m + 1)) -
          ((m + 1 : ℕ) : R) • ((X - C a) ^ (k + 1) * (C b - X) ^ m) := by
      dsimp [G]
      rw [derivative_mul, derivative_pow, derivative_pow, derivative_sub, derivative_sub,
        derivative_X, derivative_C, derivative_C, sub_zero, zero_sub,
        Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [← C_mul']; ring
    have hftc : defInt a b (derivative G) = 0 := by
      rw [defInt_derivative]; dsimp [G]; simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hG_deriv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at hftc
    have hm_inv : algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
        one_div_mul_cancel (by positivity), map_one]
    have hstep : defInt a b ((X - C a) ^ (k + 1) * (C b - X) ^ m) =
        algebraMap ℚ R (((k + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) *
          defInt a b ((X - C a) ^ k * (C b - X) ^ (m + 1)) := by
      rw [← one_div_mul_eq_div, map_mul (algebraMap ℚ R), map_natCast (algebraMap ℚ R)]
      linear_combination -defInt a b ((X - C a) ^ (k + 1) * (C b - X) ^ m) * hm_inv -
        algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ)) * hftc
    have hleib : (((k + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) * leibnizNumber (k + (m + 1)) k =
        leibnizNumber (k + 1 + m) (k + 1) := by
      have hN : k + (m + 1) = k + 1 + m := by omega
      rw [hN, leibnizNumber_def, leibnizNumber_def]
      set N : ℕ := k + 1 + m
      have hch_q : (N.choose k : ℚ) * ((m + 1 : ℕ) : ℚ) =
          (N.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
        have h := (Nat.choose_succ_right_eq N k).symm
        rw [show N - k = m + 1 by omega] at h
        exact_mod_cast h
      have hc1 : (N.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (N.choose (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hc1, hc2]; linarith
    rw [hstep, ih (m + 1), show k + (m + 1) + 1 = k + 1 + m + 1 by omega, ← hleib, map_mul]; ring

/-- Closed-form algebraic evaluation of the generalized Leibnitz numbers over any commutative
$\mathbb{Q}$-algebra $R$:
$\mathcal{L}(n, k; a, b) = (b - a)^{n + 1} \boldsymbol{l}(n, k)$ for all $n, k \in \mathbb{N}$
and $a, b \in R$. -/
theorem generalizedLeibniz_eq_sub_pow_mul_leibnizNumber {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (a b : R) :
    generalizedLeibniz n k a b = (b - a) ^ (n + 1) * algebraMap ℚ R (leibnizNumber n k) := by
  rcases le_or_gt k n with hk | hgt
  · rw [← defInt_sub_pow_mul_sub_pow_eq_generalizedLeibniz hk a b,
      defInt_sub_pow_mul_sub_pow_eq_leibnizNumber k (n - k) a b, Nat.add_sub_of_le hk]
  · rw [generalizedLeibniz_eq_zero_of_lt hgt, leibnizNumber_eq_zero_of_lt hgt, map_zero, mul_zero]

/-- Unit-interval specialization $\mathcal{L}(n, k; 0, 1) = \boldsymbol{l}(n, k)$ in any
commutative $\mathbb{Q}$-algebra $R$. -/
@[simp, grind =]
theorem generalizedLeibniz_zero_one {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    generalizedLeibniz n k (0 : R) 1 = algebraMap ℚ R (leibnizNumber n k) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, sub_zero, one_pow, one_mul]

/-- Closed form at $k = 0$: $\mathcal{L}(n, 0; a, b) = \frac{(b - a)^{n + 1}}{n + 1}$. -/
theorem generalizedLeibniz_zero_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a b : R) :
    generalizedLeibniz n 0 a b =
      (b - a) ^ (n + 1) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_zero_right]

/-- Closed form on the main diagonal $k = n$:
$\mathcal{L}(n, n; a, b) = \frac{(b - a)^{n + 1}}{n + 1}$. -/
theorem generalizedLeibniz_self {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (a b : R) :
    generalizedLeibniz n n a b =
      (b - a) ^ (n + 1) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_self]

/-- Closed form at $k = 1$ for row $n + 1$ in terms of the pronic denominator $(n + 1)(n + 2)$:
$\mathcal{L}(n + 1, 1; a, b) = \frac{(b - a)^{n + 2}}{(n + 1)(n + 2)}$. -/
theorem generalizedLeibniz_succ_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a b : R) :
    generalizedLeibniz (n + 1) 1 a b =
      (b - a) ^ (n + 2) * algebraMap ℚ R (1 / ((((n + 1) * (n + 2) : ℕ) : ℚ))) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def, Nat.choose_one_right]
  congr 2
  push_cast
  ring

/-- Index-reflection symmetry $\mathcal{L}(n, n - k; a, b) = \mathcal{L}(n, k; a, b)$ for
$k \le n$. -/
theorem generalizedLeibniz_symm {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hk : k ≤ n) (a b : R) :
    generalizedLeibniz n (n - k) a b = generalizedLeibniz n k a b := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber,
    generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_symm hk]

/-- Endpoint-reversal parity $\mathcal{L}(n, k; b, a) = (-1)^{n + 1} \mathcal{L}(n, k; a, b)$. -/
theorem generalizedLeibniz_swap {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (a b : R) :
    generalizedLeibniz n k b a = (-1 : R) ^ (n + 1) * generalizedLeibniz n k a b := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber,
    generalizedLeibniz_eq_sub_pow_mul_leibnizNumber,
    show a - b = (-1 : R) * (b - a) by ring, mul_pow, mul_assoc]

/-- Strict positivity $\mathcal{L}(n, k; a, b) > 0$ over $\mathbb{R}$ for $k \le n$ and $a < b$. -/
theorem generalizedLeibniz_pos {n k : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a < b) :
    0 < generalizedLeibniz n k a b := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, eq_ratCast]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hl : 0 < (leibnizNumber n k : ℝ) := Rat.cast_pos.mpr (leibnizNumber_pos hk)
  positivity

/-! ### Real integral representations, repaired identities, and discrepancy counterexamples -/

/-- Real polynomial Beta integral representation for $k \le n$ and all $a, b \in \mathbb{R}$:
$\int_a^b (x - a)^k (b - x)^{n - k}\,dx = \mathcal{L}(n, k; a, b)$. -/
theorem integral_sub_pow_mul_sub_pow_eq_generalizedLeibniz {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    ∫ x : ℝ in a..b, (x - a) ^ k * (b - x) ^ (n - k) = generalizedLeibniz n k a b := by
  let P : ℝ[X] := (X - C a) ^ k * (C b - X) ^ (n - k)
  let F : ℝ[X] := polyInt P
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ F.eval t) ((x - a) ^ k * (b - x) ^ (n - k)) x := by
    intro x _
    have hd := F.hasDerivAt x
    rwa [derivative_polyInt P,
      show P.eval x = (x - a) ^ k * (b - x) ^ (n - k) by simp [P]] at hd
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ k * (b - x) ^ (n - k)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ k * (b - x) ^ (n - k)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← defInt_sub_pow_mul_sub_pow_eq_generalizedLeibniz hk a b]
  rfl

/-- Exact Beta-function identity for the generalized Leibnitz numbers when $k \le n$ and $a < b$:
$\mathcal{L}(n, k; a, b) = (b - a)^{n + 1} B(k + 1, n - k + 1)$. -/
theorem generalizedLeibniz_eq_sub_pow_mul_beta {n k : ℕ} (hk : k ≤ n) {a b : ℝ} (hab : a < b) :
    generalizedLeibniz n k a b =
      (b - a) ^ (n + 1) * ProbabilityTheory.beta ((k + 1 : ℕ) : ℝ) ((n - k + 1 : ℕ) : ℝ) := by
  have hα : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hβ : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
  rw [← integral_sub_pow_mul_sub_pow_eq_generalizedLeibniz hk a b]
  have hint_eq :
      (∫ x : ℝ in a..b, (x - a) ^ k * (b - x) ^ (n - k)) =
        ∫ x : ℝ in a..b,
          (x - a) ^ (((k + 1 : ℕ) : ℝ) - 1) * (b - x) ^ (((n - k + 1 : ℕ) : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have he1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have he2 : ((n - k + 1 : ℕ) : ℝ) - 1 = ((n - k : ℕ) : ℝ) := by push_cast; ring
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
  rw [hint_eq, integral_sub_rpow_mul_sub_rpow_eq_beta hα hβ hab]
  have hexp : ((k + 1 : ℕ) : ℝ) + ((n - k + 1 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by
    have hnat : (k + 1) + (n - k + 1) = (n + 1) + 1 := by omega
    have hcast : ((k + 1 : ℕ) : ℝ) + ((n - k + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith
  rw [hexp, Real.rpow_natCast]

/-- Exact integral of the modified Bernstein basis function `Polynomial.intervalBernstein`
in terms of `generalizedLeibniz` for $k \le n$ and $a < b$:
$\int_a^b B_k^n(x; a, b)\,dx = \frac{\binom{n}{k}}{(b - a)^n} \mathcal{L}(n, k; a, b)$. -/
theorem integral_intervalBernstein_eq_generalizedLeibniz {n k : ℕ} (hk : k ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ in a..b, intervalBernstein a b n k x =
      ((n.choose k : ℝ) / (b - a) ^ n) * generalizedLeibniz n k a b := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [← integral_sub_pow_mul_sub_pow_eq_generalizedLeibniz hk a b,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [intervalBernstein_apply hab]
  field_simp [hba]

/-- Closed-form integral of the modified Bernstein basis function `Polynomial.intervalBernstein`
for $k \le n$ and $a < b$:
$\int_a^b B_k^n(x; a, b)\,dx = \frac{b - a}{n + 1}$. -/
theorem integral_intervalBernstein_eq_sub_div_succ {n k : ℕ} (hk : k ≤ n)
    {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ in a..b, intervalBernstein a b n k x = (b - a) / ((n + 1 : ℕ) : ℝ) := by
  simpa only [Nat.cast_add_one] using integral_intervalBernstein hab hk

/-- At $(a, b, n, k) = (1, 3, 1, 0)$ (satisfying $0 \le a$, $0 \le b$, $a < b$, and
$0 \le k \le n$), $\mathcal{L}(1, 0; 1, 3) = 2$ whereas $(3 - 1) B(1, 2) = 1$, showing that the
exponent $n + 1$ on $(b - a)$ in `generalizedLeibniz_eq_sub_pow_mul_beta` cannot be replaced
by $1$. -/
theorem printed_glnum_counterexample :
    generalizedLeibniz 1 0 (1 : ℝ) 3 ≠ (3 - 1) * ProbabilityTheory.beta 1 2 := by
  have hlhs : generalizedLeibniz 1 0 (1 : ℝ) 3 = 2 := by
    rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
    norm_num
  have hrhs : (3 - 1 : ℝ) * ProbabilityTheory.beta 1 2 = 1 := by
    rw [ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- At $(a, b, n, k) = (1, 3, 1, 0)$ (satisfying $0 \le a$, $0 \le b$, $a < b$, and
$0 \le k \le n$), $\int_1^3 B_0^1(x; 1, 3)\,dx = 1$ whereas
$\binom{1}{0} \mathcal{L}(1, 0; 1, 3) = 2$, showing that the factor $(b - a)^{-n}$ in
`integral_intervalBernstein_eq_generalizedLeibniz` is essential. -/
theorem printed_intervalBernstein_integral_counterexample :
    (∫ x : ℝ in (1 : ℝ)..3, intervalBernstein 1 3 1 0 x) ≠
      (Nat.choose 1 0 : ℝ) * generalizedLeibniz 1 0 (1 : ℝ) 3 := by
  have hlhs : (∫ x : ℝ in (1 : ℝ)..3, intervalBernstein 1 3 1 0 x) = 1 := by
    rw [integral_intervalBernstein (by norm_num) (by omega)]
    norm_num
  have hrhs : (Nat.choose 1 0 : ℝ) * generalizedLeibniz 1 0 (1 : ℝ) 3 = 2 := by
    rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-! ### Alternating binomial-harmonic specialization and explicit table evaluations -/

/-- Specializing `generalizedLeibniz n k 0 1` for $k \le n$ yields the alternating
binomial-harmonic identity
$\frac{1}{(n + 1)\binom{n}{k}} = \sum_{v=0}^{n - k} (-1)^{n - k - v} \binom{n - k}{v}
\frac{1}{n - v + 1}$. -/
theorem inv_succ_mul_choose_eq_alternating_sum_sub {n k : ℕ} (hk : k ≤ n) :
    1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      ∑ v ∈ Finset.range (n - k + 1),
        (-1 : ℚ) ^ (n - k - v) * ((n - k).choose v : ℚ) * (1 / ((n - v + 1 : ℕ) : ℚ)) := by
  have heval : generalizedLeibniz n k (0 : ℚ) 1 =
      1 / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) := by
    rw [generalizedLeibniz_zero_one, Algebra.algebraMap_self, RingHom.id_apply, leibnizNumber_def]
  rw [← heval, generalizedLeibniz_def, show n + 1 - k = n - k + 1 by omega,
    Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_le : v ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hnv : n - v + 1 ≠ 0 := by omega
    rw [Nat.sub_self, pow_zero, one_pow, one_mul, zero_pow hnv, one_pow, mul_one, sub_zero,
      mul_one, Nat.choose_self, Nat.cast_one, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
      show n + k - k - v + 1 = n - v + 1 by omega]
  · intro j hj hjk
    have hj_lt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_le : v ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hkj : k - j ≠ 0 := by omega
    have hnv : n - v + 1 ≠ 0 := by omega
    rw [zero_pow hkj, zero_mul, zero_pow hnv, zero_mul, sub_self, mul_zero]
  · intro hk_mem
    exact False.elim (hk_mem (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- Symbolic evaluation $\mathcal{L}(0, 1; a, b) = 0$. -/
theorem generalizedLeibniz_zero_one_idx {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 0 1 a b = 0 := by simp

/-- Symbolic evaluation $\mathcal{L}(1, 1; a, b) = \frac{1}{2} (b - a)^2$. -/
theorem generalizedLeibniz_one_one {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 1 1 a b = (b - a) ^ 2 * algebraMap ℚ R (1 / 2) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]; congr 2; norm_num

/-- Symbolic evaluation $\mathcal{L}(2, 1; a, b) = \frac{1}{6} (b - a)^3$. -/
theorem generalizedLeibniz_two_one {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 2 1 a b = (b - a) ^ 3 * algebraMap ℚ R (1 / 6) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
  congr 2; norm_num [Nat.choose]

/-- Symbolic evaluation $\mathcal{L}(3, 1; a, b) = \frac{1}{12} (b - a)^4$. -/
theorem generalizedLeibniz_three_one {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 3 1 a b = (b - a) ^ 4 * algebraMap ℚ R (1 / 12) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
  congr 2; norm_num [Nat.choose]

/-- Symbolic evaluation $\mathcal{L}(4, 1; a, b) = \frac{1}{20} (b - a)^5$. -/
theorem generalizedLeibniz_four_one {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 4 1 a b = (b - a) ^ 5 * algebraMap ℚ R (1 / 20) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
  congr 2; norm_num [Nat.choose]

/-- Symbolic evaluation $\mathcal{L}(0, 2; a, b) = 0$. -/
theorem generalizedLeibniz_zero_two {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 0 2 a b = 0 := by simp

/-- Symbolic evaluation $\mathcal{L}(1, 2; a, b) = 0$. -/
theorem generalizedLeibniz_one_two {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 1 2 a b = 0 := by simp

/-- Symbolic evaluation $\mathcal{L}(2, 2; a, b) = \frac{1}{3} (b - a)^3$. -/
theorem generalizedLeibniz_two_two {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 2 2 a b = (b - a) ^ 3 * algebraMap ℚ R (1 / 3) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]; congr 2; norm_num

/-- Symbolic evaluation $\mathcal{L}(3, 2; a, b) = \frac{1}{12} (b - a)^4$. -/
theorem generalizedLeibniz_three_two {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 3 2 a b = (b - a) ^ 4 * algebraMap ℚ R (1 / 12) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
  congr 2; norm_num [Nat.choose]

/-- Symbolic evaluation $\mathcal{L}(4, 2; a, b) = \frac{1}{30} (b - a)^5$. -/
theorem generalizedLeibniz_four_two {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 4 2 a b = (b - a) ^ 5 * algebraMap ℚ R (1 / 30) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]
  congr 2; norm_num [Nat.choose]

/-- Symbolic evaluation $\mathcal{L}(0, 0; a, b) = b - a$. -/
theorem generalizedLeibniz_zero_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 0 0 a b = b - a := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_zero_zero, pow_one, map_one,
    mul_one]

/-- Symbolic evaluation $\mathcal{L}(1, 0; a, b) = \frac{1}{2} (b - a)^2$. -/
theorem generalizedLeibniz_one_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 1 0 a b = (b - a) ^ 2 * algebraMap ℚ R (1 / 2) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]; congr 2; norm_num

/-- Symbolic evaluation $\mathcal{L}(2, 0; a, b) = \frac{1}{3} (b - a)^3$. -/
theorem generalizedLeibniz_two_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 2 0 a b = (b - a) ^ 3 * algebraMap ℚ R (1 / 3) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]; congr 2; norm_num

/-- Symbolic evaluation $\mathcal{L}(3, 0; a, b) = \frac{1}{4} (b - a)^4$. -/
theorem generalizedLeibniz_three_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    generalizedLeibniz 3 0 a b = (b - a) ^ 4 * algebraMap ℚ R (1 / 4) := by
  rw [generalizedLeibniz_eq_sub_pow_mul_leibnizNumber, leibnizNumber_def]; congr 2; norm_num

/-- Concrete unit-interval evaluation $\mathcal{L}(8, 0; 0, 1) = \frac{1}{9}$. -/
theorem generalizedLeibniz_eight_zero_zero_one :
    generalizedLeibniz 8 0 (0 : ℚ) 1 = 1 / 9 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num

/-- Concrete unit-interval evaluation $\mathcal{L}(8, 1; 0, 1) = \frac{1}{72}$. -/
theorem generalizedLeibniz_eight_one_zero_one :
    generalizedLeibniz 8 1 (0 : ℚ) 1 = 1 / 72 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num [Nat.choose]

/-- Concrete unit-interval evaluation $\mathcal{L}(8, 2; 0, 1) = \frac{1}{252}$. -/
theorem generalizedLeibniz_eight_two_zero_one :
    generalizedLeibniz 8 2 (0 : ℚ) 1 = 1 / 252 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num [Nat.choose]

/-- Concrete unit-interval evaluation $\mathcal{L}(8, 3; 0, 1) = \frac{1}{504}$. -/
theorem generalizedLeibniz_eight_three_zero_one :
    generalizedLeibniz 8 3 (0 : ℚ) 1 = 1 / 504 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num [Nat.choose]

/-- Concrete central unit-interval evaluation $\mathcal{L}(8, 4; 0, 1) = \frac{1}{630}$. -/
theorem generalizedLeibniz_eight_four_zero_one :
    generalizedLeibniz 8 4 (0 : ℚ) 1 = 1 / 630 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num [Nat.choose]

/-- Concrete central unit-interval evaluation $\mathcal{L}(6, 3; 0, 1) = \frac{1}{140}$. -/
theorem generalizedLeibniz_six_three_zero_one :
    generalizedLeibniz 6 3 (0 : ℚ) 1 = 1 / 140 := by
  rw [generalizedLeibniz_zero_one, leibnizNumber_def]; norm_num [Nat.choose]

/-- Superdiagonal unit-interval evaluation $\mathcal{L}(4, 7; 0, 1) = 0$. -/
theorem generalizedLeibniz_four_seven_zero_one :
    generalizedLeibniz 4 7 (0 : ℚ) 1 = 0 := by simp

end GeneralizedLeibniz

end Papers.arxiv_2011_13701
