module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryForm.BeanExtremal
public import Papers.arxiv_2012_13274.ChebyshevFirst
public import Papers.arxiv_2012_13274.ChebyshevSecond

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Bean's Invariant Bounds, Asymptotic Limits, and $Q(T_n) \le Q(S_n)$ (`arXiv:2012.13274`, §8)

This module formalizes the discriminant-rescaled upper bounds, asymptotic limits, exact degree-$3$
evaluations, shared analytic bounds, and the first-kind Chebyshev comparison $Q(T_n) \le Q(S_n)$
from Proposition 8.1 of Mosunov (`arXiv:2012.13274`):

1. **Discriminant-scaled upper bounds and asymptotic limits**:
   - Explicit upper bounds on $2^{-(n - 1)/n} n^{-1/(n - 1)} Q(T_n)$ and
     $2^{-n/(n - 1)} (n + 1)^{-(n - 2)/(n(n - 1))} Q(U_n)$ for all $n \ge 3$.
   - The discriminant root limits
     $\lim_{n \to \infty} |D_{T_n}|^{1/(n(n - 1))} = 2$ and
     $\lim_{n \to \infty} |D_{U_n}|^{1/(n(n - 1))} = 2$,
     together with $\lim_{n \to \infty} Q(T_n) = \lim_{n \to \infty} Q(U_n) = 16 / 3$.
2. **Exact degree-$3$ Beta evaluation**:
   - $Q(T_3) = Q(U_3) = Q(S_3) = 3 B(1 / 3, 1 / 3)$ via Legendre's duplication formula and Euler's
     reflection identity.
3. **Comparison $Q(T_n) \le Q(S_n)$ for all $n \ge 3$**:
   - Proved analytically from the folded area bound on $T_n$, trigonometric lower bounds, and
     Beta function lower bounds.

## Main declarations

- `Papers.arxiv_2012_13274.beanInvariant_chebyshevTForm_lt_bound`,
  `Papers.arxiv_2012_13274.beanInvariant_chebyshevUForm_lt_bound`.
- `Papers.arxiv_2012_13274.tendsto_norm_discr_rpow_chebyshevTForm`,
  `Papers.arxiv_2012_13274.tendsto_norm_discr_rpow_chebyshevUForm`,
  `Papers.arxiv_2012_13274.tendsto_beanInvariant_chebyshevTForm`,
  `Papers.arxiv_2012_13274.tendsto_beanInvariant_chebyshevUForm`.
- `Papers.arxiv_2012_13274.beanInvariant_scaledBeanForm_three`,
  `Papers.arxiv_2012_13274.beanInvariant_chebyshevTForm_three`,
  `Papers.arxiv_2012_13274.beanInvariant_chebyshevUForm_three`.
- `Papers.arxiv_2012_13274.beanInvariant_chebyshevTForm_le_scaledBeanForm`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex` (`arXiv:2012.13274`):

- Section 1 (`lines 252–256`) and Section 8 (, Proposition 8.1
  , , , `lines 1034–1106`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology
open scoped BigOperators

/-! ### Section 1: Discriminant Powers, Upper Bounds, and Asymptotic Limits -/

private lemma norm_binaryFormClassicDiscr_chebyshevTForm {n : ℕ} (hn : 1 ≤ n) :
    ‖binaryFormClassicDiscr n (chebyshevTForm n)‖ =
      (2 : ℝ) ^ ((n - 1) ^ 2) * (n : ℝ) ^ n := by
  rw [binaryFormClassicDiscr_chebyshevTForm hn, norm_mul, norm_pow, norm_pow,
    Complex.norm_ofNat, Complex.norm_natCast]

private lemma norm_binaryFormClassicDiscr_rpow_chebyshevTForm {n : ℕ} (hn : 2 ≤ n) :
    ‖binaryFormClassicDiscr n (chebyshevTForm n)‖ ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (2 : ℝ) ^ (((n : ℝ) - 1) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  rw [norm_binaryFormClassicDiscr_chebyshevTForm (by omega),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) ((n - 1) ^ 2), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le]
  congr 2
  · rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne', hn1_pos.ne']
  · field_simp [hn_pos.ne', hn1_pos.ne']

private lemma norm_binaryFormClassicDiscr_chebyshevUForm {n : ℕ} (hn : 2 ≤ n) :
    ‖binaryFormClassicDiscr n (chebyshevUForm n)‖ =
      (2 : ℝ) ^ (n ^ 2) * ((n : ℝ) + 1) ^ (n - 2) := by
  rw [binaryFormClassicDiscr_chebyshevUForm hn, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat,
    show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
      rw [← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one]]

/-- Exact discriminant root $|D_{U_n}|^{1/(n(n - 1))}$ for the Chebyshev form of the second kind. -/
theorem norm_binaryFormClassicDiscr_rpow_chebyshevUForm {n : ℕ} (hn : 2 ≤ n) :
    ‖binaryFormClassicDiscr n (chebyshevUForm n)‖ ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
        ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  rw [norm_binaryFormClassicDiscr_chebyshevUForm hn,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) (n ^ 2), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((n : ℝ) + 1) (n - 2), ← Real.rpow_mul (by positivity)]
  congr 2
  · rw [Nat.cast_pow]
    field_simp [hn_pos.ne', hn1_pos.ne']
  · rw [Nat.cast_sub hn, Nat.cast_ofNat]
    ring

/-- Explicit upper bound on the discriminant-rescaled Bean invariant of `chebyshevTForm n`
for all `3 ≤ n`. -/
theorem beanInvariant_chebyshevTForm_lt_bound {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (-(((n : ℝ) - 1) / n)) * (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) *
        beanInvariant n (chebyshevTForm n) <
      8 / 3 + 2 / 3 * ((4 : ℝ) ^ ((1 : ℝ) / n) - 1) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcancel : (2 : ℝ) ^ (-(((n : ℝ) - 1) / n)) * (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) *
      beanInvariant n (chebyshevTForm n) = fundamentalRegionArea (chebyshevTForm n) := by
    rw [beanInvariant_def, norm_binaryFormClassicDiscr_rpow_chebyshevTForm (by omega)]
    have h2 : (2 : ℝ) ^ (-(((n : ℝ) - 1) / n)) * (2 : ℝ) ^ (((n : ℝ) - 1) / n) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hn' :
        (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ (-(((n : ℝ) - 1) / n)) * (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) *
          ((2 : ℝ) ^ (((n : ℝ) - 1) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
            fundamentalRegionArea (chebyshevTForm n))
        = ((2 : ℝ) ^ (-(((n : ℝ) - 1) / n)) * (2 : ℝ) ^ (((n : ℝ) - 1) / n)) *
            ((n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) *
            fundamentalRegionArea (chebyshevTForm n) := by ring
      _ = fundamentalRegionArea (chebyshevTForm n) := by rw [h2, hn', one_mul, one_mul]
  rw [hcancel]
  exact (fundamentalRegionArea_chebyshevTForm_bounds hn).2

/-- Explicit upper bound on the discriminant-rescaled Bean invariant of `chebyshevUForm n`
for all `3 ≤ n`. -/
theorem beanInvariant_chebyshevUForm_lt_bound {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) *
        ((n : ℝ) + 1) ^ (-(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
        beanInvariant n (chebyshevUForm n) <
      8 / 3 + (ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2) - 2) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi := by
  have hcancel : (2 : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) *
      ((n : ℝ) + 1) ^ (-(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
      beanInvariant n (chebyshevUForm n) = fundamentalRegionArea (chebyshevUForm n) := by
    rw [beanInvariant_def, norm_binaryFormClassicDiscr_rpow_chebyshevUForm (by omega)]
    have h2 :
        (2 : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hn1 : ((n : ℝ) + 1) ^ (-(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
        ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) *
          ((n : ℝ) + 1) ^ (-(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
          ((2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
            ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
            fundamentalRegionArea (chebyshevUForm n))
        = ((2 : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1))) *
            (((n : ℝ) + 1) ^ (-(((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
              ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))) *
            fundamentalRegionArea (chebyshevUForm n) := by ring
      _ = fundamentalRegionArea (chebyshevUForm n) := by rw [h2, hn1, one_mul, one_mul]
  rw [hcancel]
  exact (fundamentalRegionArea_chebyshevUForm_bounds hn).2

private lemma tendsto_nat_rpow_one_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) atTop (nhds 1) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / (x - 1)) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, sub_eq_add_neg] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hexp :
      Tendsto (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / ((n : ℝ) - 1))) atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hlog
    rwa [Real.exp_zero] at h
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n)), mul_one_div]

/-- The discriminant root $|D_{T_n}|^{1/(n(n - 1))}$ converges to $2$ as $n \to \infty$. -/
theorem tendsto_norm_discr_rpow_chebyshevTForm :
    Tendsto
      (fun n : ℕ ↦ ‖binaryFormClassicDiscr n (chebyshevTForm n)‖ ^
        ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (nhds 2) := by
  have hexp : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) atTop (nhds 2) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((Real.continuous_const_rpow two_pos.ne').tendsto 1).comp hexp
  have hprod := h2.mul tendsto_nat_rpow_one_div_sub_one
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (norm_binaryFormClassicDiscr_rpow_chebyshevTForm hn).symm

/-- The discriminant root $|D_{U_n}|^{1/(n(n - 1))}$ converges to $2$ as $n \to \infty$. -/
theorem tendsto_norm_discr_rpow_chebyshevUForm :
    Tendsto
      (fun n : ℕ ↦ ‖binaryFormClassicDiscr n (chebyshevUForm n)‖ ^
        ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (nhds 2) := by
  have hsub1 : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub1
  have hexp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    field_simp [hn1]; ring
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1))) atTop (nhds 2) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((Real.continuous_const_rpow two_pos.ne').tendsto 1).comp hexp2
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / ((n : ℝ) - 1)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv1
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    field_simp [hn1]; ring
  have hexp_arg : Tendsto
      (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) * (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (nhds 0) := by
    have h := hlog_div.mul hrat
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    field_simp [hn0, hn1]
  have hn1_rpow : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (nhds 1) := by
    have h : Tendsto
        (fun n : ℕ ↦ Real.exp (Real.log ((n : ℝ) + 1) *
          (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)))))
        atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.tendsto 0 |>.comp hexp_arg
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    exact (Real.rpow_def_of_pos (by positivity) _).symm
  have hprod := h2.mul hn1_rpow
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (norm_binaryFormClassicDiscr_rpow_chebyshevUForm hn).symm

/-- Bean's invariant $Q(T_n)$ converges to $16 / 3$ as $n \to \infty$. -/
theorem tendsto_beanInvariant_chebyshevTForm :
    Tendsto (fun n : ℕ ↦ beanInvariant n (chebyshevTForm n)) atTop (nhds (16 / 3)) := by
  have hprod :=
    tendsto_norm_discr_rpow_chebyshevTForm.mul tendsto_fundamentalRegionArea_chebyshevTForm
  rw [show (2 : ℝ) * (8 / 3) = 16 / 3 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  rw [beanInvariant_def]

/-- Bean's invariant $Q(U_n)$ converges to $16 / 3$ as $n \to \infty$. -/
theorem tendsto_beanInvariant_chebyshevUForm :
    Tendsto (fun n : ℕ ↦ beanInvariant n (chebyshevUForm n)) atTop (nhds (16 / 3)) := by
  have hprod :=
    tendsto_norm_discr_rpow_chebyshevUForm.mul tendsto_fundamentalRegionArea_chebyshevUForm
  rw [show (2 : ℝ) * (8 / 3) = 16 / 3 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  rw [beanInvariant_def]

/-! ### Section 2: Exact Degree-3 Equality `Q(T_3) = Q(U_3) = Q(S_3) = 3 B(1/3, 1/3)` -/

/-- At degree $3$, Mosunov's scaled Bean form satisfies $Q(S_3) = 3 B(1 / 3, 1 / 3)$. -/
theorem beanInvariant_scaledBeanForm_three :
    beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) =
      3 * ProbabilityTheory.beta (1 / 3) (1 / 3) := by
  rw [beanInvariant_scaledBeanForm le_rfl, beanInvariant_beanExtremalForm le_rfl]
  norm_num [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  norm_num at hdup
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at href
  have hΓ23_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add two_pos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have h3pow : (3 : ℝ) ^ ((1 : ℝ) / 2) = √3 := (Real.sqrt_eq_rpow 3).symm
  rw [h3pow]
  field_simp [hΓ23_ne, hs3_ne]
  have hsqpi : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (2 : ℝ) ^ ((1 : ℝ) / 3) * √3 * Real.Gamma (1 / 6) * √Real.pi
      = (2 : ℝ) ^ ((1 : ℝ) / 3) * √3 * (Real.Gamma (1 / 6) * Real.Gamma (2 / 3)) * √Real.pi /
          Real.Gamma (2 / 3) := by field_simp [hΓ23_ne]
    _ = ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) * √3 * Real.Gamma (1 / 3) *
          (√Real.pi) ^ 2 / Real.Gamma (2 / 3) := by rw [hdup]; ring
    _ = 2 * √3 * Real.Gamma (1 / 3) * Real.pi / Real.Gamma (2 / 3) := by rw [h2pow, hsqpi]
    _ = 2 * √3 * Real.Gamma (1 / 3) * Real.pi * Real.Gamma (1 / 3) /
          (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by
          have hΓ13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
          field_simp [hΓ13_ne, hΓ23_ne]
    _ = (√3) ^ 2 * Real.Gamma (1 / 3) ^ 2 := by
          rw [href]; field_simp [hpi_ne, hs3_ne]
    _ = 3 * Real.Gamma (1 / 3) ^ 2 := by rw [hsq3]

/-- At degree $3$, $Q(T_3) = 3 B(1 / 3, 1 / 3)$. -/
theorem beanInvariant_chebyshevTForm_three :
    beanInvariant 3 (chebyshevTForm 3) = 3 * ProbabilityTheory.beta (1 / 3) (1 / 3) := by
  rw [chebyshevTForm_def 3, Nat.cast_ofNat, beanInvariant_chebyshev_T_three_eq_scaledBeanForm,
    beanInvariant_scaledBeanForm_three]

/-- At degree $3$, $Q(U_3) = 3 B(1 / 3, 1 / 3)$. -/
theorem beanInvariant_chebyshevUForm_three :
    beanInvariant 3 (chebyshevUForm 3) = 3 * ProbabilityTheory.beta (1 / 3) (1 / 3) := by
  rw [chebyshevUForm_def 3, Nat.cast_ofNat, beanInvariant_chebyshev_U_three_eq_scaledBeanForm,
    beanInvariant_scaledBeanForm_three]

/-! ### Section 3: Elementary Trigonometric, Power, and Beta Bounds -/

/-- Fourth-order Taylor upper bound $\cos x \le 1 - x^2 / 2 + x^4 / 24$ for $x \ge 0$. -/
theorem cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, deriv f t = Real.sin t - (t - t ^ 3 / 6) := fun t ↦ by
    have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24)
          (0 - 2 * t ^ (2 - 1) / 2 + 4 * t ^ (4 - 1) / 24) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)
      convert h1.fun_sub (Real.hasDerivAt_cos t) using 1
      ring
    exact hd.deriv
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [hderiv t]
    linarith [Real.sin_ge_sub_cube ht.le]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [f] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at h0
  linarith

/-- Fifth-order Taylor upper bound $\sin x \le x - x^3 / 6 + x^5 / 120$ for $x \ge 0$. -/
theorem sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, deriv f t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ↦ by
    have hd : HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - 3 * t ^ (3 - 1) / 6 + 5 * t ^ (5 - 1) / 120) t :=
        ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
          ((hasDerivAt_pow 5 t).div_const 120)
      convert h1.fun_sub (Real.hasDerivAt_sin t) using 1
      ring
    exact hd.deriv
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [hderiv t]
    linarith [cos_le_one_sub_sq_add_fourth ht.le]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [f] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.sin_zero, sub_self] at h0
  linarith

private lemma sin_le_mul_one_sub_sq_div_seven {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.sin θ ≤ θ * (1 - θ ^ 2 / 7) := by
  have h5 := sin_le_sub_cube_add_fifth h0
  have hpow5 : θ ^ 5 ≤ θ ^ 3 := by
    have hsq : θ ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg h0 3]
  linarith [pow_nonneg h0 3, show θ * (1 - θ ^ 2 / 7) = θ - θ ^ 3 / 7 by ring]

/-- Strict lower bound $4^{1/n} \pi < B(1/2 - 1/n, 1/2)$ for all $n \ge 3$. -/
theorem beta_half_sub_inv_gt_four_rpow_mul_pi {n : ℕ} (hn : 3 ≤ n) :
    (4 : ℝ) ^ ((1 : ℝ) / n) * Real.pi <
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt := ProbabilityTheory.pi_lt_two_rpow_neg_mul_beta
    (α := (2 : ℝ) / n) (by positivity) ((div_lt_one hn_pos).mpr (by linarith))
  rw [show (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n by ring,
    Real.rpow_neg zero_le_two, ← div_eq_inv_mul] at hlt
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / n) = (2 : ℝ) ^ ((2 : ℝ) / n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  rw [h4]
  exact (lt_div_iff₀' (Real.rpow_pos_of_pos two_pos _)).mp hlt

/-- Lower bound $\pi + 4 / (n - 2) \le B(1/2 - 1/n, 1/2)$ for all $n \ge 3$. -/
theorem beta_half_sub_inv_ge_pi_add {n : ℕ} (hn : 3 ≤ n) :
    Real.pi + 4 / ((n : ℝ) - 2) ≤
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_lt : (2 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by linarith)
  have hbeta := Real.two_mul_integral_sin_rpow h2n_lt
  rw [show (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n by ring] at hbeta
  rw [← hbeta]
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have h1mem : (1 : ℝ) ∈ uIcc 0 (Real.pi / 2) :=
    Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hpi2⟩)
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (-((2 : ℝ) / n)))
      volume 0 (Real.pi / 2) := by
    simpa only [show 2 * ((1 : ℝ) / 2 - (1 : ℝ) / n) - 1 = -((2 : ℝ) / n) by ring,
      show 2 * ((1 : ℝ) / 2) - 1 = (0 : ℝ) by norm_num, Real.rpow_zero, mul_one] using
      Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := 1 / 2 - (1 : ℝ) / n) (y := 1 / 2)
        (by rw [sub_pos, div_lt_div_iff₀ hn_pos two_pos]; linarith) (by norm_num)
  have hint_rpow : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-((2 : ℝ) / n))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sin.mono_set (uIcc_subset_uIcc_left h1mem))
    (hint_sin.mono_set (uIcc_subset_uIcc_right h1mem))]
  have h1 : (n : ℝ) / ((n : ℝ) - 2) ≤ ∫ θ in (0 : ℝ)..1, Real.sin θ ^ (-((2 : ℝ) / n)) := by
    have hval : ∫ θ in (0 : ℝ)..1, θ ^ (-((2 : ℝ) / n)) = (n : ℝ) / ((n : ℝ) - 2) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith : -((2 : ℝ) / n) + 1 ≠ 0), sub_zero]
      field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith, show -(2 : ℝ) + n ≠ 0 by linarith]
      ring
    rw [← hval]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_rpow)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (hint_sin.mono_set (uIcc_subset_uIcc_left h1mem)))
      measurableSet_Ioo fun θ hθ ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
      (Real.sin_le hθ.1.le) (neg_nonpos.mpr (by positivity))
  have h2 : Real.pi / 2 - 1 ≤
      ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.sin θ ^ (-((2 : ℝ) / n)) := by
    have hval : ∫ _ in (1 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 - 1 := by simp
    rw [← hval]
    refine intervalIntegral.integral_mono_on hpi2 intervalIntegrable_const
      (hint_sin.mono_set (uIcc_subset_uIcc_right h1mem)) fun θ hθ ↦ ?_
    calc (1 : ℝ) = (1 : ℝ) ^ (-((2 : ℝ) / n)) := Real.one_rpow _ |>.symm
      _ ≤ Real.sin θ ^ (-((2 : ℝ) / n)) :=
          Real.rpow_le_rpow_of_nonpos
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
            (Real.sin_le_one θ) (neg_nonpos.mpr (by positivity))
  have hsum : 2 * ((n : ℝ) / ((n : ℝ) - 2) + (Real.pi / 2 - 1)) =
      Real.pi + 4 / ((n : ℝ) - 2) := by
    field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]; ring
  linarith

/-- Numeric lower bound $5.198 < B(1/4, 1/2)$ used in the degree-$4$ comparison. -/
theorem beta_quarter_half_gt :
    (5198 : ℝ) / 1000 < ProbabilityTheory.beta (1 / 4) (1 / 2) := by
  have hbeta := Real.two_mul_integral_sin_rpow (α := 1 / 2) (by norm_num)
  norm_num at hbeta
  rw [← hbeta]
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have h1mem : (1 : ℝ) ∈ uIcc 0 (Real.pi / 2) :=
    Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hpi2⟩)
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (-(1 / 2 : ℝ)))
      volume 0 (Real.pi / 2) := by
    simpa only [show 2 * ((1 : ℝ) / 4) - 1 = -(1 / 2 : ℝ) by norm_num,
      show 2 * ((1 : ℝ) / 2) - 1 = (0 : ℝ) by norm_num, Real.rpow_zero, mul_one] using
      Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := 1 / 4) (y := 1 / 2)
        (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sin.mono_set (uIcc_subset_uIcc_left h1mem))
    (hint_sin.mono_set (uIcc_subset_uIcc_right h1mem))]
  have hint_a : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_b : IntervalIntegrable (fun θ : ℝ ↦ (1 / 14 : ℝ) * θ ^ (3 / 2 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h1 : (71 : ℝ) / 35 ≤ ∫ θ in (0 : ℝ)..1, Real.sin θ ^ (-(1 / 2 : ℝ)) := by
    have hval : ∫ θ in (0 : ℝ)..1, (θ ^ (-(1 / 2 : ℝ)) + (1 / 14 : ℝ) * θ ^ (3 / 2 : ℝ)) =
        71 / 35 := by
      rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
      norm_num
    rw [← hval, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hint_a.add hint_b))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (hint_sin.mono_set (uIcc_subset_uIcc_left h1mem)))
      measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsin_ub := sin_le_mul_one_sub_sq_div_seven hθ.1.le hθ.2.le
    set u : ℝ := θ ^ 2 / 7
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by dsimp [u]; nlinarith [hθ.1, hθ.2]
    have h1u_pos : 0 < 1 - u := by linarith
    have hpow_fac : (θ * (1 - u)) ^ (-(1 / 2 : ℝ)) =
        θ ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow hθ.1.le h1u_pos.le
    have hquad : 1 + u / 2 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := by
      have hsq : (1 - u) * (1 + u / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      have hmul : (1 + u / 2) ^ 2 ≤ (1 - u)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1u_pos]; linarith
      have hsqrt := Real.sqrt_le_sqrt hmul
      rw [Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow, Real.inv_rpow h1u_pos.le,
        ← Real.rpow_neg h1u_pos.le] at hsqrt
      exact hsqrt
    have hθ_split : θ ^ (-(1 / 2 : ℝ)) * (θ ^ 2 / 14) = (1 / 14 : ℝ) * θ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast θ 2, ← mul_div_assoc, mul_comm (θ ^ (-(1 / 2 : ℝ))),
        ← Real.rpow_add hθ.1]
      ring_nf
    calc θ ^ (-(1 / 2 : ℝ)) + (1 / 14 : ℝ) * θ ^ (3 / 2 : ℝ)
        = θ ^ (-(1 / 2 : ℝ)) * (1 + u / 2) := by
            dsimp [u]; rw [← hθ_split]; ring
      _ ≤ θ ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hquad (Real.rpow_nonneg hθ.1.le _)
      _ = (θ * (1 - θ ^ 2 / 7)) ^ (-(1 / 2 : ℝ)) := hpow_fac.symm
      _ ≤ Real.sin θ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hsin_pos hsin_ub (by norm_num)
  have h2 : Real.pi / 2 - 1 ≤
      ∫ θ in (1 : ℝ)..(Real.pi / 2), Real.sin θ ^ (-(1 / 2 : ℝ)) := by
    have hval : ∫ _ in (1 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 - 1 := by simp
    rw [← hval]
    refine intervalIntegral.integral_mono_on hpi2 intervalIntegrable_const
      (hint_sin.mono_set (uIcc_subset_uIcc_right h1mem)) fun θ hθ ↦ ?_
    calc (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.one_rpow _ |>.symm
      _ ≤ Real.sin θ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
            (Real.sin_le_one θ) (by norm_num)
  linarith [Real.pi_gt_d4]

/-- Lower bound $(\pi / 2)(1 - 10 / (24 m^2)) \le m \sin(\pi / (2 m))$ for $m \ge 2$. -/
theorem nat_mul_sin_pi_div_two_mul_ge {m : ℕ} (hm : 2 ≤ m) :
    (Real.pi / 2) * (1 - 10 / (24 * (m : ℝ) ^ 2)) ≤
      (m : ℝ) * Real.sin (Real.pi / (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x : ℝ := Real.pi / (2 * m)
  have hx_pos : 0 < x := by positivity
  have hsin := Real.sin_gt_sub_cube hx_pos
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
  have hsub : (Real.pi / 2) * (1 - 10 / (24 * (m : ℝ) ^ 2)) ≤ (m : ℝ) * (x - x ^ 3 / 6) := by
    have hid : (m : ℝ) * (x - x ^ 3 / 6) =
        (Real.pi / 2) * (1 - Real.pi ^ 2 / (24 * (m : ℝ) ^ 2)) := by
      dsimp [x]; field_simp [hm_pos.ne']; ring
    rw [hid]
    have hdiv : Real.pi ^ 2 / (24 * (m : ℝ) ^ 2) ≤ 10 / (24 * (m : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hpi_sq.le (by positivity)
    nlinarith [Real.pi_pos]
  nlinarith

private lemma rpow_inv_nat_le_of_pow_ge {b r : ℝ} {k : ℕ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hk : 1 ≤ k) (hpow : b ≤ r ^ k) : b ^ ((1 : ℝ) / k) ≤ r := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.rpow_le_rpow hb hpow (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
  exact h1

private lemma rpow_neg_div_le_of_pow_ge {b r : ℝ} {p q : ℕ} (hb : 0 < b) (hr : 0 ≤ r)
    (hq : 1 ≤ q) (hpow : (b⁻¹) ^ p ≤ r ^ q) : b ^ (-((p : ℝ) / q)) ≤ r := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← Real.rpow_natCast r q, ← Real.rpow_mul hr, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast b⁻¹ p, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le,
    ← Real.rpow_mul hb.le, neg_mul, mul_one_div] at h1
  exact h1

/-! ### Section 4: Comparison `Q(T_n) ≤ Q(S_n)` for All `n ≥ 3` -/

private lemma beanInvariant_chebyshevTForm_le_scaledBeanForm_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    beanInvariant n (chebyshevTForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  set s : ℝ := (n : ℝ) * Real.sin (Real.pi / (2 * n))
  have hs_pos : 0 < s := mul_pos hn_pos hsin_pos
  have hs_ge : (Real.pi / 2) * (59 / 60) ≤ s := by
    have h := nat_mul_sin_pi_div_two_mul_ge (by omega : 2 ≤ n)
    have h600 : (600 : ℝ) ≤ 24 * (n : ℝ) ^ 2 := by nlinarith
    have hdiv : 10 / (24 * (n : ℝ) ^ 2) ≤ 10 / 600 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h600
    nlinarith [Real.pi_pos]
  have h2n_le : (2 : ℝ) ^ ((1 : ℝ) / n) ≤ 115 / 100 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / n) ≤ (2 : ℝ) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (one_div_le_one_div_of_le (by norm_num) h5)
      _ ≤ 115 / 100 :=
          rpow_inv_nat_le_of_pow_ge zero_le_two (by norm_num) (by norm_num) (by norm_num)
  have hpi_gt : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hs_gt : (154 : ℝ) / 100 < s := by nlinarith
  have hB_gt : (4 : ℝ) ^ ((1 : ℝ) / n) * Real.pi <
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) :=
    beta_half_sub_inv_gt_four_rpow_mul_pi (by omega)
  have h4_eq : (4 : ℝ) ^ ((1 : ℝ) / n) = (2 : ℝ) ^ ((2 : ℝ) / n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have h2_split : (2 : ℝ) ^ (((n : ℝ) - 1) / n) =
      (2 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ (1 - (2 : ℝ) / n) := by
    rw [← Real.rpow_add two_pos]
    congr 1; field_simp [hn_pos.ne']; ring
  rw [beanInvariant_scaledBeanForm (by omega), beanInvariant_beanExtremalForm (by omega),
    beanInvariant_def, norm_binaryFormClassicDiscr_rpow_chebyshevTForm (by omega), h2_split]
  have hpref_pos : 0 < (2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    positivity
  have harea : (2 : ℝ) ^ ((1 : ℝ) / n) * fundamentalRegionArea (chebyshevTForm n) ≤
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
    have hfold := fundamentalRegionArea_chebyshevTForm_lt_folded (by omega : 3 ≤ n)
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / n) * fundamentalRegionArea (chebyshevTForm n) ≤
        (2 : ℝ) ^ ((1 : ℝ) / n) *
          (2 / 3 * (4 : ℝ) ^ ((1 : ℝ) / n) +
            ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) / s) :=
      mul_le_mul_of_nonneg_left hfold.le (by positivity)
    have hsub_pos : 0 < 1 - (2 : ℝ) ^ ((1 : ℝ) / n) / s := by
      rw [sub_pos, div_lt_one hs_pos]; linarith
    have hB_step : (4 : ℝ) ^ ((1 : ℝ) / n) * (Real.pi * (1 - (2 : ℝ) ^ ((1 : ℝ) / n) / s)) ≤
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) *
          (1 - (2 : ℝ) ^ ((1 : ℝ) / n) / s) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB_gt.le hsub_pos.le
    have hpi_over_s : Real.pi / s ≤ 120 / 59 := by
      rw [div_le_iff₀ hs_pos]
      nlinarith [Real.pi_pos]
    have hrat_ineq : (2 : ℝ) ^ ((1 : ℝ) / n) * (2 / 3 + Real.pi / s) ≤ Real.pi := by
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / n) := by positivity
      have hsum_pos : (0 : ℝ) < 2 / 3 + Real.pi / s := by positivity
      nlinarith
    have hscaled :
        (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (2 / 3 + Real.pi / s)) ≤
        (4 : ℝ) ^ ((1 : ℝ) / n) * Real.pi :=
      mul_le_mul_of_nonneg_left hrat_ineq (by positivity)
    linarith [show (2 : ℝ) ^ ((1 : ℝ) / n) *
        (2 / 3 * (4 : ℝ) ^ ((1 : ℝ) / n) +
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) / s) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) *
          (1 - (2 : ℝ) ^ ((1 : ℝ) / n) / s) =
        (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (2 / 3)) +
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) by ring,
      show (4 : ℝ) ^ ((1 : ℝ) / n) * (Real.pi * (1 - (2 : ℝ) ^ ((1 : ℝ) / n) / s)) =
        (4 : ℝ) ^ ((1 : ℝ) / n) * Real.pi -
          (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (Real.pi / s)) by ring,
      show (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (2 / 3 + Real.pi / s)) =
        (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (2 / 3)) +
          (4 : ℝ) ^ ((1 : ℝ) / n) * ((2 : ℝ) ^ ((1 : ℝ) / n) * (Real.pi / s)) by ring]
  calc (2 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ (1 - (2 : ℝ) / n) *
        (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) * fundamentalRegionArea (chebyshevTForm n)
      = ((2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) *
          ((2 : ℝ) ^ ((1 : ℝ) / n) * fundamentalRegionArea (chebyshevTForm n)) := by ring
    _ ≤ (2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) :=
        mul_le_mul_of_nonneg_left harea hpref_pos.le

private lemma beanInvariant_chebyshevTForm_le_scaledBeanForm_four :
    beanInvariant 4 (chebyshevTForm 4) ≤
      beanInvariant 4 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 4)) := by
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 119 / 100 :=
    rpow_inv_nat_le_of_pow_ge zero_le_two (by norm_num) (by norm_num) (by norm_num)
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 169 / 100 :=
    rpow_inv_nat_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24_eq :
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (4 : ℝ) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have hs_gt : (15304 : ℝ) / 10000 < 4 * (√(2 - √2) / 2) := by
    have hsqrt2 : √2 < 2 - (15304 / 20000 : ℝ) ^ 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsub : (15304 / 20000 : ℝ) ^ 2 < 2 - √2 := by linarith
    have hsqrt : (15304 / 20000 : ℝ) < √(2 - √2) := by
      rw [Real.lt_sqrt (by norm_num)]; exact hsub
    linarith
  have hB : (51415 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 4) (1 / 2) := by
    have h := beta_half_sub_inv_ge_pi_add (n := 4) (by omega)
    norm_num at h
    linarith [Real.pi_gt_d4]
  have hfold := fundamentalRegionArea_chebyshevTForm_lt_folded (n := 4) (by omega)
  norm_num at hfold
  rw [beanInvariant_scaledBeanForm (by omega), beanInvariant_beanExtremalForm (by omega),
    beanInvariant_def, norm_binaryFormClassicDiscr_rpow_chebyshevTForm (by omega)]
  norm_num
  have h2_split :
      (2 : ℝ) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; norm_num
  rw [h2_split]
  have hpref_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have harea : (2 : ℝ) ^ ((1 : ℝ) / 4) * fundamentalRegionArea (chebyshevTForm 4) ≤
      ProbabilityTheory.beta (1 / 4) (1 / 2) := by
    set s : ℝ := 4 * (√(2 - √2) / 2)
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / 4) * fundamentalRegionArea (chebyshevTForm 4) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 4) *
          (2 / 3 * (4 : ℝ) ^ ((1 : ℝ) / 4) + ProbabilityTheory.beta (1 / 4) (1 / 2) / s) :=
      mul_le_mul_of_nonneg_left hfold.le (by positivity)
    have hs_pos : 0 < s := by linarith
    have hsub_pos : 0 < 1 - (2 : ℝ) ^ ((1 : ℝ) / 4) / s := by
      rw [sub_pos, div_lt_one hs_pos]; linarith
    have hsub_ge : 1 - (119 / 100 : ℝ) / (15304 / 10000) ≤ 1 - (2 : ℝ) ^ ((1 : ℝ) / 4) / s := by
      have hdiv : (2 : ℝ) ^ ((1 : ℝ) / 4) / s ≤ (119 / 100 : ℝ) / (15304 / 10000) := by
        rw [div_le_div_iff₀ hs_pos (by norm_num)]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) by positivity]
      linarith
    have hrhs_ge : (51415 / 10000 : ℝ) * (1 - (119 / 100 : ℝ) / (15304 / 10000)) ≤
        ProbabilityTheory.beta (1 / 4) (1 / 2) * (1 - (2 : ℝ) ^ ((1 : ℝ) / 4) / s) :=
      mul_le_mul hB hsub_ge (by norm_num) (by linarith)
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) * fundamentalRegionArea (chebyshevTForm 4)
        ≤ 2 / 3 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (4 : ℝ) ^ ((1 : ℝ) / 4)) +
            ProbabilityTheory.beta (1 / 4) (1 / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4) / s) := by
          linarith [show (2 : ℝ) ^ ((1 : ℝ) / 4) *
              (2 / 3 * (4 : ℝ) ^ ((1 : ℝ) / 4) +
                ProbabilityTheory.beta (1 / 4) (1 / 2) / s) =
              2 / 3 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (4 : ℝ) ^ ((1 : ℝ) / 4)) +
                ProbabilityTheory.beta (1 / 4) (1 / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4) / s) by ring]
      _ ≤ ProbabilityTheory.beta (1 / 4) (1 / 2) := by
          rw [h24_eq]; nlinarith
  calc (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 3) *
        fundamentalRegionArea (chebyshevTForm 4)
      = ((2 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 3)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * fundamentalRegionArea (chebyshevTForm 4)) := by ring
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 3) *
          ProbabilityTheory.beta (1 / 4) (1 / 2) :=
        mul_le_mul_of_nonneg_left harea hpref_pos.le

/-- For every integer $n \ge 3$, Bean's invariant of the Chebyshev form of the first kind
satisfies $Q(T_n) \le Q(S_n)$. -/
theorem beanInvariant_chebyshevTForm_le_scaledBeanForm {n : ℕ} (hn : 3 ≤ n) :
    beanInvariant n (chebyshevTForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [chebyshevTForm_def 3, Nat.cast_ofNat, beanInvariant_chebyshev_T_three_eq_scaledBeanForm]
  · rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn5
    · exact beanInvariant_chebyshevTForm_le_scaledBeanForm_four
    · exact beanInvariant_chebyshevTForm_le_scaledBeanForm_of_five_le hn5

end Papers.arxiv_2012_13274
