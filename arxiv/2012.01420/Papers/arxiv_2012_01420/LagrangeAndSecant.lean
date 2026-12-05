module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Secant Lines, Lagrange Interpolation, and Single-Segment Average Quadratics

This module formalizes the polynomial interpolation foundations for segmented differentiable
quadratics in Ananth Goyal's paper *"Constructing Segmented Differentiable Quadratics to
Determine Algorithmic Run Times and Model Non-Polynomial Functions"* (`arXiv:2012.01420v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_01420.secantPoly`: point-slope secant line polynomial through `(x₀, y₀)`
  and `(x₁, y₁)`, with endpoint evaluation, degree bound, and derivative identities.
- `Papers.arxiv_2012_01420.quadLagrangePoly`: three-point quadratic Lagrange interpolant on
  `![x₀, x₁, x₂]` and `![y₀, y₁, y₂]`, with explicit three-term expansion, nodal evaluation, and
  degree bound.
- `Papers.arxiv_2012_01420.lagrangeBasis`, `Papers.arxiv_2012_01420.lagrangeInterpolant`:
  general `n`-point Lagrange basis polynomials and interpolant on `Fin n → ℝ`.
- `Papers.arxiv_2012_01420.lemma_2_2_lagrange_interpolation`,
  `Papers.arxiv_2012_01420.lemma_2_2_lagrange_interpolation_unique`: existence and uniqueness of
  the degree `< n` Lagrange interpolant on `n` distinct real nodes.
- `Papers.arxiv_2012_01420.segmentQuadPoly`: single-segment average of the three-point
  quadratic Lagrange interpolant and the right-subinterval secant line, together with nodal
  interpolation at `x₁` and `x₂`, quadratic expansion, second-divided-difference leading
  coefficient, first and second derivatives, and the Fundamental Theorem of Calculus identity.

## Source correspondence

- `Template.tex` (`arXiv:2012.01420v1`):
  - Section 2, unnumbered FTC display (lines 103–105): `hasDerivAt_segmentQuadPoly`,
    `hasDerivAt_segmentQuadPoly_deriv`, `segmentQuadPoly_ftc`.
  - Section 2.1, Eq. (2.1) (lines 111–113): `secantPoly`, `secantPoly_eval_left`,
    `secantPoly_eval_right`.
  - Section 2.1, Eq. (2.2) (lines 116–118): `quadLagrangePoly`,
    `quadLagrangePoly_eq_explicit`.
  - Section 2.1, Eqs. (2.4)–(2.6) (lines 129–138): `lagrangeInterpolant_eq_sum`,
    `lagrangeBasis_eq_prod`, `lagrangeBasis_eval_ne`.
  - Section 2.2, Eq. (2.7) (lines 141–143): `segmentQuadPoly`,
    `segmentQuadPoly_eq_explicit`, `segmentQuadPoly_eval_left`, `segmentQuadPoly_eval_right`.
  - Section 2.4, Lemma 2.2 and Eqs. (2.37)–(2.39) (lines 288–302):
    `lemma_2_2_lagrange_interpolation`, `lemma_2_2_lagrange_interpolation_unique`.
  - Section 2.4, Eq. (2.41) (lines 318–325): `segmentQuadPoly_eq_quadratic`,
    `segmentQuadPoly_coeff_two`.

## Formalization Notes

- Eq. (2.7) (`Template.tex` line 142) writes upper summation index `k = j + 3` instead of
  `k = j + 2`; see `README.md#formalization-notes` and `errata_eq_2_7_cubic_upper_limit`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open scoped Polynomial

noncomputable section

section Helpers

private theorem poly_div_C_eq_C_inv_mul (p : ℝ[X]) (c : ℝ) :
    p / Polynomial.C c = Polynomial.C c⁻¹ * p := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Polynomial.div_def, Polynomial.leadingCoeff_C, ← Polynomial.C_mul,
      mul_inv_cancel₀ hc, Polynomial.C_1, Polynomial.divByMonic_one]

private theorem vec3_injective {x₀ x₁ x₂ : ℝ}
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    Function.Injective ![x₀, x₁, x₂] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private theorem natDegree_basisDivisor_le (a b : ℝ) :
    (Lagrange.basisDivisor a b).natDegree ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    simp [Lagrange.basisDivisor_self]
  · rw [Lagrange.natDegree_basisDivisor_of_ne hab]

private theorem natDegree_lagrangeBasis_le {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    (Lagrange.basis Finset.univ x j).natDegree ≤ n - 1 := by
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ m ∈ Finset.univ.erase j, (Lagrange.basisDivisor (x j) (x m)).natDegree
      ≤ ∑ _m ∈ Finset.univ.erase j, 1 :=
        Finset.sum_le_sum fun m _ => natDegree_basisDivisor_le (x j) (x m)
    _ = (Finset.univ.erase j).card := by simp
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

private theorem natDegree_lagrangeInterpolant_le {n : ℕ} (x y : Fin n → ℝ) :
    (Lagrange.interpolate Finset.univ x y).natDegree ≤ n - 1 := by
  rw [Lagrange.interpolate_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  simpa using natDegree_lagrangeBasis_le x j

private theorem natDegree_C_mul_sub_mul_sub (a b c : ℝ) :
    (Polynomial.C a *
      ((Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c))).natDegree ≤ 2 := by
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem degree_add_three_lt_three (p q r : ℝ[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (hr : r.natDegree ≤ 2) :
    (p + q + r).degree < (3 : ℕ) := by
  have hnat : (p + q + r).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hp hq)) hr)
  calc (p + q + r).degree
      ≤ ((p + q + r).natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
    _ ≤ ((2 : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr hnat
    _ < ((3 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (by omega)

private theorem eq_quadratic_of_natDegree_le_two {P : ℝ[X]} (hP : P.natDegree ≤ 2) :
    P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
  ext n
  rcases lt_trichotomy n 2 with hn | rfl | hn
  · interval_cases n <;> simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hn)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp

private lemma C_mul_sub_mul_sub_eq (c a b : ℝ) :
    Polynomial.C c * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) =
      Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (-c * (a + b)) * Polynomial.X +
        Polynomial.C (c * a * b) := by
  simp only [map_add, map_neg, map_mul]
  ring

private theorem coeff_two_C_mul_sub_mul_sub (c a b : ℝ) :
    (Polynomial.C c *
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))).coeff 2 = c := by
  rw [C_mul_sub_mul_sub_eq]
  simp [Polynomial.coeff_X_pow]

private theorem coeff_one_C_mul_sub_mul_sub (c a b : ℝ) :
    (Polynomial.C c *
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))).coeff 1 =
      -c * (a + b) := by
  rw [C_mul_sub_mul_sub_eq]
  simp [Polynomial.coeff_X_pow]

private theorem coeff_zero_C_mul_sub_mul_sub (c a b : ℝ) :
    (Polynomial.C c *
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))).coeff 0 =
      c * a * b := by
  rw [C_mul_sub_mul_sub_eq]
  simp [Polynomial.coeff_X_pow]

end Helpers

section SecantPolynomial

/-- Point-slope secant line polynomial passing through `(x₀, y₀)` and `(x₁, y₁)` when
`x₀ ≠ x₁`. -/
def secantPoly (x₀ y₀ x₁ y₁ : ℝ) : ℝ[X] :=
  Polynomial.C ((y₁ - y₀) / (x₁ - x₀)) * (Polynomial.X - Polynomial.C x₁) + Polynomial.C y₁

/-- Definitional unfolding of `secantPoly`. -/
theorem secantPoly_def (x₀ y₀ x₁ y₁ : ℝ) :
    secantPoly x₀ y₀ x₁ y₁ =
      Polynomial.C ((y₁ - y₀) / (x₁ - x₀)) * (Polynomial.X - Polynomial.C x₁) + Polynomial.C y₁ :=
  rfl

/-- Pointwise evaluation of `secantPoly x₀ y₀ x₁ y₁` at `x`. -/
@[simp, grind =]
theorem secantPoly_eval (x₀ y₀ x₁ y₁ x : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).eval x = (y₁ - y₀) / (x₁ - x₀) * (x - x₁) + y₁ := by
  simp [secantPoly_def]

/-- Evaluation of `secantPoly x₀ y₀ x₁ y₁` at the left endpoint `x₀` yields `y₀` when
`x₀ ≠ x₁`. -/
theorem secantPoly_eval_left (x₀ y₀ x₁ y₁ : ℝ) (h : x₀ ≠ x₁) :
    (secantPoly x₀ y₀ x₁ y₁).eval x₀ = y₀ := by
  rw [secantPoly_eval]
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp
  ring

/-- Evaluation of `secantPoly x₀ y₀ x₁ y₁` at the right endpoint `x₁` yields `y₁`. -/
@[simp high, grind =]
theorem secantPoly_eval_right (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).eval x₁ = y₁ := by
  simp [secantPoly_def]

/-- The secant line polynomial `secantPoly x₀ y₀ x₁ y₁` has natural degree at most `1`. -/
theorem secantPoly_natDegree_le (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).natDegree ≤ 1 := by
  rw [secantPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_mul_le).trans (by simp)

/-- Linear coefficient of `secantPoly x₀ y₀ x₁ y₁`. -/
@[simp, grind =]
theorem secantPoly_coeff_one (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).coeff 1 = (y₁ - y₀) / (x₁ - x₀) := by
  rw [secantPoly_def]
  simp [Polynomial.coeff_X]

/-- Constant coefficient of `secantPoly x₀ y₀ x₁ y₁`. -/
@[simp, grind =]
theorem secantPoly_coeff_zero (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).coeff 0 = y₁ - (y₁ - y₀) / (x₁ - x₀) * x₁ := by
  rw [secantPoly_def]
  simp
  ring

/-- All coefficients of `secantPoly x₀ y₀ x₁ y₁` of degree strictly greater than `1` vanish. -/
theorem secantPoly_coeff_of_gt_one (x₀ y₀ x₁ y₁ : ℝ) {k : ℕ} (hk : 1 < k) :
    (secantPoly x₀ y₀ x₁ y₁).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((secantPoly_natDegree_le x₀ y₀ x₁ y₁).trans_lt hk)

/-- The formal polynomial derivative of `secantPoly x₀ y₀ x₁ y₁` is the constant slope
`(y₁ - y₀) / (x₁ - x₀)`. -/
@[simp, grind =]
theorem secantPoly_derivative (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).derivative = Polynomial.C ((y₁ - y₀) / (x₁ - x₀)) := by
  simp [secantPoly_def]

/-- The second formal derivative of `secantPoly x₀ y₀ x₁ y₁` vanishes identically. -/
theorem secantPoly_second_derivative (x₀ y₀ x₁ y₁ : ℝ) :
    (secantPoly x₀ y₀ x₁ y₁).derivative.derivative = 0 := by
  rw [secantPoly_derivative, Polynomial.derivative_C]

/-- Pointwise differentiability of `secantPoly x₀ y₀ x₁ y₁` with derivative
`(y₁ - y₀) / (x₁ - x₀)`. -/
theorem hasDerivAt_secantPoly (x₀ y₀ x₁ y₁ x : ℝ) :
    HasDerivAt (fun t => (secantPoly x₀ y₀ x₁ y₁).eval t) ((y₁ - y₀) / (x₁ - x₀)) x := by
  simpa [secantPoly_derivative] using (secantPoly x₀ y₀ x₁ y₁).hasDerivAt x

end SecantPolynomial

section QuadraticLagrange

/-- Three-point quadratic Lagrange interpolating polynomial through `(x₀, y₀)`, `(x₁, y₁)`, and
`(x₂, y₂)`. -/
def quadLagrangePoly (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ ![x₀, x₁, x₂] ![y₀, y₁, y₂]

/-- Definitional unfolding of `quadLagrangePoly`. -/
theorem quadLagrangePoly_def (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Lagrange.interpolate Finset.univ ![x₀, x₁, x₂] ![y₀, y₁, y₂] :=
  rfl

/-- Pointwise evaluation of `quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂` at `x`. -/
@[simp, grind =]
theorem quadLagrangePoly_eval (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x =
      y₀ * ((x - x₁) / (x₀ - x₁) * ((x - x₂) / (x₀ - x₂))) +
        y₁ * ((x - x₀) / (x₁ - x₀) * ((x - x₂) / (x₁ - x₂))) +
        y₂ * ((x - x₀) / (x₂ - x₀) * ((x - x₁) / (x₂ - x₁))) := by
  rw [quadLagrangePoly_def, Lagrange.interpolate_apply]
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Fin.sum_univ_three]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  simp [div_eq_inv_mul, add_assoc]

/-- Explicit three-term expansion of `quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂` when the three nodes
`x₀`, `x₁`, `x₂` are pairwise distinct. -/
theorem quadLagrangePoly_eq_explicit (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C (y₀ / ((x₀ - x₁) * (x₀ - x₂))) *
          ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂)) +
        Polynomial.C (y₁ / ((x₁ - x₀) * (x₁ - x₂))) *
          ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₂)) +
        Polynomial.C (y₂ / ((x₂ - x₀) * (x₂ - x₁))) *
          ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁)) := by
  rw [quadLagrangePoly_def]
  symm
  refine Lagrange.eq_interpolate_of_eval_eq ![y₀, y₁, y₂]
    (vec3_injective h₀₁ h₀₂ h₁₂).injOn ?_ ?_
  · rw [Finset.card_fin]
    exact degree_add_three_lt_three _ _ _
      (natDegree_C_mul_sub_mul_sub _ _ _)
      (natDegree_C_mul_sub_mul_sub _ _ _)
      (natDegree_C_mul_sub_mul_sub _ _ _)
  · intro k _
    fin_cases k
    · dsimp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, zero_mul, add_zero]
      have hne : (x₀ - x₁) * (x₀ - x₂) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr h₀₁) (sub_ne_zero.mpr h₀₂)
      field_simp
    · dsimp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, zero_mul, zero_add, add_zero]
      have hne : (x₁ - x₀) * (x₁ - x₂) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr h₀₁.symm) (sub_ne_zero.mpr h₁₂)
      field_simp
    · dsimp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, zero_add]
      have hne : (x₂ - x₀) * (x₂ - x₁) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr h₀₂.symm) (sub_ne_zero.mpr h₁₂.symm)
      field_simp

/-- Evaluation of `quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂` at `x₀` yields `y₀` for pairwise distinct
nodes. -/
theorem quadLagrangePoly_eval_zero (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x₀ = y₀ := by
  rw [quadLagrangePoly_def]
  exact Lagrange.eval_interpolate_at_node ![y₀, y₁, y₂]
    (vec3_injective h₀₁ h₀₂ h₁₂).injOn (Finset.mem_univ (0 : Fin 3))

/-- Evaluation of `quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂` at `x₁` yields `y₁` for pairwise distinct
nodes. -/
theorem quadLagrangePoly_eval_one (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x₁ = y₁ := by
  rw [quadLagrangePoly_def]
  exact Lagrange.eval_interpolate_at_node ![y₀, y₁, y₂]
    (vec3_injective h₀₁ h₀₂ h₁₂).injOn (Finset.mem_univ (1 : Fin 3))

/-- Evaluation of `quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂` at `x₂` yields `y₂` for pairwise distinct
nodes. -/
theorem quadLagrangePoly_eval_two (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x₂ = y₂ := by
  rw [quadLagrangePoly_def]
  exact Lagrange.eval_interpolate_at_node ![y₀, y₁, y₂]
    (vec3_injective h₀₁ h₀₂ h₁₂).injOn (Finset.mem_univ (2 : Fin 3))

/-- The three-point quadratic Lagrange interpolant has natural degree at most `2`. -/
theorem quadLagrangePoly_natDegree_le (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).natDegree ≤ 2 :=
  natDegree_lagrangeInterpolant_le ![x₀, x₁, x₂] ![y₀, y₁, y₂]

end QuadraticLagrange

section GeneralLagrange

/-- The `j`-th Lagrange basis polynomial on `n` real nodes `x : Fin n → ℝ`. -/
def lagrangeBasis {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ x j

/-- The Lagrange interpolating polynomial on `n` real nodes `x : Fin n → ℝ` with target values
`y : Fin n → ℝ`. -/
def lagrangeInterpolant {n : ℕ} (x y : Fin n → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ x y

/-- Definitional unfolding of `lagrangeBasis`. -/
theorem lagrangeBasis_def {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    lagrangeBasis x j = Lagrange.basis Finset.univ x j :=
  rfl

/-- Definitional unfolding of `lagrangeInterpolant`. -/
theorem lagrangeInterpolant_def {n : ℕ} (x y : Fin n → ℝ) :
    lagrangeInterpolant x y = Lagrange.interpolate Finset.univ x y :=
  rfl

/-- Product representation of the `j`-th Lagrange basis polynomial over all nodes `m ≠ j`. -/
theorem lagrangeBasis_eq_prod {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    lagrangeBasis x j =
      ∏ m ∈ Finset.univ.erase j,
        (Polynomial.X - Polynomial.C (x m)) / Polynomial.C (x j - x m) := by
  rw [lagrangeBasis_def, Lagrange.basis]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Lagrange.basisDivisor, poly_div_C_eq_C_inv_mul]

/-- For injective nodes `x`, the `j`-th Lagrange basis polynomial evaluates to `1` at `x j`. -/
@[simp, grind =]
theorem lagrangeBasis_eval_self {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    (lagrangeBasis x j).eval (x j) = 1 := by
  rw [lagrangeBasis_def]
  exact Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)

/-- For `j ≠ i`, the `j`-th Lagrange basis polynomial vanishes at `x i`. -/
theorem lagrangeBasis_eval_ne {n : ℕ} (x : Fin n → ℝ) {j i : Fin n} (hji : j ≠ i) :
    (lagrangeBasis x j).eval (x i) = 0 := by
  rw [lagrangeBasis_def]
  exact Lagrange.eval_basis_of_ne hji (Finset.mem_univ i)

/-- Linear combination representation of `lagrangeInterpolant x y` in terms of the Lagrange
basis polynomials. -/
theorem lagrangeInterpolant_eq_sum {n : ℕ} (x y : Fin n → ℝ) :
    lagrangeInterpolant x y = ∑ j : Fin n, Polynomial.C (y j) * lagrangeBasis x j :=
  rfl

/-- Pointwise evaluation of `lagrangeInterpolant x y` at `t`. -/
@[simp, grind =]
theorem lagrangeInterpolant_eval {n : ℕ} (x y : Fin n → ℝ) (t : ℝ) :
    (lagrangeInterpolant x y).eval t = ∑ j : Fin n, y j * (lagrangeBasis x j).eval t := by
  rw [lagrangeInterpolant_eq_sum, Polynomial.eval_finsetSum]
  simp

/-- The `n`-point Lagrange interpolant has natural degree at most `n - 1`. -/
theorem lagrangeInterpolant_natDegree_le {n : ℕ} (x y : Fin n → ℝ) :
    (lagrangeInterpolant x y).natDegree ≤ n - 1 :=
  natDegree_lagrangeInterpolant_le x y

/-- Existence of a polynomial interpolant of degree strictly less than `n` taking prescribed
values `y k` at `n` distinct real nodes `x k`. -/
theorem lemma_2_2_lagrange_interpolation (n : ℕ) (x y : Fin n → ℝ)
    (hx : Function.Injective x) :
    (lagrangeInterpolant x y).degree < n ∧
      (0 < n → (lagrangeInterpolant x y).natDegree < n) ∧
      (∀ k : Fin n, (lagrangeInterpolant x y).eval (x k) = y k) := by
  have hdeg : (lagrangeInterpolant x y).degree < n := by
    rw [lagrangeInterpolant_def]
    have h : (Lagrange.interpolate (Finset.univ : Finset (Fin n)) x y).degree <
        (Finset.univ : Finset (Fin n)).card :=
      Lagrange.degree_interpolate_lt y hx.injOn
    rwa [Finset.card_fin] at h
  refine ⟨hdeg, ?_, ?_⟩
  · intro hn
    by_cases hzero : lagrangeInterpolant x y = 0
    · rw [hzero, Polynomial.natDegree_zero]
      exact hn
    · have hcoe : ((lagrangeInterpolant x y).natDegree : WithBot ℕ) < (n : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hzero]
        exact hdeg
      exact WithBot.coe_lt_coe.mp hcoe
  · intro k
    rw [lagrangeInterpolant_def]
    exact Lagrange.eval_interpolate_at_node y hx.injOn (Finset.mem_univ k)

/-- Uniqueness of the polynomial interpolant of degree strictly less than `n` on `n` distinct
real nodes. -/
theorem lemma_2_2_lagrange_interpolation_unique (n : ℕ) (x y : Fin n → ℝ)
    (hx : Function.Injective x) (Q : ℝ[X]) (hdeg : Q.degree < n)
    (heval : ∀ k : Fin n, Q.eval (x k) = y k) :
    Q = lagrangeInterpolant x y := by
  rw [lagrangeInterpolant_def]
  refine Lagrange.eq_interpolate_of_eval_eq y hx.injOn ?_ fun k _ => heval k
  simpa using hdeg

end GeneralLagrange

section SegmentQuadratic

/-- Single-segment quadratic polynomial formed by averaging the three-point quadratic Lagrange
interpolant on `(x₀, y₀), (x₁, y₁), (x₂, y₂)` with the secant line through `(x₁, y₁)` and
`(x₂, y₂)`. -/
def segmentQuadPoly (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ +
    Polynomial.C (1 / 2 : ℝ) * secantPoly x₁ y₁ x₂ y₂

/-- Definitional unfolding of `segmentQuadPoly`. -/
theorem segmentQuadPoly_def (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C (1 / 2 : ℝ) * quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ +
        Polynomial.C (1 / 2 : ℝ) * secantPoly x₁ y₁ x₂ y₂ :=
  rfl

/-- Pointwise evaluation of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` at `x`. -/
@[simp, grind =]
theorem segmentQuadPoly_eval (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x =
      (1 / 2 : ℝ) * (quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x +
        (1 / 2 : ℝ) * (secantPoly x₁ y₁ x₂ y₂).eval x := by
  simp [segmentQuadPoly_def]

/-- Explicit formula for `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` when `x₀`, `x₁`, `x₂` are pairwise
distinct. -/
theorem segmentQuadPoly_eq_explicit (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.C (y₀ / ((x₀ - x₁) * (x₀ - x₂))) *
              ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂)) +
            Polynomial.C (y₁ / ((x₁ - x₀) * (x₁ - x₂))) *
              ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₂)) +
            Polynomial.C (y₂ / ((x₂ - x₀) * (x₂ - x₁))) *
              ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁))) +
        Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.C ((y₂ - y₁) / (x₂ - x₁)) * (Polynomial.X - Polynomial.C x₂) +
            Polynomial.C y₂) := by
  rw [segmentQuadPoly_def, quadLagrangePoly_eq_explicit x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    secantPoly_def]

/-- Evaluation of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` at the segment left endpoint `x₁` yields
`y₁` for pairwise distinct nodes. -/
theorem segmentQuadPoly_eval_left (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x₁ = y₁ := by
  rw [segmentQuadPoly_eval, quadLagrangePoly_eval_one x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    secantPoly_eval_left x₁ y₁ x₂ y₂ h₁₂]
  ring

/-- Evaluation of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` at the segment right endpoint `x₂` yields
`y₂` for pairwise distinct nodes. -/
theorem segmentQuadPoly_eval_right (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x₂ = y₂ := by
  rw [segmentQuadPoly_eval, quadLagrangePoly_eval_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    secantPoly_eval_right]
  ring

/-- The single-segment average quadratic polynomial has natural degree at most `2`. -/
theorem segmentQuadPoly_natDegree_le (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).natDegree ≤ 2 := by
  rw [segmentQuadPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simpa using quadLagrangePoly_natDegree_le x₀ y₀ x₁ y₁ x₂ y₂
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simpa using (secantPoly_natDegree_le x₁ y₁ x₂ y₂).trans (by omega)

/-- Canonical quadratic representation `a * X ^ 2 + b * X + c` of
`segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
theorem segmentQuadPoly_eq_quadratic (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1) * Polynomial.X +
        Polynomial.C ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 0) :=
  eq_quadratic_of_natDegree_le_two (segmentQuadPoly_natDegree_le x₀ y₀ x₁ y₁ x₂ y₂)

/-- Explicit second-divided-difference formula for the quadratic coefficient of
`segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` when `x₀`, `x₁`, `x₂` are pairwise distinct. -/
theorem segmentQuadPoly_coeff_two (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 =
      ((y₂ - y₁) / (x₂ - x₁) - (y₁ - y₀) / (x₁ - x₀)) / (2 * (x₂ - x₀)) := by
  rw [segmentQuadPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    secantPoly_coeff_of_gt_one x₁ y₁ x₂ y₂ (by decide), mul_zero, add_zero,
    quadLagrangePoly_eq_explicit x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂, Polynomial.coeff_add,
    Polynomial.coeff_add, coeff_two_C_mul_sub_mul_sub, coeff_two_C_mul_sub_mul_sub,
    coeff_two_C_mul_sub_mul_sub]
  have h10 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h20 : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h01' : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr h₀₁
  have h02' : x₀ - x₂ ≠ 0 := sub_ne_zero.mpr h₀₂
  have h12' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  field_simp
  ring

/-- Explicit formula for the linear coefficient of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` when
`x₀`, `x₁`, `x₂` are pairwise distinct. -/
theorem segmentQuadPoly_coeff_one (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1 =
      (1 / 2 : ℝ) * (-(y₀ / ((x₀ - x₁) * (x₀ - x₂))) * (x₁ + x₂) -
        y₁ / ((x₁ - x₀) * (x₁ - x₂)) * (x₀ + x₂) -
        y₂ / ((x₂ - x₀) * (x₂ - x₁)) * (x₀ + x₁) +
        (y₂ - y₁) / (x₂ - x₁)) := by
  rw [segmentQuadPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    secantPoly_coeff_one, quadLagrangePoly_eq_explicit x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    Polynomial.coeff_add, Polynomial.coeff_add, coeff_one_C_mul_sub_mul_sub,
    coeff_one_C_mul_sub_mul_sub, coeff_one_C_mul_sub_mul_sub]
  ring

/-- Explicit formula for the constant coefficient of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` when
`x₀`, `x₁`, `x₂` are pairwise distinct. -/
theorem segmentQuadPoly_coeff_zero (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 0 =
      (1 / 2 : ℝ) * (y₀ / ((x₀ - x₁) * (x₀ - x₂)) * x₁ * x₂ +
        y₁ / ((x₁ - x₀) * (x₁ - x₂)) * x₀ * x₂ +
        y₂ / ((x₂ - x₀) * (x₂ - x₁)) * x₀ * x₁ +
        y₂ - (y₂ - y₁) / (x₂ - x₁) * x₂) := by
  rw [segmentQuadPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    secantPoly_coeff_zero, quadLagrangePoly_eq_explicit x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    Polynomial.coeff_add, Polynomial.coeff_add, coeff_zero_C_mul_sub_mul_sub,
    coeff_zero_C_mul_sub_mul_sub, coeff_zero_C_mul_sub_mul_sub]
  ring

/-- First formal polynomial derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
theorem segmentQuadPoly_derivative (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative =
      Polynomial.C (2 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2) * Polynomial.X +
        Polynomial.C ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1) := by
  conv_lhs => rw [segmentQuadPoly_eq_quadratic x₀ y₀ x₁ y₁ x₂ y₂]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.derivative_X,
    mul_one, add_zero]
  have h21 : (2 - 1 : ℕ) = 1 := rfl
  rw [h21, pow_one, ← mul_assoc, ← Polynomial.C_mul, mul_comm _ (2 : ℝ)]

/-- Pointwise evaluation of the first derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
@[simp, grind =]
theorem segmentQuadPoly_derivative_eval (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.eval x =
      2 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 * x +
        (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1 := by
  rw [segmentQuadPoly_derivative]
  simp

/-- Second formal polynomial derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
theorem segmentQuadPoly_second_derivative (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.derivative =
      Polynomial.C (2 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2) := by
  rw [segmentQuadPoly_derivative]
  simp

/-- Pointwise evaluation of the second derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
@[simp, grind =]
theorem segmentQuadPoly_second_derivative_eval (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.derivative.eval x =
      2 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 := by
  rw [segmentQuadPoly_second_derivative]
  simp

/-- Pointwise differentiability of the single-segment average quadratic polynomial
`segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` at any real point `x`. -/
theorem hasDerivAt_segmentQuadPoly (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    HasDerivAt (fun t => (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval t)
      ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.eval x) x :=
  (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).hasDerivAt x

/-- Pointwise differentiability of the first derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`
at any real point `x`. -/
theorem hasDerivAt_segmentQuadPoly_deriv (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    HasDerivAt (fun t => (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.eval t)
      ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.derivative.eval x) x :=
  (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.hasDerivAt x

/-- Fundamental Theorem of Calculus identity on `[x, x + c]` for the single-segment average
quadratic polynomial `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`. -/
theorem segmentQuadPoly_ftc (x₀ y₀ x₁ y₁ x₂ y₂ x c : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval (x + c) -
      (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x =
      ∫ t in x..(x + c), (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.eval t := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂ t)
    ((segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).derivative.continuous.intervalIntegrable x (x + c))

end SegmentQuadratic

end

end Papers.arxiv_2012_01420
