module

/- Source paper attribution (adapted work):
   Creators: Shin-ya Koyama and Nobushige Kurokawa
   Title: Functional equations for Selberg zeta functions with Tate motives
   Source: arXiv:2011.08429 (v1) (https://arxiv.org/abs/2011.08429),
   DOI https://doi.org/10.1016/j.jnt.2021.05.012
   Copyright: Copyright © 2020 Shin-ya Koyama and Nobushige Kurokawa (retained under license)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: As set forth in Section 5 of CC BY 4.0, the licensed material is
   provided as-is without warranties of any kind.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor any affiliated institution endorse this adaptation. -/

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Absolute Automorphy of Integer Laurent Polynomials (`arXiv:2011.08429v1`)

This module formalizes the Laurent-polynomial absolute automorphy algebra underlying the functional
equations for Selberg zeta functions twisted by Tate motives in Koyama and Kurokawa,
*Functional equations for Selberg zeta functions with Tate motives* (`arXiv:2011.08429v1`,
<https://arxiv.org/abs/2011.08429>).

Evaluation at `T = 1` (`LaurentPolynomial.evalOne` and its API `evalOne_def`, `evalOne_C`,
`evalOne_T`, `evalOne_invert`, `evalOne_eq_sum`, `evalOne_eq_sum_of_support_subset`) is reused
from `PaperLib.Algebra.Polynomial.SymmetricLaurent`, shifted-monomial coefficient extraction
(`LaurentPolynomial.coeff_T_mul`, `LaurentPolynomial.coeff_C_mul`, `LaurentPolynomial.coeff_one`)
from `TauCeti.Algebra.Polynomial.Laurent.Coeff`, and inversion coefficients
(`LaurentPolynomial.invert_apply`) from `Mathlib.Algebra.Polynomial.Laurent`.

## Main declarations

* `Papers.arxiv_2011_08429.coeff_T_mul_invert`, `Papers.arxiv_2011_08429.support_T_mul_invert`,
  `Papers.arxiv_2011_08429.evalOne_eq_sum_coeff_sub`,
  `Papers.arxiv_2011_08429.sum_coeff_sub_of_support_subset`,
  `Papers.arxiv_2011_08429.prod_zpow_coeff_of_support_subset`,
  `Papers.arxiv_2011_08429.prod_zpow_coeff_sub_eq`,
  `Papers.arxiv_2011_08429.prod_zpow_coeff_sub_of_support_subset`: reflection `T D * invert f`,
  reindexing `k ↦ D - k` for coefficient sums and finite integer-power products over supports.
* `Papers.arxiv_2011_08429.invert_eq_C_mul_T_neg_mul_iff_T_mul_invert`,
  `Papers.arxiv_2011_08429.invert_eq_C_mul_T_neg_mul_iff_coeff`,
  `Papers.arxiv_2011_08429.invert_eq_neg_T_neg_mul_iff_coeff`,
  `Papers.arxiv_2011_08429.invert_eq_T_neg_mul_iff_coeff`,
  `Papers.arxiv_2011_08429.evalOne_eq_zero_of_invert_eq_neg_T_neg_mul`,
  `Papers.arxiv_2011_08429.evalOne_eq_zero_of_coeff_sub_eq_neg`: equivalence between the absolute
  automorphy relation `f(T⁻¹) = c T⁻ᴰ f(T)` and coefficient symmetry `a(D - k) = c a(k)` (for
  general `c`, odd `c = -1`, and even `c = 1`), together with vanishing of `evalOne f` in the
  odd case.
* `Papers.arxiv_2011_08429.invert_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.invert_T_sub_one_pow_of_odd`,
  `Papers.arxiv_2011_08429.invert_T_sub_one_pow_of_even`,
  `Papers.arxiv_2011_08429.evalOne_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.T_sub_one_pow_eq_sum`,
  `Papers.arxiv_2011_08429.coeff_T_sub_one_pow_nat`,
  `Papers.arxiv_2011_08429.coeff_T_sub_one_pow_neg`,
  `Papers.arxiv_2011_08429.support_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.support_T_sub_one_pow_subset`,
  `Papers.arxiv_2011_08429.prod_support_T_sub_one_pow`: absolute automorphy, value at `1`, binomial
  coefficients, support, and twisted product formula for `(T 1 - 1) ^ r`.
* `Papers.arxiv_2011_08429.support_coeff_one`, `Papers.arxiv_2011_08429.prod_support_one`,
  `Papers.arxiv_2011_08429.coeff_T_one_sub_one`, `Papers.arxiv_2011_08429.support_T_one_sub_one`,
  `Papers.arxiv_2011_08429.prod_support_T_one_sub_one`: explicit coefficient, support, and product
  evaluations for `1` and `T 1 - 1`.
* `Papers.arxiv_2011_08429.invert_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.evalOne_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.coeff_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.support_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.prod_support_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.T_neg_one_sub_one_sq_eq`,
  `Papers.arxiv_2011_08429.invert_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.evalOne_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.coeff_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.support_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.prod_support_T_neg_one_sub_one_sq`: absolute automorphy, values at `1`,
  coefficients, supports, and product evaluations for `T (-1) - 1` and `(T (-1) - 1) ^ 2`.

## Source correspondence

`arXiv:2011.08429v1` (`main.tex`):

* Introduction (`f(x⁻¹) = C x⁻ᴰ f(x)` with `C = ±1`, ll. 184–191):
  `Papers.arxiv_2011_08429.invert_eq_C_mul_T_neg_mul_iff_coeff`.
* Section 2, Theorem 2 `(2) ↔ (3)` and `f(1) = 0` (ll. 378–406, 420–431):
  `Papers.arxiv_2011_08429.coeff_T_mul_invert`,
  `Papers.arxiv_2011_08429.invert_eq_C_mul_T_neg_mul_iff_T_mul_invert`,
  `Papers.arxiv_2011_08429.invert_eq_neg_T_neg_mul_iff_coeff`,
  `Papers.arxiv_2011_08429.evalOne_eq_zero_of_invert_eq_neg_T_neg_mul`,
  `Papers.arxiv_2011_08429.evalOne_eq_zero_of_coeff_sub_eq_neg`,
  `Papers.arxiv_2011_08429.evalOne_eq_sum_coeff_sub`,
  `Papers.arxiv_2011_08429.prod_zpow_coeff_sub_eq`.
* Section 2, Theorem 3 `(2) ↔ (3)` (ll. 473–496):
  `Papers.arxiv_2011_08429.invert_eq_T_neg_mul_iff_coeff`.
* Introduction and Section 2 Example & Remark for `(x - 1) ^ r` and `x - 1` (ll. 139, 160–176,
  532–557): `Papers.arxiv_2011_08429.invert_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.invert_T_sub_one_pow_of_odd`,
  `Papers.arxiv_2011_08429.invert_T_sub_one_pow_of_even`,
  `Papers.arxiv_2011_08429.evalOne_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.coeff_T_sub_one_pow_nat`,
  `Papers.arxiv_2011_08429.coeff_T_sub_one_pow_neg`,
  `Papers.arxiv_2011_08429.support_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.support_T_sub_one_pow_subset`,
  `Papers.arxiv_2011_08429.prod_support_T_sub_one_pow`,
  `Papers.arxiv_2011_08429.support_coeff_one`,
  `Papers.arxiv_2011_08429.prod_support_one`, `Papers.arxiv_2011_08429.coeff_T_one_sub_one`,
  `Papers.arxiv_2011_08429.support_T_one_sub_one`,
  `Papers.arxiv_2011_08429.prod_support_T_one_sub_one`.
* Introduction examples `f(x) = x⁻¹ - 1` and `f(x)^2 = (x⁻¹ - 1)^2` (ll. 212–236):
  `Papers.arxiv_2011_08429.invert_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.evalOne_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.coeff_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.support_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.prod_support_T_neg_one_sub_one`,
  `Papers.arxiv_2011_08429.T_neg_one_sub_one_sq_eq`,
  `Papers.arxiv_2011_08429.invert_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.evalOne_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.coeff_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.support_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.prod_support_T_neg_one_sub_one_sq`.

## Formalization Notes

In `arXiv:2011.08429v1` (`main.tex`, Introduction, l. 226), the displayed formula for
`Z_{M(f²)}(s)` with `f(x) = x⁻¹ - 1` omits the exponent `2` on the denominator `Z_M(s + 1)` in
the first fraction (writing `Z_M(s+2) Z_M(s) / Z_M(s+1)` before immediately rewriting it as
`ζ_M(s+1) / ζ_M(s)`). Here `T_neg_one_sub_one_sq_eq`, `coeff_T_neg_one_sub_one_sq`, and
`prod_support_T_neg_one_sub_one_sq` record the exact expansion
`(T (-1) - 1) ^ 2 = T (-2) - C 2 * T (-1) + 1`, which yields the squared denominator `g (-1) ^ 2`.
-/

public section

open LaurentPolynomial

namespace Papers.arxiv_2011_08429

section ReflectionReindex

/-- Multiplying `invert f` by `T D` reflects coefficients across `D / 2`: the coefficient of
`T k` in `T D * invert f` is `f.coeff (D - k)`. -/
theorem coeff_T_mul_invert (D : ℤ) (f : LaurentPolynomial ℤ) (k : ℤ) :
    (T D * invert f).coeff k = f.coeff (D - k) := by
  rw [coeff_T_mul, invert_apply, neg_sub]

/-- The support of `T D * invert f` is the reflection `k ↦ D - k` of `f.coeff.support`. -/
theorem support_T_mul_invert (D : ℤ) (f : LaurentPolynomial ℤ) :
    (T D * invert f).coeff.support = f.coeff.support.image (D - ·) := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_T_mul_invert, Finset.mem_image]
  constructor
  · intro hk
    exact ⟨D - k, hk, sub_sub_cancel D k⟩
  · rintro ⟨m, hm, rfl⟩
    simpa only [sub_sub_cancel] using hm

/-- Summing the reflected coefficients `f.coeff (D - k)` over the support of `T D * invert f`
recovers `evalOne f`. -/
theorem evalOne_eq_sum_coeff_sub (f : LaurentPolynomial ℤ) (D : ℤ) :
    evalOne f = ∑ k ∈ (T D * invert f).coeff.support, f.coeff (D - k) := by
  have h1 : evalOne (T D * invert f) = evalOne f := by
    rw [map_mul, evalOne_T, one_mul, evalOne_invert]
  rw [← h1, evalOne_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ coeff_T_mul_invert D f k

/-- Summing `f.coeff (D - k)` over any finite set containing `(T D * invert f).coeff.support`
equals `evalOne f`. -/
theorem sum_coeff_sub_of_support_subset {f : LaurentPolynomial ℤ} {D : ℤ} {s : Finset ℤ}
    (hs : (T D * invert f).coeff.support ⊆ s) :
    ∑ k ∈ s, f.coeff (D - k) = evalOne f := by
  rw [evalOne_eq_sum_coeff_sub f D]
  symm
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff, coeff_T_mul_invert] at hk
  exact hk

/-- Extending the finite product `∏ k ∈ f.coeff.support, g k ^ f.coeff k` to any superset `s` of
`f.coeff.support` leaves its value unchanged. -/
theorem prod_zpow_coeff_of_support_subset {G : Type*} [DivisionCommMonoid G]
    {f : LaurentPolynomial ℤ} {s : Finset ℤ} (hs : f.coeff.support ⊆ s) (g : ℤ → G) :
    ∏ k ∈ f.coeff.support, g k ^ f.coeff k = ∏ k ∈ s, g k ^ f.coeff k := by
  refine Finset.prod_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hk, zpow_zero]

/-- Reindexing `k ↦ D - k` transforms `∏ k ∈ f.coeff.support, g (D - k) ^ f.coeff k` into
`∏ k ∈ (T D * invert f).coeff.support, g k ^ f.coeff (D - k)`. -/
theorem prod_zpow_coeff_sub_eq {G : Type*} [DivisionCommMonoid G]
    (f : LaurentPolynomial ℤ) (D : ℤ) (g : ℤ → G) :
    ∏ k ∈ f.coeff.support, g (D - k) ^ f.coeff k =
      ∏ k ∈ (T D * invert f).coeff.support, g k ^ f.coeff (D - k) := by
  rw [support_T_mul_invert, Finset.prod_image]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sub_sub_cancel]
  · intro a _ b _ hab
    dsimp only at hab
    omega

/-- Reindexing `k ↦ D - k` over any finite set `s` containing `(T D * invert f).coeff.support`
gives `∏ k ∈ f.coeff.support, g (D - k) ^ f.coeff k = ∏ k ∈ s, g k ^ f.coeff (D - k)`. -/
theorem prod_zpow_coeff_sub_of_support_subset {G : Type*} [DivisionCommMonoid G]
    {f : LaurentPolynomial ℤ} {D : ℤ} {s : Finset ℤ}
    (hs : (T D * invert f).coeff.support ⊆ s) (g : ℤ → G) :
    ∏ k ∈ f.coeff.support, g (D - k) ^ f.coeff k = ∏ k ∈ s, g k ^ f.coeff (D - k) := by
  rw [prod_zpow_coeff_sub_eq f D g]
  refine Finset.prod_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff, coeff_T_mul_invert] at hk
  rw [hk, zpow_zero]

end ReflectionReindex

section AbsoluteAutomorphy

/-- Multiplying both sides of `invert f = C c * T (-D) * f` by `T D` yields the equivalent
shifted-reflection identity `T D * invert f = C c * f`. -/
theorem invert_eq_C_mul_T_neg_mul_iff_T_mul_invert (f : LaurentPolynomial ℤ) (c D : ℤ) :
    invert f = C c * T (-D) * f ↔ T D * invert f = C c * f := by
  constructor
  · intro h
    rw [h]
    calc
      T D * (C c * T (-D) * f) = C c * (T D * T (-D)) * f := by ring
      _ = C c * T (D + -D) * f := by rw [← T_add]
      _ = C c * f := by simp
  · intro h
    calc
      invert f = T (-D) * (T D * invert f) := by rw [← mul_assoc, ← T_add]; simp
      _ = T (-D) * (C c * f) := by rw [h]
      _ = C c * T (-D) * f := by ring

/-- General signed absolute automorphy equivalence: an integer Laurent polynomial `f` satisfies
`invert f = C c * T (-D) * f` if and only if `f.coeff (D - k) = c * f.coeff k` for all `k : ℤ`. -/
theorem invert_eq_C_mul_T_neg_mul_iff_coeff (f : LaurentPolynomial ℤ) (c D : ℤ) :
    invert f = C c * T (-D) * f ↔ ∀ k : ℤ, f.coeff (D - k) = c * f.coeff k := by
  rw [invert_eq_C_mul_T_neg_mul_iff_T_mul_invert]
  constructor
  · intro h k
    have hk := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) h
    simpa only [coeff_T_mul_invert, coeff_C_mul] using hk
  · intro h
    ext k
    rw [coeff_T_mul_invert, coeff_C_mul]
    exact h k

/-- Odd absolute automorphy equivalence: `invert f = -(T (-D) * f)` if and only if
`f.coeff (D - k) = -f.coeff k` for all `k : ℤ`. -/
theorem invert_eq_neg_T_neg_mul_iff_coeff (f : LaurentPolynomial ℤ) (D : ℤ) :
    invert f = -(T (-D) * f) ↔ ∀ k : ℤ, f.coeff (D - k) = -f.coeff k := by
  simpa only [map_neg, map_one, neg_mul, one_mul] using
    invert_eq_C_mul_T_neg_mul_iff_coeff f (-1) D

/-- Even absolute automorphy equivalence: `invert f = T (-D) * f` if and only if
`f.coeff (D - k) = f.coeff k` for all `k : ℤ`. -/
theorem invert_eq_T_neg_mul_iff_coeff (f : LaurentPolynomial ℤ) (D : ℤ) :
    invert f = T (-D) * f ↔ ∀ k : ℤ, f.coeff (D - k) = f.coeff k := by
  simpa only [map_one, one_mul] using invert_eq_C_mul_T_neg_mul_iff_coeff f 1 D

/-- Any integer Laurent polynomial satisfying odd absolute automorphy `invert f = -(T (-D) * f)`
vanishes at `1`. -/
theorem evalOne_eq_zero_of_invert_eq_neg_T_neg_mul {f : LaurentPolynomial ℤ} {D : ℤ}
    (h : invert f = -(T (-D) * f)) : evalOne f = 0 := by
  have h1 := congr_arg evalOne h
  simp only [evalOne_invert, map_neg, map_mul, evalOne_T, one_mul] at h1
  omega

/-- Any integer Laurent polynomial whose coefficients satisfy `f.coeff (D - k) = -f.coeff k` for
all `k : ℤ` vanishes at `1`. -/
theorem evalOne_eq_zero_of_coeff_sub_eq_neg {f : LaurentPolynomial ℤ} {D : ℤ}
    (h : ∀ k : ℤ, f.coeff (D - k) = -f.coeff k) : evalOne f = 0 :=
  evalOne_eq_zero_of_invert_eq_neg_T_neg_mul ((invert_eq_neg_T_neg_mul_iff_coeff f D).mpr h)

end AbsoluteAutomorphy

section TateMotiveExamples

/-- Inversion formula for `(T 1 - 1) ^ r`:
`invert ((T 1 - 1) ^ r) = (-1) ^ r * T (-r) * (T 1 - 1) ^ r`. -/
theorem invert_T_sub_one_pow (r : ℕ) :
    invert ((T 1 - 1 : LaurentPolynomial ℤ) ^ r) =
      (-1 : LaurentPolynomial ℤ) ^ r * T (-(r : ℤ)) * (T 1 - 1) ^ r := by
  have hbase : invert (T 1 - 1 : LaurentPolynomial ℤ) =
      (-1 : LaurentPolynomial ℤ) * T (-1) * (T 1 - 1) := by
    rw [map_sub, invert_T, map_one]
    calc
      T (-1) - 1 = -(T (-1) * T 1) + T (-1) := by
        rw [← T_add, neg_add_cancel, T_zero]
        ring
      _ = (-1 : LaurentPolynomial ℤ) * T (-1) * (T 1 - 1) := by ring
  rw [map_pow, hbase, mul_pow, mul_pow, T_pow, mul_neg_one]

/-- Odd absolute automorphy for `(T 1 - 1) ^ r` when `r` is odd. -/
theorem invert_T_sub_one_pow_of_odd {r : ℕ} (hr : Odd r) :
    invert ((T 1 - 1 : LaurentPolynomial ℤ) ^ r) =
      -(T (-(r : ℤ)) * (T 1 - 1) ^ r) := by
  rw [invert_T_sub_one_pow, hr.neg_one_pow, neg_one_mul, neg_mul]

/-- Even absolute automorphy for `(T 1 - 1) ^ r` when `r` is even. -/
theorem invert_T_sub_one_pow_of_even {r : ℕ} (hr : Even r) :
    invert ((T 1 - 1 : LaurentPolynomial ℤ) ^ r) =
      T (-(r : ℤ)) * (T 1 - 1) ^ r := by
  rw [invert_T_sub_one_pow, hr.neg_one_pow, one_mul]

/-- Evaluating `(T 1 - 1) ^ r` at `1` gives `1` when `r = 0` and `0` when `r ≠ 0`. -/
theorem evalOne_T_sub_one_pow (r : ℕ) :
    evalOne ((T 1 - 1 : LaurentPolynomial ℤ) ^ r) = if r = 0 then 1 else 0 := by
  rw [map_pow, map_sub, evalOne_T, map_one, sub_self, zero_pow_eq]

/-- Binomial expansion of `(T 1 - 1) ^ r` in `LaurentPolynomial ℤ`. -/
theorem T_sub_one_pow_eq_sum (r : ℕ) :
    (T 1 - 1 : LaurentPolynomial ℤ) ^ r =
      ∑ k ∈ Finset.range (r + 1), C ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) * T (k : ℤ) := by
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [T_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- The coefficient of `T k` (for `k : ℕ`) in `(T 1 - 1) ^ r` is
`(-1) ^ (r - k) * (r.choose k)` for `k ≤ r`, and `0` otherwise. -/
theorem coeff_T_sub_one_pow_nat (r k : ℕ) :
    ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff (k : ℤ) =
      if k ≤ r then (-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) else 0 := by
  rw [T_sub_one_pow_eq_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (C ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) * T (j : ℤ)).coeff (k : ℤ) =
        if j = k then (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) else 0 := by
    intro j _
    rw [coeff_C_mul, T_apply]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd (Int.ofNat.inj h1) h2
    · exact absurd (congrArg Nat.cast h2) h1
    · exact mul_zero _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Every negative-degree coefficient of `(T 1 - 1) ^ r` vanishes. -/
theorem coeff_T_sub_one_pow_neg (r : ℕ) {k : ℤ} (hk : k < 0) :
    ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff k = 0 := by
  rw [T_sub_one_pow_eq_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, T_apply, ite_eq_right (by omega), mul_zero]

/-- The support of `(T 1 - 1) ^ r` is precisely `{0, 1, ..., r}` cast to `ℤ`. -/
theorem support_T_sub_one_pow (r : ℕ) :
    ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff.support =
      (Finset.range (r + 1)).image (Nat.cast : ℕ → ℤ) := by
  ext k
  simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hk
    have hnonneg : 0 ≤ k := by
      by_contra hlt
      exact hk (coeff_T_sub_one_pow_neg r (not_le.mp hlt))
    lift k to ℕ using hnonneg
    rw [coeff_T_sub_one_pow_nat] at hk
    by_cases hle : k ≤ r
    · exact ⟨k, Nat.lt_succ_of_le hle, rfl⟩
    · rw [ite_eq_right hle] at hk
      exact absurd rfl hk
  · rintro ⟨m, hm, rfl⟩
    rw [coeff_T_sub_one_pow_nat, ite_eq_left (Nat.lt_succ_iff.mp hm)]
    refine mul_ne_zero (pow_ne_zero _ (by decide)) ?_
    exact Int.natCast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hm)).ne'

/-- The support of `(T 1 - 1) ^ r` is contained in `{0, 1, ..., r}` cast to `ℤ`. -/
theorem support_T_sub_one_pow_subset (r : ℕ) :
    ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff.support ⊆
      (Finset.range (r + 1)).image (Nat.cast : ℕ → ℤ) :=
  (support_T_sub_one_pow r).subset

/-- Evaluating a finite integer-power product weighted by the coefficients of `(T 1 - 1) ^ r`
yields the explicit alternating binomial product over `k ∈ Finset.range (r + 1)`. -/
theorem prod_support_T_sub_one_pow {G : Type*} [DivisionCommMonoid G] (r : ℕ) (g : ℤ → G) :
    ∏ k ∈ ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff.support,
        g k ^ ((T 1 - 1 : LaurentPolynomial ℤ) ^ r).coeff k =
      ∏ k ∈ Finset.range (r + 1), g (k : ℤ) ^ ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) := by
  rw [support_T_sub_one_pow, Finset.prod_image]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [coeff_T_sub_one_pow_nat, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro a _ b _ hab
    exact Int.ofNat.inj hab

/-- The support of the unit Laurent polynomial `1` is `{0}`. -/
theorem support_coeff_one : (1 : LaurentPolynomial ℤ).coeff.support = {0} := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_one, Finset.mem_singleton]
  split_ifs with hk
  · simp [hk]
  · simp [hk]

/-- Evaluating a finite integer-power product weighted by `1 : LaurentPolynomial ℤ` gives `g 0`. -/
theorem prod_support_one {G : Type*} [DivisionCommMonoid G] (g : ℤ → G) :
    ∏ k ∈ (1 : LaurentPolynomial ℤ).coeff.support,
      g k ^ (1 : LaurentPolynomial ℤ).coeff k = g 0 := by
  rw [support_coeff_one, Finset.prod_singleton, coeff_one, ite_eq_left rfl, zpow_one]

/-- Exact coefficients of `T 1 - 1`: `1` at `1`, `-1` at `0`, and `0` elsewhere. -/
theorem coeff_T_one_sub_one (k : ℤ) :
    (T 1 - 1 : LaurentPolynomial ℤ).coeff k =
      if k = 1 then 1 else if k = 0 then -1 else 0 := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply, coeff_one]
  by_cases h1 : k = 1
  · subst h1; decide
  · by_cases h0 : k = 0
    · subst h0; decide
    · simp [h1, h0, eq_comm]

/-- The support of `T 1 - 1` is `{0, 1}`. -/
theorem support_T_one_sub_one : (T 1 - 1 : LaurentPolynomial ℤ).coeff.support = {0, 1} := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_T_one_sub_one, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h1 h2 <;> omega

/-- Evaluating a finite integer-power product weighted by `T 1 - 1` gives `g 1 / g 0`. -/
theorem prod_support_T_one_sub_one {G : Type*} [DivisionCommMonoid G] (g : ℤ → G) :
    ∏ k ∈ (T 1 - 1 : LaurentPolynomial ℤ).coeff.support,
      g k ^ (T 1 - 1 : LaurentPolynomial ℤ).coeff k = g 1 / g 0 := by
  rw [support_T_one_sub_one, Finset.prod_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [coeff_T_one_sub_one, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, zpow_neg_one, zpow_one,
    mul_comm, div_eq_mul_inv]

/-- Odd absolute automorphy for `T (-1) - 1` with `D = -1`:
`invert (T (-1) - 1) = -(T 1 * (T (-1) - 1))`. -/
theorem invert_T_neg_one_sub_one :
    invert (T (-1) - 1 : LaurentPolynomial ℤ) = -(T 1 * (T (-1) - 1)) := by
  rw [map_sub, invert_T, neg_neg, map_one, mul_sub, ← T_add]
  simp [sub_eq_add_neg, add_comm]

/-- Evaluating `T (-1) - 1` at `1` yields `0`. -/
theorem evalOne_T_neg_one_sub_one : evalOne (T (-1) - 1 : LaurentPolynomial ℤ) = 0 := by
  simp only [map_sub, evalOne_T, map_one, sub_self]

/-- Exact coefficients of `T (-1) - 1`: `1` at `-1`, `-1` at `0`, and `0` elsewhere. -/
theorem coeff_T_neg_one_sub_one (k : ℤ) :
    (T (-1) - 1 : LaurentPolynomial ℤ).coeff k =
      if k = -1 then 1 else if k = 0 then -1 else 0 := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply, coeff_one]
  by_cases h1 : k = -1
  · subst h1; decide
  · by_cases h0 : k = 0
    · subst h0; decide
    · simp [h1, h0, eq_comm]

/-- The support of `T (-1) - 1` is `{-1, 0}`. -/
theorem support_T_neg_one_sub_one :
    (T (-1) - 1 : LaurentPolynomial ℤ).coeff.support = {-1, 0} := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_T_neg_one_sub_one, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h1 h2 <;> omega

/-- Evaluating a finite integer-power product weighted by `T (-1) - 1` gives `g (-1) / g 0`. -/
theorem prod_support_T_neg_one_sub_one {G : Type*} [DivisionCommMonoid G] (g : ℤ → G) :
    ∏ k ∈ (T (-1) - 1 : LaurentPolynomial ℤ).coeff.support,
      g k ^ (T (-1) - 1 : LaurentPolynomial ℤ).coeff k = g (-1) / g 0 := by
  rw [support_T_neg_one_sub_one, Finset.prod_pair (by decide : (-1 : ℤ) ≠ 0)]
  simp only [coeff_T_neg_one_sub_one, show (0 : ℤ) ≠ -1 by decide, ↓reduceIte, zpow_one,
    zpow_neg_one, div_eq_mul_inv]

/-- Explicit expansion `(T (-1) - 1) ^ 2 = T (-2) - C 2 * T (-1) + 1`. -/
theorem T_neg_one_sub_one_sq_eq :
    (T (-1) - 1 : LaurentPolynomial ℤ) ^ 2 = T (-2) - C 2 * T (-1) + 1 := by
  have h2 : (C (2 : ℤ) : LaurentPolynomial ℤ) = 2 := map_ofNat C 2
  have hsq : (T (-1) : LaurentPolynomial ℤ) ^ 2 = T (-2) := by
    rw [T_pow]
    norm_num
  rw [h2]
  calc
    (T (-1) - 1 : LaurentPolynomial ℤ) ^ 2 = T (-1) ^ 2 - 2 * T (-1) + 1 := by ring
    _ = T (-2) - 2 * T (-1) + 1 := by rw [hsq]

/-- Even absolute automorphy for `(T (-1) - 1) ^ 2` with `D = -2`:
`invert ((T (-1) - 1) ^ 2) = T 2 * (T (-1) - 1) ^ 2`. -/
theorem invert_T_neg_one_sub_one_sq :
    invert ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2) = T 2 * (T (-1) - 1) ^ 2 := by
  rw [map_pow, invert_T_neg_one_sub_one, neg_sq, mul_pow, T_pow]
  norm_num

/-- Evaluating `(T (-1) - 1) ^ 2` at `1` yields `0`. -/
theorem evalOne_T_neg_one_sub_one_sq :
    evalOne ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2) = 0 := by
  rw [map_pow, evalOne_T_neg_one_sub_one, zero_pow (by decide)]

/-- Exact coefficients of `(T (-1) - 1) ^ 2`: `1` at `-2`, `-2` at `-1`, `1` at `0`, and `0`
elsewhere. -/
theorem coeff_T_neg_one_sub_one_sq (k : ℤ) :
    ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff k =
      if k = -2 then 1 else if k = -1 then -2 else if k = 0 then 1 else 0 := by
  rw [T_neg_one_sub_one_sq_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply, coeff_C_mul, T_apply, coeff_one]
  by_cases h2 : k = -2
  · subst h2; decide
  · by_cases h1 : k = -1
    · subst h1; decide
    · by_cases h0 : k = 0
      · subst h0; decide
      · simp [h2, h1, h0, eq_comm]

/-- The support of `(T (-1) - 1) ^ 2` is `{-2, -1, 0}`. -/
theorem support_T_neg_one_sub_one_sq :
    ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff.support = {-2, -1, 0} := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_T_neg_one_sub_one_sq, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h2 h1 h0 <;> omega

/-- Evaluating a finite integer-power product weighted by `(T (-1) - 1) ^ 2` gives
`g (-2) * g 0 / g (-1) ^ 2`. -/
theorem prod_support_T_neg_one_sub_one_sq {G : Type*} [DivisionCommMonoid G] (g : ℤ → G) :
    ∏ k ∈ ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff.support,
      g k ^ ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff k =
      g (-2) * g 0 / g (-1) ^ 2 := by
  rw [support_T_neg_one_sub_one_sq]
  rw [Finset.prod_insert (by decide : (-2 : ℤ) ∉ ({-1, 0} : Finset ℤ))]
  rw [Finset.prod_pair (by decide : (-1 : ℤ) ≠ 0)]
  have hc2 : ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff (-2) = 1 := by
    rw [coeff_T_neg_one_sub_one_sq]; decide
  have hc1 : ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff (-1) = -2 := by
    rw [coeff_T_neg_one_sub_one_sq]; decide
  have hc0 : ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2).coeff 0 = 1 := by
    rw [coeff_T_neg_one_sub_one_sq]; decide
  rw [hc2, hc1, hc0, zpow_one, zpow_one, show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast,
    div_eq_mul_inv, mul_left_comm, mul_comm (g (-1) ^ 2)⁻¹]

end TateMotiveExamples

end Papers.arxiv_2011_08429
