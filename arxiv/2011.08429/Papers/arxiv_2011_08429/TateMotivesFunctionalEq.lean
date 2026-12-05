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

public import Papers.arxiv_2011_08429.AbsoluteAutomorphy
public import Papers.arxiv_2011_08429.SelbergFunctionalEq

/-!
# Functional Equations for Selberg Zeta Functions with Tate Motives (`arXiv:2011.08429v1`)

This module formalizes the Tate-motive twisted Selberg zeta functions `Z_{M(f)}(s)`,
`\zeta_{M(f)}(s)`, and sine factors `S_{M(f)}(s)` of Koyama and Kurokawa, *Functional equations
for Selberg zeta functions with Tate motives* (`arXiv:2011.08429v1`,
<https://arxiv.org/abs/2011.08429>), proving the Introduction's `Z_{M(f)}` / `\zeta_{M(f)}`
functional equations and examples as well as Section 2's odd and even Tate-motive equivalences
(Theorems 2 and 3, equation `(2.1)`, and the `(T 1 - 1) ^ r` example and remark).

## Main declarations

* `Papers.arxiv_2011_08429.simpleSelbergZetaTwist`, `Papers.arxiv_2011_08429.selbergZetaTwist`,
  `Papers.arxiv_2011_08429.selbergSineFactorTwist`: Tate-motive twists `\zeta_{M(f)}(s)`,
  `Z_{M(f)}(s)`, and `S_{M(f)}(s)` for `f : LaurentPolynomial ℤ`, together with `_def` unfoldings
  and explicit evaluations at `1`, `T 1 - 1`, `T (-1) - 1`, `(T (-1) - 1) ^ 2`, and `(T 1 - 1) ^ r`.
* `Papers.arxiv_2011_08429.selbergZetaTwist_functionalEq`,
  `Papers.arxiv_2011_08429.selbergZetaTwist_T_neg_one_sub_one_functionalEq`,
  `Papers.arxiv_2011_08429.selbergSineFactorTwist_T_neg_one_sub_one_sq`,
  `Papers.arxiv_2011_08429.selbergZetaTwist_T_neg_one_sub_one_sq_symm`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_neg_one_sub_one_symm`: the general `Z_{M(f)}`
  functional equation under signed absolute automorphy `invert f = C c * T (-D) * f` (`c = ±1`)
  and its consequences for `f = T (-1) - 1` and `f ^ 2`.
* `Papers.arxiv_2011_08429.two_mul_sin_pi_sub_int_pow_even`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_prod_mul_sin`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_div_eq`: integer-shift invariance of even
  powers of `2 * \sin(\pi s)`, reflected evaluation `\zeta_{M(f)}(D - s)`, and equation `(2.1)`.
* `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_codiscrete_iff_automorphy`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_tfae`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_iff_automorphy`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_self_iff_coeff`: equivalences (globally
  along `Filter.codiscreteWithin Set.univ` and pointwise for `s ∉ ℤ`) between
  `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)`, odd absolute automorphy `invert f = -(T (-D) * f)`,
  and `f.coeff (D - k) = -f.coeff k` for all `k : ℤ`.
* `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_iff_automorphy`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_tfae`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_automorphy`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_coeff`: equivalences
  (globally along `Filter.codiscreteWithin Set.univ` and pointwise for `s ∉ ℤ`) between
  `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ (2 \sin(\pi s)) ^ ((4 - 4g) f(1))`, even absolute
  automorphy `invert f = T (-D) * f`, and `f.coeff (D - k) = f.coeff k` for all `k : ℤ`.
* `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_sub_one_pow_of_odd`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_one_sub_one_symm`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_sub_one_pow_of_even`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_sub_one_pow_zero`,
  `Papers.arxiv_2011_08429.simpleSelbergZetaTwist_T_sub_one_pow_of_even_pos`,
  `Papers.arxiv_2011_08429.genusTwo_tateMotives_witness`,
  `Papers.arxiv_2011_08429.selbergZetaTwist_sq_erratum_counterexample`: odd and even `(T 1 - 1) ^ r`
  specializations, concrete genus-`2` odd/even witnesses, and a genus-`2` counterexample
  witnessing the missing square in the Introduction's `Z_{M(f ^ 2)}(s)` denominator.

## Source correspondence

`arXiv:2011.08429v1` (`main.tex`):

* Introduction definitions and `1`-specialization (ll. 128–140):
  `simpleSelbergZetaTwist`, `simpleSelbergZetaTwist_one`.
* Introduction Theorem and `r = 1` / odd `(x - 1) ^ r` examples (ll. 144–176):
  `simpleSelbergZetaTwist_sub_eq_self_codiscrete_iff_automorphy`,
  `simpleSelbergZetaTwist_sub_eq_self_iff_automorphy`,
  `simpleSelbergZetaTwist_T_sub_one_pow_of_odd`, `simpleSelbergZetaTwist_T_one_sub_one`,
  `simpleSelbergZetaTwist_T_one_sub_one_symm`.
* Introduction `Z_{M(f)}` functional equation and `f(x) = x⁻¹ - 1`, `f(x) ^ 2` examples
  (ll. 179–236): `selbergZetaTwist`, `selbergZetaTwist_one`, `selbergSineFactorTwist`,
  `selbergZetaTwist_functionalEq`, `selbergZetaTwist_T_neg_one_sub_one`,
  `selbergSineFactorTwist_T_neg_one_sub_one`, `selbergZetaTwist_T_neg_one_sub_one_functionalEq`,
  `selbergZetaTwist_T_neg_one_sub_one_sq`, `selbergZetaTwist_T_neg_one_sub_one_sq_eq_simple`,
  `selbergZetaTwist_T_neg_one_sub_one_sq_eq_simpleTwist`,
  `selbergSineFactorTwist_T_neg_one_sub_one_sq`, `selbergZetaTwist_T_neg_one_sub_one_sq_symm`,
  `simpleSelbergZetaTwist_T_neg_one_sub_one_symm`, `selbergZetaTwist_sq_erratum_counterexample`.
* Section 2, equation `(2.1)` (ll. 408–428): `two_mul_sin_pi_sub_int_pow_even`,
  `simpleSelbergZetaTwist_sub_eq_prod_mul_sin`, `simpleSelbergZetaTwist_sub_div_eq`.
* Section 2, Theorem 2 (ll. 378–468): `simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae`,
  `simpleSelbergZetaTwist_sub_eq_self_codiscrete_iff_automorphy`,
  `simpleSelbergZetaTwist_sub_eq_self_tfae`,
  `simpleSelbergZetaTwist_sub_eq_self_iff_automorphy`,
  `simpleSelbergZetaTwist_sub_eq_self_iff_coeff`.
* Section 2, Theorem 3 (ll. 473–530):
  `simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae`,
  `simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_iff_automorphy`,
  `simpleSelbergZetaTwist_sub_eq_inv_mul_sin_tfae`,
  `simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_automorphy`,
  `simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_coeff`.
* Section 2, Example and Remark (ll. 532–557):
  `simpleSelbergZetaTwist_T_sub_one_pow_of_even`,
  `simpleSelbergZetaTwist_T_sub_one_pow_zero`,
  `simpleSelbergZetaTwist_T_sub_one_pow_of_even_pos`,
  `simpleSelbergZetaTwist_T_sub_one_pow`.

## Formalization Notes

* In `arXiv:2011.08429v1` (`main.tex`, Introduction, l. 222), for `f(x) = x⁻¹ - 1`, the preprint
  writes `S_{M(f)}(s) = S_M(s + 1) / S_M(s) = (2 \sin(\pi s))^{4 - 4g}`, whereas
  `S_M(s + 1) / S_M(s)` equals `(2 \sin(\pi s))^{4g - 4}`
  (`selbergSineFactorTwist_T_neg_one_sub_one`). Because `C = -1` in the `Z_{M(f)}` functional
  equation `Z_{M(f)}(D + 1 - s) = Z_{M(f)}(s)^C S_{M(f)}(s)^C` (`selbergZetaTwist_functionalEq`),
  taking the `-1` power flips the exponent back to `4 - 4g`, recovering
  `\zeta_M(-s) = \zeta_M(s)⁻¹ (2 \sin(\pi s))^{4 - 4g}`
  (`selbergZetaTwist_T_neg_one_sub_one_functionalEq`).
* In `arXiv:2011.08429v1` (`main.tex`, Introduction, l. 226), the preprint omits the exponent `2`
  on `Z_M(s + 1)` in the first fraction `Z_M(s + 2) Z_M(s) / Z_M(s + 1)` before equating it to
  `\zeta_M(s + 1) / \zeta_M(s)`. Here `selbergZetaTwist_T_neg_one_sub_one_sq` and
  `selbergZetaTwist_T_neg_one_sub_one_sq_eq_simple` record the exact squared denominator
  `selbergZeta Γ (s + 1) ^ 2`, and `selbergZetaTwist_sq_erratum_counterexample` witnesses the
  discrepancy on a genus-`2` compact hyperbolic surface at `s = 3 / 2`.
-/

public section

open Filter Set Topology
open LaurentPolynomial TauCeti.Fuchsian PaperLib.NumberTheory.SelbergZeta
open scoped MatrixGroups

namespace Papers.arxiv_2011_08429

private lemma not_int_sub {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) (m : ℤ) :
    ∀ k : ℤ, s - (m : ℂ) ≠ (k : ℂ) := fun k hk ↦
  hs (k + m) (by push_cast; linear_combination hk)

private lemma not_int_add_one {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    ∀ k : ℤ, s + 1 ≠ (k : ℂ) := fun k hk ↦
  hs (k - 1) (by push_cast; linear_combination hk)

private lemma two_mul_sin_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    2 * Complex.sin (Real.pi * s) ≠ 0 := by
  refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
  rw [Complex.sin_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hs k (mul_left_cancel₀ hpi (by linear_combination -hk.symm))

private lemma even_four_sub_four_mul (g : ℕ) : Even (4 - 4 * (g : ℤ)) :=
  ⟨2 - 2 * (g : ℤ), by ring⟩

private lemma even_four_mul_sub_four (g : ℕ) : Even (4 * (g : ℤ) - 4) :=
  ⟨2 * (g : ℤ) - 2, by ring⟩

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (e : ι → ℤ) {a : ℂ} (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ e i = a ^ ∑ i ∈ s, e i :=
  Finset.cons_induction (by simp)
    (fun _ _ _ ih ↦ by simp only [Finset.prod_cons, Finset.sum_cons, zpow_add₀ ha, ih]) s

section TwistedZetaDefinitions

/-- The simple Selberg zeta function twisted by an integer Laurent polynomial `f`:
`\zeta_{M(f)}(s) = \prod_k \zeta_M(s - k)^{a(k)}`. -/
@[expose]
noncomputable def simpleSelbergZetaTwist (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ)
    (s : ℂ) : ℂ :=
  ∏ k ∈ f.coeff.support, simpleSelbergZeta Γ (s - (k : ℂ)) ^ f.coeff k

/-- Definitional unfolding of `Papers.arxiv_2011_08429.simpleSelbergZetaTwist`. -/
theorem simpleSelbergZetaTwist_def (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ) (s : ℂ) :
    simpleSelbergZetaTwist Γ f s =
      ∏ k ∈ f.coeff.support, simpleSelbergZeta Γ (s - (k : ℂ)) ^ f.coeff k :=
  rfl

/-- The canonical Selberg zeta function twisted by an integer Laurent polynomial `f`:
`Z_{M(f)}(s) = \prod_k Z_M(s - k)^{a(k)}`. -/
@[expose]
noncomputable def selbergZetaTwist (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ)
    (s : ℂ) : ℂ :=
  ∏ k ∈ f.coeff.support, selbergZeta Γ (s - (k : ℂ)) ^ f.coeff k

/-- Definitional unfolding of `Papers.arxiv_2011_08429.selbergZetaTwist`. -/
theorem selbergZetaTwist_def (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ) (s : ℂ) :
    selbergZetaTwist Γ f s = ∏ k ∈ f.coeff.support, selbergZeta Γ (s - (k : ℂ)) ^ f.coeff k :=
  rfl

/-- The Selberg sine factor twisted by an integer Laurent polynomial `f`:
`S_{M(f)}(s) = \prod_k S_M(s - k)^{a(k)}`. -/
@[expose]
noncomputable def selbergSineFactorTwist (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ)
    (s : ℂ) : ℂ :=
  ∏ k ∈ f.coeff.support, selbergSineFactor Γ (s - (k : ℂ)) ^ f.coeff k

/-- Definitional unfolding of `Papers.arxiv_2011_08429.selbergSineFactorTwist`. -/
theorem selbergSineFactorTwist_def (Γ : Subgroup PSL(2, ℝ)) (f : LaurentPolynomial ℤ) (s : ℂ) :
    selbergSineFactorTwist Γ f s =
      ∏ k ∈ f.coeff.support, selbergSineFactor Γ (s - (k : ℂ)) ^ f.coeff k :=
  rfl

/-- Untwisted specialization `f = 1` for `simpleSelbergZetaTwist`:
`\zeta_{M(1)}(s) = \zeta_M(s)`. -/
@[simp]
theorem simpleSelbergZetaTwist_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    simpleSelbergZetaTwist Γ 1 s = simpleSelbergZeta Γ s := by
  rw [simpleSelbergZetaTwist_def, prod_support_one]
  simp

/-- Untwisted specialization `f = 1` for `selbergZetaTwist`:
`Z_{M(1)}(s) = Z_M(s)`. -/
@[simp]
theorem selbergZetaTwist_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergZetaTwist Γ 1 s = selbergZeta Γ s := by
  rw [selbergZetaTwist_def, prod_support_one]
  simp

/-- Untwisted specialization `f = 1` for `selbergSineFactorTwist`:
`S_{M(1)}(s) = S_M(s)`. -/
@[simp]
theorem selbergSineFactorTwist_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergSineFactorTwist Γ 1 s = selbergSineFactor Γ s := by
  rw [selbergSineFactorTwist_def, prod_support_one]
  simp

/-- Specialization `f = T 1 - 1` for `simpleSelbergZetaTwist`:
`\zeta_{M(T - 1)}(s) = \zeta_M(s - 1) / \zeta_M(s)`. -/
theorem simpleSelbergZetaTwist_T_one_sub_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    simpleSelbergZetaTwist Γ (T 1 - 1) s =
      simpleSelbergZeta Γ (s - 1) / simpleSelbergZeta Γ s := by
  rw [simpleSelbergZetaTwist_def, prod_support_T_one_sub_one]
  simp

/-- Specialization `f = T (-1) - 1` for `simpleSelbergZetaTwist`:
`\zeta_{M(T⁻¹ - 1)}(s) = \zeta_M(s + 1) / \zeta_M(s)`. -/
theorem simpleSelbergZetaTwist_T_neg_one_sub_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    simpleSelbergZetaTwist Γ (T (-1) - 1) s =
      simpleSelbergZeta Γ (s + 1) / simpleSelbergZeta Γ s := by
  rw [simpleSelbergZetaTwist_def, prod_support_T_neg_one_sub_one]
  simp [sub_neg_eq_add]

/-- Specialization `f = T (-1) - 1` for `selbergZetaTwist`:
`Z_{M(T⁻¹ - 1)}(s) = \zeta_M(s)`. -/
theorem selbergZetaTwist_T_neg_one_sub_one (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergZetaTwist Γ (T (-1) - 1) s = simpleSelbergZeta Γ s := by
  rw [selbergZetaTwist_def, prod_support_T_neg_one_sub_one, simpleSelbergZeta_def]
  simp [sub_neg_eq_add]

/-- Specialization `f = T (-1) - 1` for `selbergSineFactorTwist` away from `ℤ`:
`S_{M(T⁻¹ - 1)}(s) = (2 * \sin(\pi s)) ^ (4g - 4)`. -/
theorem selbergSineFactorTwist_T_neg_one_sub_one (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergSineFactorTwist Γ (T (-1) - 1) s =
      (2 * Complex.sin (Real.pi * s)) ^ (4 * (surfaceGenus Γ : ℤ) - 4) := by
  rw [selbergSineFactorTwist_def, prod_support_T_neg_one_sub_one]
  simpa [sub_neg_eq_add] using selbergSineFactor_add_one_div Γ hs

/-- Specialization `f = (T (-1) - 1) ^ 2` for `selbergZetaTwist`:
`Z_{M((T⁻¹ - 1) ^ 2)}(s) = Z_M(s + 2) Z_M(s) / Z_M(s + 1) ^ 2`. -/
theorem selbergZetaTwist_T_neg_one_sub_one_sq (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s =
      selbergZeta Γ (s + 2) * selbergZeta Γ s / selbergZeta Γ (s + 1) ^ 2 := by
  rw [selbergZetaTwist_def, prod_support_T_neg_one_sub_one_sq]
  simp [sub_neg_eq_add]

/-- Expressing `selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s` as `\zeta_M(s + 1) / \zeta_M(s)`
whenever `Z_M(s + 1) ≠ 0`. -/
theorem selbergZetaTwist_T_neg_one_sub_one_sq_eq_simple (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs1 : selbergZeta Γ (s + 1) ≠ 0) :
    selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s =
      simpleSelbergZeta Γ (s + 1) / simpleSelbergZeta Γ s := by
  rw [selbergZetaTwist_T_neg_one_sub_one_sq, simpleSelbergZeta_def, simpleSelbergZeta_def,
    show s + 1 + 1 = s + 2 by ring]
  by_cases hs0 : selbergZeta Γ s = 0
  · simp [hs0]
  · field_simp [hs1, hs0]

/-- Expressing `selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s` as `\zeta_{M(T⁻¹ - 1)}(s)`
whenever `Z_M(s + 1) ≠ 0`. -/
theorem selbergZetaTwist_T_neg_one_sub_one_sq_eq_simpleTwist (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs1 : selbergZeta Γ (s + 1) ≠ 0) :
    selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s = simpleSelbergZetaTwist Γ (T (-1) - 1) s := by
  rw [selbergZetaTwist_T_neg_one_sub_one_sq_eq_simple Γ hs1,
    simpleSelbergZetaTwist_T_neg_one_sub_one]

/-- Explicit binomial product expansion for `simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) s`:
`\prod_{k=0}^r \zeta_M(s - k)^{(-1)^{r - k} \binom{r}{k}}`. -/
theorem simpleSelbergZetaTwist_T_sub_one_pow (Γ : Subgroup PSL(2, ℝ)) (r : ℕ) (s : ℂ) :
    simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) s =
      ∏ k ∈ Finset.range (r + 1),
        simpleSelbergZeta Γ (s - (k : ℂ)) ^ ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) := by
  rw [simpleSelbergZetaTwist_def,
    prod_support_T_sub_one_pow (G := ℂ) r (fun k ↦ simpleSelbergZeta Γ (s - (k : ℂ)))]
  simp only [Int.cast_natCast]

end TwistedZetaDefinitions

section GeneralFunctionalEquation

/-- Shifting `s` by any integer `k : ℤ` leaves any even integer power `(2 * \sin(\pi s)) ^ m`
invariant. -/
theorem two_mul_sin_pi_sub_int_pow_even {s : ℂ} (k : ℤ) (m : ℤ) (hm : Even m) :
    (2 * Complex.sin (Real.pi * (s - (k : ℂ)))) ^ m = (2 * Complex.sin (Real.pi * s)) ^ m := by
  set q := k / 2
  have hdiv : k = 2 * q + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hk | hk
  · have hk2 : k = 2 * q := by omega
    have harg : (Real.pi : ℂ) * (s - (k : ℂ)) =
        (Real.pi : ℂ) * s - (q : ℂ) * (2 * (Real.pi : ℂ)) := by
      rw [hk2]
      push_cast
      ring
    rw [harg, Complex.sin_sub_int_mul_two_pi]
  · have hk2 : k = 2 * q + 1 := by omega
    have harg : (Real.pi : ℂ) * (s - (k : ℂ)) =
        ((Real.pi : ℂ) * s - (Real.pi : ℂ)) - (q : ℂ) * (2 * (Real.pi : ℂ)) := by
      rw [hk2]
      push_cast
      ring
    rw [harg, Complex.sin_sub_int_mul_two_pi, Complex.sin_sub_pi, mul_neg, hm.neg_zpow]

/-- Functional equation of `selbergZetaTwist` under signed absolute automorphy
`invert f = C c * T (-D) * f` with `c = ±1`:
`Z_{M(f)}(D + 1 - s) = Z_{M(f)}(s) ^ c * S_{M(f)}(s) ^ c` for every `s ∉ ℤ`. -/
theorem selbergZetaTwist_functionalEq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {f : LaurentPolynomial ℤ} {c D : ℤ} (hc : c = 1 ∨ c = -1)
    (hf : invert f = C c * T (-D) * f) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergZetaTwist Γ f ((D : ℂ) + 1 - s) =
      selbergZetaTwist Γ f s ^ c * selbergSineFactorTwist Γ f s ^ c := by
  have hcoeff : ∀ k : ℤ, f.coeff (D - k) = c * f.coeff k :=
    (invert_eq_C_mul_T_neg_mul_iff_coeff f c D).mp hf
  have hsupp : (T D * invert f).coeff.support = f.coeff.support := by
    ext k
    simp only [Finsupp.mem_support_iff, coeff_T_mul_invert, hcoeff k]
    rcases hc with rfl | rfl <;> simp
  have hLHS : selbergZetaTwist Γ f ((D : ℂ) + 1 - s) =
      ∏ k ∈ f.coeff.support,
        (selbergZeta Γ (s - (k : ℂ)) * selbergSineFactor Γ (s - (k : ℂ))) ^ (c * f.coeff k) := by
    rw [selbergZetaTwist_def]
    calc ∏ k ∈ f.coeff.support, selbergZeta Γ ((D : ℂ) + 1 - s - (k : ℂ)) ^ f.coeff k
        = ∏ k ∈ f.coeff.support, selbergZeta Γ (1 - (s - ((D - k : ℤ) : ℂ))) ^ f.coeff k :=
          Finset.prod_congr rfl fun k _ ↦ by congr 2; push_cast; ring
      _ = ∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
            selbergZeta Γ (1 - (s - (k : ℂ))) ^ f.coeff (D - k) :=
          prod_zpow_coeff_sub_eq (G := ℂ) f D (fun k ↦ selbergZeta Γ (1 - (s - (k : ℂ))))
      _ = ∏ k ∈ f.coeff.support,
            (selbergZeta Γ (s - (k : ℂ)) * selbergSineFactor Γ (s - (k : ℂ))) ^
              (c * f.coeff k) := by
          rw [hsupp]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [selbergZeta_one_sub_eq_mul_selbergSineFactor Γ (not_int_sub hs k), hcoeff k]
  rw [hLHS, selbergZetaTwist_def, selbergSineFactorTwist_def]
  have hprod_split :
      (∏ k ∈ f.coeff.support,
        (selbergZeta Γ (s - (k : ℂ)) * selbergSineFactor Γ (s - (k : ℂ))) ^ (c * f.coeff k)) =
      (∏ k ∈ f.coeff.support, (selbergZeta Γ (s - (k : ℂ)) ^ f.coeff k) ^ c) *
        (∏ k ∈ f.coeff.support, (selbergSineFactor Γ (s - (k : ℂ)) ^ f.coeff k) ^ c) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [mul_zpow, mul_comm c (f.coeff k), zpow_mul, zpow_mul]
  rw [hprod_split, Finset.prod_zpow, Finset.prod_zpow]

/-- Applying `selbergZetaTwist_functionalEq` to `f = T (-1) - 1` (`c = -1`, `D = -1`) recovers the
functional equation `\zeta_M(-s) = \zeta_M(s)⁻¹ * (2 * \sin(\pi s)) ^ (4 - 4g)` for `s ∉ ℤ`. -/
theorem selbergZetaTwist_T_neg_one_sub_one_functionalEq (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergZetaTwist Γ (T (-1) - 1) (-s) =
      (selbergZetaTwist Γ (T (-1) - 1) s)⁻¹ *
        (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have hf : invert (T (-1) - 1 : LaurentPolynomial ℤ) =
      C (-1) * T (-(-1 : ℤ)) * (T (-1) - 1) := by
    rw [invert_T_neg_one_sub_one]
    simp only [map_neg, map_one, neg_neg, neg_mul, one_mul]
  have hfe := selbergZetaTwist_functionalEq Γ (Or.inr rfl) hf hs
  rw [show ((-1 : ℤ) : ℂ) + 1 - s = -s by push_cast; ring,
    zpow_neg_one, selbergSineFactorTwist_T_neg_one_sub_one Γ hs,
    zpow_neg_one, ← zpow_neg, neg_sub] at hfe
  exact hfe

/-- The twisted Selberg sine factor for `(T (-1) - 1) ^ 2` is identically `1` away from `ℤ`:
`S_{M((T⁻¹ - 1) ^ 2)}(s) = 1`. -/
theorem selbergSineFactorTwist_T_neg_one_sub_one_sq (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergSineFactorTwist Γ ((T (-1) - 1) ^ 2) s = 1 := by
  rw [selbergSineFactorTwist_def, prod_support_T_neg_one_sub_one_sq]
  simp only [sub_neg_eq_add, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero]
  have hs1 : selbergSineFactor Γ (s + 1) ≠ 0 := selbergSineFactor_ne_zero (not_int_add_one hs)
  have hsplit : selbergSineFactor Γ (s + 2) * selbergSineFactor Γ s /
        selbergSineFactor Γ (s + 1) ^ 2 =
      (selbergSineFactor Γ (s + 2) / selbergSineFactor Γ (s + 1)) *
        (selbergSineFactor Γ s / selbergSineFactor Γ (s + 1)) := by
    field_simp [hs1]
  rw [hsplit, show s + 2 = (s + 1) + 1 by ring,
    selbergSineFactor_add_one_div Γ (not_int_add_one hs),
    selbergSineFactor_div_add_one Γ hs]
  have hsin : (2 * Complex.sin (Real.pi * (s + 1))) ^ (4 * (surfaceGenus Γ : ℤ) - 4) =
      (2 * Complex.sin (Real.pi * s)) ^ (4 * (surfaceGenus Γ : ℤ) - 4) := by
    simpa only [sub_neg_eq_add, Int.cast_neg, Int.cast_one] using
      two_mul_sin_pi_sub_int_pow_even (-1) (4 * (surfaceGenus Γ : ℤ) - 4)
        (even_four_mul_sub_four (surfaceGenus Γ))
  rw [hsin, ← zpow_add₀ (two_mul_sin_ne_zero hs)]
  simp

/-- Functional symmetry for `f² = (T (-1) - 1) ^ 2` (`c = 1`, `D = -2`):
`Z_{M((T⁻¹ - 1) ^ 2)}(-1 - s) = Z_{M((T⁻¹ - 1) ^ 2)}(s)` for every `s ∉ ℤ`. -/
theorem selbergZetaTwist_T_neg_one_sub_one_sq_symm (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergZetaTwist Γ ((T (-1) - 1) ^ 2) (-1 - s) =
      selbergZetaTwist Γ ((T (-1) - 1) ^ 2) s := by
  have hf : invert ((T (-1) - 1 : LaurentPolynomial ℤ) ^ 2) =
      C 1 * T (-(-2 : ℤ)) * (T (-1) - 1) ^ 2 := by
    rw [invert_T_neg_one_sub_one_sq]
    simp only [map_one, neg_neg, one_mul]
  have hfe := selbergZetaTwist_functionalEq Γ (Or.inl rfl) hf hs
  rw [show ((-2 : ℤ) : ℂ) + 1 - s = -1 - s by push_cast; ring,
    zpow_one, zpow_one, selbergSineFactorTwist_T_neg_one_sub_one_sq Γ hs, mul_one] at hfe
  exact hfe

/-- Functional symmetry for `f = T (-1) - 1`:
`\zeta_{M(T⁻¹ - 1)}(-1 - s) = \zeta_{M(T⁻¹ - 1)}(s)` for every `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_T_neg_one_sub_one_symm (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ (T (-1) - 1) (-1 - s) =
      simpleSelbergZetaTwist Γ (T (-1) - 1) s := by
  have hs1 : ∀ k : ℤ, s + 1 ≠ (k : ℂ) := not_int_add_one hs
  rw [simpleSelbergZetaTwist_T_neg_one_sub_one, simpleSelbergZetaTwist_T_neg_one_sub_one,
    show (-1 - s : ℂ) + 1 = -s by ring, show (-1 - s : ℂ) = -(s + 1) by ring,
    simpleSelbergZeta_neg Γ hs, simpleSelbergZeta_neg Γ hs1]
  have hsin : (2 * Complex.sin (Real.pi * (s + 1))) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) =
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
    simpa only [sub_neg_eq_add, Int.cast_neg, Int.cast_one] using
      two_mul_sin_pi_sub_int_pow_even (-1) (4 - 4 * (surfaceGenus Γ : ℤ))
        (even_four_sub_four_mul (surfaceGenus Γ))
  have hsin_ne : (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (two_mul_sin_ne_zero hs)
  rw [hsin, mul_div_mul_right _ _ hsin_ne, div_inv_eq_mul, inv_mul_eq_div]

end GeneralFunctionalEquation

section RatioIdentities

/-- Reflected evaluation of `simpleSelbergZetaTwist Γ f` at `D - s` for any
`f : LaurentPolynomial ℤ` and `D : ℤ`:
`\zeta_{M(f)}(D - s) = (\prod_k \zeta_M(s - k)^{-a(D - k)}) (2 \sin(\pi s))^{(4 - 4g) f(1)}`
for every `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_prod_mul_sin (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
      (∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
        simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k))) *
        (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) := by
  have hLHS : simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
      ∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
        (simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k)) *
          (2 * Complex.sin (Real.pi * s)) ^
            ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.coeff (D - k))) := by
    rw [simpleSelbergZetaTwist_def]
    calc ∏ k ∈ f.coeff.support, simpleSelbergZeta Γ ((D : ℂ) - s - (k : ℂ)) ^ f.coeff k
        = ∏ k ∈ f.coeff.support,
            simpleSelbergZeta Γ (-(s - ((D - k : ℤ) : ℂ))) ^ f.coeff k :=
          Finset.prod_congr rfl fun k _ ↦ by congr 2; push_cast; ring
      _ = ∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
            simpleSelbergZeta Γ (-(s - (k : ℂ))) ^ f.coeff (D - k) :=
          prod_zpow_coeff_sub_eq (G := ℂ) f D (fun k ↦ simpleSelbergZeta Γ (-(s - (k : ℂ))))
      _ = ∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
            (simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k)) *
              (2 * Complex.sin (Real.pi * s)) ^
                ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.coeff (D - k))) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [simpleSelbergZeta_neg Γ (not_int_sub hs k), mul_zpow, inv_zpow, ← zpow_neg,
            ← zpow_mul,
            two_mul_sin_pi_sub_int_pow_even k ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.coeff (D - k))
              ((even_four_sub_four_mul (surfaceGenus Γ)).mul_right _)]
  rw [hLHS, Finset.prod_mul_distrib]
  congr 1
  rw [prod_zpow_eq_zpow_sum _ _ (two_mul_sin_ne_zero hs), ← Finset.mul_sum,
    ← evalOne_eq_sum_coeff_sub]

/-- Quotient ratio identity: for any `f : LaurentPolynomial ℤ`, `D : ℤ`, and `s ∉ ℤ` at which
`\zeta_M(s - k) ≠ 0` for all `k : ℤ`, `\zeta_{M(f)}(D - s) / \zeta_{M(f)}(s)` equals
`(\prod_k \zeta_M(s - k)^{-a(D - k) - a(k)}) * (2 \sin(\pi s))^{(4 - 4g) f(1)}`. -/
theorem simpleSelbergZetaTwist_sub_div_eq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (f : LaurentPolynomial ℤ) (D : ℤ) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ))
    (hf : ∀ k : ℤ, simpleSelbergZeta Γ (s - (k : ℂ)) ≠ 0) :
    simpleSelbergZetaTwist Γ f ((D : ℂ) - s) / simpleSelbergZetaTwist Γ f s =
      (∏ k ∈ (T D * invert f + f : LaurentPolynomial ℤ).coeff.support,
        simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k) - f.coeff k)) *
        (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) := by
  classical
  let S : Finset ℤ := (T D * invert f).coeff.support ∪ f.coeff.support
  have hsub_add : (T D * invert f + f).coeff.support ⊆ S := by
    intro k hk
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hk
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hnone
    push Not at hnone
    exact hk (by rw [hnone.1, hnone.2, add_zero])
  have hprod1 : (∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
        simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k))) =
      ∏ k ∈ S, simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k)) :=
    Finset.prod_subset Finset.subset_union_left fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff, coeff_T_mul_invert] at hk
      rw [hk, neg_zero, zpow_zero]
  have hprod2 : simpleSelbergZetaTwist Γ f s =
      ∏ k ∈ S, simpleSelbergZeta Γ (s - (k : ℂ)) ^ f.coeff k := by
    rw [simpleSelbergZetaTwist_def]
    exact prod_zpow_coeff_of_support_subset Finset.subset_union_right
      (fun k ↦ simpleSelbergZeta Γ (s - (k : ℂ)))
  have hprod3 : (∏ k ∈ (T D * invert f + f : LaurentPolynomial ℤ).coeff.support,
        simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k) - f.coeff k)) =
      ∏ k ∈ S, simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k) - f.coeff k) :=
    Finset.prod_subset hsub_add fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_T_mul_invert] at hk
      rw [show -f.coeff (D - k) - f.coeff k = -(f.coeff (D - k) + f.coeff k) by ring, hk, neg_zero,
        zpow_zero]
  rw [simpleSelbergZetaTwist_sub_eq_prod_mul_sin Γ f D hs, hprod1, hprod2, hprod3,
    mul_div_right_comm, ← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ (zpow_sub₀ (hf k) (-f.coeff (D - k)) (f.coeff k)).symm

end RatioIdentities

section MeromorphicOrderHelpers

private lemma meromorphicAt_simpleSelbergZeta_sub (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (k : ℤ) (x : ℂ) :
    MeromorphicAt (fun s : ℂ ↦ simpleSelbergZeta Γ (s - (k : ℂ))) x := by
  have heq : (fun s : ℂ ↦ simpleSelbergZeta Γ (s - (k : ℂ))) =
      simpleSelbergZeta Γ ∘ (fun s : ℂ ↦ s - (k : ℂ)) := rfl
  rw [heq]
  exact MeromorphicAt.comp_analyticAt (f := simpleSelbergZeta Γ) (g := fun s : ℂ ↦ s - (k : ℂ))
    (meromorphic_simpleSelbergZeta Γ (x - (k : ℂ))) (analyticAt_id.sub analyticAt_const)

private lemma meromorphicOrderAt_simpleSelbergZeta_sub (Γ : Subgroup PSL(2, ℝ)) (k x : ℤ) :
    meromorphicOrderAt (fun s : ℂ ↦ simpleSelbergZeta Γ (s - (k : ℂ))) (x : ℂ) =
      meromorphicOrderAt (simpleSelbergZeta Γ) ((x - k : ℤ) : ℂ) := by
  simpa only [Int.cast_sub] using
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt
      (f := simpleSelbergZeta Γ) (c := (k : ℂ)) (x := (x : ℂ))

private lemma meromorphicOrderAt_simpleSelbergZeta_sub_lt (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {k x : ℤ} (hk : k + 1 < x) :
    meromorphicOrderAt (fun s : ℂ ↦ simpleSelbergZeta Γ (s - (k : ℂ))) (x : ℂ) = (0 : ℤ) := by
  rw [meromorphicOrderAt_simpleSelbergZeta_sub]
  exact meromorphicOrderAt_simpleSelbergZeta_of_one_lt_re Γ
    (by simp only [Complex.intCast_re]; exact_mod_cast (by omega : (1 : ℤ) < x - k))

private lemma meromorphicOrderAt_simpleSelbergZeta_sub_pred (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (x : ℤ) :
    meromorphicOrderAt (fun s : ℂ ↦ simpleSelbergZeta Γ (s - ((x - 1 : ℤ) : ℂ))) (x : ℂ) =
      (-1 : ℤ) := by
  rw [meromorphicOrderAt_simpleSelbergZeta_sub, show x - (x - 1) = (1 : ℤ) by ring, Int.cast_one]
  exact meromorphicOrderAt_simpleSelbergZeta_one Γ

private lemma meromorphicOrderAt_two_mul_sin_pi (N : ℤ) :
    meromorphicOrderAt (fun s : ℂ ↦ 2 * Complex.sin (Real.pi * s)) (N : ℂ) = (1 : ℤ) := by
  let g : ℂ → ℂ := fun s ↦ 2 * Complex.sin (Real.pi * s)
  have hg_an : AnalyticAt ℂ g (N : ℂ) :=
    (((Complex.differentiable_sin.comp
      (differentiable_const _ |>.mul differentiable_id)).const_mul 2).analyticAt (N : ℂ))
  have hg_zero : g (N : ℂ) = 0 := by
    simp [g, mul_comm (Real.pi : ℂ) (N : ℂ), Complex.sin_int_mul_pi]
  have hlin : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s) (Real.pi : ℂ) (N : ℂ) := by
    simpa using (hasDerivAt_id (N : ℂ)).const_mul (Real.pi : ℂ)
  have hg_deriv : HasDerivAt g (2 * (Complex.cos ((Real.pi : ℂ) * (N : ℂ)) * (Real.pi : ℂ)))
      (N : ℂ) :=
    ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * (N : ℂ))).comp (N : ℂ) hlin).const_mul 2
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (N : ℂ)) ≠ 0 := fun h0 ↦ by
    have h1 := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (N : ℂ))
    rw [mul_comm (Real.pi : ℂ) (N : ℂ), Complex.sin_int_mul_pi, mul_comm (N : ℂ) (Real.pi : ℂ),
      h0] at h1
    norm_num at h1
  have hg_deriv_ne : deriv g (N : ℂ) ≠ 0 := by
    rw [hg_deriv.deriv]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hcos_ne (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [hg_an.meromorphicOrderAt_eq, hg_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg_zero
    hg_deriv_ne]
  rfl

private lemma meromorphicOrderAt_simpleSelbergZetaTwist_eq_sum (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {g : LaurentPolynomial ℤ} {S : Finset ℤ}
    (hS : g.coeff.support ⊆ S) (x : ℤ) :
    meromorphicOrderAt (simpleSelbergZetaTwist Γ g) (x : ℂ) =
      ((∑ k ∈ S, g.coeff k *
        (meromorphicOrderAt (simpleSelbergZeta Γ) ((x - k : ℤ) : ℂ)).untop₀ : ℤ) : WithTop ℤ) := by
  have heq : simpleSelbergZetaTwist Γ g =
      fun s : ℂ ↦ ∏ k ∈ S, (fun z : ℂ ↦ simpleSelbergZeta Γ (z - (k : ℂ)) ^ g.coeff k) s := by
    funext s
    rw [simpleSelbergZetaTwist_def]
    exact prod_zpow_coeff_of_support_subset hS (fun k ↦ simpleSelbergZeta Γ (s - (k : ℂ)))
  have hm : ∀ k ∈ S, MeromorphicAt
      (fun z : ℂ ↦ simpleSelbergZeta Γ (z - (k : ℂ)) ^ g.coeff k) (x : ℂ) := fun k _ ↦
    (meromorphicAt_simpleSelbergZeta_sub Γ k (x : ℂ)).zpow (g.coeff k)
  rw [heq, meromorphicOrderAt_fun_prod hm]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk := meromorphicAt_simpleSelbergZeta_sub Γ k (x : ℂ)
  rw [show (fun z : ℂ ↦ simpleSelbergZeta Γ (z - (k : ℂ)) ^ g.coeff k) =
      (fun z : ℂ ↦ simpleSelbergZeta Γ (z - (k : ℂ))) ^ g.coeff k from rfl,
    meromorphicOrderAt_zpow hzk, meromorphicOrderAt_simpleSelbergZeta_sub Γ k x]
  have hnt : meromorphicOrderAt (simpleSelbergZeta Γ) ((x - k : ℤ) : ℂ) ≠ ⊤ :=
    meromorphicOrderAt_simpleSelbergZeta_ne_top Γ ((x - k : ℤ) : ℂ)
  rw [← WithTop.coe_untop₀_of_ne_top hnt]
  push_cast
  rfl

private lemma meromorphicOrderAt_simpleSelbergZetaTwist_of_forall_lt (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (g : LaurentPolynomial ℤ) {N : ℤ}
    (hN : ∀ k ∈ g.coeff.support, k + 1 < N) :
    meromorphicOrderAt (simpleSelbergZetaTwist Γ g) (N : ℂ) = (0 : ℤ) := by
  rw [meromorphicOrderAt_simpleSelbergZetaTwist_eq_sum Γ Subset.rfl N]
  rw [Finset.sum_eq_zero fun k hk ↦ ?_]
  have hord := meromorphicOrderAt_simpleSelbergZeta_sub_lt Γ (hN k hk)
  rw [meromorphicOrderAt_simpleSelbergZeta_sub] at hord
  rw [hord]
  simp

private lemma meromorphicAt_simpleSelbergZetaTwist (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (g : LaurentPolynomial ℤ) (x : ℂ) :
    MeromorphicAt (simpleSelbergZetaTwist Γ g) x := by
  have heq : simpleSelbergZetaTwist Γ g =
      fun s : ℂ ↦ ∏ k ∈ g.coeff.support,
        (fun z : ℂ ↦ simpleSelbergZeta Γ (z - (k : ℂ)) ^ g.coeff k) s :=
    funext (simpleSelbergZetaTwist_def Γ g)
  rw [heq]
  exact MeromorphicAt.fun_prod fun k _ ↦ (meromorphicAt_simpleSelbergZeta_sub Γ k x).zpow _

private lemma eq_of_simpleSelbergZetaTwist_eventuallyEq_codiscrete (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {p q : LaurentPolynomial ℤ}
    (hpq : simpleSelbergZetaTwist Γ p =ᶠ[Filter.codiscreteWithin Set.univ]
      simpleSelbergZetaTwist Γ q) :
    p = q := by
  classical
  by_contra hne
  let S : Finset ℤ := p.coeff.support ∪ q.coeff.support
  let D_supp : Finset ℤ := {k ∈ S | p.coeff k ≠ q.coeff k}
  have hmemS : ∀ {k : ℤ}, p.coeff k ≠ q.coeff k → k ∈ S := fun {k} hck ↦ by
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hnone
    push Not at hnone
    exact hck (hnone.1.trans hnone.2.symm)
  have hD_ne : D_supp.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hne
    ext k
    by_contra hck
    have hkD : k ∈ D_supp := Finset.mem_filter.mpr ⟨hmemS hck, hck⟩
    rw [h_empty] at hkD
    exact Finset.notMem_empty k hkD
  let K : ℤ := D_supp.max' hD_ne
  have hK_mem : K ∈ D_supp := Finset.max'_mem D_supp hD_ne
  have hK_S : K ∈ S := (Finset.mem_filter.mp hK_mem).1
  have hK_ne : p.coeff K ≠ q.coeff K := (Finset.mem_filter.mp hK_mem).2
  have hgt : ∀ k : ℤ, K < k → p.coeff k = q.coeff k := fun k hk ↦ by
    by_contra hck
    have hle : k ≤ K := Finset.le_max' D_supp k (Finset.mem_filter.mpr ⟨hmemS hck, hck⟩)
    omega
  have hev : simpleSelbergZetaTwist Γ p =ᶠ[𝓝[≠] ((K + 1 : ℤ) : ℂ)]
      simpleSelbergZetaTwist Γ q :=
    hpq.filter_mono (nhdsNE_le_codiscrete ((K + 1 : ℤ) : ℂ))
  have hord := meromorphicOrderAt_congr hev
  rw [meromorphicOrderAt_simpleSelbergZetaTwist_eq_sum Γ (S := S) Finset.subset_union_left (K + 1),
    meromorphicOrderAt_simpleSelbergZetaTwist_eq_sum Γ (S := S) Finset.subset_union_right (K + 1)]
    at hord
  have hdiff : ∑ k ∈ S, (p.coeff k - q.coeff k) *
      (meromorphicOrderAt (simpleSelbergZeta Γ) (((K + 1) - k : ℤ) : ℂ)).untop₀ = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact WithTop.coe_inj.mp hord
  have hsingle : ∑ k ∈ S, (p.coeff k - q.coeff k) *
        (meromorphicOrderAt (simpleSelbergZeta Γ) (((K + 1) - k : ℤ) : ℂ)).untop₀ =
      (p.coeff K - q.coeff K) * (-1) := by
    rw [Finset.sum_eq_single K]
    · have h1 := meromorphicOrderAt_simpleSelbergZeta_sub_pred Γ (K + 1)
      rw [meromorphicOrderAt_simpleSelbergZeta_sub, add_sub_cancel_right] at h1
      rw [h1]
      rfl
    · intro k _ hkK
      rcases lt_trichotomy k K with hlt | rfl | hgt_k
      · have h0 := meromorphicOrderAt_simpleSelbergZeta_sub_lt Γ (k := k) (x := K + 1) (by omega)
        rw [meromorphicOrderAt_simpleSelbergZeta_sub] at h0
        rw [h0]
        simp
      · exact absurd rfl hkK
      · rw [hgt k hgt_k, sub_self, zero_mul]
    · exact fun hnot ↦ absurd hK_S hnot
  rw [hsingle] at hdiff
  exact hK_ne (by omega)

end MeromorphicOrderHelpers

section OddAndEvenTheorems

private lemma simpleSelbergZetaTwist_sub_eq_self_of_coeff (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {f : LaurentPolynomial ℤ} {D : ℤ}
    (hcoeff : ∀ k : ℤ, f.coeff (D - k) = -f.coeff k) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ f ((D : ℂ) - s) = simpleSelbergZetaTwist Γ f s := by
  have heval : f.evalOne = 0 := evalOne_eq_zero_of_coeff_sub_eq_neg hcoeff
  have hsupp : (T D * invert f).coeff.support = f.coeff.support := by
    ext k
    simp only [Finsupp.mem_support_iff, coeff_T_mul_invert, hcoeff k, neg_ne_zero]
  rw [simpleSelbergZetaTwist_sub_eq_prod_mul_sin Γ f D hs, heval, mul_zero, zpow_zero, mul_one,
    simpleSelbergZetaTwist_def, hsupp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hcoeff k, neg_neg]

/-- Global meromorphic three-way equivalence for odd Tate motives: for any cocompact torsion-free
`Γ ≤ PSL(2, ℝ)`, `f : LaurentPolynomial ℤ`, and `D : ℤ`, the following are equivalent:
1. `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)` along `Filter.codiscreteWithin Set.univ`;
2. `invert f = -(T (-D) * f)`;
3. `f.coeff (D - k) = -f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    List.TFAE
      [(fun s : ℂ ↦ simpleSelbergZetaTwist Γ f ((D : ℂ) - s)) =ᶠ[Filter.codiscreteWithin Set.univ]
          simpleSelbergZetaTwist Γ f,
       invert f = -(T (-D) * f),
       ∀ k : ℤ, f.coeff (D - k) = -f.coeff k] := by
  tfae_have 2 ↔ 3 := invert_eq_neg_T_neg_mul_iff_coeff f D
  tfae_have 3 → 1 := fun hcoeff ↦
    Filter.eventually_of_mem compl_int_mem_codiscreteWithin fun _ hs ↦
      simpleSelbergZetaTwist_sub_eq_self_of_coeff Γ hcoeff hs
  tfae_have 1 → 3 := by
    intro hsymm
    let S : Finset ℤ := f.coeff.support ∪ (T D * invert f).coeff.support
    let N : ℤ := if hS : S.Nonempty then S.max' hS + 2 else 2
    have hN_S : ∀ k ∈ S, k + 1 < N := fun k hkS ↦ by
      dsimp only [N]
      split_ifs with hS
      · have hle := Finset.le_max' S k hkS
        omega
      · exact absurd ⟨k, hkS⟩ hS
    have hN_f : ∀ k ∈ f.coeff.support, k + 1 < N := fun k hk ↦
      hN_S k (Finset.mem_union_left _ hk)
    have hN_inv : ∀ k ∈ (-(T D * invert f)).coeff.support, k + 1 < N := fun k hk ↦ by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        neg_ne_zero] at hk
      exact hN_S k (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hk))
    have hrel_neg : simpleSelbergZetaTwist Γ f =ᶠ[Filter.codiscreteWithin Set.univ]
        fun s : ℂ ↦ simpleSelbergZetaTwist Γ (-(T D * invert f)) s *
          (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) := by
      filter_upwards [hsymm, compl_int_mem_codiscreteWithin] with s hs_eq hs
      rw [← hs_eq, simpleSelbergZetaTwist_sub_eq_prod_mul_sin Γ f D hs]
      congr 1
      rw [simpleSelbergZetaTwist_def]
      have hsupp_neg : (-(T D * invert f)).coeff.support = (T D * invert f).coeff.support := by
        ext k
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
          neg_ne_zero]
      rw [hsupp_neg]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_T_mul_invert]
    have hev : simpleSelbergZetaTwist Γ f =ᶠ[𝓝[≠] (N : ℂ)]
        fun s : ℂ ↦ simpleSelbergZetaTwist Γ (-(T D * invert f)) s *
          (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) :=
      hrel_neg.filter_mono (nhdsNE_le_codiscrete (N : ℂ))
    have hord := meromorphicOrderAt_congr hev
    have hm_sin : MeromorphicAt (fun s : ℂ ↦ 2 * Complex.sin (Real.pi * s)) (N : ℂ) :=
      (((Complex.differentiable_sin.comp
        (differentiable_const _ |>.mul differentiable_id)).const_mul 2).analyticAt
          (N : ℂ)).meromorphicAt
    rw [show (fun s : ℂ ↦ simpleSelbergZetaTwist Γ (-(T D * invert f)) s *
          (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne)) =
        simpleSelbergZetaTwist Γ (-(T D * invert f)) *
          ((fun s : ℂ ↦ 2 * Complex.sin (Real.pi * s)) ^
            ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne)) from rfl,
      meromorphicOrderAt_mul (meromorphicAt_simpleSelbergZetaTwist Γ (-(T D * invert f)) (N : ℂ))
        (hm_sin.zpow _),
      meromorphicOrderAt_simpleSelbergZetaTwist_of_forall_lt Γ f hN_f,
      meromorphicOrderAt_simpleSelbergZetaTwist_of_forall_lt Γ (-(T D * invert f)) hN_inv,
      meromorphicOrderAt_zpow hm_sin, meromorphicOrderAt_two_mul_sin_pi N] at hord
    have heval_eq : (0 : ℤ) = (4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne := by
      simp only [WithTop.coe_zero, WithTop.coe_one, zero_add, mul_one] at hord
      exact WithTop.coe_inj.mp (by simpa only [WithTop.coe_zero] using hord)
    have hg2 : 2 ≤ surfaceGenus Γ := two_le_surfaceGenus Γ
    have heval : f.evalOne = 0 :=
      (mul_eq_zero.mp heval_eq.symm).resolve_left (by omega)
    have hpoly : f = -(T D * invert f) :=
      eq_of_simpleSelbergZetaTwist_eventuallyEq_codiscrete Γ <| by
        filter_upwards [hrel_neg] with s hs_eq
        simpa only [heval, mul_zero, zpow_zero, mul_one] using hs_eq
    intro k
    have hk := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) hpoly
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_T_mul_invert] at hk
    omega
  tfae_finish

/-- Global meromorphic equivalence between `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)` along
`Filter.codiscreteWithin Set.univ` and odd absolute automorphy `invert f = -(T (-D) * f)`. -/
theorem simpleSelbergZetaTwist_sub_eq_self_codiscrete_iff_automorphy (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    ((fun s : ℂ ↦ simpleSelbergZetaTwist Γ f ((D : ℂ) - s)) =ᶠ[Filter.codiscreteWithin Set.univ]
        simpleSelbergZetaTwist Γ f) ↔
      invert f = -(T (-D) * f) :=
  (simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae Γ f D).out 1 2

/-- Three-way equivalence for odd Tate motives: for any `Γ` cocompact torsion-free,
`f : LaurentPolynomial ℤ`, and `D : ℤ`, the following are equivalent:
1. `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)` for all `s ∉ ℤ`;
2. `invert f = -(T (-D) * f)`;
3. `f.coeff (D - k) = -f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_self_tfae (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    List.TFAE
      [∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
          simpleSelbergZetaTwist Γ f ((D : ℂ) - s) = simpleSelbergZetaTwist Γ f s,
       invert f = -(T (-D) * f),
       ∀ k : ℤ, f.coeff (D - k) = -f.coeff k] := by
  tfae_have 2 ↔ 3 := invert_eq_neg_T_neg_mul_iff_coeff f D
  tfae_have 3 → 1 := fun hcoeff _ hs ↦ simpleSelbergZetaTwist_sub_eq_self_of_coeff Γ hcoeff hs
  tfae_have 1 → 3 := fun hsymm ↦
    ((simpleSelbergZetaTwist_sub_eq_self_codiscrete_tfae Γ f D).out 1 3).mp
      (Filter.eventually_of_mem compl_int_mem_codiscreteWithin hsymm)
  tfae_finish

/-- Equivalence between `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)` for all `s ∉ ℤ` and odd absolute
automorphy `invert f = -(T (-D) * f)`. -/
theorem simpleSelbergZetaTwist_sub_eq_self_iff_automorphy (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    (∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
        simpleSelbergZetaTwist Γ f ((D : ℂ) - s) = simpleSelbergZetaTwist Γ f s) ↔
      invert f = -(T (-D) * f) :=
  (simpleSelbergZetaTwist_sub_eq_self_tfae Γ f D).out 1 2

/-- Equivalence between `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)` for all `s ∉ ℤ` and the
coefficient antisymmetry `f.coeff (D - k) = -f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_self_iff_coeff (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    (∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
        simpleSelbergZetaTwist Γ f ((D : ℂ) - s) = simpleSelbergZetaTwist Γ f s) ↔
      ∀ k : ℤ, f.coeff (D - k) = -f.coeff k :=
  (simpleSelbergZetaTwist_sub_eq_self_tfae Γ f D).out 1 3

private lemma simpleSelbergZetaTwist_sub_eq_inv_mul_sin_of_coeff (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {f : LaurentPolynomial ℤ} {D : ℤ}
    (hcoeff : ∀ k : ℤ, f.coeff (D - k) = f.coeff k) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
      (simpleSelbergZetaTwist Γ f s)⁻¹ *
        (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) := by
  have hsupp : (T D * invert f).coeff.support = f.coeff.support := by
    ext k
    simp only [Finsupp.mem_support_iff, coeff_T_mul_invert, hcoeff k]
  rw [simpleSelbergZetaTwist_sub_eq_prod_mul_sin Γ f D hs, hsupp]
  congr 1
  rw [simpleSelbergZetaTwist_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hcoeff k, zpow_neg]

/-- Global meromorphic three-way equivalence for even Tate motives: for any cocompact torsion-free
`Γ ≤ PSL(2, ℝ)`, `f : LaurentPolynomial ℤ`, and `D : ℤ`, the following are equivalent:
1. `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ * (2 \sin(\pi s)) ^ ((4 - 4g) f(1))` along
   `Filter.codiscreteWithin Set.univ`;
2. `invert f = T (-D) * f`;
3. `f.coeff (D - k) = f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    List.TFAE
      [(fun s : ℂ ↦ simpleSelbergZetaTwist Γ f ((D : ℂ) - s)) =ᶠ[Filter.codiscreteWithin Set.univ]
          fun s : ℂ ↦ (simpleSelbergZetaTwist Γ f s)⁻¹ *
            (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne),
       invert f = T (-D) * f,
       ∀ k : ℤ, f.coeff (D - k) = f.coeff k] := by
  tfae_have 2 ↔ 3 := invert_eq_T_neg_mul_iff_coeff f D
  tfae_have 3 → 1 := fun hcoeff ↦
    Filter.eventually_of_mem compl_int_mem_codiscreteWithin fun _ hs ↦
      simpleSelbergZetaTwist_sub_eq_inv_mul_sin_of_coeff Γ hcoeff hs
  tfae_have 1 → 3 := by
    intro hfe
    have htw_eq : simpleSelbergZetaTwist Γ f =ᶠ[Filter.codiscreteWithin Set.univ]
        simpleSelbergZetaTwist Γ (T D * invert f) := by
      filter_upwards [hfe, compl_int_mem_codiscreteWithin] with s h0 hs
      rw [simpleSelbergZetaTwist_sub_eq_prod_mul_sin Γ f D hs] at h0
      have hne : (2 * Complex.sin (Real.pi * s)) ^
          ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne) ≠ 0 :=
        zpow_ne_zero _ (two_mul_sin_ne_zero hs)
      have hinv : (simpleSelbergZetaTwist Γ f s)⁻¹ =
          ∏ k ∈ (T D * invert f : LaurentPolynomial ℤ).coeff.support,
            simpleSelbergZeta Γ (s - (k : ℂ)) ^ (-f.coeff (D - k)) :=
        mul_right_cancel₀ hne h0.symm
      have h1 := congr_arg Inv.inv hinv
      rw [inv_inv, ← Finset.prod_inv_distrib] at h1
      rw [h1, simpleSelbergZetaTwist_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [coeff_T_mul_invert, zpow_neg, inv_inv]
    have hpoly : f = T D * invert f :=
      eq_of_simpleSelbergZetaTwist_eventuallyEq_codiscrete Γ htw_eq
    intro k
    have hk := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) hpoly
    simpa only [coeff_T_mul_invert] using hk.symm
  tfae_finish

/-- Global meromorphic equivalence between
`\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ * (2 \sin(\pi s)) ^ ((4 - 4g) f(1))` along
`Filter.codiscreteWithin Set.univ` and even absolute automorphy `invert f = T (-D) * f`. -/
theorem simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_iff_automorphy
    (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    ((fun s : ℂ ↦ simpleSelbergZetaTwist Γ f ((D : ℂ) - s)) =ᶠ[Filter.codiscreteWithin Set.univ]
        fun s : ℂ ↦ (simpleSelbergZetaTwist Γ f s)⁻¹ *
          (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne)) ↔
      invert f = T (-D) * f :=
  (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae Γ f D).out 1 2

/-- Three-way equivalence for even Tate motives: for any `Γ` cocompact torsion-free,
`f : LaurentPolynomial ℤ`, and `D : ℤ`, the following are equivalent:
1. `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ * (2 \sin(\pi s)) ^ ((4 - 4g) f(1))` for `s ∉ ℤ`;
2. `invert f = T (-D) * f`;
3. `f.coeff (D - k) = f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_inv_mul_sin_tfae (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    List.TFAE
      [∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
          simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
            (simpleSelbergZetaTwist Γ f s)⁻¹ *
              (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne),
       invert f = T (-D) * f,
       ∀ k : ℤ, f.coeff (D - k) = f.coeff k] := by
  tfae_have 2 ↔ 3 := invert_eq_T_neg_mul_iff_coeff f D
  tfae_have 3 → 1 := fun hcoeff _ hs ↦
    simpleSelbergZetaTwist_sub_eq_inv_mul_sin_of_coeff Γ hcoeff hs
  tfae_have 1 → 3 := fun hfe ↦
    ((simpleSelbergZetaTwist_sub_eq_inv_mul_sin_codiscrete_tfae Γ f D).out 1 3).mp
      (Filter.eventually_of_mem compl_int_mem_codiscreteWithin hfe)
  tfae_finish

/-- Equivalence between `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ (2 \sin(\pi s)) ^ ((4 - 4g) f(1))`
for all `s ∉ ℤ` and even absolute automorphy `invert f = T (-D) * f`. -/
theorem simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_automorphy (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    (∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
        simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
          (simpleSelbergZetaTwist Γ f s)⁻¹ *
            (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne)) ↔
      invert f = T (-D) * f :=
  (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_tfae Γ f D).out 1 2

/-- Equivalence between `\zeta_{M(f)}(D - s) = \zeta_{M(f)}(s)⁻¹ (2 \sin(\pi s)) ^ ((4 - 4g) f(1))`
for all `s ∉ ℤ` and the coefficient symmetry `f.coeff (D - k) = f.coeff k` for all `k : ℤ`. -/
theorem simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_coeff (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (f : LaurentPolynomial ℤ) (D : ℤ) :
    (∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
        simpleSelbergZetaTwist Γ f ((D : ℂ) - s) =
          (simpleSelbergZetaTwist Γ f s)⁻¹ *
            (2 * Complex.sin (Real.pi * s)) ^ ((4 - 4 * (surfaceGenus Γ : ℤ)) * f.evalOne)) ↔
      ∀ k : ℤ, f.coeff (D - k) = f.coeff k :=
  (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_tfae Γ f D).out 1 3

end OddAndEvenTheorems

section ExamplesAndGenusTwoWitness

/-- For odd `r : ℕ`, `f = (T 1 - 1) ^ r` satisfies `\zeta_{M(f)}(r - s) = \zeta_{M(f)}(s)` for
all `s ∉ ℤ` with no gamma or sine factors. -/
theorem simpleSelbergZetaTwist_T_sub_one_pow_of_odd (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {r : ℕ} (hr : Odd r) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) ((r : ℂ) - s) =
      simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) s := by
  have h := (simpleSelbergZetaTwist_sub_eq_self_iff_automorphy Γ ((T 1 - 1) ^ r) (r : ℤ)).mpr
    (invert_T_sub_one_pow_of_odd hr) s hs
  simpa only [Int.cast_natCast] using h

/-- Simplest odd Tate-motive symmetry (`r = 1`):
`\zeta_{M(T - 1)}(1 - s) = \zeta_{M(T - 1)}(s)` for all `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_T_one_sub_one_symm (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ (T 1 - 1) (1 - s) = simpleSelbergZetaTwist Γ (T 1 - 1) s := by
  simpa only [pow_one, Nat.cast_one] using
    simpleSelbergZetaTwist_T_sub_one_pow_of_odd Γ odd_one hs

/-- For even `r : ℕ`, `f = (T 1 - 1) ^ r` satisfies
`\zeta_{M(f)}(r - s) = \zeta_{M(f)}(s)⁻¹ * (if r = 0 then (2 \sin(\pi s))^{4 - 4g} else 1)`
for all `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_T_sub_one_pow_of_even (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {r : ℕ} (hr : Even r) {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) ((r : ℂ) - s) =
      (simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) s)⁻¹ *
        (if r = 0 then
          (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ))
        else 1) := by
  have h := (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_automorphy Γ ((T 1 - 1) ^ r)
    (r : ℤ)).mpr (invert_T_sub_one_pow_of_even hr) s hs
  rw [evalOne_T_sub_one_pow] at h
  by_cases hr0 : r = 0 <;> simpa [hr0] using h

/-- The `r = 0` case of the even Tate-motive example recovers the functional equation of
`\zeta_M(s)`: `\zeta_M(-s) = \zeta_M(s)⁻¹ * (2 \sin(\pi s))^{4 - 4g}` for all `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_T_sub_one_pow_zero (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 0) (-s) =
        (simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 0) s)⁻¹ *
          (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) ∧
      simpleSelbergZeta Γ (-s) =
        (simpleSelbergZeta Γ s)⁻¹ *
          (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have h0 := simpleSelbergZetaTwist_T_sub_one_pow_of_even Γ Even.zero hs
  simp only [Nat.cast_zero, zero_sub, ↓reduceIte] at h0
  refine ⟨h0, ?_⟩
  simpa only [pow_zero, simpleSelbergZetaTwist_one] using h0

/-- For positive even `r ≥ 2`, `f = (T 1 - 1) ^ r` satisfies the sine-free inversion symmetry
`\zeta_{M(f)}(r - s) = \zeta_{M(f)}(s)⁻¹` for all `s ∉ ℤ`. -/
theorem simpleSelbergZetaTwist_T_sub_one_pow_of_even_pos (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) ((r : ℂ) - s) =
      (simpleSelbergZetaTwist Γ ((T 1 - 1) ^ r) s)⁻¹ := by
  have hne : r ≠ 0 := by omega
  have h := simpleSelbergZetaTwist_T_sub_one_pow_of_even Γ hr hs
  simpa only [hne, ↓reduceIte, mul_one] using h

/-- Concrete intended-domain genus-`2` witness applying the odd and even Tate-motive
characterizations to the regular-octagon surface group
`Γ = TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` with `f = T 1 - 1` (`D = 1`)
and `f = (T 1 - 1) ^ 2` (`D = 2`). -/
theorem genusTwo_tateMotives_witness :
    let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    surfaceGenus Γ = 2 ∧
      ((∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
          simpleSelbergZetaTwist Γ (T 1 - 1) (1 - s) = simpleSelbergZetaTwist Γ (T 1 - 1) s) ∧
        invert (T 1 - 1 : LaurentPolynomial ℤ) = -(T (-1) * (T 1 - 1)) ∧
        (∀ k : ℤ, (T 1 - 1 : LaurentPolynomial ℤ).coeff (1 - k) =
          -(T 1 - 1 : LaurentPolynomial ℤ).coeff k)) ∧
      ((∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
          simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 2) (2 - s) =
            (simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 2) s)⁻¹) ∧
        invert ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2) = T (-2) * (T 1 - 1) ^ 2 ∧
        (∀ k : ℤ, ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2).coeff (2 - k) =
          ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2).coeff k)) := by
  intro Γ
  have hg : surfaceGenus Γ = 2 := surfaceGenus_hyperbolicSurfaceGroup (g := 2) le_rfl
  have hodd_aut : invert (T 1 - 1 : LaurentPolynomial ℤ) = -(T (-1) * (T 1 - 1)) := by
    simpa only [pow_one, Nat.cast_one] using invert_T_sub_one_pow_of_odd (r := 1) odd_one
  have hodd_symm : ∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
      simpleSelbergZetaTwist Γ (T 1 - 1) (1 - s) = simpleSelbergZetaTwist Γ (T 1 - 1) s :=
    fun s hs ↦ by
      simpa only [Int.cast_one] using
        (simpleSelbergZetaTwist_sub_eq_self_iff_automorphy Γ (T 1 - 1) 1).mpr hodd_aut s hs
  have hodd_coeff : ∀ k : ℤ, (T 1 - 1 : LaurentPolynomial ℤ).coeff (1 - k) =
      -(T 1 - 1 : LaurentPolynomial ℤ).coeff k :=
    (simpleSelbergZetaTwist_sub_eq_self_iff_coeff Γ (T 1 - 1) 1).mp fun s hs ↦ by
      simpa only [Int.cast_one] using hodd_symm s hs
  have heven_aut : invert ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2) = T (-2) * (T 1 - 1) ^ 2 := by
    simpa only [Nat.cast_ofNat] using invert_T_sub_one_pow_of_even (r := 2) even_two
  have heven_symm : ∀ s : ℂ, (∀ k : ℤ, s ≠ (k : ℂ)) →
      simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 2) (2 - s) =
        (simpleSelbergZetaTwist Γ ((T 1 - 1) ^ 2) s)⁻¹ := fun s hs ↦ by
    have hs' := (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_automorphy Γ
      ((T 1 - 1) ^ 2) 2).mpr heven_aut s hs
    rw [evalOne_T_sub_one_pow] at hs'
    simpa only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zpow_zero, mul_one,
      Int.cast_ofNat] using hs'
  have heven_coeff : ∀ k : ℤ, ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2).coeff (2 - k) =
      ((T 1 - 1 : LaurentPolynomial ℤ) ^ 2).coeff k :=
    (simpleSelbergZetaTwist_sub_eq_inv_mul_sin_iff_coeff Γ ((T 1 - 1) ^ 2) 2).mp fun s hs ↦ by
      rw [evalOne_T_sub_one_pow]
      simpa only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zpow_zero, mul_one,
        Int.cast_ofNat] using heven_symm s hs
  exact ⟨hg, ⟨hodd_symm, hodd_aut, hodd_coeff⟩, ⟨heven_symm, heven_aut, heven_coeff⟩⟩

/-- On the genus-`2` surface group `Γ = hyperbolicSurfaceGroup (g := 2) le_rfl` at `f = T (-1) - 1`
and `s = 3 / 2`, `Z_{M(f ^ 2)}(3 / 2) = Z_M(7 / 2) * Z_M(3 / 2) / Z_M(5 / 2) ^ 2` differs from
`Z_M(7 / 2) * Z_M(3 / 2) / Z_M(5 / 2)` because `Z_M(5 / 2) ∉ {0, 1}`. -/
theorem selbergZetaTwist_sq_erratum_counterexample :
    let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    let f : LaurentPolynomial ℤ := T (-1) - 1
    let s : ℂ := 3 / 2
    selbergZetaTwist Γ (f ^ 2) s =
        selbergZeta Γ (s + 2) * selbergZeta Γ s / selbergZeta Γ (s + 1) ^ 2 ∧
      selbergZetaTwist Γ (f ^ 2) s ≠
        selbergZeta Γ (s + 2) * selbergZeta Γ s / selbergZeta Γ (s + 1) := by
  intro Γ f s
  have hsq : selbergZetaTwist Γ (f ^ 2) s =
      selbergZeta Γ (s + 2) * selbergZeta Γ s / selbergZeta Γ (s + 1) ^ 2 :=
    selbergZetaTwist_T_neg_one_sub_one_sq Γ s
  refine ⟨hsq, fun heq ↦ ?_⟩
  rw [hsq] at heq
  have hs0 : 1 < s.re := by norm_num [s]
  have hs1 : 1 < (s + 1).re := by norm_num [s]
  have hs2 : 1 < (s + 2).re := by norm_num [s]
  have ha : selbergZeta Γ (s + 2) * selbergZeta Γ s ≠ 0 :=
    mul_ne_zero (selbergZeta_ne_zero_of_one_lt_re Γ hs2) (selbergZeta_ne_zero_of_one_lt_re Γ hs0)
  have hb : selbergZeta Γ (s + 1) ≠ 0 := selbergZeta_ne_zero_of_one_lt_re Γ hs1
  have hb_ne_one : selbergZeta Γ (s + 1) ≠ 1 := by
    rw [selbergZeta_eq_selbergEulerProduct Γ hs1]
    have hcast : s + 1 = ((5 / 2 : ℝ) : ℂ) := by
      simp only [s]
      push_cast
      norm_num
    rw [hcast]
    exact selbergEulerProduct_real_ne_one
      (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) (by norm_num)
  have hab : selbergZeta Γ (s + 2) * selbergZeta Γ s * 1 =
      selbergZeta Γ (s + 2) * selbergZeta Γ s * selbergZeta Γ (s + 1) := by
    field_simp [hb] at heq
    linear_combination heq
  exact hb_ne_one (mul_left_cancel₀ ha hab).symm

end ExamplesAndGenusTwoWitness

end Papers.arxiv_2011_08429
