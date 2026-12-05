module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabi K. C., Abdalnaser Algoud, "Staircase
   palindromic polynomials", arXiv:2012.15663 (v1), https://arxiv.org/abs/2012.15663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15663.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Irreducible Factors, Root Structure, Worked Examples, and Real Roots of Staircase Polynomials

This module completes the formalization of Section 3 (together with the rational irreducibility
note from Section 2.1 and the root-of-unity structure highlighted in Section 1) of Rabi K. C. and
Abdalnaser Algoud, *Staircase palindromic polynomials* (`arXiv:2012.15663v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2012_15663.cyclotomic_rat_monic_irreducible`: monicity and irreducibility of
  `Polynomial.cyclotomic d ℚ` over `ℚ` for `1 ≤ d`.
* `Papers.arxiv_2012_15663.staircasePoly_int_irreducible_factors`,
  `Papers.arxiv_2012_15663.staircasePoly_rat_irreducible_factors`: complete factorization of
  `staircasePoly R n h` over `ℤ[X]` and `ℚ[X]` into monic irreducible cyclotomic polynomials
  `Polynomial.cyclotomic d R` with `d ≥ 2`.
* `Papers.arxiv_2012_15663.isRoot_staircasePoly_iff_exists_cyclotomic`,
  `Papers.arxiv_2012_15663.isRoot_staircasePoly_iff_pow_eq_one`,
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.isRoot_iff_pow_eq_one`: characterizations of
  roots of staircase palindromic polynomials as roots of nontrivial cyclotomic divisors of `h` and
  `n + 2 - h`, and over characteristic-zero fields as elements `ζ ≠ 1` satisfying `ζ ^ h = 1` or
  `ζ ^ (n + 2 - h) = 1`.
* `Papers.arxiv_2012_15663.norm_eq_one_of_isRoot_staircasePoly`,
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.norm_eq_one_of_isRoot`: unit-circle localization
  `‖ζ‖ = 1` for every complex root `ζ` of a staircase palindromic polynomial.
* `Papers.arxiv_2012_15663.staircasePoly_seven_one`,
  `Papers.arxiv_2012_15663.staircasePoly_seven_two`,
  `Papers.arxiv_2012_15663.staircasePoly_seven_three`,
  `Papers.arxiv_2012_15663.staircasePoly_seven_four`,
  `Papers.arxiv_2012_15663.setOf_isStaircasePalindromic_seven`: explicit expansions and complete
  classification of the four degree-`7` staircase palindromic polynomials.
* `Papers.arxiv_2012_15663.staircasePoly_four_three_expanded`,
  `Papers.arxiv_2012_15663.staircasePoly_four_three_eq_cyclotomic_sq`: explicit expansion and
  cyclotomic square factorization `(X ^ 2 + X + 1) ^ 2` of `S(x, 4, 3)`.
* `Papers.arxiv_2012_15663.isRoot_star_staircasePoly`,
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.isRoot_star_of_isRoot`: complex-conjugate root
  symmetry for staircase palindromic polynomials.
* `Papers.arxiv_2012_15663.eq_neg_one_of_isRoot_staircasePoly_real`,
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.eq_neg_one_of_isRoot_real`: `-1` is the unique
  possible real root of any staircase palindromic polynomial.
* `Papers.arxiv_2012_15663.isRoot_neg_one_staircasePoly_iff`,
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.isRoot_neg_one_iff`,
  `Papers.arxiv_2012_15663.counterexample_remark_neg_one_root`: sharp parity criterion
  `Odd n ∨ Even h` (equivalently `Odd n ∨ (Even n ∧ Even h)`) for `-1` to be a root, together with
  the degree-`6`, height-`4` counterexample to the literal `h = 2` clause.

## Source correspondence

* `main.tex` (`arXiv:2012.15663v1`):
  * Section 1 and Section 2.1 (lines 94–95, 161): `cyclotomic_rat_monic_irreducible`,
    `staircasePoly_int_irreducible_factors`, `staircasePoly_rat_irreducible_factors`,
    `IsStaircasePalindromic.int_irreducible_factors`,
    `IsStaircasePalindromic.rat_irreducible_factors`.
  * Section 3, degree-`7` classification example (Example 1, lines 228–241):
    `staircasePoly_seven_one`, `staircasePoly_seven_two`, `staircasePoly_seven_three`,
    `staircasePoly_seven_four`, `setOf_isStaircasePalindromic_seven`,
    `staircasePoly_seven_one_cyclotomic`, `staircasePoly_seven_two_cyclotomic`,
    `staircasePoly_seven_three_cyclotomic`, `staircasePoly_seven_four_cyclotomic`.
  * Theorem 3.3 root structure (lines 94–95, 333–377): `eval_one_allOnePoly`,
    `not_isRoot_one_allOnePoly`, `isRoot_allOnePoly_iff_pow_eq_one`,
    `isRoot_staircasePoly_iff_exists_cyclotomic`,
    `IsStaircasePalindromic.isRoot_iff_exists_cyclotomic`,
    `isRoot_staircasePoly_one_iff_exists_cyclotomic`, `isRoot_staircasePoly_iff_pow_eq_one`,
    `IsStaircasePalindromic.isRoot_iff_pow_eq_one`, `isRoot_staircasePoly_one_iff_pow_eq_one`,
    `eval_one_staircasePoly`, `not_isRoot_one_staircasePoly`,
    `IsStaircasePalindromic.not_isRoot_one`, `exists_pow_eq_one_of_isRoot_staircasePoly`,
    `norm_eq_one_of_isRoot_staircasePoly`, `IsStaircasePalindromic.norm_eq_one_of_isRoot`.
  * Section 3, `S(x, 4, 3)` factorization example (Example 2, lines 380–389):
    `staircasePoly_four_three_expanded`, `staircasePoly_four_three_eq_cyclotomic_sq`,
    `isStaircasePalindromic_four_three`, `not_isRoot_real_staircasePoly_four_three`.
  * Section 3, closing remark on conjugate symmetry, real roots, and `-1` (Remark 3.4, lines
    392–399): `isRoot_star_staircasePoly`, `IsStaircasePalindromic.isRoot_star_of_isRoot`,
    `eq_neg_one_of_isRoot_staircasePoly_real`, `IsStaircasePalindromic.eq_neg_one_of_isRoot_real`,
    `eval_neg_one_allOnePoly`, `isRoot_neg_one_allOnePoly_iff`, `eval_neg_one_staircasePoly`,
    `isRoot_neg_one_staircasePoly_iff`, `IsStaircasePalindromic.isRoot_neg_one_iff`,
    `exists_isRoot_real_staircasePoly_iff`, `IsStaircasePalindromic.exists_isRoot_real_iff`,
    `counterexample_remark_neg_one_root`.

## Formalization Notes

* In the closing remark of Section 3 (Remark 3.4, `main.tex` lines 397–399, `arXiv:2012.15663v1`),
  the text states that if `ζ = -1` is a root of `S(x, n, h)`, then either `n` is odd or `n` is
  even and `h = 2`. In fact, when `n` is even, `-1` is a root of `S(x, n, h)` whenever `h` is even
  (since `2 ∣ h` places `Ψ₂(x) = x + 1` in the first cyclotomic product). For `n = 6, h = 4`,
  `S(x, 6, 4) = (1 + x + x^2 + x^3)^2` satisfies `S(-1, 6, 4) = 0` with `n` even and `h = 4 ≠ 2`,
  as verified in `counterexample_remark_neg_one_root`; the sharp parity criterion `Odd n ∨ Even h`
  (equivalently `Odd n ∨ (Even n ∧ Even h)`) is proved in `isRoot_neg_one_staircasePoly_iff` and
  `IsStaircasePalindromic.isRoot_neg_one_iff`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2012_15663

/-! ### Irreducible Cyclotomic Factors and Root-of-Unity Structure -/

private lemma two_le_of_mem_erase_one_divisors {m d : ℕ} (hd : d ∈ m.divisors.erase 1) :
    2 ≤ d := by
  obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp hd
  obtain ⟨hdvd, hm0⟩ := Nat.mem_divisors.mp hmem
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)
  omega

/-- For `1 ≤ d`, the `d`-th cyclotomic polynomial over `ℚ` is monic and irreducible in `ℚ[X]`. -/
theorem cyclotomic_rat_monic_irreducible {d : ℕ} (hd : 1 ≤ d) :
    (Polynomial.cyclotomic d ℚ).Monic ∧ Irreducible (Polynomial.cyclotomic d ℚ) :=
  ⟨Polynomial.cyclotomic.monic d ℚ, Polynomial.cyclotomic.irreducible_rat (by omega)⟩

/-- Every staircase palindromic polynomial `staircasePoly ℤ n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`)
factors in `ℤ[X]` as the product of a multiset of monic irreducible cyclotomic polynomials
`Polynomial.cyclotomic d ℤ` with `d ≥ 2`. -/
theorem staircasePoly_int_irreducible_factors {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    ∃ F : Multiset ℤ[X],
      (∀ q ∈ F, q.Monic ∧ Irreducible q ∧ ∃ d ≥ 2, q = Polynomial.cyclotomic d ℤ) ∧
        staircasePoly ℤ n h = F.prod := by
  refine ⟨(h.divisors.erase 1).val.map (fun d ↦ Polynomial.cyclotomic d ℤ) +
    ((n + 2 - h).divisors.erase 1).val.map (fun d ↦ Polynomial.cyclotomic d ℤ), ?_, ?_⟩
  · intro q hq
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hq
    rcases hq with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hd2 : 2 ≤ d := two_le_of_mem_erase_one_divisors hd
      exact ⟨Polynomial.cyclotomic.monic d ℤ,
        Polynomial.cyclotomic.irreducible (by omega), d, hd2, rfl⟩
    · have hd2 : 2 ≤ d := two_le_of_mem_erase_one_divisors hd
      exact ⟨Polynomial.cyclotomic.monic d ℤ,
        Polynomial.cyclotomic.irreducible (by omega), d, hd2, rfl⟩
  · rw [Multiset.prod_add]
    exact staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2

/-- Every staircase palindromic polynomial `staircasePoly ℚ n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`)
factors in `ℚ[X]` as the product of a multiset of monic irreducible cyclotomic polynomials
`Polynomial.cyclotomic d ℚ` with `d ≥ 2`. -/
theorem staircasePoly_rat_irreducible_factors {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    ∃ F : Multiset ℚ[X],
      (∀ q ∈ F, q.Monic ∧ Irreducible q ∧ ∃ d ≥ 2, q = Polynomial.cyclotomic d ℚ) ∧
        staircasePoly ℚ n h = F.prod := by
  refine ⟨(h.divisors.erase 1).val.map (fun d ↦ Polynomial.cyclotomic d ℚ) +
    ((n + 2 - h).divisors.erase 1).val.map (fun d ↦ Polynomial.cyclotomic d ℚ), ?_, ?_⟩
  · intro q hq
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hq
    rcases hq with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hd2 : 2 ≤ d := two_le_of_mem_erase_one_divisors hd
      obtain ⟨hmon, hirr⟩ := cyclotomic_rat_monic_irreducible (by omega : 1 ≤ d)
      exact ⟨hmon, hirr, d, hd2, rfl⟩
    · have hd2 : 2 ≤ d := two_le_of_mem_erase_one_divisors hd
      obtain ⟨hmon, hirr⟩ := cyclotomic_rat_monic_irreducible (by omega : 1 ≤ d)
      exact ⟨hmon, hirr, d, hd2, rfl⟩
  · rw [Multiset.prod_add]
    exact staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2

/-- Every integer staircase palindromic polynomial `P : ℤ[X]` factors as the product of a multiset
of monic irreducible cyclotomic polynomials `Polynomial.cyclotomic d ℤ` with `d ≥ 2`. -/
theorem IsStaircasePalindromic.int_irreducible_factors {n h : ℕ} {P : ℤ[X]}
    (hP : IsStaircasePalindromic n h P) :
    ∃ F : Multiset ℤ[X],
      (∀ q ∈ F, q.Monic ∧ Irreducible q ∧ ∃ d ≥ 2, q = Polynomial.cyclotomic d ℤ) ∧
        P = F.prod := by
  rw [hP.eq_staircasePoly]
  exact staircasePoly_int_irreducible_factors hP.one_le_height hP.height_le

/-- Every rational staircase palindromic polynomial `P : ℚ[X]` factors as the product of a multiset
of monic irreducible cyclotomic polynomials `Polynomial.cyclotomic d ℚ` with `d ≥ 2`. -/
theorem IsStaircasePalindromic.rat_irreducible_factors {n h : ℕ} {P : ℚ[X]}
    (hP : IsStaircasePalindromic n h P) :
    ∃ F : Multiset ℚ[X],
      (∀ q ∈ F, q.Monic ∧ Irreducible q ∧ ∃ d ≥ 2, q = Polynomial.cyclotomic d ℚ) ∧
        P = F.prod := by
  rw [hP.eq_staircasePoly]
  exact staircasePoly_rat_irreducible_factors hP.one_le_height hP.height_le

/-- Over any integral domain `K`, `ζ : K` is a root of `staircasePoly K n h`
(`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) if and only if `ζ` is a root of `Polynomial.cyclotomic d K` for
some nontrivial divisor `d ≠ 1` of `h` or of `n + 2 - h`. -/
theorem isRoot_staircasePoly_iff_exists_cyclotomic {K : Type*} [CommRing K] [IsDomain K]
    {n h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) {ζ : K} :
    (staircasePoly K n h).IsRoot ζ ↔
      (∃ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ K).IsRoot ζ) ∨
        (∃ τ ∈ (n + 2 - h).divisors.erase 1, (Polynomial.cyclotomic τ K).IsRoot ζ) := by
  rw [staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2, Polynomial.IsRoot.def, Polynomial.eval_mul,
    mul_eq_zero, Polynomial.eval_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
    Finset.prod_eq_zero_iff]
  rfl

/-- Over any integral domain `K`, `ζ : K` is a root of a staircase palindromic polynomial `P` of
degree `n` and height `h` if and only if `ζ` is a root of `Polynomial.cyclotomic d K` for some
nontrivial divisor `d ≠ 1` of `h` or of `n + 2 - h`. -/
theorem IsStaircasePalindromic.isRoot_iff_exists_cyclotomic {K : Type*} [CommRing K] [IsDomain K]
    {n h : ℕ} {P : K[X]} (hP : IsStaircasePalindromic n h P) {ζ : K} :
    P.IsRoot ζ ↔
      (∃ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ K).IsRoot ζ) ∨
        (∃ τ ∈ (n + 2 - h).divisors.erase 1, (Polynomial.cyclotomic τ K).IsRoot ζ) := by
  rw [hP.eq_staircasePoly]
  exact isRoot_staircasePoly_iff_exists_cyclotomic hP.one_le_height hP.height_le

/-- At height `h = 1`, `ζ` is a root of `staircasePoly K n 1` over an integral domain `K` if and
only if `ζ` is a root of `Polynomial.cyclotomic τ₁ K` for some divisor `τ₁ ≠ 1` of `n + 1`. -/
theorem isRoot_staircasePoly_one_iff_exists_cyclotomic {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {ζ : K} :
    (staircasePoly K n 1).IsRoot ζ ↔
      ∃ τ₁ ∈ (n + 1).divisors.erase 1, (Polynomial.cyclotomic τ₁ K).IsRoot ζ := by
  rw [staircasePoly_one_eq_prod_cyclotomic, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  rfl

/-- Evaluation of `allOnePoly R m` at `1` equals `m + 1`. -/
theorem eval_one_allOnePoly {R : Type*} [Semiring R] (m : ℕ) :
    (allOnePoly R m).eval 1 = (m + 1 : R) := by
  rw [eval_allOnePoly]
  simp

/-- Over any characteristic-zero semiring `R`, `1` is never a root of `allOnePoly R m`. -/
theorem not_isRoot_one_allOnePoly {R : Type*} [Semiring R] [CharZero R] (m : ℕ) :
    ¬ (allOnePoly R m).IsRoot 1 := by
  rw [Polynomial.IsRoot.def, eval_one_allOnePoly]
  exact_mod_cast Nat.succ_ne_zero m

/-- Over any characteristic-zero field `K`, the roots of `allOnePoly K m` are precisely the
`(m + 1)`-th roots of unity other than `1`. -/
theorem isRoot_allOnePoly_iff_pow_eq_one {K : Type*} [Field K] [CharZero K] {m : ℕ} {ζ : K} :
    (allOnePoly K m).IsRoot ζ ↔ ζ ≠ 1 ∧ ζ ^ (m + 1) = 1 := by
  have hmul := congr_arg (Polynomial.eval ζ) (allOnePoly_mul_X_sub_one K m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow] at hmul
  constructor
  · intro hroot
    have hζ1 : ζ ≠ 1 := by
      rintro rfl
      exact not_isRoot_one_allOnePoly m hroot
    rw [hroot.eq_zero, zero_mul] at hmul
    exact ⟨hζ1, sub_eq_zero.mp hmul.symm⟩
  · rintro ⟨hζ1, hpow⟩
    rw [hpow, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_right (sub_ne_zero.mpr hζ1)

/-- Over any characteristic-zero field `K`, `ζ : K` is a root of `staircasePoly K n h`
(`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) if and only if `ζ ≠ 1` and either `ζ ^ h = 1` or
`ζ ^ (n + 2 - h) = 1`. -/
theorem isRoot_staircasePoly_iff_pow_eq_one {K : Type*} [Field K] [CharZero K] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) {ζ : K} :
    (staircasePoly K n h).IsRoot ζ ↔ ζ ≠ 1 ∧ (ζ ^ h = 1 ∨ ζ ^ (n + 2 - h) = 1) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  have hh_eq : (h - 1) + 1 = h := by omega
  have hn_eq : (n + 1 - h) + 1 = n + 2 - h := by omega
  rw [staircasePoly_eq_mul_allOnePoly hh1 hh2, Polynomial.IsRoot.def, Polynomial.eval_mul,
    mul_eq_zero, ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def, isRoot_allOnePoly_iff_pow_eq_one,
    isRoot_allOnePoly_iff_pow_eq_one, hh_eq, hn_eq, ← and_or_left]

/-- Over any characteristic-zero field `K`, `ζ : K` is a root of a staircase palindromic polynomial
`P` of degree `n` and height `h` if and only if `ζ ≠ 1` and either `ζ ^ h = 1` or
`ζ ^ (n + 2 - h) = 1`. -/
theorem IsStaircasePalindromic.isRoot_iff_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {n h : ℕ} {P : K[X]} (hP : IsStaircasePalindromic n h P) {ζ : K} :
    P.IsRoot ζ ↔ ζ ≠ 1 ∧ (ζ ^ h = 1 ∨ ζ ^ (n + 2 - h) = 1) := by
  rw [hP.eq_staircasePoly]
  exact isRoot_staircasePoly_iff_pow_eq_one hP.one_le_height hP.height_le

/-- At height `h = 1`, `ζ` is a root of `staircasePoly K n 1` over a characteristic-zero field `K`
if and only if `ζ ≠ 1` and `ζ ^ (n + 1) = 1`. -/
theorem isRoot_staircasePoly_one_iff_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {ζ : K} :
    (staircasePoly K n 1).IsRoot ζ ↔ ζ ≠ 1 ∧ ζ ^ (n + 1) = 1 := by
  rw [staircasePoly_one, isRoot_allOnePoly_iff_pow_eq_one]

/-- Evaluation of `staircasePoly R n h` at `1` equals `h * (n + 2 - h)` for
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem eval_one_staircasePoly {R : Type*} [CommSemiring R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    (staircasePoly R n h).eval 1 = (h : R) * ((n + 2 - h : ℕ) : R) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  have hh_eq : ((h - 1 : ℕ) : R) + 1 = (h : R) := by
    norm_cast
    exact congr_arg Nat.cast (by omega)
  have hn_eq : ((n + 1 - h : ℕ) : R) + 1 = ((n + 2 - h : ℕ) : R) := by
    norm_cast
    exact congr_arg Nat.cast (by omega)
  rw [staircasePoly_eq_mul_allOnePoly hh1 hh2, Polynomial.eval_mul, eval_one_allOnePoly,
    eval_one_allOnePoly, hh_eq, hn_eq]

/-- Over a characteristic-zero commutative semiring without zero divisors, `1` is never a root of
`staircasePoly R n h` for valid height `h`. -/
theorem not_isRoot_one_staircasePoly {R : Type*} [CommSemiring R] [NoZeroDivisors R] [CharZero R]
    {n h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    ¬ (staircasePoly R n h).IsRoot 1 := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  rw [Polynomial.IsRoot.def, eval_one_staircasePoly hh1 hh2, mul_eq_zero]
  push Not
  exact ⟨by exact_mod_cast (by omega : h ≠ 0), by exact_mod_cast (by omega : n + 2 - h ≠ 0)⟩

/-- Over a characteristic-zero commutative semiring without zero divisors, `1` is never a root of
any staircase palindromic polynomial `P`. -/
theorem IsStaircasePalindromic.not_isRoot_one {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [CharZero R] {n h : ℕ} {P : R[X]} (hP : IsStaircasePalindromic n h P) :
    ¬ P.IsRoot 1 := by
  rw [hP.eq_staircasePoly]
  exact not_isRoot_one_staircasePoly hP.one_le_height hP.height_le

/-- Every root `ζ` of `staircasePoly K n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) in a
characteristic-zero field `K` is an `m`-th root of unity other than `1` for some exponent
`2 ≤ m ≤ n + 1`. -/
theorem exists_pow_eq_one_of_isRoot_staircasePoly {K : Type*} [Field K] [CharZero K] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) {ζ : K}
    (hζ : (staircasePoly K n h).IsRoot ζ) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ n + 1 ∧ ζ ≠ 1 ∧ ζ ^ m = 1 := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  obtain ⟨hζ1, hpow | hpow⟩ := (isRoot_staircasePoly_iff_pow_eq_one hh1 hh2).mp hζ
  · have hh_ne_one : h ≠ 1 := by
      rintro rfl
      exact hζ1 (by simpa using hpow)
    exact ⟨h, by omega, by omega, hζ1, hpow⟩
  · have hn_ne_one : n + 2 - h ≠ 1 := by
      intro heq
      rw [heq, pow_one] at hpow
      exact hζ1 hpow
    exact ⟨n + 2 - h, by omega, by omega, hζ1, hpow⟩

/-- Every complex root `ζ` of `staircasePoly ℂ n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) lies on the
complex unit circle `‖ζ‖ = 1`. -/
theorem norm_eq_one_of_isRoot_staircasePoly {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) {ζ : ℂ}
    (hζ : (staircasePoly ℂ n h).IsRoot ζ) : ‖ζ‖ = 1 := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  obtain ⟨-, hpow | hpow⟩ := (isRoot_staircasePoly_iff_pow_eq_one hh1 hh2).mp hζ
  · exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
  · exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)

/-- Every complex root `ζ` of a staircase palindromic polynomial `P : ℂ[X]` satisfies `‖ζ‖ = 1`. -/
theorem IsStaircasePalindromic.norm_eq_one_of_isRoot {n h : ℕ} {P : ℂ[X]}
    (hP : IsStaircasePalindromic n h P) {ζ : ℂ} (hζ : P.IsRoot ζ) : ‖ζ‖ = 1 :=
  norm_eq_one_of_isRoot_staircasePoly hP.one_le_height hP.height_le (hP.eq_staircasePoly ▸ hζ)

/-! ### Worked Classification and Factorization Examples -/

private lemma eq_of_staircasePoly_nat {R : Type*} [Semiring R] {n h : ℕ} {Q : ℕ[X]} {P : R[X]}
    (hQ : staircasePoly ℕ n h = Q) (hP : Q.map (Nat.castRingHom R) = P) :
    staircasePoly R n h = P := by
  rw [← hP, ← hQ, map_staircasePoly]

/-- Explicit monomial expansion of the degree-`7`, height-`1` staircase polynomial `S(x, 7, 1)`. -/
theorem staircasePoly_seven_one (R : Type*) [Semiring R] :
    staircasePoly R 7 1 =
      Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  refine eq_of_staircasePoly_nat
    (Q := Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
      Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) ?_ (by simp)
  rw [staircasePoly_def]; norm_num [Finset.sum_range_succ]; ring

/-- Explicit monomial expansion of the degree-`7`, height-`2` staircase polynomial `S(x, 7, 2)`. -/
theorem staircasePoly_seven_two (R : Type*) [Semiring R] :
    staircasePoly R 7 2 =
      Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  refine eq_of_staircasePoly_nat
    (Q := Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
      2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) ?_ (by simp)
  rw [staircasePoly_def]; norm_num [Finset.sum_range_succ]; ring

/-- Explicit monomial expansion of the degree-`7`, height-`3` staircase polynomial `S(x, 7, 3)`. -/
theorem staircasePoly_seven_three (R : Type*) [Semiring R] :
    staircasePoly R 7 3 =
      Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 +
        3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  refine eq_of_staircasePoly_nat
    (Q := Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 +
      3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) ?_ (by simp)
  rw [staircasePoly_def]; norm_num [Finset.sum_range_succ]; ring

/-- Explicit monomial expansion of the degree-`7`, height-`4` staircase polynomial `S(x, 7, 4)`. -/
theorem staircasePoly_seven_four (R : Type*) [Semiring R] :
    staircasePoly R 7 4 =
      Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 +
        4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  refine eq_of_staircasePoly_nat
    (Q := Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 +
      4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) ?_ (by simp)
  rw [staircasePoly_def]; norm_num [Finset.sum_range_succ]; ring

/-- Over any characteristic-zero semiring `R`, the set of staircase palindromic polynomials of
degree `7` consists precisely of `S(x, 7, 1)`, `S(x, 7, 2)`, `S(x, 7, 3)`, and `S(x, 7, 4)`. -/
theorem setOf_isStaircasePalindromic_seven (R : Type*) [Semiring R] [CharZero R] :
    {P : R[X] | ∃ h, IsStaircasePalindromic 7 h P} =
      {staircasePoly R 7 1, staircasePoly R 7 2, staircasePoly R 7 3, staircasePoly R 7 4} := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    isStaircasePalindromic_iff_eq_staircasePoly, ceil_add_one_div_two]
  constructor
  · rintro ⟨h, hh1, hh2, rfl⟩
    have hh : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hh with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by omega, by omega, rfl⟩
    · exact ⟨2, by omega, by omega, rfl⟩
    · exact ⟨3, by omega, by omega, rfl⟩
    · exact ⟨4, by omega, by omega, rfl⟩

/-- Cyclotomic factorization `S(x, 7, 1) = Ψ₂(x) Ψ₄(x) Ψ₈(x)` over any commutative ring `R`. -/
theorem staircasePoly_seven_one_cyclotomic (R : Type*) [CommRing R] :
    staircasePoly R 7 1 =
      Polynomial.cyclotomic 2 R * Polynomial.cyclotomic 4 R * Polynomial.cyclotomic 8 R := by
  have hdiv : (8 : ℕ).divisors.erase 1 = {2, 4, 8} := by decide
  have h8 : 7 + 1 = 8 := rfl
  rw [staircasePoly_one_eq_prod_cyclotomic, h8, hdiv, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-- Cyclotomic factorization `S(x, 7, 2) = Ψ₂(x) Ψ₇(x)` over any commutative ring `R`. -/
theorem staircasePoly_seven_two_cyclotomic (R : Type*) [CommRing R] :
    staircasePoly R 7 2 =
      Polynomial.cyclotomic 2 R * Polynomial.cyclotomic 7 R := by
  have hh2 : 2 ≤ ⌈(((7 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]; omega
  have hd2 : (2 : ℕ).divisors.erase 1 = {2} := by decide
  have hd7 : (7 : ℕ).divisors.erase 1 = {7} := by decide
  have hsub : 7 + 2 - 2 = 7 := rfl
  rw [staircasePoly_eq_prod_cyclotomic_of_pos (by omega) hh2, hsub, hd2, hd7,
    Finset.prod_singleton, Finset.prod_singleton]

/-- Cyclotomic factorization `S(x, 7, 3) = Ψ₂(x) Ψ₃(x)² Ψ₆(x)` over any commutative ring `R`. -/
theorem staircasePoly_seven_three_cyclotomic (R : Type*) [CommRing R] :
    staircasePoly R 7 3 =
      Polynomial.cyclotomic 2 R * Polynomial.cyclotomic 3 R ^ 2 *
        Polynomial.cyclotomic 6 R := by
  have hh2 : 3 ≤ ⌈(((7 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]; omega
  have hd3 : (3 : ℕ).divisors.erase 1 = {3} := by decide
  have hd6 : (6 : ℕ).divisors.erase 1 = {2, 3, 6} := by decide
  have hsub : 7 + 2 - 3 = 6 := rfl
  rw [staircasePoly_eq_prod_cyclotomic_of_pos (by omega) hh2, hsub, hd3, hd6,
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  ring

/-- Cyclotomic factorization `S(x, 7, 4) = Ψ₂(x) Ψ₄(x) Ψ₅(x)` over any commutative ring `R`. -/
theorem staircasePoly_seven_four_cyclotomic (R : Type*) [CommRing R] :
    staircasePoly R 7 4 =
      Polynomial.cyclotomic 2 R * Polynomial.cyclotomic 4 R * Polynomial.cyclotomic 5 R := by
  have hh2 : 4 ≤ ⌈(((7 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  have hd4 : (4 : ℕ).divisors.erase 1 = {2, 4} := by decide
  have hd5 : (5 : ℕ).divisors.erase 1 = {5} := by decide
  have hsub : 7 + 2 - 4 = 5 := rfl
  rw [staircasePoly_eq_prod_cyclotomic_of_pos (by omega) hh2, hsub, hd4, hd5,
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]

/-- Explicit monomial expansion `S(x, 4, 3) = x^4 + 2 x^3 + 3 x^2 + 2 x + 1` over any semiring
`R`. -/
theorem staircasePoly_four_three_expanded (R : Type*) [Semiring R] :
    staircasePoly R 4 3 =
      Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  refine eq_of_staircasePoly_nat
    (Q := Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1)
    ?_ (by simp)
  rw [staircasePoly_def]; norm_num [Finset.sum_range_succ]; ring

/-- Cyclotomic factorization `S(x, 4, 3) = Ψ₃(x) · Ψ₃(x) = (x^2 + x + 1)^2` over any commutative
ring `R`. -/
theorem staircasePoly_four_three_eq_cyclotomic_sq (R : Type*) [CommRing R] :
    staircasePoly R 4 3 = Polynomial.cyclotomic 3 R * Polynomial.cyclotomic 3 R ∧
      staircasePoly R 4 3 = (Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2 := by
  have hh2 : 3 ≤ ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  have hd3 : (3 : ℕ).divisors.erase 1 = {3} := by decide
  have hsub : 4 + 2 - 3 = 3 := rfl
  have hcyc : staircasePoly R 4 3 = Polynomial.cyclotomic 3 R * Polynomial.cyclotomic 3 R := by
    rw [staircasePoly_eq_prod_cyclotomic_of_pos (by omega) hh2, hsub, hd3, Finset.prod_singleton]
  refine ⟨hcyc, ?_⟩
  rw [hcyc, cyclotomic_prime_eq_allOnePoly R Nat.prime_three, allOnePoly_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, pow_one]
  ring

/-- Over any nontrivial semiring `R`, `staircasePoly R 4 3` satisfies
`IsStaircasePalindromic 4 3`. -/
theorem isStaircasePalindromic_four_three (R : Type*) [Semiring R] [Nontrivial R] :
    IsStaircasePalindromic 4 3 (staircasePoly R 4 3) := by
  have hh2 : 3 ≤ ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  exact isStaircasePalindromic_staircasePoly (by omega) hh2

/-! ### Conjugate Root Symmetry, Real Roots, and Parity at `-1` -/

/-- Complex conjugation preserves roots of `staircasePoly ℂ n h`. -/
theorem isRoot_star_staircasePoly {n h : ℕ} {ζ : ℂ}
    (hζ : (staircasePoly ℂ n h).IsRoot ζ) :
    (staircasePoly ℂ n h).IsRoot (starRingEnd ℂ ζ) := by
  rw [Polynomial.IsRoot.def, eval_staircasePoly] at hζ ⊢
  simpa only [map_sum, map_mul, map_natCast, map_pow, map_zero] using
    congr_arg (starRingEnd ℂ) hζ

/-- Complex conjugation preserves roots of any staircase palindromic polynomial `P : ℂ[X]`. -/
theorem IsStaircasePalindromic.isRoot_star_of_isRoot {n h : ℕ} {P : ℂ[X]}
    (hP : IsStaircasePalindromic n h P) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    P.IsRoot (starRingEnd ℂ ζ) := by
  rw [hP.eq_staircasePoly] at hζ ⊢
  exact isRoot_star_staircasePoly hζ

private lemma real_eq_one_or_neg_one_of_pow_eq_one {r : ℝ} {m : ℕ} (hm : m ≠ 0)
    (h : r ^ m = 1) : r = 1 ∨ r = -1 := by
  have habs_pow : |r| ^ m = 1 := by rw [← abs_pow, h, abs_one]
  have habs : |r| = 1 := by
    rcases lt_trichotomy |r| 1 with hlt | heq | hgt
    · exact absurd habs_pow (ne_of_lt (pow_lt_one₀ (abs_nonneg r) hlt hm))
    · exact heq
    · exact absurd habs_pow (ne_of_gt (one_lt_pow₀ hgt hm))
  exact eq_or_eq_neg_of_abs_eq habs

/-- The only possible real root of `staircasePoly ℝ n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) is
`-1`. -/
theorem eq_neg_one_of_isRoot_staircasePoly_real {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) {r : ℝ}
    (hr : (staircasePoly ℝ n h).IsRoot r) : r = -1 := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  obtain ⟨hr1, hpow | hpow⟩ := (isRoot_staircasePoly_iff_pow_eq_one hh1 hh2).mp hr
  · exact (real_eq_one_or_neg_one_of_pow_eq_one (by omega) hpow).resolve_left hr1
  · exact (real_eq_one_or_neg_one_of_pow_eq_one (by omega) hpow).resolve_left hr1

/-- The only possible real root of any real staircase palindromic polynomial `P : ℝ[X]` is `-1`. -/
theorem IsStaircasePalindromic.eq_neg_one_of_isRoot_real {n h : ℕ} {P : ℝ[X]}
    (hP : IsStaircasePalindromic n h P) {r : ℝ} (hr : P.IsRoot r) : r = -1 :=
  eq_neg_one_of_isRoot_staircasePoly_real hP.one_le_height hP.height_le
    (hP.eq_staircasePoly ▸ hr)

/-- Evaluation of `allOnePoly R m` at `-1` over any ring `R` equals `1` if `m` is even and `0` if
`m` is odd. -/
theorem eval_neg_one_allOnePoly {R : Type*} [Ring R] (m : ℕ) :
    (allOnePoly R m).eval (-1) = if Even m then 1 else 0 := by
  induction m with
  | zero =>
    rw [allOnePoly_zero, Polynomial.eval_one]
    simp
  | succ k ih =>
    have hsucc := congr_arg (Polynomial.eval (-1 : R)) (allOnePoly_succ R k)
    rw [Polynomial.eval_add, Polynomial.eval_X_pow, ih] at hsucc
    rw [hsucc]
    rcases Nat.even_or_odd k with hk | hk
    · have hodd : Odd (k + 1) := hk.add_one
      have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hodd
      simp [hk, hnot, hodd.neg_one_pow]
    · have hev : Even (k + 1) := hk.add_one
      have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp [hnot, hev, hev.neg_one_pow]

/-- Over any nontrivial ring `R`, `-1` is a root of `allOnePoly R m` if and only if `m` is odd. -/
theorem isRoot_neg_one_allOnePoly_iff {R : Type*} [Ring R] [Nontrivial R] {m : ℕ} :
    (allOnePoly R m).IsRoot (-1) ↔ Odd m := by
  rw [Polynomial.IsRoot.def, eval_neg_one_allOnePoly]
  split_ifs with hm
  · simp [Nat.not_odd_iff_even.mpr hm]
  · simp [Nat.not_even_iff_odd.mp hm]

/-- Evaluation of `staircasePoly R n h` at `-1` over any commutative ring `R` equals `0` when
`Odd n ∨ Even h` and `1` otherwise, for `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem eval_neg_one_staircasePoly {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    (staircasePoly R n h).eval (-1) = if Odd n ∨ Even h then 0 else 1 := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  have hpar : (Even (h - 1) ∧ Even (n + 1 - h)) ↔ ¬ (Odd n ∨ Even h) := by
    simp only [Nat.even_iff, Nat.odd_iff]
    omega
  rw [staircasePoly_eq_mul_allOnePoly hh1 hh2, Polynomial.eval_mul, eval_neg_one_allOnePoly,
    eval_neg_one_allOnePoly, ite_mul, one_mul, zero_mul, ← ite_and]
  by_cases hp : Odd n ∨ Even h
  · have hne : ¬ (Even (h - 1) ∧ Even (n + 1 - h)) := fun hc ↦ hpar.mp hc hp
    simp [hp, hne]
  · have hev : Even (h - 1) ∧ Even (n + 1 - h) := hpar.mpr hp
    simp [hp, hev]

/-- Over any characteristic-zero commutative ring `R`, `-1` is a root of `staircasePoly R n h`
(`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) if and only if either `n` is odd or `h` is even. -/
theorem isRoot_neg_one_staircasePoly_iff {R : Type*} [CommRing R] [CharZero R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    (staircasePoly R n h).IsRoot (-1) ↔ Odd n ∨ Even h := by
  rw [Polynomial.IsRoot.def, eval_neg_one_staircasePoly hh1 hh2]
  split_ifs with hpar
  · simp [hpar]
  · simp [hpar]

/-- Over any characteristic-zero commutative ring `R`, `-1` is a root of a staircase palindromic
polynomial `P` of degree `n` and height `h` if and only if either `n` is odd, or both `n` and `h`
are even. -/
theorem IsStaircasePalindromic.isRoot_neg_one_iff {R : Type*} [CommRing R] [CharZero R]
    {n h : ℕ} {P : R[X]} (hP : IsStaircasePalindromic n h P) :
    P.IsRoot (-1) ↔ Odd n ∨ (Even n ∧ Even h) := by
  rw [hP.eq_staircasePoly, isRoot_neg_one_staircasePoly_iff hP.one_le_height hP.height_le]
  rcases Nat.even_or_odd n with hn | hn
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
    simp [hn, hno]
  · simp [hn]

/-- A real staircase polynomial `staircasePoly ℝ n h` (`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`) admits a
real root if and only if `Odd n ∨ Even h`. -/
theorem exists_isRoot_real_staircasePoly_iff {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    (∃ r : ℝ, (staircasePoly ℝ n h).IsRoot r) ↔ Odd n ∨ Even h := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hpar ↦ ⟨-1, (isRoot_neg_one_staircasePoly_iff hh1 hh2).mpr hpar⟩⟩
  have hr_eq := eq_neg_one_of_isRoot_staircasePoly_real hh1 hh2 hr
  rw [hr_eq] at hr
  exact (isRoot_neg_one_staircasePoly_iff hh1 hh2).mp hr

/-- A real staircase palindromic polynomial `P : ℝ[X]` of degree `n` and height `h` admits a real
root if and only if `Odd n ∨ (Even n ∧ Even h)`. -/
theorem IsStaircasePalindromic.exists_isRoot_real_iff {n h : ℕ} {P : ℝ[X]}
    (hP : IsStaircasePalindromic n h P) :
    (∃ r : ℝ, P.IsRoot r) ↔ Odd n ∨ (Even n ∧ Even h) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hpar ↦ ⟨-1, hP.isRoot_neg_one_iff.mpr hpar⟩⟩
  have hr_eq := hP.eq_neg_one_of_isRoot_real hr
  rw [hr_eq] at hr
  exact hP.isRoot_neg_one_iff.mp hr

/-- The worked example `S(x, 4, 3) = (x^2 + x + 1)^2` has no real roots. -/
theorem not_isRoot_real_staircasePoly_four_three (r : ℝ) :
    ¬ (staircasePoly ℝ 4 3).IsRoot r := by
  have hh2 : 3 ≤ ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  intro hr
  have hpar := (exists_isRoot_real_staircasePoly_iff (by omega) hh2).mp ⟨r, hr⟩
  simp only [Nat.odd_iff, Nat.even_iff] at hpar
  omega

/-- Counterexample over `ℝ[X]` (`n = 6, h = 4`) showing that `-1` is a root of `staircasePoly ℝ 6 4`
even though `n = 6` is even and `h = 4 ≠ 2`. -/
theorem counterexample_remark_neg_one_root :
    1 ≤ (6 : ℕ) ∧
      IsStaircasePalindromic 6 4 (staircasePoly ℝ 6 4) ∧
      (staircasePoly ℝ 6 4).IsRoot (-1) ∧
      ¬ (Odd 6 ∨ (Even 6 ∧ 4 = 2)) := by
  have hh2 : 4 ≤ ⌈(((6 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  refine ⟨by omega, isStaircasePalindromic_staircasePoly (by omega) hh2,
    (isRoot_neg_one_staircasePoly_iff (by omega) hh2).mpr (Or.inr (by decide)), ?_⟩
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

end Papers.arxiv_2012_15663
