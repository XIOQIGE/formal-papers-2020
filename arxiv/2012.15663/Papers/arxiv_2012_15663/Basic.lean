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

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Roots of Unity, All-One Polynomials, and Staircase Palindromic Factorization

This module formalizes Sections 2 and 3 (through the cyclotomic factorization of staircase
palindromic polynomials) of Rabi K. C. and Abdalnaser Algoud, *Staircase palindromic polynomials*
(`arXiv:2012.15663v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15663.unitRootGenerator`: the standard complex primitive `n`-th root of
  unity `exp (2 * π * I / n)`, with trigonometric expansion, injectivity of powers on `range n`,
  and linear factorization of `X ^ n - 1` over `ℂ`.
* `Papers.arxiv_2012_15663.cyclotomic_int_unique_divisor`: characterization of the `n`-th
  cyclotomic polynomial `Polynomial.cyclotomic n ℤ` as the unique monic irreducible divisor of
  `X ^ n - 1` in `ℤ[X]` not dividing `X ^ k - 1` for `1 ≤ k < n`.
* `Papers.arxiv_2012_15663.allOnePoly`, `Papers.arxiv_2012_15663.IsAllOnePoly`: the degree-`n`
  all-one polynomial `∑ i ∈ range (n + 1), X ^ i` and its coefficient predicate, together with
  cyclotomic prime and divisor-product identities.
* `Papers.arxiv_2012_15663.IsStaircasePalindromic`,
  `Papers.arxiv_2012_15663.staircasePoly`: predicate and explicit constructor `S(x, n, h)` for
  staircase palindromic polynomials of degree `n` and height `h`, equivalence between the predicate
  and constructor, height injectivity, and exact count `⌈((n : ℝ) + 1) / 2⌉₊` over characteristic
  zero semirings.
* `Papers.arxiv_2012_15663.staircasePoly_eq_three_sums`,
  `Papers.arxiv_2012_15663.staircasePoly_eq_mul_allOnePoly`: three-sum decomposition of
  `S(x, n, h)` and factorization as the product of two all-one polynomials of degrees `h - 1` and
  `n + 1 - h`.
* `Papers.arxiv_2012_15663.staircasePoly_eq_prod_cyclotomic`,
  `Papers.arxiv_2012_15663.staircasePoly_one_eq_prod_cyclotomic`: factorization of `S(x, n, h)`
  into products of cyclotomic polynomials indexed by nontrivial divisors of `h` and `n + 2 - h`
  (and of `n + 1` when `h = 1`).

## Source correspondence

* `main.tex` (`arXiv:2012.15663v1`):
  * Section 2.1 (Roots of unity, lines 125–162): `unitRootGenerator`, `unitRootGenerator_def`,
    `unitRootGenerator_eq_cos_add_sin`, `isPrimitiveRoot_unitRootGenerator`,
    `injOn_pow_unitRootGenerator`, `X_pow_sub_one_eq_prod_unitRootGenerator`,
    `cyclotomic_int_spec`, `eq_cyclotomic_int_of_irreducible_dvd`,
    `cyclotomic_int_unique_divisor`.
  * Section 2.1, prime cyclotomic lemma (Lemma 2.2, lines 164–169):
    `cyclotomic_prime_eq_allOnePoly`.
  * Theorem 2.3 (lines 173–178): `X_pow_sub_one_eq_prod_cyclotomic`,
    `prod_cyclotomic_erase_one_eq_allOnePoly`.
  * Section 2.2 (Elementary polynomial definitions, lines 181–200): `allOnePoly`, `allOnePoly_def`,
    `allOnePoly_zero`, `allOnePoly_succ`, `coeff_allOnePoly`, `eval_allOnePoly`, `map_allOnePoly`,
    `comp_allOnePoly`, `natDegree_allOnePoly`, `monic_allOnePoly`, `isSelfReciprocal_allOnePoly`,
    `allOnePoly_mul_X_sub_one`, `IsAllOnePoly`, `isAllOnePoly_def`, `isAllOnePoly_iff`,
    `isAllOnePoly_allOnePoly`, `isAllOnePoly_iff_eq_allOnePoly`.
  * Section 3, staircase palindromic definition and count (Definition 3.1, lines 214–225):
    `ceil_add_one_div_two`, `IsStaircasePalindromic`, `isStaircasePalindromic_def`,
    `isStaircasePalindromic_iff`, `IsStaircasePalindromic.monic`,
    `IsStaircasePalindromic.natDegree_eq`, `IsStaircasePalindromic.isSelfReciprocal`,
    `IsStaircasePalindromic.one_le_height`, `IsStaircasePalindromic.height_le`,
    `IsStaircasePalindromic.coeff_ramp`, `IsStaircasePalindromic.coeff_plateau`, `staircasePoly`,
    `staircasePoly_def`, `coeff_staircasePoly`, `map_staircasePoly`, `eval_staircasePoly`,
    `comp_staircasePoly`, `staircasePoly_one`, `coeff_staircasePoly_zero`,
    `coeff_staircasePoly_self`, `coeff_staircasePoly_one`, `coeff_staircasePoly_one_one`,
    `coeff_staircasePoly_one_of_two_le`, `coeff_staircasePoly_half`, `eval_zero_staircasePoly`,
    `natDegree_staircasePoly`, `monic_staircasePoly`, `isSelfReciprocal_staircasePoly`,
    `isStaircasePalindromic_staircasePoly`, `IsStaircasePalindromic.eq_staircasePoly`,
    `isStaircasePalindromic_iff_eq_staircasePoly`, `staircasePoly_injective_height`,
    `ncard_setOf_isStaircasePalindromic`.
  * Lemma 3.2 (lines 286–331): `staircasePoly_eq_three_sums`,
    `staircasePoly_eq_mul_allOnePoly`, `IsStaircasePalindromic.exists_eq_mul_allOnePoly`,
    `counterexample_lem_all1_lower_index`, `counterexample_lem_all1_third_sum_exponent`.
  * Theorem 3.3, Eqs. (3.1)–(3.3) (lines 333–377): `staircasePoly_eq_prod_cyclotomic_of_pos`,
    `staircasePoly_eq_prod_cyclotomic`, `staircasePoly_one_eq_prod_cyclotomic`,
    `IsStaircasePalindromic.eq_prod_cyclotomic`, `IsStaircasePalindromic.eq_prod_cyclotomic_one`.

## Formalization Notes

* In Lemma 3.2 (`main.tex` lines 289 and 293), the displayed statement writes the third
  sum as `∑_{i=1}^{h} (h - i) x^{i + n}` instead of `∑_{i=1}^{h-1} (h - i) x^{n + 1 - h + i}` (as
  derived on line 327 of the proof) and starts the two all-one factor sums at `i = 1` and `j = 1`
  instead of `0` (whereas line 302 of the proof expands `(1 + x + ⋯ + x^ℓ)(1 + x + ⋯ + x^m)`). For
  `n = 2, h = 2` (`S(x, 2, 2) = x^2 + 2x + 1` over `ℝ[X]`), the literal displayed formulas fail as
  shown in `counterexample_lem_all1_lower_index` and `counterexample_lem_all1_third_sum_exponent`;
  the repaired identities matching the proof are formalized in `staircasePoly_eq_three_sums`,
  `staircasePoly_eq_mul_allOnePoly`, and `IsStaircasePalindromic.exists_eq_mul_allOnePoly`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2012_15663

/-! ### Section 2.1: Roots of Unity and Cyclotomic Uniqueness -/

/-- The canonical complex generator `exp (2 * π * I / n)` of the `n`-th roots of unity. -/
noncomputable def unitRootGenerator (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- Unfolding identity for `unitRootGenerator`. -/
theorem unitRootGenerator_def (n : ℕ) :
    unitRootGenerator n = Complex.exp (2 * Real.pi * Complex.I / n) := rfl

/-- Trigonometric expansion `cos (2π / n) + i sin (2π / n)` of `unitRootGenerator n`. -/
theorem unitRootGenerator_eq_cos_add_sin (n : ℕ) :
    unitRootGenerator n =
      Complex.cos (2 * Real.pi / n) + Complex.I * Complex.sin (2 * Real.pi / n) := by
  have hexp : (2 * Real.pi * Complex.I / n : ℂ) = (2 * Real.pi / n : ℂ) * Complex.I := by ring
  rw [unitRootGenerator, hexp, Complex.exp_mul_I]
  ring

/-- For `1 ≤ n`, `unitRootGenerator n` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_unitRootGenerator {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (unitRootGenerator n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

/-- For `1 ≤ n`, the powers `k ↦ unitRootGenerator n ^ k` are distinct on `Finset.range n`. -/
theorem injOn_pow_unitRootGenerator {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun k : ℕ ↦ unitRootGenerator n ^ k) (Finset.range n) := by
  have hζ := isPrimitiveRoot_unitRootGenerator hn
  have hζ0 : unitRootGenerator n ≠ 0 := hζ.ne_zero (by omega)
  have haux : ∀ {a b : ℕ}, a ≤ b → b < n →
      unitRootGenerator n ^ a = unitRootGenerator n ^ b → a = b := by
    intro a b hab hbn heq
    have hpow : unitRootGenerator n ^ (b - a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a hζ0)
      rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, heq]
    have hdvd : n ∣ b - a := hζ.dvd_of_pow_eq_one (b - a) hpow
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases le_total i j with hij | hji
  · exact haux hij hj heq
  · exact (haux hji hi heq.symm).symm

/-- For `1 ≤ n`, `X ^ n - 1` factors over `ℂ` into linear factors indexed by `0, …, n - 1`
generated by `unitRootGenerator n`. -/
theorem X_pow_sub_one_eq_prod_unitRootGenerator {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : ℂ[X]) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (unitRootGenerator n ^ k)) := by
  have hζ := isPrimitiveRoot_unitRootGenerator hn
  have : NeZero n := ⟨by omega⟩
  have himg :
      (Finset.range n).image (fun k : ℕ ↦ unitRootGenerator n ^ k) =
        Polynomial.nthRootsFinset n (1 : ℂ) := by
    ext μ
    simp only [Finset.mem_image, Finset.mem_range, Polynomial.mem_nthRootsFinset (by omega : 0 < n)]
    refine ⟨?_, fun hμ ↦ hζ.eq_pow_of_pow_eq_one hμ⟩
    rintro ⟨k, -, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < n) hζ, ← himg,
    Finset.prod_image (injOn_pow_unitRootGenerator hn)]

/-- For `1 ≤ n`, `Polynomial.cyclotomic n ℤ` is monic, irreducible in `ℤ[X]`, divides `X ^ n - 1`,
and does not divide `X ^ k - 1` for any `1 ≤ k < n`. -/
theorem cyclotomic_int_spec {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.cyclotomic n ℤ).Monic ∧
      Irreducible (Polynomial.cyclotomic n ℤ) ∧
      Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ n - 1 ∧
      ∀ k, 1 ≤ k → k < n → ¬ Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ k - 1 := by
  refine ⟨Polynomial.cyclotomic.monic n ℤ, Polynomial.cyclotomic.irreducible (by omega),
    Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ, ?_⟩
  intro k hk1 hkn hdvd
  have hdvdC : Polynomial.cyclotomic n ℂ ∣ (Polynomial.X ^ k - 1 : ℂ[X]) := by
    simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one] using Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
  have hζ := isPrimitiveRoot_unitRootGenerator hn
  have hroot : (Polynomial.cyclotomic n ℂ).IsRoot (unitRootGenerator n) :=
    hζ.isRoot_cyclotomic (by omega)
  have heval : Polynomial.eval (unitRootGenerator n) (Polynomial.X ^ k - 1 : ℂ[X]) = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvdC hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, sub_eq_zero] at heval
  have hnk : n ∣ k := hζ.dvd_of_pow_eq_one k heval
  have hle : n ≤ k := Nat.le_of_dvd (by omega) hnk
  omega

private lemma exists_dvd_of_prime_dvd_prod {M ι : Type*} [CommMonoidWithZero M] {p : M}
    (hp : Prime p) {s : Finset ι} {f : ι → M} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hps
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

/-- Any monic irreducible integer polynomial dividing `X ^ n - 1` (with `1 ≤ n`) that does not
divide `X ^ k - 1` for `1 ≤ k < n` equals `Polynomial.cyclotomic n ℤ`. -/
theorem eq_cyclotomic_int_of_irreducible_dvd {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hmon : P.Monic) (hirr : Irreducible P) (hdvd : P ∣ Polynomial.X ^ n - 1)
    (hndvd : ∀ k, 1 ≤ k → k < n → ¬ P ∣ Polynomial.X ^ k - 1) :
    P = Polynomial.cyclotomic n ℤ := by
  have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ] at hdvd
  obtain ⟨d, hd_mem, hPd⟩ := exists_dvd_of_prime_dvd_prod hprime hdvd
  obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
  have hassoc : Associated P (Polynomial.cyclotomic d ℤ) :=
    Irreducible.associated_of_dvd hirr (Polynomial.cyclotomic.irreducible hd_pos) hPd
  have hPeq : P = Polynomial.cyclotomic d ℤ :=
    Polynomial.eq_of_monic_of_associated hmon (Polynomial.cyclotomic.monic d ℤ) hassoc
  rcases eq_or_lt_of_le hd_le with rfl | hlt
  · exact hPeq
  · exfalso
    exact hndvd d hd_pos hlt (hPeq ▸ Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ)

/-- Uniqueness characterization of `Polynomial.cyclotomic n ℤ` for `1 ≤ n` as the unique monic
irreducible divisor of `X ^ n - 1` in `ℤ[X]` not dividing `X ^ k - 1` for any `1 ≤ k < n`. -/
theorem cyclotomic_int_unique_divisor {n : ℕ} (hn : 1 ≤ n) :
    ∃! P : ℤ[X],
      P.Monic ∧ Irreducible P ∧ P ∣ Polynomial.X ^ n - 1 ∧
        ∀ k, 1 ≤ k → k < n → ¬ P ∣ Polynomial.X ^ k - 1 := by
  refine ⟨Polynomial.cyclotomic n ℤ, cyclotomic_int_spec hn, ?_⟩
  rintro P ⟨hmon, hirr, hdvd, hndvd⟩
  exact eq_cyclotomic_int_of_irreducible_dvd hn hmon hirr hdvd hndvd

/-! ### Section 2.2: All-One Polynomials and Cyclotomic Factorizations -/

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eval_finset_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma finset_sum_comp {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (q : R[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

/-- The degree-`n` all-one polynomial `1 + X + X ^ 2 + ⋯ + X ^ n` over a semiring `R`. -/
noncomputable def allOnePoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i

/-- Unfolding identity for `allOnePoly`. -/
theorem allOnePoly_def (R : Type*) [Semiring R] (n : ℕ) :
    allOnePoly R n = ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i := rfl

@[simp]
theorem allOnePoly_zero (R : Type*) [Semiring R] : allOnePoly R 0 = 1 := by
  simp [allOnePoly]

/-- Recurrence `allOnePoly R (n + 1) = allOnePoly R n + X ^ (n + 1)`. -/
theorem allOnePoly_succ (R : Type*) [Semiring R] (n : ℕ) :
    allOnePoly R (n + 1) = allOnePoly R n + Polynomial.X ^ (n + 1) := by
  rw [allOnePoly, Finset.sum_range_succ, ← allOnePoly]

@[simp, grind =]
theorem coeff_allOnePoly (R : Type*) [Semiring R] (n k : ℕ) :
    (allOnePoly R n).coeff k = if k ≤ n then 1 else 0 := by
  rw [allOnePoly, coeff_finset_sum]
  simp_rw [Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr fun hkb ↦ absurd hkb.symm hbk
    · intro hmem
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    exact ite_eq_right_iff.mpr fun hki ↦ by omega

/-- Evaluation of `allOnePoly R n` at `x : R` equals the geometric sum
`∑ i ∈ range (n + 1), x ^ i`. -/
theorem eval_allOnePoly {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    (allOnePoly R n).eval x = ∑ i ∈ Finset.range (n + 1), x ^ i := by
  rw [allOnePoly, eval_finset_sum_eq]
  simp_rw [Polynomial.eval_X_pow]

@[simp]
theorem map_allOnePoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (allOnePoly R n).map f = allOnePoly S n := by
  simp [allOnePoly, Polynomial.map_sum]

/-- Composition of `allOnePoly R n` with a polynomial `p : R[X]`. -/
theorem comp_allOnePoly {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) :
    (allOnePoly R n).comp p = ∑ i ∈ Finset.range (n + 1), p ^ i := by
  rw [allOnePoly, finset_sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.X_pow_comp]

/-- Over a nontrivial semiring `R`, `allOnePoly R n` has natural degree `n`. -/
theorem natDegree_allOnePoly {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    (allOnePoly R n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_allOnePoly]
    split_ifs with hkn
    · omega
    · rfl
  · simp

/-- Over any semiring `R`, `allOnePoly R n` is monic. -/
theorem monic_allOnePoly (R : Type*) [Semiring R] (n : ℕ) : (allOnePoly R n).Monic := by
  nontriviality R
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_allOnePoly, coeff_allOnePoly]
  simp

/-- Over any semiring `R`, `allOnePoly R n` is self-reciprocal (palindromic). -/
theorem isSelfReciprocal_allOnePoly (R : Type*) [Semiring R] (n : ℕ) :
    (allOnePoly R n).IsSelfReciprocal := by
  nontriviality R
  rw [Polynomial.isSelfReciprocal_iff_coeff, natDegree_allOnePoly]
  intro k hk
  have hsub : n - k ≤ n := Nat.sub_le n k
  simp [hk, hsub]

/-- Telescoping product identity `allOnePoly R n * (X - 1) = X ^ (n + 1) - 1` over any ring `R`. -/
theorem allOnePoly_mul_X_sub_one (R : Type*) [Ring R] (n : ℕ) :
    allOnePoly R n * (Polynomial.X - 1) = Polynomial.X ^ (n + 1) - 1 := by
  rw [allOnePoly, geom_sum_mul]

/-- Predicate characterizing nonzero polynomials all of whose coefficients up to `natDegree` equal
`1`. -/
def IsAllOnePoly {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  P ≠ 0 ∧ ∀ i ≤ P.natDegree, P.coeff i = 1

/-- Unfolding equivalence for `IsAllOnePoly`. -/
theorem isAllOnePoly_def {R : Type*} [Semiring R] (P : R[X]) :
    IsAllOnePoly P ↔ P ≠ 0 ∧ ∀ i ≤ P.natDegree, P.coeff i = 1 := Iff.rfl

@[simp, grind =]
theorem isAllOnePoly_iff {R : Type*} [Semiring R] {P : R[X]} :
    IsAllOnePoly P ↔ P ≠ 0 ∧ ∀ i ≤ P.natDegree, P.coeff i = 1 := Iff.rfl

/-- Over a nontrivial semiring `R`, `allOnePoly R n` satisfies `IsAllOnePoly`. -/
theorem isAllOnePoly_allOnePoly {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    IsAllOnePoly (allOnePoly R n) := by
  rw [isAllOnePoly_iff, natDegree_allOnePoly]
  refine ⟨(monic_allOnePoly R n).ne_zero, fun i hi ↦ ?_⟩
  simp [hi]

/-- Over a nontrivial semiring `R`, `P` satisfies `IsAllOnePoly` if and only if
`P = allOnePoly R P.natDegree`. -/
theorem isAllOnePoly_iff_eq_allOnePoly {R : Type*} [Semiring R] [Nontrivial R] {P : R[X]} :
    IsAllOnePoly P ↔ P = allOnePoly R P.natDegree := by
  refine ⟨fun ⟨_, hcoeff⟩ ↦ ?_, fun hP ↦ ?_⟩
  · ext k
    rw [coeff_allOnePoly]
    split_ifs with hk
    · exact hcoeff k hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · nth_rw 1 [hP]
    exact isAllOnePoly_allOnePoly P.natDegree

/-- For a prime `k`, the `k`-th cyclotomic polynomial over any ring `R` equals
`allOnePoly R (k - 1)`. -/
theorem cyclotomic_prime_eq_allOnePoly (R : Type*) [Ring R] {k : ℕ} (hk : k.Prime) :
    Polynomial.cyclotomic k R = allOnePoly R (k - 1) := by
  have : Fact k.Prime := ⟨hk⟩
  rw [Polynomial.cyclotomic_prime, allOnePoly, Nat.sub_add_cancel hk.one_le]

/-- For `1 ≤ n` and any commutative ring `R`, `X ^ n - 1` equals the product of
`Polynomial.cyclotomic d R` over all divisors `d` of `n`. -/
theorem X_pow_sub_one_eq_prod_cyclotomic (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : R[X]) = ∏ d ∈ n.divisors, Polynomial.cyclotomic d R :=
  (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) R).symm

/-- Over any commutative ring `R`, the product of `Polynomial.cyclotomic d R` over all divisors
`d ≠ 1` of `n + 1` equals `allOnePoly R n`. -/
theorem prod_cyclotomic_erase_one_eq_allOnePoly (R : Type*) [CommRing R] (n : ℕ) :
    ∏ d ∈ (n + 1).divisors.erase 1, Polynomial.cyclotomic d R = allOnePoly R n := by
  rw [Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos n) R, allOnePoly]

/-! ### Section 3: Staircase Palindromic Polynomials -/

/-- Exact natural ceiling identity `⌈((n : ℝ) + 1) / 2⌉₊ = (n + 2) / 2`. -/
@[simp]
theorem ceil_add_one_div_two (n : ℕ) : ⌈((n : ℝ) + 1) / 2⌉₊ = (n + 2) / 2 := by
  set m : ℕ := (n + 2) / 2
  have hm : m ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hm]
  have h1 : (2 * (m - 1) : ℕ) < n + 1 := by omega
  have h2 : n + 1 ≤ (2 * m : ℕ) := by omega
  have h1' : ((2 * (m - 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
  have h2' : ((n + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h1' h2'
  constructor <;> linarith

/-- Predicate characterizing a staircase palindromic (SP) polynomial `P : R[X]` of degree `n` and
height `h`: `P` is monic, of natural degree `n`, self-reciprocal, with `1 ≤ h ≤ ⌈(n + 1) / 2⌉₊`,
symmetric linear ramps `a_ℓ = a_{n - ℓ} = ℓ + 1` for `0 ≤ ℓ < h`, and central plateau `a_j = h`
for `h - 1 ≤ j ≤ n + 1 - h`. -/
def IsStaircasePalindromic {R : Type*} [Semiring R] (n h : ℕ) (P : R[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ P.IsSelfReciprocal ∧
    1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧
    (∀ ℓ < h, P.coeff ℓ = (ℓ + 1 : R) ∧ P.coeff (n - ℓ) = (ℓ + 1 : R)) ∧
    (∀ j, h - 1 ≤ j → j ≤ n + 1 - h → P.coeff j = (h : R))

/-- Unfolding equivalence for `IsStaircasePalindromic`. -/
theorem isStaircasePalindromic_def {R : Type*} [Semiring R] (n h : ℕ) (P : R[X]) :
    IsStaircasePalindromic n h P ↔
      P.Monic ∧ P.natDegree = n ∧ P.IsSelfReciprocal ∧
        1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧
        (∀ ℓ < h, P.coeff ℓ = (ℓ + 1 : R) ∧ P.coeff (n - ℓ) = (ℓ + 1 : R)) ∧
        (∀ j, h - 1 ≤ j → j ≤ n + 1 - h → P.coeff j = (h : R)) := Iff.rfl

@[simp, grind =]
theorem isStaircasePalindromic_iff {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]} :
    IsStaircasePalindromic n h P ↔
      P.Monic ∧ P.natDegree = n ∧ P.IsSelfReciprocal ∧
        1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧
        (∀ ℓ < h, P.coeff ℓ = (ℓ + 1 : R) ∧ P.coeff (n - ℓ) = (ℓ + 1 : R)) ∧
        (∀ j, h - 1 ≤ j → j ≤ n + 1 - h → P.coeff j = (h : R)) := Iff.rfl

/-- Every staircase palindromic polynomial is monic. -/
theorem IsStaircasePalindromic.monic {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) : P.Monic := hP.1

/-- Every staircase palindromic polynomial of degree parameter `n` has `P.natDegree = n`. -/
theorem IsStaircasePalindromic.natDegree_eq {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) : P.natDegree = n := hP.2.1

/-- Every staircase palindromic polynomial is self-reciprocal. -/
theorem IsStaircasePalindromic.isSelfReciprocal {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) : P.IsSelfReciprocal := hP.2.2.1

/-- Lower bound `1 ≤ h` on the height of a staircase palindromic polynomial. -/
theorem IsStaircasePalindromic.one_le_height {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) : 1 ≤ h := hP.2.2.2.1

/-- Upper bound `h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` on the height of a staircase palindromic polynomial. -/
theorem IsStaircasePalindromic.height_le {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ := hP.2.2.2.2.1

/-- Symmetric ramp coefficients of a staircase palindromic polynomial for `ℓ < h`. -/
theorem IsStaircasePalindromic.coeff_ramp {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) {ℓ : ℕ} (hℓ : ℓ < h) :
    P.coeff ℓ = (ℓ + 1 : R) ∧ P.coeff (n - ℓ) = (ℓ + 1 : R) := hP.2.2.2.2.2.1 ℓ hℓ

/-- Central plateau coefficients of a staircase palindromic polynomial for
`h - 1 ≤ j ≤ n + 1 - h`. -/
theorem IsStaircasePalindromic.coeff_plateau {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) {j : ℕ} (hj1 : h - 1 ≤ j) (hj2 : j ≤ n + 1 - h) :
    P.coeff j = (h : R) := hP.2.2.2.2.2.2 j hj1 hj2

/-- Explicit staircase palindromic polynomial `S(x, n, h)` over a semiring `R`, with `k`-th
coefficient `min (min (k + 1) (n + 1 - k)) h` for `0 ≤ k ≤ n`. -/
noncomputable def staircasePoly (R : Type*) [Semiring R] (n h : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((min (min (k + 1) (n + 1 - k)) h : ℕ) : R) * Polynomial.X ^ k

/-- Unfolding identity for `staircasePoly`. -/
theorem staircasePoly_def (R : Type*) [Semiring R] (n h : ℕ) :
    staircasePoly R n h =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((min (min (k + 1) (n + 1 - k)) h : ℕ) : R) * Polynomial.X ^ k := rfl

@[simp, grind =]
theorem coeff_staircasePoly (R : Type*) [Semiring R] (n h k : ℕ) :
    (staircasePoly R n h).coeff k =
      if k ≤ n then ((min (min (k + 1) (n + 1 - k)) h : ℕ) : R) else 0 := by
  rw [staircasePoly, coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr fun hkb ↦ absurd hkb.symm hbk
    · intro hmem
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    exact ite_eq_right_iff.mpr fun hki ↦ by omega

@[simp]
theorem map_staircasePoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n h : ℕ) :
    (staircasePoly R n h).map f = staircasePoly S n h := by
  ext k
  rw [Polynomial.coeff_map, coeff_staircasePoly, coeff_staircasePoly]
  split_ifs <;> simp

/-- Evaluation of `staircasePoly R n h` at `x : R`. -/
theorem eval_staircasePoly {R : Type*} [Semiring R] (n h : ℕ) (x : R) :
    (staircasePoly R n h).eval x =
      ∑ k ∈ Finset.range (n + 1),
        ((min (min (k + 1) (n + 1 - k)) h : ℕ) : R) * x ^ k := by
  simp [staircasePoly, eval_finset_sum_eq]

/-- Composition of `staircasePoly R n h` with a polynomial `q : R[X]`. -/
theorem comp_staircasePoly {R : Type*} [Semiring R] (n h : ℕ) (q : R[X]) :
    (staircasePoly R n h).comp q =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((min (min (k + 1) (n + 1 - k)) h : ℕ) : R) * q ^ k := by
  rw [staircasePoly, finset_sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_comp]

/-- At height `h = 1`, `staircasePoly R n 1` coincides with `allOnePoly R n`. -/
theorem staircasePoly_one (R : Type*) [Semiring R] (n : ℕ) :
    staircasePoly R n 1 = allOnePoly R n := by
  ext k
  rw [coeff_staircasePoly, coeff_allOnePoly]
  split_ifs with hk
  · have hmin : min (min (k + 1) (n + 1 - k)) 1 = 1 := by omega
    simp [hmin]
  · rfl

/-- Constant coefficient of `staircasePoly R n h` when `1 ≤ h`. -/
theorem coeff_staircasePoly_zero {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).coeff 0 = 1 := by
  rw [coeff_staircasePoly, ite_eq_left_iff.mpr fun h0 ↦ absurd (Nat.zero_le n) h0]
  have hmin : min (min (0 + 1) (n + 1 - 0)) h = 1 := by omega
  rw [hmin, Nat.cast_one]

/-- Leading degree-`n` coefficient of `staircasePoly R n h` when `1 ≤ h`. -/
theorem coeff_staircasePoly_self {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).coeff n = 1 := by
  rw [coeff_staircasePoly, ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn]
  have hmin : min (min (n + 1) (n + 1 - n)) h = 1 := by omega
  rw [hmin, Nat.cast_one]

/-- Linear coefficient `(staircasePoly R n h).coeff 1` when `1 ≤ n`. -/
theorem coeff_staircasePoly_one {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    (staircasePoly R n h).coeff 1 = ((min (min 2 n) h : ℕ) : R) := by
  rw [coeff_staircasePoly]
  have hsub : n + 1 - 1 = n := by omega
  simp [hn, hsub]

/-- Linear coefficient of `staircasePoly R n 1` when `1 ≤ n`. -/
theorem coeff_staircasePoly_one_one {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    (staircasePoly R n 1).coeff 1 = 1 := by
  rw [coeff_staircasePoly_one hn]
  have hmin : min (min 2 n) 1 = 1 := by omega
  simp [hmin]

/-- Linear coefficient of `staircasePoly R n h` when `2 ≤ n` and `2 ≤ h`. -/
theorem coeff_staircasePoly_one_of_two_le {R : Type*} [Semiring R] {n h : ℕ}
    (hn : 2 ≤ n) (hh : 2 ≤ h) :
    (staircasePoly R n h).coeff 1 = 2 := by
  rw [coeff_staircasePoly_one (by omega)]
  have hmin : min (min 2 n) h = 2 := by omega
  simp [hmin]

/-- Evaluation `(staircasePoly R n h).eval 0 = 1` when `1 ≤ h`. -/
theorem eval_zero_staircasePoly {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_staircasePoly_zero hh]

/-- Over a nontrivial semiring `R`, `staircasePoly R n h` has natural degree `n` when `1 ≤ h`. -/
theorem natDegree_staircasePoly {R : Type*} [Semiring R] [Nontrivial R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_staircasePoly]
    split_ifs with hkn
    · omega
    · rfl
  · rw [coeff_staircasePoly_self hh]
    exact one_ne_zero

/-- Over any semiring `R`, `staircasePoly R n h` is monic when `1 ≤ h`. -/
theorem monic_staircasePoly {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).Monic := by
  nontriviality R
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_staircasePoly hh,
    coeff_staircasePoly_self hh]

/-- Over any semiring `R`, `staircasePoly R n h` is self-reciprocal when `1 ≤ h`. -/
theorem isSelfReciprocal_staircasePoly {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) :
    (staircasePoly R n h).IsSelfReciprocal := by
  nontriviality R
  rw [Polynomial.isSelfReciprocal_iff_coeff, natDegree_staircasePoly hh]
  intro k hk
  have hnk : n - k ≤ n := Nat.sub_le n k
  have hmin :
      min (min (k + 1) (n + 1 - k)) h = min (min (n - k + 1) (n + 1 - (n - k))) h := by omega
  simp [hk, hnk, hmin]

/-- Over a nontrivial semiring `R`, `staircasePoly R n h` satisfies `IsStaircasePalindromic n h`
whenever `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem isStaircasePalindromic_staircasePoly {R : Type*} [Semiring R] [Nontrivial R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    IsStaircasePalindromic n h (staircasePoly R n h) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  refine ⟨monic_staircasePoly hh1, natDegree_staircasePoly hh1,
    isSelfReciprocal_staircasePoly hh1, hh1, hh2, ?_, ?_⟩
  · intro ℓ hℓ
    have hℓn : ℓ ≤ n := by omega
    have hnℓ : n - ℓ ≤ n := Nat.sub_le n ℓ
    have hmin1 : min (min (ℓ + 1) (n + 1 - ℓ)) h = ℓ + 1 := by omega
    have hmin2 : min (min (n - ℓ + 1) (n + 1 - (n - ℓ))) h = ℓ + 1 := by omega
    exact ⟨by rw [coeff_staircasePoly]; simp [hℓn, hmin1],
      by rw [coeff_staircasePoly]; simp [hnℓ, hmin2]⟩
  · intro j hj1 hj2
    have hjn : j ≤ n := by omega
    have hmin : min (min (j + 1) (n + 1 - j)) h = h := by omega
    rw [coeff_staircasePoly]; simp [hjn, hmin]

/-- Middle coefficient `(staircasePoly R n h).coeff (n / 2) = h` for valid height `h`. -/
theorem coeff_staircasePoly_half {R : Type*} [Semiring R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    (staircasePoly R n h).coeff (n / 2) = (h : R) := by
  nontriviality R
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  exact (isStaircasePalindromic_staircasePoly hh1 hh2).coeff_plateau (by omega) (by omega)

/-- Every polynomial satisfying `IsStaircasePalindromic n h P` equals `staircasePoly R n h`. -/
theorem IsStaircasePalindromic.eq_staircasePoly {R : Type*} [Semiring R] {n h : ℕ} {P : R[X]}
    (hP : IsStaircasePalindromic n h P) :
    P = staircasePoly R n h := by
  have hh1 := hP.one_le_height
  have hh2 : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hP.height_le
  ext k
  rw [coeff_staircasePoly]
  split_ifs with hkn
  · by_cases hk1 : k < h
    · have hmin : min (min (k + 1) (n + 1 - k)) h = k + 1 := by omega
      rw [(hP.coeff_ramp hk1).1, hmin]
      push_cast
      rfl
    · by_cases hk2 : k ≤ n + 1 - h
      · have hmin : min (min (k + 1) (n + 1 - k)) h = h := by omega
        rw [hP.coeff_plateau (by omega) hk2, hmin]
      · have hℓ : n - k < h := by omega
        have hnk : n - (n - k) = k := by omega
        have hmin : min (min (k + 1) (n + 1 - k)) h = n - k + 1 := by omega
        have hr := (hP.coeff_ramp hℓ).2
        rw [hnk] at hr
        rw [hr, hmin]
        push_cast
        rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree_eq]; omega)

/-- Over a nontrivial semiring `R`, `IsStaircasePalindromic n h P` holds if and only if
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` and `P = staircasePoly R n h`. -/
theorem isStaircasePalindromic_iff_eq_staircasePoly {R : Type*} [Semiring R] [Nontrivial R]
    {n h : ℕ} {P : R[X]} :
    IsStaircasePalindromic n h P ↔
      1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧ P = staircasePoly R n h := by
  refine ⟨fun hP ↦ ⟨hP.one_le_height, hP.height_le, hP.eq_staircasePoly⟩, ?_⟩
  rintro ⟨hh1, hh2, rfl⟩
  exact isStaircasePalindromic_staircasePoly hh1 hh2

/-- Over a characteristic-zero semiring `R`, the height parameter `h` of `staircasePoly R n h` is
uniquely determined on `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem staircasePoly_injective_height {R : Type*} [Semiring R] [CharZero R] {n h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁' : h₁ ≤ ⌈((n : ℝ) + 1) / 2⌉₊)
    (hh₂ : 1 ≤ h₂) (hh₂' : h₂ ≤ ⌈((n : ℝ) + 1) / 2⌉₊)
    (heq : staircasePoly R n h₁ = staircasePoly R n h₂) :
    h₁ = h₂ := by
  have hc := congr_arg (fun P : R[X] ↦ P.coeff (n / 2)) heq
  rw [coeff_staircasePoly_half hh₁ hh₁', coeff_staircasePoly_half hh₂ hh₂'] at hc
  exact Nat.cast_injective hc

/-- Over any characteristic-zero semiring `R`, there are `⌈((n : ℝ) + 1) / 2⌉₊` staircase
palindromic polynomials of degree `n`. -/
theorem ncard_setOf_isStaircasePalindromic (R : Type*) [Semiring R] [CharZero R] (n : ℕ) :
    {P : R[X] | ∃ h, IsStaircasePalindromic n h P}.ncard = ⌈((n : ℝ) + 1) / 2⌉₊ := by
  let M := ⌈((n : ℝ) + 1) / 2⌉₊
  have hset :
      {P : R[X] | ∃ h, IsStaircasePalindromic n h P} =
        staircasePoly R n '' (Finset.Icc 1 M : Set ℕ) := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_Icc, Set.mem_Icc,
      isStaircasePalindromic_iff_eq_staircasePoly, M]
    exact ⟨fun ⟨h, hh1, hh2, hP⟩ ↦ ⟨h, ⟨hh1, hh2⟩, hP.symm⟩,
      fun ⟨h, ⟨hh1, hh2⟩, hP⟩ ↦ ⟨h, hh1, hh2, hP.symm⟩⟩
  have hinj : Set.InjOn (staircasePoly R n) (Finset.Icc 1 M : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hh₁ hh₂
    exact staircasePoly_injective_height hh₁.1 hh₁.2 hh₂.1 hh₂.2 heq
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-! ### Lemma 3.2 and Discrepancy Counterexamples: All-One Factorization -/

private lemma coeff_first_ramp_sum {R : Type*} [Semiring R] {h : ℕ} (hh1 : 1 ≤ h) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (h - 1), Polynomial.C (i : R) * Polynomial.X ^ (i - 1)).coeff k =
      if k + 1 < h then ((k + 1 : ℕ) : R) else 0 := by
  rw [coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro i hi hik; simp only [Finset.mem_Icc] at hi
      exact ite_eq_right_iff.mpr fun hki ↦ by omega
    · intro hmem; simp only [Finset.mem_Icc, not_and_or, not_le] at hmem; omega
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi; exact ite_eq_right_iff.mpr fun hki ↦ by omega

private lemma coeff_middle_plateau_sum {R : Type*} [Semiring R] (n h k : ℕ) :
    (Polynomial.C (h : R) * ∑ j ∈ Finset.Icc (h - 1) (n + 1 - h), Polynomial.X ^ j).coeff k =
      if h - 1 ≤ k ∧ k ≤ n + 1 - h then (h : R) else 0 := by
  rw [Polynomial.coeff_C_mul, coeff_finset_sum]
  simp_rw [Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm hjk
    · intro hmem; simp only [Finset.mem_Icc] at hmem; exact absurd hk hmem
  · suffices (∑ j ∈ Finset.Icc (h - 1) (n + 1 - h), if k = j then (1 : R) else 0) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj; exact ite_eq_right_iff.mpr fun hkj ↦ absurd (hkj ▸ hj) hk

private lemma coeff_third_ramp_sum {R : Type*} [Semiring R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ (n + 2) / 2) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (h - 1),
        Polynomial.C ((h - i : ℕ) : R) * Polynomial.X ^ (n + 1 - h + i)).coeff k =
      if n + 1 - h < k ∧ k ≤ n then ((n + 1 - k : ℕ) : R) else 0 := by
  rw [coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k - (n + 1 - h))]
    · have hexp : n + 1 - h + (k - (n + 1 - h)) = k := by omega
      have hval : h - (k - (n + 1 - h)) = n + 1 - k := by omega
      simp [hexp, hval]
    · intro i hi hik; simp only [Finset.mem_Icc] at hi
      exact ite_eq_right_iff.mpr fun hki ↦ by omega
    · intro hmem; simp only [Finset.mem_Icc, not_and_or, not_le] at hmem; omega
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi; exact ite_eq_right_iff.mpr fun hki ↦ by omega

/-- Decomposition of `staircasePoly R n h` into lower ramp, central plateau, and upper ramp sums
for `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem staircasePoly_eq_three_sums {R : Type*} [Semiring R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    staircasePoly R n h =
      (∑ i ∈ Finset.Icc 1 (h - 1), Polynomial.C (i : R) * Polynomial.X ^ (i - 1)) +
        Polynomial.C (h : R) * (∑ j ∈ Finset.Icc (h - 1) (n + 1 - h), Polynomial.X ^ j) +
        (∑ i ∈ Finset.Icc 1 (h - 1),
          Polynomial.C ((h - i : ℕ) : R) * Polynomial.X ^ (n + 1 - h + i)) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  ext k
  rw [coeff_staircasePoly, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_first_ramp_sum hh1, coeff_middle_plateau_sum, coeff_third_ramp_sum hh1 hh2']
  split_ifs
  all_goals try omega
  · rw [add_zero, add_zero]; exact congr_arg Nat.cast (by omega)
  · rw [zero_add, add_zero]; exact congr_arg Nat.cast (by omega)
  · rw [zero_add, zero_add]; exact congr_arg Nat.cast (by omega)
  · simp

/-- Factorization of `staircasePoly R n h` as the product `allOnePoly R (h - 1) * allOnePoly R
(n + 1 - h)` of two all-one polynomials for `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem staircasePoly_eq_mul_allOnePoly {R : Type*} [Semiring R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    staircasePoly R n h = allOnePoly R (h - 1) * allOnePoly R (n + 1 - h) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  ext k
  rw [coeff_staircasePoly, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (allOnePoly R (h - 1)).coeff i * (allOnePoly R (n + 1 - h)).coeff j) k]
  simp_rw [coeff_allOnePoly, ite_mul, one_mul, zero_mul, ← ite_and]
  split_ifs with hkn
  · have hfilter :
        (Finset.range k.succ).filter (fun i ↦ i ≤ h - 1 ∧ k - i ≤ n + 1 - h) =
          Finset.Icc (k - (n + 1 - h)) (min k (h - 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [Finset.sum_boole, hfilter, Nat.card_Icc]
    exact congr_arg Nat.cast (by omega)
  · symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi; exact ite_eq_right_iff.mpr fun hcond ↦ by omega

/-- Every staircase palindromic polynomial `P : R[X]` factors as a product of two all-one sums
`∑ i ∈ Icc 0 ℓ, X ^ i` and `∑ j ∈ Icc 0 m, X ^ j`. -/
theorem IsStaircasePalindromic.exists_eq_mul_allOnePoly {R : Type*} [Semiring R] {n h : ℕ}
    {P : R[X]} (hP : IsStaircasePalindromic n h P) :
    ∃ ℓ m : ℕ,
      P = (∑ i ∈ Finset.Icc 0 ℓ, Polynomial.X ^ i) *
        (∑ j ∈ Finset.Icc 0 m, Polynomial.X ^ j) := by
  refine ⟨h - 1, n + 1 - h, ?_⟩
  have hrange : ∀ a : ℕ, Finset.Icc 0 a = Finset.range (a + 1) := fun a ↦ by
    ext i; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
  rw [hP.eq_staircasePoly, staircasePoly_eq_mul_allOnePoly hP.one_le_height hP.height_le,
    hrange, hrange, allOnePoly, allOnePoly]

/-- Counterexample over `ℝ[X]` (`n = 2, h = 2`) showing that starting the two factor sums at index
`1` rather than `0` fails because any such product vanishes at `0`. -/
theorem counterexample_lem_all1_lower_index :
    IsStaircasePalindromic 2 2 (staircasePoly ℝ 2 2) ∧
      ¬ ∃ ℓ m : ℕ,
        staircasePoly ℝ 2 2 =
          (∑ i ∈ Finset.Icc 1 ℓ, (Polynomial.X : ℝ[X]) ^ i) *
            (∑ j ∈ Finset.Icc 1 m, (Polynomial.X : ℝ[X]) ^ j) := by
  have hh2 : 2 ≤ ⌈(((2 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  refine ⟨isStaircasePalindromic_staircasePoly (by omega) hh2, ?_⟩
  rintro ⟨ℓ, m, heq⟩
  have heval := congr_arg (Polynomial.eval (0 : ℝ)) heq
  rw [eval_zero_staircasePoly (by omega), Polynomial.eval_mul, eval_finset_sum_eq,
    eval_finset_sum_eq] at heval
  have hsum0 : ∑ i ∈ Finset.Icc 1 ℓ, Polynomial.eval (0 : ℝ) ((Polynomial.X : ℝ[X]) ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi; rw [Polynomial.eval_X_pow, zero_pow (by omega)]
  rw [hsum0, zero_mul] at heval
  exact one_ne_zero heval

/-- Counterexample over `ℝ[X]` (`n = 2, h = 2`) showing that the literal exponent `x ^ (i + n)` in
the third sum produces a nonzero cubic term and therefore disagrees with `staircasePoly ℝ 2 2`. -/
theorem counterexample_lem_all1_third_sum_exponent :
    IsStaircasePalindromic 2 2 (staircasePoly ℝ 2 2) ∧
      staircasePoly ℝ 2 2 ≠
        (∑ i ∈ Finset.Icc (1 : ℕ) (2 - 1), Polynomial.C (i : ℝ) * Polynomial.X ^ (i - 1)) +
          Polynomial.C (2 : ℝ) * (∑ j ∈ Finset.Icc (2 - 1) (2 + 1 - 2), Polynomial.X ^ j) +
          (∑ i ∈ Finset.Icc 1 2, Polynomial.C ((2 - i : ℕ) : ℝ) * Polynomial.X ^ (i + 2)) := by
  have hh2 : 2 ≤ ⌈(((2 : ℕ) : ℝ) + 1) / 2⌉₊ := by rw [ceil_add_one_div_two]
  refine ⟨isStaircasePalindromic_staircasePoly (by omega) hh2, ?_⟩
  intro heq
  have hc := congr_arg (fun P : ℝ[X] ↦ P.coeff 3) heq
  have hlhs : (staircasePoly ℝ 2 2).coeff 3 = 0 := by simp [coeff_staircasePoly]
  have hi1 : Finset.Icc (1 : ℕ) (2 - 1) = {1} := rfl
  have hi2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hlhs, hi1, hi2, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)] at hc
  norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc

/-! ### Theorem 3.3: Cyclotomic Factorization of Staircase Palindromic Polynomials -/

/-- Cyclotomic factorization of `staircasePoly R n h` for all valid heights
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` over any commutative ring `R`. -/
theorem staircasePoly_eq_prod_cyclotomic_of_pos {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    staircasePoly R n h =
      (∏ δ ∈ h.divisors.erase 1, Polynomial.cyclotomic δ R) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1, Polynomial.cyclotomic τ R) := by
  have hh2' : h ≤ (n + 2) / 2 := by simpa only [ceil_add_one_div_two] using hh2
  have hh_eq : (h - 1) + 1 = h := by omega
  have hn_eq : (n + 1 - h) + 1 = n + 2 - h := by omega
  rw [staircasePoly_eq_mul_allOnePoly hh1 hh2,
    ← prod_cyclotomic_erase_one_eq_allOnePoly R (h - 1),
    ← prod_cyclotomic_erase_one_eq_allOnePoly R (n + 1 - h), hh_eq, hn_eq]

/-- Cyclotomic factorization of `staircasePoly R n h` for `1 < h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem staircasePoly_eq_prod_cyclotomic {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 < h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    staircasePoly R n h =
      (∏ δ ∈ h.divisors.erase 1, Polynomial.cyclotomic δ R) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1, Polynomial.cyclotomic τ R) :=
  staircasePoly_eq_prod_cyclotomic_of_pos (Nat.le_of_lt hh1) hh2

/-- Cyclotomic factorization of `staircasePoly R n 1` over any commutative ring `R`. -/
theorem staircasePoly_one_eq_prod_cyclotomic (R : Type*) [CommRing R] (n : ℕ) :
    staircasePoly R n 1 = ∏ τ₁ ∈ (n + 1).divisors.erase 1, Polynomial.cyclotomic τ₁ R := by
  rw [staircasePoly_one, prod_cyclotomic_erase_one_eq_allOnePoly]

/-- Every staircase palindromic polynomial `P : R[X]` of degree `n` and height `h > 1` factors as
the product of cyclotomic polynomials over nontrivial divisors of `h` and `n + 2 - h`. -/
theorem IsStaircasePalindromic.eq_prod_cyclotomic {R : Type*} [CommRing R] {n h : ℕ}
    {P : R[X]} (hP : IsStaircasePalindromic n h P) (hh : 1 < h) :
    P = (∏ δ ∈ h.divisors.erase 1, Polynomial.cyclotomic δ R) *
      (∏ τ ∈ (n + 2 - h).divisors.erase 1, Polynomial.cyclotomic τ R) := by
  rw [hP.eq_staircasePoly]
  exact staircasePoly_eq_prod_cyclotomic hh hP.height_le

/-- Every staircase palindromic polynomial `P : R[X]` of degree `n` and height `1` equals the
product of cyclotomic polynomials over nontrivial divisors of `n + 1`. -/
theorem IsStaircasePalindromic.eq_prod_cyclotomic_one {R : Type*} [CommRing R] {n : ℕ}
    {P : R[X]} (hP : IsStaircasePalindromic n 1 P) :
    P = ∏ τ₁ ∈ (n + 1).divisors.erase 1, Polynomial.cyclotomic τ₁ R := by
  rw [hP.eq_staircasePoly, staircasePoly_one_eq_prod_cyclotomic]

end Papers.arxiv_2012_15663
