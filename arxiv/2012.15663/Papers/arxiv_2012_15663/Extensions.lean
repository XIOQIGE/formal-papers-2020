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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_15663.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Extensions of Staircase Palindromic Polynomials

This module formalizes Section 4 of Rabi K. C. and Abdalnaser Algoud, *Staircase palindromic
polynomials* (`arXiv:2012.15663v1`), under standard Lean axioms. Building on the cyclotomic
factorization of staircase palindromic (SP) polynomials in `Papers.«arxiv-2012.15663».Basic`, we
establish the cyclotomic polynomial substitution identities and formalize the three polynomial
families obtained from SP polynomials by sign alternation, exponent dilation, and geometric
variable scaling:

1. **Alternating sign SP polynomials (ASP)** `T(x, n, h) = S(-x, n, h)`;
2. **Missing terms SP polynomials (MSP)** `M(x, n, h) = S(x^d, n / d, h)` for `d ∣ n`;
3. **Geometric SP polynomials (GSP)** `G(x) = S(α x, n, h)` for nonzero scaling parameter `α`.

## Main declarations

* `Papers.«arxiv-2012.15663».cyclotomic_comp_neg_X_of_odd`,
  `Papers.«arxiv-2012.15663».cyclotomic_mul_prime_eq_comp_X_pow`,
  `Papers.«arxiv-2012.15663».cyclotomic_comp_X_pow_eq_mul_of_not_dvd`: cyclotomic composition
  identities for `Ψ_m(-X)` (odd `m > 1`, with sharpness witness `cyclotomic_one_comp_neg_X_ne`)
  and `Ψ_m(X ^ p)` for prime `p`.
* `Papers.«arxiv-2012.15663».IsAltStaircasePoly`,
  `Papers.«arxiv-2012.15663».altStaircasePoly`: predicate and explicit constructor `T(x, n, h)` for
  alternating sign SP polynomials, composition bridge `altStaircasePoly_eq_comp_neg_X`, and
  cyclotomic factorizations `altStaircasePoly_eq_prod_cyclotomic_neg_X`,
  `altStaircasePoly_one_eq_prod_cyclotomic_neg_X`, `IsAltStaircasePoly.eq_prod_cyclotomic_neg_X`,
  and `IsAltStaircasePoly.eq_prod_cyclotomic_neg_X_one`.
* `Papers.«arxiv-2012.15663».IsMissingStaircasePoly`,
  `Papers.«arxiv-2012.15663».missingStaircasePoly`: predicate and explicit constructor for missing
  terms SP polynomials with step `d ∣ n`, composition bridge `missingStaircasePoly_eq_comp_X_pow`,
  cyclotomic factorizations `missingStaircasePoly_eq_prod_cyclotomic_X_pow`,
  `missingStaircasePoly_one_eq_prod_cyclotomic_X_pow`,
  `IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow`, and
  `IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow_one`, plus discrepancy witness
  `counterexample_msp_one_unscaled_divisors`.
* `Papers.«arxiv-2012.15663».IsGeomStaircasePoly`, `Papers.«arxiv-2012.15663».IsGSP`,
  `Papers.«arxiv-2012.15663».geomStaircasePoly`: predicates and explicit constructor for geometric
  SP polynomials, uniqueness of `(h, α)` over characteristic-zero fields
  (`IsGeomStaircasePoly.unique_params`), real fractional-power recovery
  (`IsGeomStaircasePoly.alpha_eq_rpow`), specialization equivalences at `α = 1` and `α = -1`
  (`isGeomStaircasePoly_one_iff`, `isGeomStaircasePoly_neg_one_iff`), cyclotomic factorizations
  (`IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X`,
  `IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X_one`), middle-index height recovery
  (`IsGeomStaircasePoly.coeff_half_div_pow_eq_height`), and discrepancy witness
  `counterexample_gsp_ceil_index_height`.

## Source correspondence

* `main.tex` (`arXiv:2012.15663v1`):
  * Section 4.1 (Some properties of cyclotomic polynomials, lines 412–420):
    `cyclotomic_comp_neg_X_of_odd`, `cyclotomic_one_comp_neg_X_ne`,
    `cyclotomic_mul_prime_eq_comp_X_pow`, `cyclotomic_comp_X_pow_eq_mul_of_not_dvd`.
  * Section 4.2, ASP definition (lines 465–470): `IsAltStaircasePoly`, `isAltStaircasePoly_def`,
    `isAltStaircasePoly_iff`, `IsAltStaircasePoly.one_le_height`, `IsAltStaircasePoly.height_le`,
    `altStaircasePoly`, `altStaircasePoly_def`, `coeff_altStaircasePoly`, `map_altStaircasePoly`,
    `altStaircasePoly_eq_comp_neg_X`, `coeff_altStaircasePoly_zero`,
    `coeff_altStaircasePoly_self`, `natDegree_altStaircasePoly`, `leadingCoeff_altStaircasePoly`,
    `IsAltStaircasePoly.natDegree_eq`, `isAltStaircasePoly_altStaircasePoly`,
    `IsAltStaircasePoly.eq_altStaircasePoly`, `isAltStaircasePoly_iff_eq_altStaircasePoly`,
    `altStaircasePoly_injective_height`.
  * Lemma 4.2 (lines 473–508): `altStaircasePoly_eq_prod_cyclotomic_neg_X`,
    `altStaircasePoly_one_eq_prod_cyclotomic_neg_X`, `IsAltStaircasePoly.eq_prod_cyclotomic_neg_X`,
    `IsAltStaircasePoly.eq_prod_cyclotomic_neg_X_one`,
    `altStaircasePoly_eq_prod_cyclotomic_two_mul_of_odd`.
  * Section 4.3, MSP definition (lines 526–533): `IsMissingStaircasePoly`,
    `isMissingStaircasePoly_def`, `isMissingStaircasePoly_iff`,
    `IsMissingStaircasePoly.one_le_step`, `IsMissingStaircasePoly.dvd_deg`,
    `IsMissingStaircasePoly.natDegree_eq`, `IsMissingStaircasePoly.one_le_height`,
    `IsMissingStaircasePoly.height_le`, `missingStaircasePoly`, `missingStaircasePoly_def`,
    `map_missingStaircasePoly`, `missingStaircasePoly_eq_comp_X_pow`, `coeff_missingStaircasePoly`,
    `coeff_missingStaircasePoly_mul`, `coeff_missingStaircasePoly_zero`,
    `natDegree_missingStaircasePoly`, `monic_missingStaircasePoly`,
    `isSelfReciprocal_missingStaircasePoly`, `isMissingStaircasePoly_missingStaircasePoly`,
    `IsMissingStaircasePoly.eq_missingStaircasePoly`,
    `isMissingStaircasePoly_iff_eq_missingStaircasePoly`.
  * Lemma 4.4 (lines 535–566): `missingStaircasePoly_eq_prod_cyclotomic_X_pow`,
    `missingStaircasePoly_one_eq_prod_cyclotomic_X_pow`,
    `IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow`,
    `IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow_one`,
    `counterexample_msp_one_unscaled_divisors`.
  * Section 4.4, GSP definition and remark (lines 662–672): `IsGeomStaircasePoly`,
    `isGeomStaircasePoly_def`, `isGeomStaircasePoly_iff`, `IsGeomStaircasePoly.alpha_ne_zero`,
    `IsGeomStaircasePoly.natDegree_eq`, `IsGeomStaircasePoly.pow_eq_coeff`,
    `IsGeomStaircasePoly.coeff_zero`, `IsGeomStaircasePoly.one_le_height`,
    `IsGeomStaircasePoly.height_le`, `IsGSP`, `isGSP_def`, `isGSP_iff`, `geomStaircasePoly`,
    `geomStaircasePoly_def`, `coeff_geomStaircasePoly`, `map_geomStaircasePoly`,
    `geomStaircasePoly_eq_comp_C_mul_X`, `coeff_geomStaircasePoly_zero`,
    `coeff_geomStaircasePoly_self`, `natDegree_geomStaircasePoly`,
    `isGeomStaircasePoly_geomStaircasePoly`, `IsGeomStaircasePoly.eq_geomStaircasePoly`,
    `isGeomStaircasePoly_iff_eq_geomStaircasePoly`, `isGSP_geomStaircasePoly`,
    `IsGeomStaircasePoly.unique_params`, `IsGeomStaircasePoly.alpha_eq_rpow`,
    `isGeomStaircasePoly_one_iff`, `isGeomStaircasePoly_neg_one_iff`.
  * Lemma 4.7 (lines 674–706): `geomStaircasePoly_eq_prod_cyclotomic_C_mul_X`,
    `geomStaircasePoly_one_eq_prod_cyclotomic_C_mul_X`,
    `IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X`,
    `IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X_one`,
    `IsGeomStaircasePoly.coeff_half_div_pow_eq_height`,
    `counterexample_gsp_ceil_index_height`.

## Formalization Notes

* In Lemma 4.4 (`main.tex` lines 541, 543, 545, and 564), the prose on line 541 writes
  `n + 2 - h` where the displayed product on line 539 has `(n / d) + 2 - h`, and the `h = 1`
  formula on lines 543 and 564 indexes `τ₁` over nontrivial divisors of `n + 1` rather than
  `(n / d) + 1` (since `M(x, n, 1) = S(x^d, n / d, 1)` has reduced degree `n / d`). For
  `n = 4, d = 2, h = 1` over `ℝ[X]`, `M(x, 4, 1) = x^4 + x^2 + 1` has degree `4`, whereas
  `∏_{τ₁ ∣ 5, τ₁ ≠ 1} Ψ_{τ₁}(x^2) = Ψ_5(x^2)` has degree `8`, as verified in
  `counterexample_msp_one_unscaled_divisors`; the repaired `h = 1` factorization over nontrivial
  divisors of `n / d + 1` is proved in `missingStaircasePoly_one_eq_prod_cyclotomic_X_pow` and
  `IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow_one`.
* In Lemma 4.7 (`main.tex` line 677; cf. also Definition 4.3, line 532), the height is written as
  `h = a_{⌈(n + 1) / 2⌉}` under `0`-indexed coefficients `a_0, …, a_n`. For even `n ≥ 4` at
  maximum height `h = ⌈(n + 1) / 2⌉ = n / 2 + 1`, index `n / 2 + 1` lies one step past the central
  peak `n / 2`, so `a_{n / 2 + 1} = h - 1 ≠ h` while `a_{n / 2} = h`. For `n = 4, h = 3, α = 3`
  over `ℝ[X]`, `a_{⌈5 / 2⌉} = a_3 = 2 ≠ 3` and substituting height `2` into the cyclotomic product
  disagrees with `G(x)`, as verified in `counterexample_gsp_ceil_index_height`; height recovery at
  the middle index `n / 2` is proved in `IsGeomStaircasePoly.coeff_half_div_pow_eq_height`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2012_15663

/-! ### Private Helpers -/

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma finset_prod_comp {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (q : R[X]) : (∏ i ∈ s, f i).comp q = ∏ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.mul_comp, ih, Finset.prod_insert ha]

private lemma coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i).coeff k =
      if k ≤ n then f k else 0 := by
  rw [coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr fun hkb ↦ absurd hkb.symm hbk
    · intro hmem
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    exact ite_eq_right_iff.mpr fun hki ↦ by omega

/-! ### Section 4.1: Cyclotomic Polynomial Identities -/

private lemma prod_cyclotomic_erase_one_comp_neg_X_int {m : ℕ} (hodd : Odd m) :
    ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ).comp (-Polynomial.X) =
      ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic (2 * d) ℤ := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hodd; omega
  have h1_mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hlhs :
      (Polynomial.X + 1 : ℤ[X]) *
          (∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ).comp (-Polynomial.X)) =
        Polynomial.X ^ m + 1 := by
    have hcomp := congr_arg (fun P : ℤ[X] ↦ P.comp (-Polynomial.X))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ)
    rw [finset_prod_comp, ← Finset.mul_prod_erase _ _ h1_mem, Polynomial.cyclotomic_one,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.sub_comp,
      Polynomial.X_pow_comp, Polynomial.one_comp, hodd.neg_pow] at hcomp
    have hneg :
        ((-Polynomial.X - 1 : ℤ[X]) *
            ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ).comp (-Polynomial.X)) =
          -((Polynomial.X + 1) *
            ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ).comp (-Polynomial.X)) := by ring
    have hrhs_neg : (-Polynomial.X ^ m - 1 : ℤ[X]) = -(Polynomial.X ^ m + 1) := by ring
    rw [hneg, hrhs_neg] at hcomp
    exact neg_inj.mp hcomp
  let emb : ℕ ↪ ℕ := ⟨(2 * ·), mul_right_injective₀ (by omega : 2 ≠ 0)⟩
  have hdiv_eq : (2 * m).divisors = m.divisors ∪ m.divisors.map emb := by
    ext k
    simp only [Finset.mem_union, Finset.mem_map, Nat.mem_divisors, emb]
    refine ⟨fun ⟨hk_dvd, _⟩ ↦ ?_, fun hk ↦ ?_⟩
    · by_cases h2 : 2 ∣ k
      · obtain ⟨d, rfl⟩ := h2
        exact Or.inr ⟨d, ⟨(mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp hk_dvd, by omega⟩, rfl⟩
      · have hcop : k.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        have hk_m : k ∣ m := hcop.dvd_of_dvd_mul_left (mul_comm 2 m ▸ hk_dvd)
        exact Or.inl ⟨hk_m, by omega⟩
    · rcases hk with ⟨hk_m, _⟩ | ⟨d, ⟨hd_m, _⟩, rfl⟩
      · exact ⟨dvd_mul_of_dvd_right hk_m 2, by omega⟩
      · exact ⟨mul_dvd_mul_left 2 hd_m, by omega⟩
  have hdisj : Disjoint m.divisors (m.divisors.map emb) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_map, Nat.mem_divisors, emb] at hk1 hk2
    obtain ⟨d, _, hk2_eq⟩ := hk2
    have h2k : 2 ∣ k := ⟨d, hk2_eq.symm⟩
    have h2m : 2 ∣ m := dvd_trans h2k hk1.1
    obtain ⟨q, hq⟩ := hodd
    obtain ⟨r, hr⟩ := h2m
    omega
  have hprod_2m : ∏ d ∈ m.divisors, Polynomial.cyclotomic (2 * d) ℤ = Polynomial.X ^ m + 1 := by
    have h2m := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * m) ℤ
    rw [hdiv_eq, Finset.prod_union hdisj, Finset.prod_map,
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ] at h2m
    have hfac : (Polynomial.X ^ (2 * m) - 1 : ℤ[X]) =
        (Polynomial.X ^ m - 1) * (Polynomial.X ^ m + 1) := by
      rw [mul_comm 2 m, pow_mul]; ring
    have hxm_ne : (Polynomial.X ^ m - 1 : ℤ[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega)).ne_zero
    exact mul_left_cancel₀ hxm_ne (h2m.trans hfac)
  have hrhs :
      (Polynomial.X + 1 : ℤ[X]) * (∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic (2 * d) ℤ) =
        Polynomial.X ^ m + 1 := by
    rw [← Finset.mul_prod_erase _ _ h1_mem, mul_one, Polynomial.cyclotomic_two] at hprod_2m
    exact hprod_2m
  have hx1_ne : (Polynomial.X + 1 : ℤ[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
  exact mul_left_cancel₀ hx1_ne (hlhs.trans hrhs.symm)

private lemma cyclotomic_int_comp_neg_X_of_odd {m : ℕ} (hodd : Odd m) (hm : 1 < m) :
    (Polynomial.cyclotomic m ℤ).comp (-Polynomial.X) = Polynomial.cyclotomic (2 * m) ℤ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm_mem : m ∈ m.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self m (by omega)⟩
    have hprod := prod_cyclotomic_erase_one_comp_neg_X_int hodd
    rw [← Finset.mul_prod_erase _ _ hm_mem, ← Finset.mul_prod_erase _ _ hm_mem] at hprod
    let S := (m.divisors.erase 1).erase m
    have hS_eq :
        ∏ d ∈ S, (Polynomial.cyclotomic d ℤ).comp (-Polynomial.X) =
          ∏ d ∈ S, Polynomial.cyclotomic (2 * d) ℤ := by
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hd_ne_m : d ≠ m := (Finset.mem_erase.mp hd).1
      have hd_er1 : d ∈ m.divisors.erase 1 := (Finset.mem_erase.mp hd).2
      have hd_ne_1 : d ≠ 1 := (Finset.mem_erase.mp hd_er1).1
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd_er1).2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd
      have hd_odd : Odd d := hodd.of_dvd_nat hd_dvd
      exact ih d (by omega) hd_odd (by omega)
    rw [hS_eq] at hprod
    have hS_ne : (∏ d ∈ S, Polynomial.cyclotomic (2 * d) ℤ) ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.cyclotomic.monic (2 * d) ℤ).ne_zero
    exact mul_right_cancel₀ hS_ne hprod

/-- For any odd natural number `m > 1` and commutative ring `R`, composing the `m`-th cyclotomic
polynomial with `-X` yields the `(2 * m)`-th cyclotomic polynomial. -/
theorem cyclotomic_comp_neg_X_of_odd (R : Type*) [CommRing R] {m : ℕ}
    (hodd : Odd m) (hm : 1 < m) :
    (Polynomial.cyclotomic m R).comp (-Polynomial.X) = Polynomial.cyclotomic (2 * m) R := by
  have hmap := congr_arg (Polynomial.map (Int.castRingHom R))
    (cyclotomic_int_comp_neg_X_of_odd hodd hm)
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic_int, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_cyclotomic_int] at hmap
  exact hmap

/-- Sharpness of `1 < m` in `cyclotomic_comp_neg_X_of_odd`: at `m = 1`,
`(cyclotomic 1 ℤ).comp (-X) = -X - 1` differs from `cyclotomic 2 ℤ = X + 1`. -/
theorem cyclotomic_one_comp_neg_X_ne :
    (Polynomial.cyclotomic 1 ℤ).comp (-Polynomial.X) ≠ Polynomial.cyclotomic 2 ℤ := by
  intro heq
  have h0 := congr_arg (Polynomial.eval (0 : ℤ)) heq
  simp at h0

/-- For a prime `p` and positive integer `m` divisible by `p`,
`cyclotomic (m * p) R = (cyclotomic m R).comp (X ^ p)` over any commutative ring `R`. -/
theorem cyclotomic_mul_prime_eq_comp_X_pow (R : Type*) [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hdvd : p ∣ m) :
    Polynomial.cyclotomic (m * p) R = (Polynomial.cyclotomic m R).comp (Polynomial.X ^ p) := by
  have : NeZero m := .of_pos hm
  suffices Polynomial.expand ℤ p (Polynomial.cyclotomic m ℤ) =
      Polynomial.cyclotomic (m * p) ℤ by
    have hmap := congr_arg (Polynomial.map (Int.castRingHom R)) this
    rw [Polynomial.map_expand, Polynomial.expand_eq_comp_X_pow, Polynomial.map_cyclotomic_int,
      Polynomial.map_cyclotomic_int] at hmap
    exact hmap.symm
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.cyclotomic.monic (m * p) ℤ)
    ((Polynomial.cyclotomic.monic m ℤ).expand hp.pos) ?_ ?_
  · have hpos : 1 ≤ m * p := Nat.mul_pos hm hp.pos
    have hprim := isPrimitiveRoot_unitRootGenerator hpos
    rw [Polynomial.cyclotomic_eq_minpoly hprim hpos]
    refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hpos) ?_
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_expand, Polynomial.map_cyclotomic,
      Polynomial.expand_eval, ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff]
    simpa only [Nat.mul_div_cancel m hp.pos] using
      hprim.pow_of_dvd hp.ne_zero (dvd_mul_left p m)
  · rw [Polynomial.natDegree_expand, Polynomial.natDegree_cyclotomic,
      Polynomial.natDegree_cyclotomic, mul_comm m p,
      Nat.totient_mul_of_dvd hdvd, mul_comm]

/-- For a prime `p` and positive integer `m` not divisible by `p`,
`(cyclotomic m R).comp (X ^ p) = cyclotomic (p * m) R * cyclotomic m R` over any commutative ring
`R`. -/
theorem cyclotomic_comp_X_pow_eq_mul_of_not_dvd (R : Type*) [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) :
    (Polynomial.cyclotomic m R).comp (Polynomial.X ^ p) =
      Polynomial.cyclotomic (p * m) R * Polynomial.cyclotomic m R := by
  have : NeZero m := .of_pos hm
  suffices Polynomial.expand ℤ p (Polynomial.cyclotomic m ℤ) =
      Polynomial.cyclotomic (m * p) ℤ * Polynomial.cyclotomic m ℤ by
    have hmap := congr_arg (Polynomial.map (Int.castRingHom R)) this
    rw [Polynomial.map_expand, Polynomial.expand_eq_comp_X_pow, Polynomial.map_cyclotomic_int,
      Polynomial.map_mul, Polynomial.map_cyclotomic_int, Polynomial.map_cyclotomic_int,
      mul_comm m p] at hmap
    exact hmap
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    ((Polynomial.cyclotomic.monic (m * p) ℤ).mul (Polynomial.cyclotomic.monic m ℤ))
    ((Polynomial.cyclotomic.monic m ℤ).expand hp.pos) ?_ ?_
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      ((Polynomial.cyclotomic.isPrimitive (m * p) ℤ).mul
        (Polynomial.cyclotomic.isPrimitive m ℤ))).2 ?_
    rw [Polynomial.map_mul, Polynomial.map_cyclotomic_int, Polynomial.map_cyclotomic_int,
      Polynomial.map_expand, Polynomial.map_cyclotomic_int]
    refine IsCoprime.mul_dvd (Polynomial.cyclotomic.isCoprime_rat fun heq ↦ ?_) ?_ ?_
    · exact hp.ne_one (mul_left_cancel₀ (Nat.ne_zero_of_lt hm) (by simpa using heq))
    · have hpos : 1 ≤ m * p := Nat.mul_pos hm hp.pos
      have hprim := isPrimitiveRoot_unitRootGenerator hpos
      rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hpos]
      refine minpoly.dvd ℚ _ ?_
      rw [← Polynomial.eval_map_algebraMap, Polynomial.map_expand, Polynomial.map_cyclotomic,
        Polynomial.expand_eval, ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff]
      simpa only [Nat.mul_div_cancel m hp.pos] using
        hprim.pow_of_dvd hp.ne_zero (dvd_mul_left p m)
    · have hprim := isPrimitiveRoot_unitRootGenerator hm
      rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hm]
      refine minpoly.dvd ℚ _ ?_
      rw [← Polynomial.eval_map_algebraMap, Polynomial.map_expand, Polynomial.expand_eval,
        ← Polynomial.IsRoot.def, ← Polynomial.cyclotomic_eq_minpoly_rat hprim hm,
        Polynomial.map_cyclotomic, Polynomial.isRoot_cyclotomic_iff]
      exact hprim.pow_of_prime hp hndvd
  · rw [Polynomial.natDegree_expand, Polynomial.natDegree_cyclotomic,
      Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero _ ℤ)
        (Polynomial.cyclotomic_ne_zero _ ℤ),
      Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic, mul_comm m p,
      Nat.totient_mul ((hp.coprime_iff_not_dvd).2 hndvd), Nat.totient_prime hp,
      mul_comm (p - 1), ← Nat.mul_succ, Nat.sub_one, Nat.succ_pred_eq_of_pos hp.pos]

/-! ### Section 4.2: Alternating Sign Staircase Palindromic Polynomials (ASP) -/

/-- Predicate characterizing an alternating sign staircase palindromic (ASP) polynomial `T : R[X]`
of degree `n` and height `h`: `T(X) = ∑_{i=0}^n (-1)^i a_i X^i` where `S(X) = ∑_{i=0}^n a_i X^i`
is a staircase palindromic polynomial of degree `n` and height `h`. -/
def IsAltStaircasePoly {R : Type*} [Ring R] (n h : ℕ) (T : R[X]) : Prop :=
  ∃ S : R[X], IsStaircasePalindromic n h S ∧
    T = ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1 : R) ^ i * S.coeff i) * Polynomial.X ^ i

/-- Unfolding equivalence for `IsAltStaircasePoly`. -/
theorem isAltStaircasePoly_def {R : Type*} [Ring R] (n h : ℕ) (T : R[X]) :
    IsAltStaircasePoly n h T ↔
      ∃ S : R[X], IsStaircasePalindromic n h S ∧
        T = ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : R) ^ i * S.coeff i) * Polynomial.X ^ i :=
  Iff.rfl

@[simp, grind =]
theorem isAltStaircasePoly_iff {R : Type*} [Ring R] {n h : ℕ} {T : R[X]} :
    IsAltStaircasePoly n h T ↔
      ∃ S : R[X], IsStaircasePalindromic n h S ∧
        T = ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : R) ^ i * S.coeff i) * Polynomial.X ^ i :=
  Iff.rfl

/-- Lower bound `1 ≤ h` on the height of an alternating sign staircase palindromic polynomial. -/
theorem IsAltStaircasePoly.one_le_height {R : Type*} [Ring R] {n h : ℕ} {T : R[X]}
    (hT : IsAltStaircasePoly n h T) : 1 ≤ h := by
  obtain ⟨S, hS, _⟩ := hT
  exact hS.one_le_height

/-- Upper bound `h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` on the height of an alternating sign staircase
palindromic polynomial. -/
theorem IsAltStaircasePoly.height_le {R : Type*} [Ring R] {n h : ℕ} {T : R[X]}
    (hT : IsAltStaircasePoly n h T) : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨S, hS, _⟩ := hT
  exact hS.height_le

/-- Explicit alternating sign staircase palindromic polynomial `T(x, n, h)` over a ring `R`. -/
noncomputable def altStaircasePoly (R : Type*) [Ring R] (n h : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : R) ^ i * (staircasePoly R n h).coeff i) * Polynomial.X ^ i

/-- Unfolding identity for `altStaircasePoly`. -/
theorem altStaircasePoly_def (R : Type*) [Ring R] (n h : ℕ) :
    altStaircasePoly R n h =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : R) ^ i * (staircasePoly R n h).coeff i) * Polynomial.X ^ i :=
  rfl

@[simp, grind =]
theorem coeff_altStaircasePoly (R : Type*) [Ring R] (n h k : ℕ) :
    (altStaircasePoly R n h).coeff k = (-1 : R) ^ k * (staircasePoly R n h).coeff k := by
  rw [altStaircasePoly_def, coeff_sum_range_C_mul_X_pow]
  split_ifs with hk
  · rfl
  · rw [coeff_staircasePoly, ite_eq_right hk, mul_zero]

@[simp]
theorem map_altStaircasePoly {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n h : ℕ) :
    (altStaircasePoly R n h).map f = altStaircasePoly S n h := by
  ext k
  rw [Polynomial.coeff_map, coeff_altStaircasePoly, coeff_altStaircasePoly, map_mul, map_pow,
    map_neg, map_one, ← Polynomial.coeff_map, map_staircasePoly]

private lemma neg_X_pow_eq_C_mul_X_pow (R : Type*) [Ring R] (k : ℕ) :
    (-Polynomial.X : R[X]) ^ k = Polynomial.C ((-1 : R) ^ k) * Polynomial.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hX : (-Polynomial.X : R[X]) = Polynomial.monomial 1 (-1 : R) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.C_neg, Polynomial.C_1,
        neg_one_mul]
    rw [pow_succ, ih, Polynomial.C_mul_X_pow_eq_monomial, hX, Polynomial.monomial_mul_monomial,
      ← pow_succ, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Over any ring `R`, `altStaircasePoly R n h` equals `(staircasePoly R n h).comp (-X)`. -/
theorem altStaircasePoly_eq_comp_neg_X (R : Type*) [Ring R] (n h : ℕ) :
    altStaircasePoly R n h = (staircasePoly R n h).comp (-Polynomial.X) := by
  rw [altStaircasePoly_def, comp_staircasePoly]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_staircasePoly, ite_eq_left hle, neg_X_pow_eq_C_mul_X_pow, ← mul_assoc,
    ← Polynomial.C_mul, (Nat.cast_commute _ ((-1 : R) ^ i)).eq]

/-- Constant coefficient `(altStaircasePoly R n h).coeff 0 = 1` when `1 ≤ h`. -/
theorem coeff_altStaircasePoly_zero {R : Type*} [Ring R] {n h : ℕ} (hh : 1 ≤ h) :
    (altStaircasePoly R n h).coeff 0 = 1 := by
  rw [coeff_altStaircasePoly, pow_zero, one_mul, coeff_staircasePoly_zero hh]

/-- Degree-`n` coefficient `(altStaircasePoly R n h).coeff n = (-1 : R) ^ n` when `1 ≤ h`. -/
theorem coeff_altStaircasePoly_self {R : Type*} [Ring R] {n h : ℕ} (hh : 1 ≤ h) :
    (altStaircasePoly R n h).coeff n = (-1 : R) ^ n := by
  rw [coeff_altStaircasePoly, coeff_staircasePoly_self hh, mul_one]

/-- Over a nontrivial ring `R`, `altStaircasePoly R n h` has natural degree `n` when `1 ≤ h`. -/
theorem natDegree_altStaircasePoly {R : Type*} [Ring R] [Nontrivial R] {n h : ℕ} (hh : 1 ≤ h) :
    (altStaircasePoly R n h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_altStaircasePoly, coeff_staircasePoly, ite_eq_right (by omega), mul_zero]
  · rw [coeff_altStaircasePoly_self hh]
    exact (isUnit_one.neg.pow n).ne_zero

/-- Over a nontrivial ring `R`, `altStaircasePoly R n h` has leading coefficient `(-1) ^ n` when
`1 ≤ h`. -/
theorem leadingCoeff_altStaircasePoly {R : Type*} [Ring R] [Nontrivial R] {n h : ℕ} (hh : 1 ≤ h) :
    (altStaircasePoly R n h).leadingCoeff = (-1 : R) ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_altStaircasePoly hh, coeff_altStaircasePoly_self hh]

/-- Over a nontrivial ring `R`, `altStaircasePoly R n h` satisfies `IsAltStaircasePoly n h` for all
valid heights `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem isAltStaircasePoly_altStaircasePoly {R : Type*} [Ring R] [Nontrivial R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    IsAltStaircasePoly n h (altStaircasePoly R n h) :=
  ⟨staircasePoly R n h, isStaircasePalindromic_staircasePoly hh1 hh2, rfl⟩

/-- Every polynomial satisfying `IsAltStaircasePoly n h T` equals `altStaircasePoly R n h`. -/
theorem IsAltStaircasePoly.eq_altStaircasePoly {R : Type*} [Ring R] {n h : ℕ} {T : R[X]}
    (hT : IsAltStaircasePoly n h T) :
    T = altStaircasePoly R n h := by
  obtain ⟨S, hS, rfl⟩ := hT
  rw [hS.eq_staircasePoly, altStaircasePoly_def]

/-- Over a nontrivial ring `R`, every polynomial satisfying `IsAltStaircasePoly n h T` has natural
degree `n`. -/
theorem IsAltStaircasePoly.natDegree_eq {R : Type*} [Ring R] [Nontrivial R] {n h : ℕ} {T : R[X]}
    (hT : IsAltStaircasePoly n h T) : T.natDegree = n := by
  rw [hT.eq_altStaircasePoly, natDegree_altStaircasePoly hT.one_le_height]

/-- Over a nontrivial ring `R`, `IsAltStaircasePoly n h T` holds if and only if
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` and `T = altStaircasePoly R n h`. -/
theorem isAltStaircasePoly_iff_eq_altStaircasePoly {R : Type*} [Ring R] [Nontrivial R]
    {n h : ℕ} {T : R[X]} :
    IsAltStaircasePoly n h T ↔
      1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧ T = altStaircasePoly R n h := by
  refine ⟨fun hT ↦ ⟨hT.one_le_height, hT.height_le, hT.eq_altStaircasePoly⟩, ?_⟩
  rintro ⟨hh1, hh2, rfl⟩
  exact isAltStaircasePoly_altStaircasePoly hh1 hh2

/-- Over a characteristic-zero ring `R`, the height parameter `h` of `altStaircasePoly R n h` is
uniquely determined on `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem altStaircasePoly_injective_height {R : Type*} [Ring R] [CharZero R] {n h₁ h₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₁' : h₁ ≤ ⌈((n : ℝ) + 1) / 2⌉₊)
    (hh₂ : 1 ≤ h₂) (hh₂' : h₂ ≤ ⌈((n : ℝ) + 1) / 2⌉₊)
    (heq : altStaircasePoly R n h₁ = altStaircasePoly R n h₂) :
    h₁ = h₂ := by
  have hc := congr_arg (fun P : R[X] ↦ (-1 : R) ^ (n / 2) * P.coeff (n / 2)) heq
  simp only [coeff_altStaircasePoly, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul, coeff_staircasePoly_half hh₁ hh₁', coeff_staircasePoly_half hh₂ hh₂'] at hc
  exact Nat.cast_injective hc

/-- Cyclotomic factorization of `altStaircasePoly R n h` into `(cyclotomic δ R).comp (-X)` factors
for `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` over any commutative ring `R`. -/
theorem altStaircasePoly_eq_prod_cyclotomic_neg_X {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    altStaircasePoly R n h =
      (∏ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ R).comp (-Polynomial.X)) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1, (Polynomial.cyclotomic τ R).comp (-Polynomial.X)) := by
  rw [altStaircasePoly_eq_comp_neg_X, staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2,
    Polynomial.mul_comp, finset_prod_comp, finset_prod_comp]

/-- Cyclotomic factorization of `altStaircasePoly R n 1` over any commutative ring `R`. -/
theorem altStaircasePoly_one_eq_prod_cyclotomic_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    altStaircasePoly R n 1 =
      ∏ τ₁ ∈ (n + 1).divisors.erase 1, (Polynomial.cyclotomic τ₁ R).comp (-Polynomial.X) := by
  rw [altStaircasePoly_eq_comp_neg_X, staircasePoly_one_eq_prod_cyclotomic, finset_prod_comp]

/-- Every alternating sign staircase palindromic polynomial `T : R[X]` of degree `n` and height `h`
factors as a product of `(cyclotomic δ R).comp (-X)` and `(cyclotomic τ R).comp (-X)` over
nontrivial divisors of `h` and `n + 2 - h`. -/
theorem IsAltStaircasePoly.eq_prod_cyclotomic_neg_X {R : Type*} [CommRing R] {n h : ℕ}
    {T : R[X]} (hT : IsAltStaircasePoly n h T) :
    T =
      (∏ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ R).comp (-Polynomial.X)) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1, (Polynomial.cyclotomic τ R).comp (-Polynomial.X)) := by
  rw [hT.eq_altStaircasePoly]
  exact altStaircasePoly_eq_prod_cyclotomic_neg_X hT.one_le_height hT.height_le

/-- Every alternating sign staircase palindromic polynomial `T : R[X]` of degree `n` and height `1`
factors as the product of `(cyclotomic τ₁ R).comp (-X)` over nontrivial divisors of `n + 1`. -/
theorem IsAltStaircasePoly.eq_prod_cyclotomic_neg_X_one {R : Type*} [CommRing R] {n : ℕ}
    {T : R[X]} (hT : IsAltStaircasePoly n 1 T) :
    T = ∏ τ₁ ∈ (n + 1).divisors.erase 1, (Polynomial.cyclotomic τ₁ R).comp (-Polynomial.X) := by
  rw [hT.eq_altStaircasePoly, altStaircasePoly_one_eq_prod_cyclotomic_neg_X]

/-- When `h` and `n + 2 - h` are both odd, every factor in the ASP factorization simplifies directly
to `cyclotomic (2 * δ) R` and `cyclotomic (2 * τ) R` via `cyclotomic_comp_neg_X_of_odd`. -/
theorem altStaircasePoly_eq_prod_cyclotomic_two_mul_of_odd {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊)
    (hodd_h : Odd h) (hodd_nh : Odd (n + 2 - h)) :
    altStaircasePoly R n h =
      (∏ δ ∈ h.divisors.erase 1, Polynomial.cyclotomic (2 * δ) R) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1, Polynomial.cyclotomic (2 * τ) R) := by
  rw [altStaircasePoly_eq_prod_cyclotomic_neg_X hh1 hh2]
  have hrew : ∀ {m : ℕ}, Odd m →
      ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d R).comp (-Polynomial.X) =
        ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic (2 * d) R := by
    intro m hm_odd
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hd_ne_1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    obtain ⟨hd_dvd, hm0⟩ := Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm0)
    exact cyclotomic_comp_neg_X_of_odd R (hm_odd.of_dvd_nat hd_dvd) (by omega)
  rw [hrew hodd_h, hrew hodd_nh]

/-! ### Section 4.3: Missing Terms Staircase Palindromic Polynomials (MSP) -/

/-- Predicate characterizing a missing terms staircase palindromic (MSP) polynomial `M : R[X]` of
degree `n`, positive divisor step `d ∣ n`, and height `h`: `M` has natural degree `n`, vanishes at
all exponents not divisible by `d`, and its coefficients at multiples `k * d` (`0 ≤ k ≤ n / d`)
match those of a staircase palindromic polynomial of reduced degree `n / d` and height `h`. -/
def IsMissingStaircasePoly {R : Type*} [Semiring R] (n d h : ℕ) (M : R[X]) : Prop :=
  1 ≤ d ∧ d ∣ n ∧ M.natDegree = n ∧
    ∃ S : R[X], IsStaircasePalindromic (n / d) h S ∧
      (∀ k ≤ n / d, M.coeff (k * d) = S.coeff k) ∧
      (∀ j, ¬ d ∣ j → M.coeff j = 0)

/-- Unfolding equivalence for `IsMissingStaircasePoly`. -/
theorem isMissingStaircasePoly_def {R : Type*} [Semiring R] (n d h : ℕ) (M : R[X]) :
    IsMissingStaircasePoly n d h M ↔
      1 ≤ d ∧ d ∣ n ∧ M.natDegree = n ∧
        ∃ S : R[X], IsStaircasePalindromic (n / d) h S ∧
          (∀ k ≤ n / d, M.coeff (k * d) = S.coeff k) ∧
          (∀ j, ¬ d ∣ j → M.coeff j = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isMissingStaircasePoly_iff {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]} :
    IsMissingStaircasePoly n d h M ↔
      1 ≤ d ∧ d ∣ n ∧ M.natDegree = n ∧
        ∃ S : R[X], IsStaircasePalindromic (n / d) h S ∧
          (∀ k ≤ n / d, M.coeff (k * d) = S.coeff k) ∧
          (∀ j, ¬ d ∣ j → M.coeff j = 0) :=
  Iff.rfl

/-- Positivity `1 ≤ d` of the step parameter of a missing terms SP polynomial. -/
theorem IsMissingStaircasePoly.one_le_step {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]}
    (hM : IsMissingStaircasePoly n d h M) : 1 ≤ d := hM.1

/-- Divisibility `d ∣ n` for a missing terms SP polynomial. -/
theorem IsMissingStaircasePoly.dvd_deg {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]}
    (hM : IsMissingStaircasePoly n d h M) : d ∣ n := hM.2.1

/-- Natural degree `M.natDegree = n` of a missing terms SP polynomial. -/
theorem IsMissingStaircasePoly.natDegree_eq {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]}
    (hM : IsMissingStaircasePoly n d h M) : M.natDegree = n := hM.2.2.1

/-- Lower bound `1 ≤ h` on the height of a missing terms SP polynomial. -/
theorem IsMissingStaircasePoly.one_le_height {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]}
    (hM : IsMissingStaircasePoly n d h M) : 1 ≤ h := by
  obtain ⟨_, _, _, S, hS, _, _⟩ := hM
  exact hS.one_le_height

/-- Upper bound `h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊` on the height of a missing terms SP
polynomial. -/
theorem IsMissingStaircasePoly.height_le {R : Type*} [Semiring R] {n d h : ℕ} {M : R[X]}
    (hM : IsMissingStaircasePoly n d h M) : h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨_, _, _, S, hS, _, _⟩ := hM
  exact hS.height_le

/-- Explicit missing terms staircase palindromic polynomial `M(x, n, h)` with step `d` over a
semiring `R`. -/
noncomputable def missingStaircasePoly (R : Type*) [Semiring R] (n d h : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n / d + 1),
    Polynomial.C ((staircasePoly R (n / d) h).coeff k) * Polynomial.X ^ (k * d)

/-- Unfolding identity for `missingStaircasePoly`. -/
theorem missingStaircasePoly_def (R : Type*) [Semiring R] (n d h : ℕ) :
    missingStaircasePoly R n d h =
      ∑ k ∈ Finset.range (n / d + 1),
        Polynomial.C ((staircasePoly R (n / d) h).coeff k) * Polynomial.X ^ (k * d) :=
  rfl

@[simp]
theorem map_missingStaircasePoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n d h : ℕ) :
    (missingStaircasePoly R n d h).map f = missingStaircasePoly S n d h := by
  rw [missingStaircasePoly_def, missingStaircasePoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    ← Polynomial.coeff_map, map_staircasePoly]

private lemma coeff_comp_X_pow {R : Type*} [Semiring R] (P : R[X]) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (P.comp (Polynomial.X ^ d)).coeff j = if d ∣ j then P.coeff (j / d) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    split_ifs with hdj
    · rw [Polynomial.coeff_add]
    · rw [add_zero]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hdj : d ∣ j
    · obtain ⟨q, rfl⟩ := hdj
      rw [ite_eq_left (dvd_mul_right d q), Nat.mul_div_cancel_left q (by omega),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hqk : q = k
      · subst hqk
        simp
      · have hmul_ne : d * q ≠ d * k := fun heq ↦
          hqk (Nat.mul_left_cancel (by omega : 0 < d) heq)
        rw [ite_eq_right hmul_ne, ite_eq_right hqk]
    · rw [ite_eq_right hdj]
      exact ite_eq_right fun hjk ↦ hdj ⟨k, hjk⟩

/-- Coefficient formula for `missingStaircasePoly R n d h` when `1 ≤ d`. -/
theorem coeff_missingStaircasePoly {R : Type*} [Semiring R] {n d h : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (missingStaircasePoly R n d h).coeff j =
      if d ∣ j then (staircasePoly R (n / d) h).coeff (j / d) else 0 := by
  rw [missingStaircasePoly_def, coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hdj
  · have hj_eq : j = j / d * d := (Nat.div_mul_cancel hdj).symm
    by_cases hle : j / d ≤ n / d
    · rw [Finset.sum_eq_single (j / d)]
      · rw [ite_eq_left hj_eq]
      · intro k _ hkne
        refine ite_eq_right fun hjk ↦ hkne ?_
        exact Nat.mul_right_cancel (by omega : 0 < d) (hj_eq ▸ hjk).symm
      · intro hmem
        simp only [Finset.mem_range, not_lt] at hmem
        omega
    · rw [coeff_staircasePoly, ite_eq_right hle]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      refine ite_eq_right fun hjk ↦ hle ?_
      have hkeq : j / d = k := Nat.mul_right_cancel (by omega : 0 < d) (hj_eq ▸ hjk)
      omega
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right fun hjk ↦ hdj ⟨k, by rw [hjk, mul_comm]⟩

/-- For `1 ≤ d`, `missingStaircasePoly R n d h` equals
`(staircasePoly R (n / d) h).comp (X ^ d)`. -/
theorem missingStaircasePoly_eq_comp_X_pow {R : Type*} [Semiring R] {n d h : ℕ} (hd : 1 ≤ d) :
    missingStaircasePoly R n d h = (staircasePoly R (n / d) h).comp (Polynomial.X ^ d) := by
  ext j
  rw [coeff_missingStaircasePoly hd, coeff_comp_X_pow _ hd]

/-- At multiples `k * d` (`1 ≤ d`), `missingStaircasePoly R n d h` has coefficient
`(staircasePoly R (n / d) h).coeff k`. -/
theorem coeff_missingStaircasePoly_mul {R : Type*} [Semiring R] {n d h : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (missingStaircasePoly R n d h).coeff (k * d) = (staircasePoly R (n / d) h).coeff k := by
  rw [coeff_missingStaircasePoly hd, ite_eq_left (dvd_mul_left d k),
    Nat.mul_div_cancel k (by omega)]

/-- Constant coefficient `(missingStaircasePoly R n d h).coeff 0 = 1` when `1 ≤ d` and `1 ≤ h`. -/
theorem coeff_missingStaircasePoly_zero {R : Type*} [Semiring R] {n d h : ℕ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) :
    (missingStaircasePoly R n d h).coeff 0 = 1 := by
  simpa only [zero_mul, coeff_staircasePoly_zero hh] using coeff_missingStaircasePoly_mul (R := R)
    (n := n) (h := h) hd 0

/-- Over a nontrivial semiring `R`, `missingStaircasePoly R n d h` has natural degree `n` when
`1 ≤ d`, `d ∣ n`, and `1 ≤ h`. -/
theorem natDegree_missingStaircasePoly {R : Type*} [Semiring R] [Nontrivial R] {n d h : ℕ}
    (hd : 1 ≤ d) (hdvd : d ∣ n) (hh : 1 ≤ h) :
    (missingStaircasePoly R n d h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_missingStaircasePoly hd]
    split_ifs with hdj
    · have hn_eq : n = n / d * d := (Nat.div_mul_cancel hdvd).symm
      have hj_eq : j = j / d * d := (Nat.div_mul_cancel hdj).symm
      have hgt : ¬ j / d ≤ n / d := fun hle ↦ by
        have hmul : j / d * d ≤ n / d * d := Nat.mul_le_mul_right d hle
        omega
      rw [coeff_staircasePoly, ite_eq_right hgt]
    · rfl
  · rw [coeff_missingStaircasePoly hd, ite_eq_left hdvd, coeff_staircasePoly_self hh]
    exact one_ne_zero

/-- Over any semiring `R`, `missingStaircasePoly R n d h` is monic when `1 ≤ d`, `d ∣ n`, and
`1 ≤ h`. -/
theorem monic_missingStaircasePoly {R : Type*} [Semiring R] {n d h : ℕ}
    (hd : 1 ≤ d) (hdvd : d ∣ n) (hh : 1 ≤ h) :
    (missingStaircasePoly R n d h).Monic := by
  nontriviality R
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_missingStaircasePoly hd hdvd hh,
    coeff_missingStaircasePoly hd, ite_eq_left hdvd, coeff_staircasePoly_self hh]

/-- Over any semiring `R`, `missingStaircasePoly R n d h` is self-reciprocal when `1 ≤ d`, `d ∣ n`,
and `1 ≤ h`. -/
theorem isSelfReciprocal_missingStaircasePoly {R : Type*} [Semiring R] {n d h : ℕ}
    (hd : 1 ≤ d) (hdvd : d ∣ n) (hh : 1 ≤ h) :
    (missingStaircasePoly R n d h).IsSelfReciprocal := by
  nontriviality R
  rw [Polynomial.isSelfReciprocal_iff_coeff, natDegree_missingStaircasePoly hd hdvd hh]
  intro j hj
  rw [coeff_missingStaircasePoly hd, coeff_missingStaircasePoly hd]
  by_cases hdj : d ∣ j
  · have hdnj : d ∣ n - j := Nat.dvd_sub hdvd hdj
    rw [ite_eq_left hdj, ite_eq_left hdnj]
    obtain ⟨a, rfl⟩ := hdvd
    obtain ⟨b, rfl⟩ := hdj
    have hba : b ≤ a := le_of_mul_le_mul_left (by omega : d * b ≤ d * a) (by omega : 0 < d)
    have hdiv1 : d * b / d = b := Nat.mul_div_cancel_left b (by omega)
    have hdiv2 : d * a / d = a := Nat.mul_div_cancel_left a (by omega)
    have hdiv3 : (d * a - d * b) / d = a - b := by
      rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv1, hdiv2, hdiv3]
    have hsr := (isSelfReciprocal_staircasePoly (R := R) (n := a) hh).coeff_natDegree_sub
      (k := b) (by rw [natDegree_staircasePoly hh]; exact hba)
    rwa [natDegree_staircasePoly hh] at hsr
  · have hndnj : ¬ d ∣ n - j := fun hdnj ↦ hdj (by
      have hsub : n - (n - j) = j := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd hdnj)
    rw [ite_eq_right hdj, ite_eq_right hndnj]

/-- Over a nontrivial semiring `R`, `missingStaircasePoly R n d h` satisfies
`IsMissingStaircasePoly n d h` whenever `1 ≤ d`, `d ∣ n`, and
`1 ≤ h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊`. -/
theorem isMissingStaircasePoly_missingStaircasePoly {R : Type*} [Semiring R] [Nontrivial R]
    {n d h : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ n) (hh1 : 1 ≤ h)
    (hh2 : h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊) :
    IsMissingStaircasePoly n d h (missingStaircasePoly R n d h) := by
  refine ⟨hd, hdvd, natDegree_missingStaircasePoly hd hdvd hh1, staircasePoly R (n / d) h,
    isStaircasePalindromic_staircasePoly hh1 hh2,
    fun k _ ↦ coeff_missingStaircasePoly_mul hd k,
    fun j hndj ↦ ?_⟩
  rw [coeff_missingStaircasePoly hd, ite_eq_right hndj]

/-- Every polynomial satisfying `IsMissingStaircasePoly n d h M` equals
`missingStaircasePoly R n d h`. -/
theorem IsMissingStaircasePoly.eq_missingStaircasePoly {R : Type*} [Semiring R] {n d h : ℕ}
    {M : R[X]} (hM : IsMissingStaircasePoly n d h M) :
    M = missingStaircasePoly R n d h := by
  obtain ⟨hd, hdvd, hdeg, S, hS, hmul, hnon⟩ := hM
  ext j
  by_cases hdj : d ∣ j
  · obtain ⟨k, rfl⟩ := hdj
    rw [mul_comm d k, coeff_missingStaircasePoly_mul hd k]
    by_cases hle : k ≤ n / d
    · rw [hmul k hle, hS.eq_staircasePoly]
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : d * q / d = q := Nat.mul_div_cancel_left q (by omega)
      have hlt : M.natDegree < k * d := by
        rw [hdeg, mul_comm k d]
        exact Nat.mul_lt_mul_of_pos_left (by omega : q < k) (by omega : 0 < d)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, coeff_staircasePoly, ite_eq_right hle]
  · rw [hnon j hdj, coeff_missingStaircasePoly hd, ite_eq_right hdj]

/-- Over a nontrivial semiring `R`, `IsMissingStaircasePoly n d h M` holds if and only if `1 ≤ d`,
`d ∣ n`, `1 ≤ h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊`, and `M = missingStaircasePoly R n d h`. -/
theorem isMissingStaircasePoly_iff_eq_missingStaircasePoly {R : Type*} [Semiring R] [Nontrivial R]
    {n d h : ℕ} {M : R[X]} :
    IsMissingStaircasePoly n d h M ↔
      1 ≤ d ∧ d ∣ n ∧ 1 ≤ h ∧ h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊ ∧
        M = missingStaircasePoly R n d h := by
  refine ⟨fun hM ↦ ⟨hM.one_le_step, hM.dvd_deg, hM.one_le_height, hM.height_le,
    hM.eq_missingStaircasePoly⟩, ?_⟩
  rintro ⟨hd, hdvd, hh1, hh2, rfl⟩
  exact isMissingStaircasePoly_missingStaircasePoly hd hdvd hh1 hh2

/-- Cyclotomic factorization of `missingStaircasePoly R n d h` into
`(cyclotomic δ R).comp (X ^ d)` and `(cyclotomic τ R).comp (X ^ d)` factors for `1 ≤ d` and
`1 ≤ h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊`. -/
theorem missingStaircasePoly_eq_prod_cyclotomic_X_pow {R : Type*} [CommRing R] {n d h : ℕ}
    (hd : 1 ≤ d) (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈(((n / d : ℕ) : ℝ) + 1) / 2⌉₊) :
    missingStaircasePoly R n d h =
      (∏ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ R).comp (Polynomial.X ^ d)) *
        (∏ τ ∈ (n / d + 2 - h).divisors.erase 1,
          (Polynomial.cyclotomic τ R).comp (Polynomial.X ^ d)) := by
  rw [missingStaircasePoly_eq_comp_X_pow hd, staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2,
    Polynomial.mul_comp, finset_prod_comp, finset_prod_comp]

/-- Repaired height-`1` cyclotomic factorization of `missingStaircasePoly R n d 1` over nontrivial
divisors of `n / d + 1` for `1 ≤ d`. -/
theorem missingStaircasePoly_one_eq_prod_cyclotomic_X_pow {R : Type*} [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d) :
    missingStaircasePoly R n d 1 =
      ∏ τ₁ ∈ (n / d + 1).divisors.erase 1,
        (Polynomial.cyclotomic τ₁ R).comp (Polynomial.X ^ d) := by
  rw [missingStaircasePoly_eq_comp_X_pow hd, staircasePoly_one_eq_prod_cyclotomic,
    finset_prod_comp]

/-- Every missing terms staircase palindromic polynomial `M : R[X]` factors as a product of
`(cyclotomic δ R).comp (X ^ d)` and `(cyclotomic τ R).comp (X ^ d)` over nontrivial divisors of
`h` and `n / d + 2 - h`. -/
theorem IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow {R : Type*} [CommRing R] {n d h : ℕ}
    {M : R[X]} (hM : IsMissingStaircasePoly n d h M) :
    M =
      (∏ δ ∈ h.divisors.erase 1, (Polynomial.cyclotomic δ R).comp (Polynomial.X ^ d)) *
        (∏ τ ∈ (n / d + 2 - h).divisors.erase 1,
          (Polynomial.cyclotomic τ R).comp (Polynomial.X ^ d)) := by
  rw [hM.eq_missingStaircasePoly]
  exact missingStaircasePoly_eq_prod_cyclotomic_X_pow hM.one_le_step hM.one_le_height hM.height_le

/-- Every height-`1` missing terms staircase palindromic polynomial `M : R[X]` equals the product of
`(cyclotomic τ₁ R).comp (X ^ d)` over nontrivial divisors of `n / d + 1`. -/
theorem IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow_one {R : Type*} [CommRing R] {n d : ℕ}
    {M : R[X]} (hM : IsMissingStaircasePoly n d 1 M) :
    M = ∏ τ₁ ∈ (n / d + 1).divisors.erase 1,
      (Polynomial.cyclotomic τ₁ R).comp (Polynomial.X ^ d) := by
  rw [hM.eq_missingStaircasePoly, missingStaircasePoly_one_eq_prod_cyclotomic_X_pow hM.one_le_step]

/-- Counterexample over `ℝ[X]` (`n = 4, d = 2, h = 1`) showing that indexing the `h = 1` MSP
product over nontrivial divisors of `n + 1` rather than `n / d + 1` produces a polynomial of degree
`8` instead of `4`. -/
theorem counterexample_msp_one_unscaled_divisors :
    IsMissingStaircasePoly 4 2 1 (missingStaircasePoly ℝ 4 2 1) ∧
      missingStaircasePoly ℝ 4 2 1 ≠
        ∏ τ₁ ∈ (4 + 1).divisors.erase 1,
          (Polynomial.cyclotomic τ₁ ℝ).comp (Polynomial.X ^ 2) := by
  have hh2 : 1 ≤ ⌈(((4 / 2 : ℕ) : ℝ) + 1) / 2⌉₊ := by
    rw [ceil_add_one_div_two]
    omega
  refine ⟨isMissingStaircasePoly_missingStaircasePoly (by omega) (by omega) (by omega) hh2, ?_⟩
  intro heq
  have hdeg := congr_arg Polynomial.natDegree heq
  have hlhs : (missingStaircasePoly ℝ 4 2 1).natDegree = 4 :=
    natDegree_missingStaircasePoly (by omega) (by omega) (by omega)
  have hdiv5 : (4 + 1 : ℕ).divisors.erase 1 = {5} := by decide
  have hrhs :
      (∏ τ₁ ∈ (4 + 1 : ℕ).divisors.erase 1,
          (Polynomial.cyclotomic τ₁ ℝ).comp (Polynomial.X ^ 2)).natDegree = 8 := by
    rw [hdiv5, Finset.prod_singleton, ← Polynomial.expand_eq_comp_X_pow,
      Polynomial.natDegree_expand, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime Nat.prime_five]
  omega

/-! ### Section 4.4: Geometric Staircase Palindromic Polynomials (GSP) -/

/-- Predicate characterizing a geometric staircase palindromic (GSP) polynomial `G : K[X]` of degree
`n`, height `h`, and nonzero scaling parameter `α : K`: `G` has natural degree `n`, constant term
`1`, leading coefficient `α ^ n`, and rescaled coefficients `G.coeff i / α ^ i` (`0 ≤ i ≤ n`)
matching those of a staircase palindromic polynomial of degree `n` and height `h`. -/
def IsGeomStaircasePoly {K : Type*} [Field K] (n h : ℕ) (α : K) (G : K[X]) : Prop :=
  α ≠ 0 ∧ G.natDegree = n ∧ α ^ n = G.coeff n ∧ G.coeff 0 = 1 ∧
    ∃ S : K[X], IsStaircasePalindromic n h S ∧ ∀ i ≤ n, S.coeff i = G.coeff i / α ^ i

/-- Unfolding equivalence for `IsGeomStaircasePoly`. -/
theorem isGeomStaircasePoly_def {K : Type*} [Field K] (n h : ℕ) (α : K) (G : K[X]) :
    IsGeomStaircasePoly n h α G ↔
      α ≠ 0 ∧ G.natDegree = n ∧ α ^ n = G.coeff n ∧ G.coeff 0 = 1 ∧
        ∃ S : K[X], IsStaircasePalindromic n h S ∧ ∀ i ≤ n, S.coeff i = G.coeff i / α ^ i :=
  Iff.rfl

@[simp, grind =]
theorem isGeomStaircasePoly_iff {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]} :
    IsGeomStaircasePoly n h α G ↔
      α ≠ 0 ∧ G.natDegree = n ∧ α ^ n = G.coeff n ∧ G.coeff 0 = 1 ∧
        ∃ S : K[X], IsStaircasePalindromic n h S ∧ ∀ i ≤ n, S.coeff i = G.coeff i / α ^ i :=
  Iff.rfl

/-- Nonvanishing `α ≠ 0` of the geometric scaling parameter. -/
theorem IsGeomStaircasePoly.alpha_ne_zero {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : α ≠ 0 := hG.1

/-- Natural degree `G.natDegree = n` of a geometric staircase palindromic polynomial. -/
theorem IsGeomStaircasePoly.natDegree_eq {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : G.natDegree = n := hG.2.1

/-- Leading-coefficient relation `α ^ n = G.coeff n` of a geometric SP polynomial. -/
theorem IsGeomStaircasePoly.pow_eq_coeff {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : α ^ n = G.coeff n := hG.2.2.1

/-- Constant coefficient `G.coeff 0 = 1` of a geometric SP polynomial. -/
theorem IsGeomStaircasePoly.coeff_zero {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : G.coeff 0 = 1 := hG.2.2.2.1

/-- Lower bound `1 ≤ h` on the height of a geometric SP polynomial. -/
theorem IsGeomStaircasePoly.one_le_height {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : 1 ≤ h := by
  obtain ⟨_, _, _, _, S, hS, _⟩ := hG
  exact hS.one_le_height

/-- Upper bound `h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` on the height of a geometric SP polynomial. -/
theorem IsGeomStaircasePoly.height_le {K : Type*} [Field K] {n h : ℕ} {α : K} {G : K[X]}
    (hG : IsGeomStaircasePoly n h α G) : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ := by
  obtain ⟨_, _, _, _, S, hS, _⟩ := hG
  exact hS.height_le

/-- Existential predicate characterizing geometric staircase palindromic polynomials of degree `n`
over a field `K`. -/
def IsGSP {K : Type*} [Field K] (n : ℕ) (G : K[X]) : Prop :=
  ∃ h α, IsGeomStaircasePoly n h α G

/-- Unfolding equivalence for `IsGSP`. -/
theorem isGSP_def {K : Type*} [Field K] (n : ℕ) (G : K[X]) :
    IsGSP n G ↔ ∃ h α, IsGeomStaircasePoly n h α G :=
  Iff.rfl

@[simp, grind =]
theorem isGSP_iff {K : Type*} [Field K] {n : ℕ} {G : K[X]} :
    IsGSP n G ↔ ∃ h α, IsGeomStaircasePoly n h α G :=
  Iff.rfl

/-- Explicit geometric staircase palindromic polynomial `S(α x, n, h)` over a semiring `R`. -/
noncomputable def geomStaircasePoly (R : Type*) [Semiring R] (n h : ℕ) (α : R) : R[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((staircasePoly R n h).coeff i * α ^ i) * Polynomial.X ^ i

/-- Unfolding identity for `geomStaircasePoly`. -/
theorem geomStaircasePoly_def (R : Type*) [Semiring R] (n h : ℕ) (α : R) :
    geomStaircasePoly R n h α =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((staircasePoly R n h).coeff i * α ^ i) * Polynomial.X ^ i :=
  rfl

@[simp, grind =]
theorem coeff_geomStaircasePoly (R : Type*) [Semiring R] (n h : ℕ) (α : R) (k : ℕ) :
    (geomStaircasePoly R n h α).coeff k = (staircasePoly R n h).coeff k * α ^ k := by
  rw [geomStaircasePoly_def, coeff_sum_range_C_mul_X_pow]
  split_ifs with hk
  · rfl
  · rw [coeff_staircasePoly, ite_eq_right hk, zero_mul]

@[simp]
theorem map_geomStaircasePoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n h : ℕ) (α : R) :
    (geomStaircasePoly R n h α).map f = geomStaircasePoly S n h (f α) := by
  ext k
  rw [Polynomial.coeff_map, coeff_geomStaircasePoly, coeff_geomStaircasePoly, map_mul, map_pow,
    ← Polynomial.coeff_map, map_staircasePoly]

private lemma C_mul_X_pow_eq {R : Type*} [Semiring R] (α : R) (k : ℕ) :
    (Polynomial.C α * Polynomial.X) ^ k = Polynomial.C (α ^ k) * Polynomial.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Polynomial.C α * Polynomial.X = Polynomial.monomial 1 α := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
    rw [pow_succ, ih, Polynomial.C_mul_X_pow_eq_monomial, h1, Polynomial.monomial_mul_monomial,
      ← pow_succ, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Over any semiring `R`, `geomStaircasePoly R n h α` equals
`(staircasePoly R n h).comp (C α * X)`. -/
theorem geomStaircasePoly_eq_comp_C_mul_X (R : Type*) [Semiring R] (n h : ℕ) (α : R) :
    geomStaircasePoly R n h α =
      (staircasePoly R n h).comp (Polynomial.C α * Polynomial.X) := by
  rw [geomStaircasePoly_def, comp_staircasePoly]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_staircasePoly, ite_eq_left hle, C_mul_X_pow_eq, ← mul_assoc, ← Polynomial.C_mul]

/-- Constant coefficient `(geomStaircasePoly R n h α).coeff 0 = 1` when `1 ≤ h`. -/
theorem coeff_geomStaircasePoly_zero {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) (α : R) :
    (geomStaircasePoly R n h α).coeff 0 = 1 := by
  rw [coeff_geomStaircasePoly, coeff_staircasePoly_zero hh, pow_zero, mul_one]

/-- Degree-`n` coefficient `(geomStaircasePoly R n h α).coeff n = α ^ n` when `1 ≤ h`. -/
theorem coeff_geomStaircasePoly_self {R : Type*} [Semiring R] {n h : ℕ} (hh : 1 ≤ h) (α : R) :
    (geomStaircasePoly R n h α).coeff n = α ^ n := by
  rw [coeff_geomStaircasePoly, coeff_staircasePoly_self hh, one_mul]

/-- Over a domain semiring `R`, `geomStaircasePoly R n h α` has natural degree `n` when `1 ≤ h` and
`α ≠ 0`. -/
theorem natDegree_geomStaircasePoly {R : Type*} [Semiring R] [IsDomain R] {n h : ℕ} {α : R}
    (hh : 1 ≤ h) (hα : α ≠ 0) :
    (geomStaircasePoly R n h α).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_geomStaircasePoly, coeff_staircasePoly, ite_eq_right (by omega), zero_mul]
  · rw [coeff_geomStaircasePoly_self hh]
    exact pow_ne_zero n hα

/-- Over any field `K`, `geomStaircasePoly K n h α` satisfies `IsGeomStaircasePoly n h α` whenever
`α ≠ 0` and `1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem isGeomStaircasePoly_geomStaircasePoly {K : Type*} [Field K] {n h : ℕ} {α : K}
    (hα : α ≠ 0) (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    IsGeomStaircasePoly n h α (geomStaircasePoly K n h α) := by
  refine ⟨hα, natDegree_geomStaircasePoly hh1 hα, (coeff_geomStaircasePoly_self hh1 α).symm,
    coeff_geomStaircasePoly_zero hh1 α, staircasePoly K n h,
    isStaircasePalindromic_staircasePoly hh1 hh2, fun i _ ↦ ?_⟩
  rw [coeff_geomStaircasePoly, mul_div_cancel_right₀ _ (pow_ne_zero i hα)]

/-- Every polynomial satisfying `IsGeomStaircasePoly n h α G` equals `geomStaircasePoly K n h α`. -/
theorem IsGeomStaircasePoly.eq_geomStaircasePoly {K : Type*} [Field K] {n h : ℕ} {α : K}
    {G : K[X]} (hG : IsGeomStaircasePoly n h α G) :
    G = geomStaircasePoly K n h α := by
  obtain ⟨hα, hdeg, _, _, S, hS, hcoeff⟩ := hG
  ext k
  rw [coeff_geomStaircasePoly]
  by_cases hk : k ≤ n
  · have hdiv := hcoeff k hk
    rw [hS.eq_staircasePoly, eq_div_iff (pow_ne_zero k hα)] at hdiv
    exact hdiv.symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), coeff_staircasePoly,
      ite_eq_right hk, zero_mul]

/-- Over any field `K`, `IsGeomStaircasePoly n h α G` holds if and only if `α ≠ 0`,
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`, and `G = geomStaircasePoly K n h α`. -/
theorem isGeomStaircasePoly_iff_eq_geomStaircasePoly {K : Type*} [Field K] {n h : ℕ}
    {α : K} {G : K[X]} :
    IsGeomStaircasePoly n h α G ↔
      α ≠ 0 ∧ 1 ≤ h ∧ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊ ∧ G = geomStaircasePoly K n h α := by
  refine ⟨fun hG ↦ ⟨hG.alpha_ne_zero, hG.one_le_height, hG.height_le, hG.eq_geomStaircasePoly⟩,
    ?_⟩
  rintro ⟨hα, hh1, hh2, rfl⟩
  exact isGeomStaircasePoly_geomStaircasePoly hα hh1 hh2

/-- Over any field `K`, `geomStaircasePoly K n h α` satisfies `IsGSP n` whenever `α ≠ 0` and
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊`. -/
theorem isGSP_geomStaircasePoly {K : Type*} [Field K] {n h : ℕ} {α : K}
    (hα : α ≠ 0) (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) :
    IsGSP n (geomStaircasePoly K n h α) :=
  ⟨h, α, isGeomStaircasePoly_geomStaircasePoly hα hh1 hh2⟩

/-- Over a characteristic-zero field `K`, both the height `h` and the scaling parameter `α` of a
geometric staircase palindromic polynomial of positive degree `1 ≤ n` are uniquely determined. -/
theorem IsGeomStaircasePoly.unique_params {K : Type*} [Field K] [CharZero K] {n h₁ h₂ : ℕ}
    {α₁ α₂ : K} {G : K[X]} (hn : 1 ≤ n)
    (hG₁ : IsGeomStaircasePoly n h₁ α₁ G) (hG₂ : IsGeomStaircasePoly n h₂ α₂ G) :
    h₁ = h₂ ∧ α₁ = α₂ := by
  have hα₁ : α₁ ≠ 0 := hG₁.alpha_ne_zero
  have hα₂ : α₂ ≠ 0 := hG₂.alpha_ne_zero
  have hh₁ : 1 ≤ h₁ := hG₁.one_le_height
  have hh₂ : 1 ≤ h₂ := hG₂.one_le_height
  have heq : geomStaircasePoly K n h₁ α₁ = geomStaircasePoly K n h₂ α₂ :=
    hG₁.eq_geomStaircasePoly.symm.trans hG₂.eq_geomStaircasePoly
  let m₁ : ℕ := min (min 2 n) h₁
  let m₂ : ℕ := min (min 2 n) h₂
  have hc1_S₁ : (staircasePoly K n h₁).coeff 1 = (m₁ : K) := coeff_staircasePoly_one hn h₁
  have hc1_S₂ : (staircasePoly K n h₂).coeff 1 = (m₂ : K) := coeff_staircasePoly_one hn h₂
  have hcn1_S₁ : (staircasePoly K n h₁).coeff (n - 1) = (m₁ : K) := by
    have hsr := (isSelfReciprocal_staircasePoly (R := K) (n := n) hh₁).coeff_natDegree_sub
      (k := 1) (by rw [natDegree_staircasePoly hh₁]; exact hn)
    rw [natDegree_staircasePoly hh₁, hc1_S₁] at hsr
    exact hsr.symm
  have hcn1_S₂ : (staircasePoly K n h₂).coeff (n - 1) = (m₂ : K) := by
    have hsr := (isSelfReciprocal_staircasePoly (R := K) (n := n) hh₂).coeff_natDegree_sub
      (k := 1) (by rw [natDegree_staircasePoly hh₂]; exact hn)
    rw [natDegree_staircasePoly hh₂, hc1_S₂] at hsr
    exact hsr.symm
  have heq1 : (m₁ : K) * α₁ = (m₂ : K) * α₂ := by
    have h := congr_arg (fun P : K[X] ↦ P.coeff 1) heq
    simpa only [coeff_geomStaircasePoly, pow_one, hc1_S₁, hc1_S₂] using h
  have heqn1 : (m₁ : K) * α₁ ^ (n - 1) = (m₂ : K) * α₂ ^ (n - 1) := by
    have h := congr_arg (fun P : K[X] ↦ P.coeff (n - 1)) heq
    simpa only [coeff_geomStaircasePoly, hcn1_S₁, hcn1_S₂] using h
  have heqn : α₁ ^ n = α₂ ^ n := hG₁.pow_eq_coeff.trans hG₂.pow_eq_coeff.symm
  have heq2 : (m₂ : K) * α₁ = (m₁ : K) * α₂ := by
    have hmul : α₂ ^ n * ((m₁ : K) * α₂) = α₂ ^ n * ((m₂ : K) * α₁) := by
      calc α₂ ^ n * ((m₁ : K) * α₂)
          = α₁ ^ n * ((m₁ : K) * α₂) := by rw [heqn]
        _ = ((m₁ : K) * (α₁ ^ (n - 1) * α₁)) * α₂ := by
            rw [← pow_succ, Nat.sub_add_cancel hn]; ring
        _ = ((m₁ : K) * α₁ ^ (n - 1)) * (α₁ * α₂) := by ring
        _ = ((m₂ : K) * α₂ ^ (n - 1)) * (α₁ * α₂) := by rw [heqn1]
        _ = ((m₂ : K) * (α₂ ^ (n - 1) * α₂)) * α₁ := by ring
        _ = α₂ ^ n * ((m₂ : K) * α₁) := by
            rw [← pow_succ, Nat.sub_add_cancel hn]; ring
    exact (mul_left_cancel₀ (pow_ne_zero n hα₂) hmul).symm
  have hsum : ((m₁ + m₂ : ℕ) : K) * α₁ = ((m₁ + m₂ : ℕ) : K) * α₂ := by
    push_cast
    linear_combination heq1 + heq2
  have hm_ne : ((m₁ + m₂ : ℕ) : K) ≠ 0 := by
    exact_mod_cast (by omega : m₁ + m₂ ≠ 0)
  have hα_eq : α₁ = α₂ := mul_left_cancel₀ hm_ne hsum
  refine ⟨?_, hα_eq⟩
  have hS_eq : staircasePoly K n h₁ = staircasePoly K n h₂ := by
    ext k
    have hk := congr_arg (fun P : K[X] ↦ P.coeff k) heq
    rw [coeff_geomStaircasePoly, coeff_geomStaircasePoly, ← hα_eq] at hk
    exact mul_right_cancel₀ (pow_ne_zero k hα₁) hk
  exact staircasePoly_injective_height hh₁ hG₁.height_le hh₂ hG₂.height_le hS_eq

/-- For `1 ≤ n` and positive real parameter `0 < α`, a real geometric SP polynomial recovers
`α = (G.coeff n) ^ (1 / n)` via `Real.rpow`. -/
theorem IsGeomStaircasePoly.alpha_eq_rpow {n h : ℕ} {α : ℝ} {G : ℝ[X]}
    (hn : 1 ≤ n) (hα : 0 < α) (hG : IsGeomStaircasePoly n h α G) :
    α = (G.coeff n) ^ ((1 : ℝ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hG.pow_eq_coeff, ← Real.rpow_natCast, ← Real.rpow_mul hα.le, mul_one_div_cancel hn0,
    Real.rpow_one]

/-- Specialization at `α = 1`: `G : K[X]` satisfies `IsGeomStaircasePoly n h 1` if and only if `G`
is a staircase palindromic polynomial of degree `n` and height `h`. -/
theorem isGeomStaircasePoly_one_iff {K : Type*} [Field K] {n h : ℕ} {G : K[X]} :
    IsGeomStaircasePoly n h (1 : K) G ↔ IsStaircasePalindromic n h G := by
  have hgeom1 : geomStaircasePoly K n h (1 : K) = staircasePoly K n h := by
    rw [geomStaircasePoly_eq_comp_C_mul_X, Polynomial.C_1, one_mul, Polynomial.comp_X]
  rw [isGeomStaircasePoly_iff_eq_geomStaircasePoly, hgeom1,
    isStaircasePalindromic_iff_eq_staircasePoly]
  exact ⟨fun ⟨_, hh1, hh2, hG⟩ ↦ ⟨hh1, hh2, hG⟩, fun ⟨hh1, hh2, hG⟩ ↦ ⟨one_ne_zero, hh1, hh2, hG⟩⟩

/-- Specialization at `α = -1`: `G : K[X]` satisfies `IsGeomStaircasePoly n h (-1)` if and only if
`G` is an alternating sign staircase palindromic polynomial of degree `n` and height `h`. -/
theorem isGeomStaircasePoly_neg_one_iff {K : Type*} [Field K] {n h : ℕ} {G : K[X]} :
    IsGeomStaircasePoly n h (-1 : K) G ↔ IsAltStaircasePoly n h G := by
  have hgeom_neg1 : geomStaircasePoly K n h (-1 : K) = altStaircasePoly K n h := by
    rw [geomStaircasePoly_eq_comp_C_mul_X, Polynomial.C_neg, Polynomial.C_1, neg_one_mul,
      ← altStaircasePoly_eq_comp_neg_X]
  rw [isGeomStaircasePoly_iff_eq_geomStaircasePoly, hgeom_neg1,
    isAltStaircasePoly_iff_eq_altStaircasePoly]
  exact ⟨fun ⟨_, hh1, hh2, hG⟩ ↦ ⟨hh1, hh2, hG⟩,
    fun ⟨hh1, hh2, hG⟩ ↦ ⟨neg_ne_zero.mpr one_ne_zero, hh1, hh2, hG⟩⟩

/-- Cyclotomic factorization of `geomStaircasePoly R n h α` into
`(cyclotomic δ R).comp (C α * X)` and `(cyclotomic τ R).comp (C α * X)` factors for
`1 ≤ h ≤ ⌈((n : ℝ) + 1) / 2⌉₊` over any commutative ring `R`. -/
theorem geomStaircasePoly_eq_prod_cyclotomic_C_mul_X {R : Type*} [CommRing R] {n h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ ⌈((n : ℝ) + 1) / 2⌉₊) (α : R) :
    geomStaircasePoly R n h α =
      (∏ δ ∈ h.divisors.erase 1,
          (Polynomial.cyclotomic δ R).comp (Polynomial.C α * Polynomial.X)) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1,
          (Polynomial.cyclotomic τ R).comp (Polynomial.C α * Polynomial.X)) := by
  rw [geomStaircasePoly_eq_comp_C_mul_X, staircasePoly_eq_prod_cyclotomic_of_pos hh1 hh2,
    Polynomial.mul_comp, finset_prod_comp, finset_prod_comp]

/-- Cyclotomic factorization of `geomStaircasePoly R n 1 α` over any commutative ring `R`. -/
theorem geomStaircasePoly_one_eq_prod_cyclotomic_C_mul_X (R : Type*) [CommRing R] (n : ℕ)
    (α : R) :
    geomStaircasePoly R n 1 α =
      ∏ τ₁ ∈ (n + 1).divisors.erase 1,
        (Polynomial.cyclotomic τ₁ R).comp (Polynomial.C α * Polynomial.X) := by
  rw [geomStaircasePoly_eq_comp_C_mul_X, staircasePoly_one_eq_prod_cyclotomic, finset_prod_comp]

/-- Every geometric staircase palindromic polynomial `G : K[X]` of height `h > 1` factors as the
product of `(cyclotomic δ K).comp (C α * X)` and `(cyclotomic τ K).comp (C α * X)` over nontrivial
divisors of `h` and `n + 2 - h`. -/
theorem IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X {K : Type*} [Field K] {n h : ℕ}
    {α : K} {G : K[X]} (hG : IsGeomStaircasePoly n h α G) (hh : 1 < h) :
    G =
      (∏ δ ∈ h.divisors.erase 1,
          (Polynomial.cyclotomic δ K).comp (Polynomial.C α * Polynomial.X)) *
        (∏ τ ∈ (n + 2 - h).divisors.erase 1,
          (Polynomial.cyclotomic τ K).comp (Polynomial.C α * Polynomial.X)) := by
  rw [hG.eq_geomStaircasePoly]
  exact geomStaircasePoly_eq_prod_cyclotomic_C_mul_X (Nat.le_of_lt hh) hG.height_le α

/-- Every height-`1` geometric staircase palindromic polynomial `G : K[X]` equals the product of
`(cyclotomic τ₁ K).comp (C α * X)` over nontrivial divisors of `n + 1`. -/
theorem IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X_one {K : Type*} [Field K] {n : ℕ}
    {α : K} {G : K[X]} (hG : IsGeomStaircasePoly n 1 α G) :
    G = ∏ τ₁ ∈ (n + 1).divisors.erase 1,
      (Polynomial.cyclotomic τ₁ K).comp (Polynomial.C α * Polynomial.X) := by
  rw [hG.eq_geomStaircasePoly, geomStaircasePoly_one_eq_prod_cyclotomic_C_mul_X]

/-- Middle-index height recovery: for any geometric staircase palindromic polynomial `G : K[X]`,
the rescaled central coefficient `G.coeff (n / 2) / α ^ (n / 2)` equals `(h : K)`. -/
theorem IsGeomStaircasePoly.coeff_half_div_pow_eq_height {K : Type*} [Field K] {n h : ℕ}
    {α : K} {G : K[X]} (hG : IsGeomStaircasePoly n h α G) :
    G.coeff (n / 2) / α ^ (n / 2) = (h : K) := by
  obtain ⟨_, _, _, _, S, hS, hcoeff⟩ := hG
  rw [← hcoeff (n / 2) (Nat.div_le_self n 2), hS.eq_staircasePoly,
    coeff_staircasePoly_half hS.one_le_height hS.height_le]

/-- Counterexample over `ℝ[X]` (`n = 4, h = 3, α = 3`) showing that the ceiling index
`⌈(n + 1) / 2⌉₊ = 3` gives `a_3 = 2 ≠ 3 = h` and that substituting `2` into the GSP cyclotomic
product disagrees with `geomStaircasePoly ℝ 4 3 3`. -/
theorem counterexample_gsp_ceil_index_height :
    IsGeomStaircasePoly 4 3 (3 : ℝ) (geomStaircasePoly ℝ 4 3 3) ∧
      (staircasePoly ℝ 4 3).coeff ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ ≠ (3 : ℝ) ∧
      geomStaircasePoly ℝ 4 3 3 ≠
        (∏ δ ∈ (2 : ℕ).divisors.erase 1,
            (Polynomial.cyclotomic δ ℝ).comp (Polynomial.C (3 : ℝ) * Polynomial.X)) *
          (∏ τ ∈ (4 + 2 - 2 : ℕ).divisors.erase 1,
            (Polynomial.cyclotomic τ ℝ).comp (Polynomial.C (3 : ℝ) * Polynomial.X)) := by
  have hh3 : 3 ≤ ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ := by
    rw [ceil_add_one_div_two]
  have hh2 : 2 ≤ ⌈(((4 : ℕ) : ℝ) + 1) / 2⌉₊ := by
    rw [ceil_add_one_div_two]
    omega
  refine ⟨isGeomStaircasePoly_geomStaircasePoly (by norm_num) (by omega) hh3, ?_, ?_⟩
  · rw [ceil_add_one_div_two]
    have hidx : (4 + 2) / 2 = 3 := rfl
    rw [hidx, coeff_staircasePoly]
    norm_num
  · rw [← geomStaircasePoly_eq_prod_cyclotomic_C_mul_X (by omega) hh2 (3 : ℝ)]
    intro heq
    have hc := congr_arg (fun P : ℝ[X] ↦ P.coeff 2) heq
    rw [coeff_geomStaircasePoly, coeff_geomStaircasePoly,
      coeff_staircasePoly_half (n := 4) (by omega) hh3,
      coeff_staircasePoly_half (n := 4) (by omega) hh2] at hc
    norm_num at hc

end Papers.arxiv_2012_15663
