module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Richard Lipton, Joël
   Ouaknine, James Worrell, "On the Skolem Problem and Prime Powers", arXiv:2006.07432 (v1),
   https://arxiv.org/abs/2006.07432, DOI: https://doi.org/10.1145/3373207.3404036. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Papers.arxiv_2006_07432.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# Decidability for Integer Polynomial Coefficients, Order-5 Example, and Complexity Bounds

Formalization of the prime-power zero-testing decidability theorems for algebraic exponential
polynomials with integer and integer-polynomial coefficients, the order-5 Pythagorean recurrence
example, and the double-exponential prime bound from Kenison, Lipton, Ouaknine, and Worrell,
*On the Skolem Problem and Prime Powers* (`arXiv:2006.07432v1`), proved entirely under standard
Lean axioms.

## Main declarations

- **Freshman's dream congruence**: `freshmans_dream_pow_prime_pow`,
  `constIntExpPoly_one_pow_prime_pow_sub_mem`, `constIntExpPoly_pow_prime_pow_sub_mem`.
- **Constant integer coefficients**: `firstCase_prime_dvd_absNorm`,
  `firstCase_prime_le_absNorm`, `firstCase_exists_zero_iff_bounded`, `decideFirstCase`,
  `decideFirstCase_eq_true_iff`.
- **Integer polynomial coefficients**: `modp2_congruence`, `secondCase_prime_dvd_absNorm`,
  `secondCase_prime_le_absNorm`, `secondCase_exists_zero_iff_bounded`, `decideSecondCase`,
  `decideSecondCase_eq_true_iff`, `introthm_exists_zero_iff_bounded`, `decideIntroThm`,
  `decideIntroThm_eq_true_iff`.
- **Order-5 example over Gaussian integers**: `exampleZeta`, `exampleCoeffs`, `exampleRoots`,
  `exampleSeq`, `exampleSeq_one_eq`, `exampleSeq_absNorm_one`,
  `exampleSeq_prime_zero_imp_eq_281`, `exampleSeq_281_ne_zero`, `exampleSeq_prime_ne_zero`.
- **Double-exponential complexity bound**: `polyHeight`, `norm_root_le_one_add_polyHeight`,
  `finrank_adjoin_le_pow`, `absNorm_u1_le_double_exp`, `prime_le_double_exp_of_zero`,
  `prime_le_double_exp_of_prime_zero`.

## Source correspondence

- `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`):
  Section 1 (Theorem 1.1, Theorem 1.2, Example 1.4),
  Section 3.1 (Corollary 3.1, Theorem 3.3, Lemma 3.4),
  and Section 3.2 (complexity upper bound).

## Formalization notes

- In Lemma 3.4, the congruence `v_l^{p^k} - u_{l p^k} ∈ p 𝓞` requires `1 ≤ k`
  when the polynomials `A_i` are non-constant (at `k = 0`, `v_l - u_l` need not be divisible
  by `p`, and the paper's proof of Theorem 3.3 handles `k = 0` separately by
  testing `u_l = 0` directly).
- In Section 3.2, bounding roots by minimal-polynomial height uses Cauchy's bound
  `1 + H(μ_{λ_i})`, the tower degree bound is `∏_i deg(λ_i) ≤ S^m ≤ S^S` (which gives the
  stated `(S 2^{3S})^{S^S}` norm bound), and bounding `p` requires `u_1 ≠ 0`.
-/

public section

namespace Papers.arxiv_2006_07432

open Polynomial NumberField
open scoped NumberField

/-! ### Section 1: Freshman's Dream for Prime Powers -/

private lemma int_dvd_pow_prime_pow_sub {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    (p : ℤ) ∣ a ^ (p ^ k) - a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

/-- **Freshman's dream for prime powers**: for any commutative ring `R`, integer coefficients
`A : Fin m → ℤ`, elements `lam : Fin m → R`, prime `p`, and exponent `k : ℕ`,
`(∑ i, (A i : R) * lam i) ^ (p ^ k) - ∑ i, (A i : R) * (lam i) ^ (p ^ k) ∈ Ideal.span {(p : R)}`.
-/
theorem freshmans_dream_pow_prime_pow {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i : Fin m, (A i : R) * lam i) ^ (p ^ k) -
      ∑ i : Fin m, (A i : R) * (lam i) ^ (p ^ k) ∈ Ideal.span {(p : R)} := by
  let I : Ideal R := Ideal.span {(p : R)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hp0 : (p : R ⧸ I) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := CharP.exists (R ⧸ I)
  have hdvd : c ∣ p := (CharP.cast_eq_zero_iff (R ⧸ I) c p).mp hp0
  rcases hp.eq_one_or_self_of_dvd c hdvd with rfl | rfl
  · have h10 : (1 : R ⧸ I) = 0 := by
      simpa only [Nat.cast_one] using CharP.cast_eq_zero (R ⧸ I) 1
    have : Subsingleton (R ⧸ I) := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have : ExpChar (R ⧸ I) c := (expChar_prime_iff (R ⧸ I) hp).mpr hc
    change q ((∑ i : Fin m, (A i : R) * lam i) ^ (c ^ k)) =
      q (∑ i : Fin m, (A i : R) * (lam i) ^ (c ^ k))
    rw [map_pow, map_sum, map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, mul_pow, map_pow]
    congr 1
    obtain ⟨d, hd⟩ := int_dvd_pow_prime_pow_sub hp (A i) k
    have hsub : (q (A i)) ^ (c ^ k) - q (A i) = 0 := by
      rw [← map_pow, ← map_sub]
      have hcast := congrArg (Int.cast (R := R ⧸ I)) hd
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast, hp0,
        zero_mul] at hcast
      simpa only [map_sub, map_pow, map_intCast] using hcast
    exact sub_eq_zero.mp hsub

/-- Freshman's dream specialized to `constIntExpPoly A lam 1` and `constIntExpPoly A lam (p ^ k)`.
-/
theorem constIntExpPoly_one_pow_prime_pow_sub_mem {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (constIntExpPoly A lam 1) ^ (p ^ k) -
      constIntExpPoly A lam (p ^ k) ∈ Ideal.span {(p : R)} := by
  simpa [constIntExpPoly_def] using freshmans_dream_pow_prime_pow A lam hp k

/-- Freshman's dream specialized to `constIntExpPoly A lam l` and
`constIntExpPoly A lam (l * p ^ k)`. -/
theorem constIntExpPoly_pow_prime_pow_sub_mem {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) {p : ℕ} (hp : p.Prime) (l k : ℕ) :
    (constIntExpPoly A lam l) ^ (p ^ k) -
      constIntExpPoly A lam (l * p ^ k) ∈ Ideal.span {(p : R)} := by
  simpa only [constIntExpPoly_def, ← pow_mul] using
    freshmans_dream_pow_prime_pow A (fun i ↦ (lam i) ^ l) hp k

/-! ### Section 2: Constant Integer Coefficients and Prime-Power Decidability -/

private lemma dvd_absNorm_of_pow_mem_span_natCast {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} {p n : ℕ} (hp : p.Prime) (hmem : b ^ n ∈ Ideal.span {(p : 𝓞 K)}) :
    p ∣ (Ideal.span {b}).absNorm := by
  have hdvd_pow : p ∣ (Ideal.span {b ^ n}).absNorm :=
    dvd_absNorm_of_span_dvd (Ideal.dvd_span_singleton.mpr hmem)
  rw [← Ideal.span_singleton_pow, map_pow] at hdvd_pow
  exact hp.dvd_of_dvd_pow hdvd_pow

/-- If `constIntExpPoly A lam (p ^ k) = 0` for a prime `p`, then `p` divides the ideal norm of
`constIntExpPoly A lam 1`. -/
theorem firstCase_prime_dvd_absNorm {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K) {p k : ℕ}
    (hp : p.Prime) (hzero : constIntExpPoly A lam (p ^ k) = 0) :
    p ∣ (Ideal.span {constIntExpPoly A lam 1}).absNorm := by
  have hmem := constIntExpPoly_one_pow_prime_pow_sub_mem A lam hp k
  rw [hzero, sub_zero] at hmem
  exact dvd_absNorm_of_pow_mem_span_natCast hp hmem

/-- Effective prime bound for simple integer-coefficient exponential polynomials: if
`constIntExpPoly A lam 1 ≠ 0` and `constIntExpPoly A lam (p ^ k) = 0` for a prime `p`, then
`p ≤ (Ideal.span {constIntExpPoly A lam 1}).absNorm`. -/
theorem firstCase_prime_le_absNorm {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K) {p k : ℕ}
    (hu1 : constIntExpPoly A lam 1 ≠ 0) (hp : p.Prime)
    (hzero : constIntExpPoly A lam (p ^ k) = 0) :
    p ≤ (Ideal.span {constIntExpPoly A lam 1}).absNorm := by
  have hne : (Ideal.span {constIntExpPoly A lam 1}).absNorm ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hu1
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (firstCase_prime_dvd_absNorm A lam hp hzero)

/-- Bounded finite-search characterization of prime-power zeros for simple integer-coefficient
exponential polynomials over `primePowSet c`. -/
theorem firstCase_exists_zero_iff_bounded {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K) (c : ℕ) :
    (∃ n ∈ primePowSet c, constIntExpPoly A lam n = 0) ↔
      constIntExpPoly A lam 1 = 0 ∨
        ∃ p ≤ (Ideal.span {constIntExpPoly A lam 1}).absNorm,
          p.Prime ∧ ∃ k ≤ c, 1 ≤ k ∧ constIntExpPoly A lam (p ^ k) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_primePowSet_iff.mp hn with ⟨p, k, hp, hkc, rfl⟩
    by_cases hu1 : constIntExpPoly A lam 1 = 0
    · exact Or.inl hu1
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [pow_zero] at hzero; exact absurd hzero hu1
      · exact Or.inr ⟨p, firstCase_prime_le_absNorm A lam hu1 hp hzero, hp, k, hkc, hkpos, hzero⟩
  · rintro (hu1 | ⟨p, _, hp, k, hkc, _, hzero⟩)
    · exact ⟨1, mem_primePowSet_iff.mpr ⟨2, 0, Nat.prime_two, Nat.zero_le c, rfl⟩, hu1⟩
    · exact ⟨p ^ k, mem_primePowSet_iff.mpr ⟨p, k, hp, hkc, rfl⟩, hzero⟩

/-- Computable Boolean decision procedure testing whether a sequence has a zero in
`primePowSet c`, given an effective prime upper bound `B` and a zero-test `isZero`. -/
def decideFirstCase (c B : ℕ) (isZero : ℕ → Bool) : Bool :=
  isZero 1 || (List.range (B + 1)).any fun p ↦
    decide p.Prime && (List.range c).any fun k ↦ isZero (p ^ (k + 1))

lemma decideFirstCase_def (c B : ℕ) (isZero : ℕ → Bool) :
    decideFirstCase c B isZero =
      (isZero 1 || (List.range (B + 1)).any fun p ↦
        decide p.Prime && (List.range c).any fun k ↦ isZero (p ^ (k + 1))) := by rfl

private lemma decideFirstCase_true_iff_aux (c B : ℕ) (P : ℕ → Prop) (isZero : ℕ → Bool)
    (hisZero : ∀ n, isZero n = true ↔ P n) :
    decideFirstCase c B isZero = true ↔
      P 1 ∨ ∃ p ≤ B, p.Prime ∧ ∃ k ≤ c, 1 ≤ k ∧ P (p ^ k) := by
  simp only [decideFirstCase, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, hisZero]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hpB, hp, j, hjc, hPj⟩
    exact ⟨p, Nat.lt_succ_iff.mp hpB, hp, j + 1, Nat.succ_le_of_lt hjc, Nat.succ_pos j, hPj⟩
  · rintro ⟨p, hpB, hp, k, hkc, hk1, hPk⟩
    refine ⟨p, Nat.lt_succ_of_le hpB, hp, k - 1, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hk1]

/-- Correctness of `decideFirstCase` for deciding whether `constIntExpPoly A lam` vanishes at
some index in `primePowSet c`. -/
theorem decideFirstCase_eq_true_iff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K) (c : ℕ) (isZero : ℕ → Bool)
    (hisZero : ∀ n, isZero n = true ↔ constIntExpPoly A lam n = 0) :
    decideFirstCase c (Ideal.span {constIntExpPoly A lam 1}).absNorm isZero = true ↔
      ∃ n ∈ primePowSet c, constIntExpPoly A lam n = 0 := by
  rw [decideFirstCase_true_iff_aux c _ _ isZero hisZero,
    ← firstCase_exists_zero_iff_bounded A lam c]

/-! ### Section 3: Integer Polynomial Coefficients (`ℤ[X]`) and Prime-Power Multiples -/

/-- Congruence relating the associated simple sequence `simpleIntExpPoly A lam l` and
`intExpPoly A lam (l * p ^ k)` modulo `p` for `p` prime and `1 ≤ k`. -/
theorem modp2_congruence {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) {p k : ℕ} (hp : p.Prime) (l : ℕ) (hk : 1 ≤ k) :
    (simpleIntExpPoly A lam l) ^ (p ^ k) -
      intExpPoly A lam (l * p ^ k) ∈ Ideal.span {(p : R)} := by
  have h1 : (simpleIntExpPoly A lam l) ^ (p ^ k) -
      simpleIntExpPoly A lam (l * p ^ k) ∈ Ideal.span {(p : R)} := by
    simpa only [simpleIntExpPoly_def, constIntExpPoly_def] using
      constIntExpPoly_pow_prime_pow_sub_mem (fun i ↦ (A i).eval 0) lam hp l k
  have h2 : simpleIntExpPoly A lam (l * p ^ k) -
      intExpPoly A lam (l * p ^ k) ∈ Ideal.span {(p : R)} := by
    rw [simpleIntExpPoly_def, intExpPoly_def, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [← sub_mul]
    have hp_dvd_nat : p ∣ l * p ^ k :=
      dvd_mul_of_dvd_right (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)) l
    have hp_dvd_sub : (p : ℤ) ∣ 0 - ((l * p ^ k : ℕ) : ℤ) := by
      rw [zero_sub, dvd_neg]
      exact Int.natCast_dvd_natCast.mpr hp_dvd_nat
    have heval_dvd : (p : ℤ) ∣ (A i).eval 0 - (A i).eval ((l * p ^ k : ℕ) : ℤ) :=
      hp_dvd_sub.trans (Polynomial.sub_dvd_eval_sub 0 ((l * p ^ k : ℕ) : ℤ) (A i))
    obtain ⟨q, hq⟩ := heval_dvd
    have hqR : (((A i).eval 0 : ℤ) : R) - (((A i).eval ((l * p ^ k : ℕ) : ℤ) : ℤ) : R) =
        (p : R) * (q : R) := by
      have hcast := congrArg (Int.cast (R := R)) hq
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast
    rw [hqR, mul_assoc]
    exact Ideal.mem_span_singleton.mpr ⟨(q : R) * (lam i) ^ (l * p ^ k), rfl⟩
  have hsum := Ideal.add_mem _ h1 h2
  simpa only [sub_add_sub_cancel] using hsum

/-- Divisibility of `(Ideal.span {simpleIntExpPoly A lam l}).absNorm` by any prime `p` such that
`intExpPoly A lam (l * p ^ k) = 0` with `1 ≤ k`. -/
theorem secondCase_prime_dvd_absNorm {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) {l p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hzero : intExpPoly A lam (l * p ^ k) = 0) :
    p ∣ (Ideal.span {simpleIntExpPoly A lam l}).absNorm := by
  have hmem := modp2_congruence A lam hp l hk
  rw [hzero, sub_zero] at hmem
  exact dvd_absNorm_of_pow_mem_span_natCast hp hmem

/-- Effective prime bound for integer-polynomial exponential polynomials over `nSet c`: if
`l ∈ lSet c (simpleIntExpPoly A lam)`, `p` is prime, `1 ≤ k`, and
`intExpPoly A lam (l * p ^ k) = 0`, then `p ≤ (Ideal.span {simpleIntExpPoly A lam l}).absNorm`. -/
theorem secondCase_prime_le_absNorm {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) {c l p k : ℕ}
    (hl : l ∈ lSet c (simpleIntExpPoly A lam)) (hp : p.Prime) (hk : 1 ≤ k)
    (hzero : intExpPoly A lam (l * p ^ k) = 0) :
    p ≤ (Ideal.span {simpleIntExpPoly A lam l}).absNorm := by
  have hdvd := secondCase_prime_dvd_absNorm A lam hp hk hzero
  have hne : (Ideal.span {simpleIntExpPoly A lam l}).absNorm ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact (mem_lSet_iff.mp hl).2
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd

/-- Bounded finite-search characterization of zeros of `intExpPoly A lam` on
`nSet c (simpleIntExpPoly A lam)`. -/
theorem secondCase_exists_zero_iff_bounded {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) (c : ℕ) :
    (∃ n ∈ nSet c (simpleIntExpPoly A lam), intExpPoly A lam n = 0) ↔
      ∃ l ≤ c, simpleIntExpPoly A lam l ≠ 0 ∧
        (intExpPoly A lam l = 0 ∨
          ∃ p ≤ (Ideal.span {simpleIntExpPoly A lam l}).absNorm,
            p.Prime ∧ ∃ k ≤ c, 1 ≤ k ∧ intExpPoly A lam (l * p ^ k) = 0) := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rw [mem_nSet_iff] at hn
    rcases hn with ⟨l, hl, p, k, hp, hkc, rfl⟩
    have hl' := mem_lSet_iff.mp hl
    refine ⟨l, hl'.1, hl'.2, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, mul_one] at hzero
      exact Or.inl hzero
    · exact Or.inr ⟨p, secondCase_prime_le_absNorm A lam hl hp hkpos hzero,
        hp, k, hkc, hkpos, hzero⟩
  · rintro ⟨l, hlc, hvl, hzero_or⟩
    have hl : l ∈ lSet c (simpleIntExpPoly A lam) := mem_lSet_iff.mpr ⟨hlc, hvl⟩
    rcases hzero_or with hzl | ⟨p, _, hp, k, hkc, _, hzero⟩
    · exact ⟨l, mem_nSet_iff.mpr ⟨l, hl, 2, 0, Nat.prime_two, Nat.zero_le c, by simp⟩, hzl⟩
    · exact ⟨l * p ^ k, mem_nSet_iff.mpr ⟨l, hl, p, k, hp, hkc, rfl⟩, hzero⟩

/-- Computable Boolean decision procedure testing whether `intExpPoly` has a zero in `nSet c`,
given zero-tests `isVZero`, `isUZero` and prime bounds `bound : ℕ → ℕ`. -/
def decideSecondCase (c : ℕ) (isVZero : ℕ → Bool) (bound : ℕ → ℕ)
    (isUZero : ℕ → Bool) : Bool :=
  (List.range (c + 1)).any fun l ↦
    !isVZero l && (isUZero l || (List.range (bound l + 1)).any fun p ↦
      decide p.Prime && (List.range c).any fun k ↦ isUZero (l * p ^ (k + 1)))

lemma decideSecondCase_def (c : ℕ) (isVZero : ℕ → Bool) (bound : ℕ → ℕ)
    (isUZero : ℕ → Bool) :
    decideSecondCase c isVZero bound isUZero =
      ((List.range (c + 1)).any fun l ↦
        !isVZero l && (isUZero l || (List.range (bound l + 1)).any fun p ↦
          decide p.Prime && (List.range c).any fun k ↦ isUZero (l * p ^ (k + 1)))) := by rfl

/-- Correctness of `decideSecondCase` for deciding whether `intExpPoly A lam` vanishes at some
index in `nSet c (simpleIntExpPoly A lam)`. -/
theorem decideSecondCase_eq_true_iff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) (c : ℕ)
    (isVZero isUZero : ℕ → Bool)
    (hisVZero : ∀ l, isVZero l = true ↔ simpleIntExpPoly A lam l = 0)
    (hisUZero : ∀ n, isUZero n = true ↔ intExpPoly A lam n = 0) :
    decideSecondCase c isVZero
        (fun l ↦ (Ideal.span {simpleIntExpPoly A lam l}).absNorm) isUZero = true ↔
      ∃ n ∈ nSet c (simpleIntExpPoly A lam), intExpPoly A lam n = 0 := by
  have hnotV : ∀ l, (!isVZero l) = true ↔ simpleIntExpPoly A lam l ≠ 0 := by
    intro l
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hisVZero]
  simp only [decideSecondCase, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, hnotV, hisUZero]
  rw [secondCase_exists_zero_iff_bounded]
  constructor
  · rintro ⟨l, hlc, hvl, hzl | ⟨p, hpB, hp, j, hjc, hzj⟩⟩
    · exact ⟨l, Nat.lt_succ_iff.mp hlc, hvl, Or.inl hzl⟩
    · exact ⟨l, Nat.lt_succ_iff.mp hlc, hvl,
        Or.inr ⟨p, Nat.lt_succ_iff.mp hpB, hp, j + 1, Nat.succ_le_of_lt hjc,
          Nat.succ_pos j, hzj⟩⟩
  · rintro ⟨l, hlc, hvl, hzl | ⟨p, hpB, hp, k, hkc, hk1, hzk⟩⟩
    · exact ⟨l, Nat.lt_succ_of_le hlc, hvl, Or.inl hzl⟩
    · refine ⟨l, Nat.lt_succ_of_le hlc, hvl,
        Or.inr ⟨p, Nat.lt_succ_of_le hpB, hp, k - 1, by omega, ?_⟩⟩
      rwa [Nat.sub_add_cancel hk1]

/-- Prime-power zero-testing characterization for `intExpPoly A lam` on `primePowSet c` assuming
`simpleIntExpPoly A lam 1 ≠ 0` (valid for every `c : ℕ`, including `c = 0`). -/
theorem introthm_exists_zero_iff_bounded {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) (c : ℕ)
    (hv1 : simpleIntExpPoly A lam 1 ≠ 0) :
    (∃ n ∈ primePowSet c, intExpPoly A lam n = 0) ↔
      intExpPoly A lam 1 = 0 ∨
        ∃ p ≤ (Ideal.span {simpleIntExpPoly A lam 1}).absNorm,
          p.Prime ∧ ∃ k ≤ c, 1 ≤ k ∧ intExpPoly A lam (p ^ k) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_primePowSet_iff.mp hn with ⟨p, k, hp, hkc, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero] at hzero; exact Or.inl hzero
    · have hdvd : p ∣ (Ideal.span {simpleIntExpPoly A lam 1}).absNorm :=
        secondCase_prime_dvd_absNorm A lam hp hkpos (by simpa only [one_mul] using hzero)
      have hne : (Ideal.span {simpleIntExpPoly A lam 1}).absNorm ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hv1
      exact Or.inr ⟨p, Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd, hp, k, hkc, hkpos, hzero⟩
  · rintro (hu1 | ⟨p, _, hp, k, hkc, _, hzero⟩)
    · exact ⟨1, mem_primePowSet_iff.mpr ⟨2, 0, Nat.prime_two, Nat.zero_le c, rfl⟩, hu1⟩
    · exact ⟨p ^ k, mem_primePowSet_iff.mpr ⟨p, k, hp, hkc, rfl⟩, hzero⟩

/-- Computable Boolean decision procedure for testing prime-power zeros of `intExpPoly` over
`primePowSet c` when `simpleIntExpPoly A lam 1 ≠ 0`. -/
def decideIntroThm (c B : ℕ) (isUZero : ℕ → Bool) : Bool :=
  decideFirstCase c B isUZero

lemma decideIntroThm_def (c B : ℕ) (isUZero : ℕ → Bool) :
    decideIntroThm c B isUZero = decideFirstCase c B isUZero := by rfl

/-- Correctness of `decideIntroThm` for deciding whether `intExpPoly A lam` vanishes at some
index in `primePowSet c` under `simpleIntExpPoly A lam 1 ≠ 0`. -/
theorem decideIntroThm_eq_true_iff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → 𝓞 K) (c : ℕ)
    (hv1 : simpleIntExpPoly A lam 1 ≠ 0) (isUZero : ℕ → Bool)
    (hisUZero : ∀ n, isUZero n = true ↔ intExpPoly A lam n = 0) :
    decideIntroThm c (Ideal.span {simpleIntExpPoly A lam 1}).absNorm isUZero = true ↔
      ∃ n ∈ primePowSet c, intExpPoly A lam n = 0 := by
  rw [decideIntroThm, decideFirstCase_true_iff_aux c _ _ isUZero hisUZero,
    ← introthm_exists_zero_iff_bounded A lam c hv1]

/-! ### Section 4: Order-5 Pythagorean Recurrence Example over `CyclotomicField 4 ℚ` -/

/-- Canonical primitive fourth root of unity `i` in `𝓞 (CyclotomicField 4 ℚ)`. -/
noncomputable def exampleZeta : 𝓞 (CyclotomicField 4 ℚ) :=
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger

lemma exampleZeta_def :
    exampleZeta =
      (have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
        CyclotomicField.isCyclotomicExtension 4 ℚ
      (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger) := by rfl

/-- Identity `exampleZeta ^ 2 = -1` in `𝓞 (CyclotomicField 4 ℚ)`. -/
theorem exampleZeta_sq : exampleZeta ^ 2 = -1 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hmin := IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_one
    (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ))
  have haeval := minpoly.aeval ℤ exampleZeta
  rw [exampleZeta_def, hmin] at haeval
  simp only [map_add, map_pow, aeval_X, map_one] at haeval
  exact eq_neg_of_add_eq_zero_left haeval

/-- Coefficient vector `(1, 1, 3, 3, 1)` of the order-5 recurrence example. -/
def exampleCoeffs : Fin 5 → ℤ :=
  ![1, 1, 3, 3, 1]

lemma exampleCoeffs_def : exampleCoeffs = ![1, 1, 3, 3, 1] := by rfl

/-- Characteristic roots `(39 + 52i, 39 - 52i, -60 + 25i, -60 - 25i, 1)` in
`𝓞 (CyclotomicField 4 ℚ)`. -/
noncomputable def exampleRoots : Fin 5 → 𝓞 (CyclotomicField 4 ℚ) :=
  ![39 + 52 * exampleZeta, 39 - 52 * exampleZeta,
    -60 + 25 * exampleZeta, -60 - 25 * exampleZeta, 1]

lemma exampleRoots_def :
    exampleRoots = ![39 + 52 * exampleZeta, 39 - 52 * exampleZeta,
      -60 + 25 * exampleZeta, -60 - 25 * exampleZeta, 1] := by rfl

/-- Order-5 linear recurrence sequence
`v_n = (39 + 52i)^n + (39 - 52i)^n + 3((-60 + 25i)^n + (-60 - 25i)^n) + 1`. -/
noncomputable def exampleSeq (n : ℕ) : 𝓞 (CyclotomicField 4 ℚ) :=
  constIntExpPoly exampleCoeffs exampleRoots n

lemma exampleSeq_def (n : ℕ) :
    exampleSeq n = constIntExpPoly exampleCoeffs exampleRoots n := by rfl

/-- Initial value `exampleSeq 1 = -281`. -/
theorem exampleSeq_one_eq : exampleSeq 1 = (-281 : 𝓞 (CyclotomicField 4 ℚ)) := by
  rw [exampleSeq_def, constIntExpPoly_def, Fin.sum_univ_five]
  simp only [exampleCoeffs, exampleRoots, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, pow_one, Int.cast_one, Int.cast_ofNat]
  ring

/-- Ideal norm `(Ideal.span {exampleSeq 1}).absNorm = 281 ^ 2`. -/
theorem exampleSeq_absNorm_one : (Ideal.span {exampleSeq 1}).absNorm = 281 ^ 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [exampleSeq_one_eq]
  have hneg : (-281 : 𝓞 (CyclotomicField 4 ℚ)) = -((281 : ℕ) : 𝓞 (CyclotomicField 4 ℚ)) := by
    norm_num
  rw [hneg, Ideal.span_singleton_neg]
  exact TauCeti.absNorm_span_natCast_four 281

/-- Any prime zero `p` of `exampleSeq` must equal `281`. -/
theorem exampleSeq_prime_zero_imp_eq_281 :
    ∀ p, p.Prime → exampleSeq p = 0 → p = 281 := by
  intro p hp hzero
  have hpow : constIntExpPoly exampleCoeffs exampleRoots (p ^ 1) = 0 := by
    simpa only [pow_one, ← exampleSeq_def] using hzero
  have hdvd : p ∣ (Ideal.span {exampleSeq 1}).absNorm := by
    rw [exampleSeq_def]
    exact firstCase_prime_dvd_absNorm exampleCoeffs exampleRoots hp hpow
  rw [exampleSeq_absNorm_one] at hdvd
  have hp281 : p ∣ 281 := hp.dvd_of_dvd_pow hdvd
  have h281_prime : Nat.Prime 281 := by norm_num
  exact ((h281_prime.dvd_iff_eq hp.ne_one).mp hp281).symm

private lemma exampleSeq_sub_one_mem_span_two (n : ℕ) :
    exampleSeq n - 1 ∈ Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} := by
  let I : Ideal (𝓞 (CyclotomicField 4 ℚ)) := Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))}
  let q : 𝓞 (CyclotomicField 4 ℚ) →+* 𝓞 (CyclotomicField 4 ℚ) ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  change q (exampleSeq n) = 1
  have hq2 : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hr0 : q (exampleRoots 0) = 1 := by
    have h : exampleRoots 0 = 1 + 2 * (19 + 26 * exampleZeta) := by
      simp only [exampleRoots, Matrix.cons_val_zero]; ring
    rw [h, map_add, map_one, map_mul, hq2, zero_mul, add_zero]
  have hr1 : q (exampleRoots 1) = 1 := by
    have h : exampleRoots 1 = 1 + 2 * (19 - 26 * exampleZeta) := by
      simp only [exampleRoots, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [h, map_add, map_one, map_mul, hq2, zero_mul, add_zero]
  have hr2 : q (exampleRoots 2) = q exampleZeta := by
    have h : exampleRoots 2 = exampleZeta + 2 * (-30 + 12 * exampleZeta) := by
      simp only [exampleRoots, Matrix.cons_val]; ring
    rw [h, map_add, map_mul, hq2, zero_mul, add_zero]
  have hr3 : q (exampleRoots 3) = q exampleZeta := by
    have h : exampleRoots 3 = exampleZeta + 2 * (-30 - 13 * exampleZeta) := by
      simp only [exampleRoots, Matrix.cons_val]; ring
    rw [h, map_add, map_mul, hq2, zero_mul, add_zero]
  have hr4 : q (exampleRoots 4) = 1 := by
    have h : exampleRoots 4 = 1 := by simp only [exampleRoots, Matrix.cons_val]
    rw [h, map_one]
  rw [exampleSeq_def, constIntExpPoly_def, Fin.sum_univ_five]
  simp only [exampleCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_one, Int.cast_ofNat, one_mul, map_add, map_mul, map_pow, map_ofNat]
  rw [hr0, hr1, hr2, hr3, hr4, one_pow]
  have hpair : (1 : 𝓞 (CyclotomicField 4 ℚ) ⧸ I) + 1 +
      3 * q exampleZeta ^ n + 3 * q exampleZeta ^ n + 1 =
      q 2 * (1 + 3 * q exampleZeta ^ n) + 1 := by
    rw [map_ofNat q 2]
    ring
  rw [hpair, hq2, zero_mul, zero_add]

/-- Candidate prime index `281` is not a zero of `exampleSeq`. -/
theorem exampleSeq_281_ne_zero : exampleSeq 281 ≠ 0 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  intro h0
  have hmem := exampleSeq_sub_one_mem_span_two 281
  rw [h0, zero_sub] at hmem
  have h1 : (1 : 𝓞 (CyclotomicField 4 ℚ)) ∈ Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} := by
    simpa using neg_mem hmem
  have htop : Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hnorm := TauCeti.absNorm_span_natCast_four (K := CyclotomicField 4 ℚ) 2
  simp only [Nat.cast_ofNat] at hnorm
  rw [htop, Ideal.absNorm_top] at hnorm
  omega

/-- No rational prime `p` is a zero of `exampleSeq`. -/
theorem exampleSeq_prime_ne_zero : ∀ p, p.Prime → exampleSeq p ≠ 0 := by
  intro p hp h0
  have hp281 := exampleSeq_prime_zero_imp_eq_281 p hp h0
  subst hp281
  exact exampleSeq_281_ne_zero h0

/-! ### Section 5: Polynomial Height, Cauchy Root Bound, and Double-Exponential Bound -/

/-- Naive height `H(P) = max_i |coeff P i|` of an integer polynomial `P : ℤ[X]`. -/
def polyHeight (P : ℤ[X]) : ℕ :=
  P.support.sup fun i ↦ (P.coeff i).natAbs

lemma polyHeight_def (P : ℤ[X]) :
    polyHeight P = P.support.sup fun i ↦ (P.coeff i).natAbs := by
  rfl

/-- Every coefficient magnitude `(P.coeff i).natAbs` is bounded by `polyHeight P`. -/
theorem coeff_natAbs_le_polyHeight (P : ℤ[X]) (i : ℕ) :
    (P.coeff i).natAbs ≤ polyHeight P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private lemma abs_intCast_real_eq_natAbs (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- **Cauchy's root bound**: every complex root `z` of a monic integer polynomial `P : ℤ[X]`
satisfies `‖z‖ ≤ 1 + polyHeight P`. -/
theorem norm_root_le_one_add_polyHeight (P : ℤ[X]) (hmonic : P.Monic) {z : ℂ}
    (hz : Polynomial.aeval z P = 0) :
    ‖z‖ ≤ 1 + (polyHeight P : ℝ) := by
  by_contra hlt
  push Not at hlt
  set d := P.natDegree
  set H : ℝ := (polyHeight P : ℝ)
  have hH_nonneg : 0 ≤ H := Nat.cast_nonneg _
  have hz_gt_one : 1 < ‖z‖ := by linarith
  have hz_sub_pos : 0 < ‖z‖ - 1 := by linarith
  have hsum_zero : (∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i) + z ^ d = 0 := by
    have haeval := hz
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at haeval
    simpa only [d, zsmul_eq_mul, hmonic.coeff_natDegree, Int.cast_one, one_mul] using haeval
  have hzd_eq : z ^ d = -∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i :=
    eq_neg_of_add_eq_zero_right hsum_zero
  have hnorm_zd : ‖z‖ ^ d ≤ H * ∑ i ∈ Finset.range d, ‖z‖ ^ i := by
    calc
      ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
      _ = ‖∑ i ∈ Finset.range d, (P.coeff i : ℂ) * z ^ i‖ := by rw [hzd_eq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range d, ‖(P.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, H * ‖z‖ ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast, abs_intCast_real_eq_natAbs]
        have hc : ((P.coeff i).natAbs : ℝ) ≤ (polyHeight P : ℝ) := by
          exact_mod_cast coeff_natAbs_le_polyHeight P i
        exact mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) i)
      _ = H * ∑ i ∈ Finset.range d, ‖z‖ ^ i := (Finset.mul_sum _ _ _).symm
  have hmul : (‖z‖ - 1) * ‖z‖ ^ d ≤ H * ‖z‖ ^ d := by
    calc
      (‖z‖ - 1) * ‖z‖ ^ d ≤ (‖z‖ - 1) * (H * ∑ i ∈ Finset.range d, ‖z‖ ^ i) :=
        mul_le_mul_of_nonneg_left hnorm_zd (le_of_lt hz_sub_pos)
      _ = H * ((‖z‖ - 1) * ∑ i ∈ Finset.range d, ‖z‖ ^ i) := by ring
      _ = H * (‖z‖ ^ d - 1) := by rw [mul_geom_sum]
      _ ≤ H * ‖z‖ ^ d := by linarith
  have hpow_pos : 0 < ‖z‖ ^ d := pow_pos (by linarith) d
  have hstrict : H * ‖z‖ ^ d < (‖z‖ - 1) * ‖z‖ ^ d :=
    mul_lt_mul_of_pos_right (by linarith) hpow_pos
  linarith

private lemma finrank_adjoin_image_le_pow {K : Type*} [Field K] [NumberField K] {m S : ℕ}
    (lam : Fin m → 𝓞 K) (hdeg : ∀ i, (minpoly ℤ (lam i)).natDegree ≤ S)
    (s : Finset (Fin m)) :
    Module.finrank ℚ
      ↥(IntermediateField.adjoin ℚ ((fun i ↦ (lam i : K)) '' (s : Set (Fin m)))) ≤
        S ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : IntermediateField.adjoin ℚ
        ((fun i ↦ (lam i : K)) '' ((∅ : Finset (Fin m)) : Set (Fin m))) = ⊥ := by
      simp [IntermediateField.adjoin_empty]
    rw [hempty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Finset.card_insert_of_notMem ha, pow_succ']
    set x : K := (lam a : K)
    set T : Set K := (fun i ↦ (lam i : K)) '' (s : Set (Fin m))
    have hsup : IntermediateField.adjoin ℚ (insert x T) =
        IntermediateField.adjoin ℚ {x} ⊔ IntermediateField.adjoin ℚ T := by
      rw [← Set.singleton_union, IntermediateField.adjoin_union]
    rw [hsup]
    have hle_mul := IntermediateField.finrank_sup_le
      (IntermediateField.adjoin ℚ {x}) (IntermediateField.adjoin ℚ T)
    have hx_intℤ : IsIntegral ℤ x := (lam a).2
    have hx_intℚ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hfx : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {x}) ≤ S := by
      rw [IntermediateField.adjoin.finrank hx_intℚ]
      have hmp : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hx_intℤ
      rw [hmp, (minpoly.monic hx_intℤ).natDegree_map, RingOfIntegers.minpoly_coe]
      exact hdeg a
    exact hle_mul.trans (Nat.mul_le_mul hfx ih)

/-- **Field degree bound**: if `K` is generated over `ℚ` by `m ≤ S` algebraic integers `lam i`
whose minimal polynomials over `ℤ` have degree at most `S` (`1 ≤ S`), then
`Module.finrank ℚ K ≤ S ^ S`. -/
theorem finrank_adjoin_le_pow {K : Type*} [Field K] [NumberField K] {m S : ℕ}
    (lam : Fin m → 𝓞 K)
    (hadjoin : Algebra.adjoin ℚ (Set.range fun i ↦ (lam i : K)) = ⊤)
    (hdeg : ∀ i, (minpoly ℤ (lam i)).natDegree ≤ S)
    (hm : m ≤ S) (hS : 1 ≤ S) :
    Module.finrank ℚ K ≤ S ^ S := by
  have htop_if : IntermediateField.adjoin ℚ (Set.range fun i ↦ (lam i : K)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (⊤ : Subalgebra ℚ K) := Algebra.mem_top
    rw [← hadjoin] at hx
    exact (Algebra.adjoin_le_iff.mpr
      (IntermediateField.subset_adjoin ℚ (Set.range fun i ↦ (lam i : K)))) hx
  have htop_univ :
      IntermediateField.adjoin ℚ
        ((fun i ↦ (lam i : K)) '' (Finset.univ : Finset (Fin m))) = ⊤ := by
    simpa only [Finset.coe_univ, Set.image_univ] using htop_if
  have huniv := finrank_adjoin_image_le_pow lam hdeg Finset.univ
  rw [htop_univ, IntermediateField.finrank_top', Finset.card_univ, Fintype.card_fin] at huniv
  exact huniv.trans (Nat.pow_le_pow_right hS hm)

/-- **Double-exponential ideal-norm bound**: if `1 ≤ S`, `m ≤ S`, each `|A i| ≤ 2 ^ S`, each
`lam i` has `ℤ`-minimal polynomial of degree `≤ S` and height `≤ 2 ^ S`, and `lam` generates `K`
over `ℚ`, then `(Ideal.span {constIntExpPoly A lam 1}).absNorm ≤ (S * 2 ^ (3 * S)) ^ (S ^ S)`. -/
theorem absNorm_u1_le_double_exp {K : Type*} [Field K] [NumberField K] {m S : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K)
    (hS : 1 ≤ S) (hm : m ≤ S)
    (hA : ∀ i, (A i).natAbs ≤ 2 ^ S)
    (hdeg : ∀ i, (minpoly ℤ (lam i)).natDegree ≤ S)
    (hH : ∀ i, polyHeight (minpoly ℤ (lam i)) ≤ 2 ^ S)
    (hadjoin : Algebra.adjoin ℚ (Set.range fun i ↦ (lam i : K)) = ⊤) :
    (Ideal.span {constIntExpPoly A lam 1}).absNorm ≤ (S * 2 ^ (3 * S)) ^ (S ^ S) := by
  classical
  set u1 : 𝓞 K := constIntExpPoly A lam 1
  have hnorm_prod : ((Ideal.span {u1}).absNorm : ℝ) =
      ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (u1 : K)‖ := by
    rw [Ideal.absNorm_span_singleton]
    have hC : ((Algebra.norm ℤ u1 : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (u1 : K) := by
      have hQ : ((Algebra.norm ℤ u1 : ℤ) : ℚ) = Algebra.norm ℚ (u1 : K) :=
        Algebra.coe_norm_int u1
      have hE := Algebra.norm_eq_prod_embeddings ℚ (E := ℂ) (u1 : K)
      rw [← hQ] at hE
      simpa using hE
    have hnormC := congrArg (‖·‖) hC
    rw [Complex.norm_intCast, abs_intCast_real_eq_natAbs, norm_prod] at hnormC
    exact_mod_cast hnormC
  have hsigma_le : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (u1 : K)‖ ≤ ((S * 2 ^ (3 * S) : ℕ) : ℝ) := by
    intro σ
    have hu1K : (u1 : K) = ∑ i : Fin m, (A i : K) * (lam i : K) := by
      simp [u1, constIntExpPoly_def]
    rw [hu1K, map_sum]
    have hsum_le : ‖∑ i : Fin m, σ ((A i : K) * (lam i : K))‖ ≤
        ∑ _i : Fin m, (2 ^ S : ℝ) * (1 + (2 ^ S : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, abs_intCast_real_eq_natAbs]
      have hAi : ((A i).natAbs : ℝ) ≤ (2 ^ S : ℝ) := by
        have hnat : ((A i).natAbs : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hA i
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
      have hlami : ‖σ (lam i : K)‖ ≤ 1 + (2 ^ S : ℝ) := by
        have hint : IsIntegral ℤ (lam i) := Algebra.IsIntegral.isIntegral (lam i)
        have hmonic : (minpoly ℤ (lam i)).Monic := minpoly.monic hint
        have hroot : Polynomial.aeval (σ (lam i : K)) (minpoly ℤ (lam i)) = 0 := by
          have haeval0 : Polynomial.aeval (lam i) (minpoly ℤ (lam i)) = 0 :=
            minpoly.aeval ℤ (lam i)
          let f : 𝓞 K →ₐ[ℤ] ℂ :=
            (σ.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
          have hf : f (lam i) = σ (lam i : K) := rfl
          rw [← hf, Polynomial.aeval_algHom_apply, haeval0, map_zero]
        have hcauchy := norm_root_le_one_add_polyHeight (minpoly ℤ (lam i)) hmonic hroot
        have hHi : (polyHeight (minpoly ℤ (lam i)) : ℝ) ≤ (2 ^ S : ℝ) := by
          have : (polyHeight (minpoly ℤ (lam i)) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
            exact_mod_cast hH i
          simpa using this
        linarith
      exact mul_le_mul hAi hlami (norm_nonneg _) (by positivity)
    have hconst_sum : (∑ _i : Fin m, (2 ^ S : ℝ) * (1 + (2 ^ S : ℝ))) =
        ((m * 2 ^ S * (1 + 2 ^ S) : ℕ) : ℝ) := by
      simp [mul_assoc]
    have hnat_bound : m * 2 ^ S * (1 + 2 ^ S) ≤ S * 2 ^ (3 * S) := by
      have h1 : 1 + 2 ^ S ≤ 2 ^ (2 * S) := by
        have hle1 : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
        have h2S : S + 1 ≤ 2 * S := by omega
        calc
          1 + 2 ^ S ≤ 2 ^ S + 2 ^ S := Nat.add_le_add_right hle1 _
          _ = 2 ^ (S + 1) := by ring
          _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide) h2S
      calc
        m * 2 ^ S * (1 + 2 ^ S) ≤ S * 2 ^ S * 2 ^ (2 * S) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ S) hm) h1
        _ = S * (2 ^ S * 2 ^ (2 * S)) := by ring
        _ = S * 2 ^ (S + 2 * S) := by rw [← pow_add]
        _ = S * 2 ^ (3 * S) := by congr 2; omega
    refine hsum_le.trans ?_
    rw [hconst_sum]
    exact_mod_cast hnat_bound
  have hprod_le : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (u1 : K)‖ ≤
      (((S * 2 ^ (3 * S)) ^ Fintype.card (K →ₐ[ℚ] ℂ) : ℕ) : ℝ) := by
    have hp := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)))
      (fun σ _ ↦ norm_nonneg (σ (u1 : K))) (fun σ _ ↦ hsigma_le σ)
    simpa only [Finset.prod_const, Finset.card_univ, Nat.cast_pow] using hp
  have habs_le_card : (Ideal.span {u1}).absNorm ≤
      (S * 2 ^ (3 * S)) ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
    have hR : ((Ideal.span {u1}).absNorm : ℝ) ≤
        (((S * 2 ^ (3 * S)) ^ Fintype.card (K →ₐ[ℚ] ℂ) : ℕ) : ℝ) :=
      hnorm_prod.le.trans hprod_le
    exact_mod_cast hR
  rw [AlgHom.card ℚ K ℂ] at habs_le_card
  have hdeg_K : Module.finrank ℚ K ≤ S ^ S :=
    finrank_adjoin_le_pow lam hadjoin hdeg hm hS
  have hbase_pos : 1 ≤ S * 2 ^ (3 * S) :=
    Nat.mul_pos hS (Nat.pos_of_ne_zero (by positivity))
  exact habs_le_card.trans (Nat.pow_le_pow_right hbase_pos hdeg_K)

/-- **Double-exponential prime bound** for prime-power zeros: if `constIntExpPoly A lam 1 ≠ 0`
and `constIntExpPoly A lam (p ^ k) = 0` for a prime `p`, then under the instance-size bounds in
`S` we have `p ≤ (S * 2 ^ (3 * S)) ^ (S ^ S)`. -/
theorem prime_le_double_exp_of_zero {K : Type*} [Field K] [NumberField K] {m S : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K)
    (hS : 1 ≤ S) (hm : m ≤ S)
    (hA : ∀ i, (A i).natAbs ≤ 2 ^ S)
    (hdeg : ∀ i, (minpoly ℤ (lam i)).natDegree ≤ S)
    (hH : ∀ i, polyHeight (minpoly ℤ (lam i)) ≤ 2 ^ S)
    (hadjoin : Algebra.adjoin ℚ (Set.range fun i ↦ (lam i : K)) = ⊤)
    (hu1 : constIntExpPoly A lam 1 ≠ 0) {p k : ℕ} (hp : p.Prime)
    (hzero : constIntExpPoly A lam (p ^ k) = 0) :
    p ≤ (S * 2 ^ (3 * S)) ^ (S ^ S) :=
  (firstCase_prime_le_absNorm A lam hu1 hp hzero).trans
    (absNorm_u1_le_double_exp A lam hS hm hA hdeg hH hadjoin)

/-- Specialization of `prime_le_double_exp_of_zero` to prime indices (`k = 1`): if
`constIntExpPoly A lam 1 ≠ 0` and `constIntExpPoly A lam p = 0` for a prime `p`, then
`p ≤ (S * 2 ^ (3 * S)) ^ (S ^ S)`. -/
theorem prime_le_double_exp_of_prime_zero {K : Type*} [Field K] [NumberField K] {m S : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → 𝓞 K)
    (hS : 1 ≤ S) (hm : m ≤ S)
    (hA : ∀ i, (A i).natAbs ≤ 2 ^ S)
    (hdeg : ∀ i, (minpoly ℤ (lam i)).natDegree ≤ S)
    (hH : ∀ i, polyHeight (minpoly ℤ (lam i)) ≤ 2 ^ S)
    (hadjoin : Algebra.adjoin ℚ (Set.range fun i ↦ (lam i : K)) = ⊤)
    (hu1 : constIntExpPoly A lam 1 ≠ 0) {p : ℕ} (hp : p.Prime)
    (hzero : constIntExpPoly A lam p = 0) :
    p ≤ (S * 2 ^ (3 * S)) ^ (S ^ S) :=
  prime_le_double_exp_of_zero A lam hS hm hA hdeg hH hadjoin hu1 hp (k := 1)
    (by simpa only [pow_one] using hzero)

end Papers.arxiv_2006_07432
