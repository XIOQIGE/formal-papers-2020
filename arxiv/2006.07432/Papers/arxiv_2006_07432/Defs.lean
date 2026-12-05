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

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Shared Definitions, Exponential Polynomials, and Number-Field Primitives

Core definitions and number-field lemmas for Kenison, Lipton, Ouaknine, and Worrell,
*On the Skolem Problem and Prime Powers* (`arXiv:2006.07432v1`).

## Main declarations

- **Exponential polynomials & `LinearRecurrence` bridge**: `expPoly`, `simpleExpPoly`,
  `intExpPoly`, `simpleIntExpPoly`, `constIntExpPoly`, `isCFinite_expPoly`,
  `isCFinite_intExpPoly`, `isCFinite_constIntExpPoly`.
- **Prime-power and Galois index sets**: `primePowSet`, `lSet`, `nSet`, `inertiaDeg`,
  `primePowGaloisSet`, `nSetGalois`, `qSetGalois`, `rSetGalois`, `sumPrimePow`,
  `nSetSumGalois`, `qSetSumGalois`, `rSetSumGalois`, `nSetSumPosGalois`,
  `qSetSumPosGalois`, `rSetSumPosGalois`.
- **Number-field Fermat's Little Theorem** (Theorem 2.1): `pow_absNorm_sub_mem`.
- **Effective ideal-norm prime bound** (Lemma 3.2): `dvd_absNorm_of_span_dvd`,
  `le_absNorm_of_span_dvd`, `finite_primes_span_dvd`.

## Source correspondence

- `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`):
  Section 2 (Theorem 2.1), Section 3 (Lemma 3.2),
  and index-set definitions in Sections 2–4.

## Formalization notes

The standing algebraic number theory convention in Section 2 defines the ideal norm on nonzero
ideals, so `pow_absNorm_sub_mem` takes a nonzero prime ideal.
-/

public section

namespace Papers.arxiv_2006_07432

open Polynomial NumberField
open scoped NumberField

/-! ### Section 1: Exponential Polynomials and `LinearRecurrence` Bridge -/

/-- Algebraic exponential polynomial `u n = ∑ i, (A i).eval n * (lam i) ^ n` over a commutative
ring `R`. -/
def expPoly {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R) (n : ℕ) : R :=
  ∑ i : Fin m, (A i).eval (n : R) * (lam i) ^ n

lemma expPoly_def {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R) (n : ℕ) :
    expPoly A lam n = ∑ i : Fin m, (A i).eval (n : R) * (lam i) ^ n := by
  rfl

@[simp]
lemma expPoly_zero {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R) :
    expPoly A lam 0 = ∑ i : Fin m, (A i).eval 0 := by
  simp [expPoly]

/-- Simple exponential polynomial `v n = ∑ i, (A i).eval 0 * (lam i) ^ n` associated to
`expPoly A lam`. -/
def simpleExpPoly {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R)
    (n : ℕ) : R :=
  ∑ i : Fin m, (A i).eval 0 * (lam i) ^ n

lemma simpleExpPoly_def {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R)
    (n : ℕ) :
    simpleExpPoly A lam n = ∑ i : Fin m, (A i).eval 0 * (lam i) ^ n := by
  rfl

@[simp]
lemma simpleExpPoly_zero {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X]) (lam : Fin m → R) :
    simpleExpPoly A lam 0 = expPoly A lam 0 := by
  simp [simpleExpPoly, expPoly]

lemma simpleExpPoly_eq_expPoly_C {R : Type*} [CommRing R] {m : ℕ} (A : Fin m → R[X])
    (lam : Fin m → R) (n : ℕ) :
    simpleExpPoly A lam n = expPoly (fun i ↦ C ((A i).eval 0)) lam n := by
  simp [simpleExpPoly, expPoly]

/-- Exponential polynomial with integer polynomial coefficients `A : Fin m → ℤ[X]` and roots
`lam : Fin m → R` in a commutative ring `R`. -/
def intExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) : R :=
  ∑ i : Fin m, (((A i).eval (n : ℤ) : ℤ) : R) * (lam i) ^ n

lemma intExpPoly_def {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) :
    intExpPoly A lam n = ∑ i : Fin m, (((A i).eval (n : ℤ) : ℤ) : R) * (lam i) ^ n := by
  rfl

lemma intExpPoly_eq_expPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) :
    intExpPoly A lam n = expPoly (fun i ↦ (A i).map (Int.castRingHom R)) lam n := by
  simp only [intExpPoly, expPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (Int.castRingHom R) ((A i).eval (n : ℤ)) =
      ((A i).map (Int.castRingHom R)).eval ((Int.castRingHom R) (n : ℤ)) := by
    simp [Polynomial.eval_map]
  simp only [eq_intCast, Int.cast_natCast] at hev
  rw [hev]

/-- Associated simple exponential polynomial for integer polynomial coefficients
`A : Fin m → ℤ[X]` and roots `lam : Fin m → R`. -/
def simpleIntExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) : R :=
  ∑ i : Fin m, (((A i).eval 0 : ℤ) : R) * (lam i) ^ n

lemma simpleIntExpPoly_def {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) :
    simpleIntExpPoly A lam n = ∑ i : Fin m, (((A i).eval 0 : ℤ) : R) * (lam i) ^ n := by
  rfl

lemma simpleIntExpPoly_eq_simpleExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) (n : ℕ) :
    simpleIntExpPoly A lam n =
      simpleExpPoly (fun i ↦ (A i).map (Int.castRingHom R)) lam n := by
  simp only [simpleIntExpPoly, simpleExpPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, eq_intCast,
    Polynomial.coeff_zero_eq_eval_zero]

/-- Simple exponential polynomial `u n = ∑ i, (A i : R) * (lam i) ^ n` with constant integer
coefficients `A : Fin m → ℤ` and roots `lam : Fin m → R`. -/
def constIntExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) (n : ℕ) : R :=
  ∑ i : Fin m, (A i : R) * (lam i) ^ n

lemma constIntExpPoly_def {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) (n : ℕ) :
    constIntExpPoly A lam n = ∑ i : Fin m, (A i : R) * (lam i) ^ n := by
  rfl

lemma constIntExpPoly_eq_intExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) (n : ℕ) :
    constIntExpPoly A lam n = intExpPoly (fun i ↦ C (A i)) lam n := by
  simp [constIntExpPoly, intExpPoly]

lemma simpleIntExpPoly_C_eq_constIntExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) (n : ℕ) :
    simpleIntExpPoly (fun i ↦ C (A i)) lam n = constIntExpPoly A lam n := by
  simp [simpleIntExpPoly, constIntExpPoly]

private lemma isCFinite_pow {R : Type*} [CommRing R] (r : R) :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ r ^ n) := by
  refine (LinearRecurrence.isCFinite_iff _).mpr ⟨⟨1, fun _ ↦ r⟩, ?_⟩
  intro n
  simp [pow_succ']

/-- Every exponential polynomial `expPoly A lam` over any commutative ring `R` is C-finite,
i.e., a solution of a `LinearRecurrence R`. -/
theorem isCFinite_expPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → R[X]) (lam : Fin m → R) :
    LinearRecurrence.IsCFinite (expPoly A lam) := by
  classical
  have hsum : ∀ s : Finset (Fin m),
      LinearRecurrence.IsCFinite (fun n : ℕ ↦ ∑ i ∈ s, (A i).eval (n : R) * (lam i) ^ n) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : ℕ ↦ (0 : R)) = (0 : ℕ → R) := rfl
      simpa [h0] using (LinearRecurrence.IsCFinite.zero (R := R))
    | insert a s ha ih =>
      have hterm : LinearRecurrence.IsCFinite (fun n : ℕ ↦ (A a).eval (n : R) * (lam a) ^ n) :=
        (LinearRecurrence.IsCFinite.eval_poly (A a)).mul (isCFinite_pow (lam a))
      have heq : (fun n : ℕ ↦ ∑ i ∈ insert a s, (A i).eval (n : R) * (lam i) ^ n) =
          (fun n : ℕ ↦ (A a).eval (n : R) * (lam a) ^ n) +
            (fun n : ℕ ↦ ∑ i ∈ s, (A i).eval (n : R) * (lam i) ^ n) := by
        ext n
        simp [Finset.sum_insert ha]
      rw [heq]
      exact hterm.add ih
  have heq : expPoly A lam = fun n : ℕ ↦ ∑ i ∈ Finset.univ, (A i).eval (n : R) * (lam i) ^ n :=
    funext fun n ↦ expPoly_def A lam n
  rw [heq]
  exact hsum Finset.univ

/-- Every `intExpPoly A lam` is a solution of a `LinearRecurrence R`. -/
theorem isCFinite_intExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ[X]) (lam : Fin m → R) :
    LinearRecurrence.IsCFinite (intExpPoly A lam) := by
  have heq : intExpPoly A lam =
      expPoly (fun i ↦ (A i).map (Int.castRingHom R)) lam :=
    funext fun n ↦ intExpPoly_eq_expPoly A lam n
  rw [heq]
  exact isCFinite_expPoly _ lam

/-- Every `constIntExpPoly A lam` is a solution of a `LinearRecurrence R`. -/
theorem isCFinite_constIntExpPoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin m → ℤ) (lam : Fin m → R) :
    LinearRecurrence.IsCFinite (constIntExpPoly A lam) := by
  have heq : constIntExpPoly A lam = intExpPoly (fun i ↦ C (A i)) lam :=
    funext fun n ↦ constIntExpPoly_eq_intExpPoly A lam n
  rw [heq]
  exact isCFinite_intExpPoly _ lam

/-! ### Section 2: Prime-Power and Galois Index Sets -/

/-- Prime powers `{p ^ k : p prime, k ≤ c}` with exponent bounded by `c`. -/
def primePowSet (c : ℕ) : Set ℕ :=
  {n | ∃ p k, p.Prime ∧ k ≤ c ∧ n = p ^ k}

@[simp]
lemma mem_primePowSet_iff {c n : ℕ} :
    n ∈ primePowSet c ↔ ∃ p k, p.Prime ∧ k ≤ c ∧ n = p ^ k := by
  rfl

/-- Bounded nonzero-index set `ℒ_c = {l ≤ c : v l ≠ 0}` for a sequence `v`. -/
def lSet {R : Type*} [Zero R] (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {l | l ≤ c ∧ v l ≠ 0}

@[simp]
lemma mem_lSet_iff {R : Type*} [Zero R] {c : ℕ} {v : ℕ → R} {l : ℕ} :
    l ∈ lSet c v ↔ l ≤ c ∧ v l ≠ 0 := by
  rfl

/-- Multiples of bounded prime powers `𝒩_c = ⋃_{l ∈ ℒ_c} {l * p ^ k : p prime, k ≤ c}`. -/
def nSet {R : Type*} [Zero R] (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ l ∈ lSet c v, ∃ p k, p.Prime ∧ k ≤ c ∧ n = l * p ^ k}

@[simp]
lemma mem_nSet_iff {R : Type*} [Zero R] {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ nSet c v ↔ ∃ l ∈ lSet c v, ∃ p k, p.Prime ∧ k ≤ c ∧ n = l * p ^ k := by
  rfl

/-- Inertial degree `f(p)` of the prime ideal `p ℤ` in `𝓞 K`. -/
noncomputable def inertiaDeg (K : Type*) [Field K] (p : ℕ) : ℕ :=
  (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K)

lemma inertiaDeg_def (K : Type*) [Field K] (p : ℕ) :
    inertiaDeg K p = (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
  rfl

/-- Inertial-degree prime powers `{p ^ (k * f(p)) : p prime, k ≤ c}` for a field `K`. -/
def primePowGaloisSet (K : Type*) [Field K] (c : ℕ) : Set ℕ :=
  {n | ∃ p k, p.Prime ∧ k ≤ c ∧ n = p ^ (k * inertiaDeg K p)}

@[simp]
lemma mem_primePowGaloisSet_iff {K : Type*} [Field K] {c n : ℕ} :
    n ∈ primePowGaloisSet K c ↔ ∃ p k, p.Prime ∧ k ≤ c ∧ n = p ^ (k * inertiaDeg K p) := by
  rfl

/-- Full Galois index set `𝒩_c(K) = ⋃_{l ∈ ℒ_c} {l * p ^ (k * f(p)) : p prime, k ≤ c}`. -/
def nSetGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ l ∈ lSet c v, ∃ p k, p.Prime ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p)}

@[simp]
lemma mem_nSetGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ nSetGalois K c v ↔
      ∃ l ∈ lSet c v, ∃ p k, p.Prime ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p) := by
  rfl

/-- Unramified Galois index set
`𝒬_c(K) = ⋃_{l ∈ ℒ_c} {l * p ^ (k * f(p)) : p prime, p unramified in K, k ≤ c}`. -/
def qSetGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ l ∈ lSet c v, ∃ p k,
    p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p)}

@[simp]
lemma mem_qSetGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ qSetGalois K c v ↔
      ∃ l ∈ lSet c v, ∃ p k,
        p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p) := by
  rfl

/-- Ramified Galois index set
`ℛ_c(K) = ⋃_{l ∈ ℒ_c} {l * p ^ (k * f(p)) : p ramified in K, k ≤ c}`. -/
def rSetGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ l ∈ lSet c v, ∃ p k,
    p ∈ NumberField.ramifiedPrimes K ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p)}

@[simp]
lemma mem_rSetGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ rSetGalois K c v ↔
      ∃ l ∈ lSet c v, ∃ p k,
        p ∈ NumberField.ramifiedPrimes K ∧ k ≤ c ∧ n = l * p ^ (k * inertiaDeg K p) := by
  rfl

/-- Partition identity `𝒩_c(K) = 𝒬_c(K) ∪ ℛ_c(K)`. -/
theorem nSetGalois_eq_union (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) :
    nSetGalois K c v = qSetGalois K c v ∪ rSetGalois K c v := by
  ext n
  simp only [mem_nSetGalois_iff, Set.mem_union, mem_qSetGalois_iff, mem_rSetGalois_iff]
  constructor
  · rintro ⟨l, hl, p, k, hp, hk, rfl⟩
    by_cases hram : p ∈ NumberField.ramifiedPrimes K
    · exact Or.inr ⟨l, hl, p, k, hram, hk, rfl⟩
    · exact Or.inl ⟨l, hl, p, k, hp, hram, hk, rfl⟩
  · rintro (⟨l, hl, p, k, hp, _, hk, rfl⟩ | ⟨l, hl, p, k, hram, hk, rfl⟩)
    · exact ⟨l, hl, p, k, hp, hk, rfl⟩
    · exact ⟨l, hl, p, k, NumberField.prime_of_mem_ramifiedPrimes hram, hk, rfl⟩

/-- Sum of inertial-degree prime powers `S_m(l; k) = ∑ j, l j * m ^ (k j * f(m))` for prime `m`,
and `∑ j, l j` for `m = 1` (and `0` otherwise). -/
noncomputable def sumPrimePow (K : Type*) [Field K] {t : ℕ}
    (l k : Fin t → ℕ) (m : ℕ) : ℕ :=
  if m.Prime then ∑ j : Fin t, l j * m ^ (k j * inertiaDeg K m)
  else if m = 1 then ∑ j : Fin t, l j
  else 0

lemma sumPrimePow_prime {K : Type*} [Field K] {t : ℕ}
    (l k : Fin t → ℕ) {p : ℕ} (hp : p.Prime) :
    sumPrimePow K l k p = ∑ j : Fin t, l j * p ^ (k j * inertiaDeg K p) := by
  simp [sumPrimePow, hp]

@[simp]
lemma sumPrimePow_one {K : Type*} [Field K] {t : ℕ}
    (l k : Fin t → ℕ) :
    sumPrimePow K l k 1 = ∑ j : Fin t, l j := by
  simp [sumPrimePow, Nat.not_prime_one]

/-- Unrestricted sum-of-prime-powers index set `𝒩'_c(K)` (allowing `k_j = 0`). -/
def nSetSumGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p}

@[simp]
lemma mem_nSetSumGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ nSetSumGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p := by
  rfl

/-- Unramified unrestricted sum-of-prime-powers index set `𝒬'_c(K)`. -/
def qSetSumGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
      (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p}

@[simp]
lemma mem_qSetSumGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ qSetSumGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
          (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p := by
  rfl

/-- Ramified unrestricted sum-of-prime-powers index set `ℛ'_c(K)`. -/
def rSetSumGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p ∈ NumberField.ramifiedPrimes K ∧
      (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p}

@[simp]
lemma mem_rSetSumGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ rSetSumGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p ∈ NumberField.ramifiedPrimes K ∧
          (∀ j, k j ≤ c) ∧ n = sumPrimePow K l k p := by
  rfl

/-- Partition identity `𝒩'_c(K) = 𝒬'_c(K) ∪ ℛ'_c(K)`. -/
theorem nSetSumGalois_eq_union (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) :
    nSetSumGalois K c v = qSetSumGalois K c v ∪ rSetSumGalois K c v := by
  ext n
  simp only [mem_nSetSumGalois_iff, Set.mem_union, mem_qSetSumGalois_iff, mem_rSetSumGalois_iff]
  constructor
  · rintro ⟨t, l, k, p, hl, hp, hk, rfl⟩
    by_cases hram : p ∈ NumberField.ramifiedPrimes K
    · exact Or.inr ⟨t, l, k, p, hl, hram, hk, rfl⟩
    · exact Or.inl ⟨t, l, k, p, hl, hp, hram, hk, rfl⟩
  · rintro (⟨t, l, k, p, hl, hp, _, hk, rfl⟩ | ⟨t, l, k, p, hl, hram, hk, rfl⟩)
    · exact ⟨t, l, k, p, hl, hp, hk, rfl⟩
    · exact ⟨t, l, k, p, hl, NumberField.prime_of_mem_ramifiedPrimes hram, hk, rfl⟩

/-- Positive-exponent sum-of-prime-powers index set `𝒩'_c⁺(K)` where every exponent satisfies
`1 ≤ k j ≤ c` (ensuring `p ∣ S_p`, needed for non-constant polynomial coefficients). -/
def nSetSumPosGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧
      n = sumPrimePow K l k p}

@[simp]
lemma mem_nSetSumPosGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ nSetSumPosGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧
          n = sumPrimePow K l k p := by
  rfl

/-- Unramified positive-exponent sum-of-prime-powers index set `𝒬'_c⁺(K)`. -/
def qSetSumPosGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
      (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧ n = sumPrimePow K l k p}

@[simp]
lemma mem_qSetSumPosGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ qSetSumPosGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
          (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧ n = sumPrimePow K l k p := by
  rfl

/-- Ramified positive-exponent sum-of-prime-powers index set `ℛ'_c⁺(K)`. -/
def rSetSumPosGalois (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : Set ℕ :=
  {n | ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
    sumPrimePow K l k 1 ∈ lSet c v ∧ p ∈ NumberField.ramifiedPrimes K ∧
      (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧ n = sumPrimePow K l k p}

@[simp]
lemma mem_rSetSumPosGalois_iff {K : Type*} [Field K] {R : Type*} [Zero R]
    {c : ℕ} {v : ℕ → R} {n : ℕ} :
    n ∈ rSetSumPosGalois K c v ↔
      ∃ (t : ℕ) (l k : Fin t → ℕ) (p : ℕ),
        sumPrimePow K l k 1 ∈ lSet c v ∧ p ∈ NumberField.ramifiedPrimes K ∧
          (∀ j, 1 ≤ k j ∧ k j ≤ c) ∧ n = sumPrimePow K l k p := by
  rfl

/-- Partition identity `𝒩'_c⁺(K) = 𝒬'_c⁺(K) ∪ ℛ'_c⁺(K)`. -/
theorem nSetSumPosGalois_eq_union (K : Type*) [Field K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) :
    nSetSumPosGalois K c v = qSetSumPosGalois K c v ∪ rSetSumPosGalois K c v := by
  ext n
  simp only [mem_nSetSumPosGalois_iff, Set.mem_union,
    mem_qSetSumPosGalois_iff, mem_rSetSumPosGalois_iff]
  constructor
  · rintro ⟨t, l, k, p, hl, hp, hk, rfl⟩
    by_cases hram : p ∈ NumberField.ramifiedPrimes K
    · exact Or.inr ⟨t, l, k, p, hl, hram, hk, rfl⟩
    · exact Or.inl ⟨t, l, k, p, hl, hp, hram, hk, rfl⟩
  · rintro (⟨t, l, k, p, hl, hp, _, hk, rfl⟩ | ⟨t, l, k, p, hl, hram, hk, rfl⟩)
    · exact ⟨t, l, k, p, hl, hp, hk, rfl⟩
    · exact ⟨t, l, k, p, hl, NumberField.prime_of_mem_ramifiedPrimes hram, hk, rfl⟩

/-! ### Section 3: Fermat's Little Theorem in Number Fields and Ideal-Norm Prime Bound -/

/-- **Fermat's Little Theorem in Number Fields** (Theorem 2.1): for any nonzero prime ideal `𝔭`
in the ring of integers `𝓞 K` of a number field `K` and any `lam : 𝓞 K`,
`lam ^ 𝔭.absNorm - lam ∈ 𝔭`. -/
theorem pow_absNorm_sub_mem {K : Type*} [Field K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (lam : 𝓞 K) :
    lam ^ 𝔭.absNorm - lam ∈ 𝔭 := by
  have hmax : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔭
  let _ : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hfin : Finite (𝓞 K ⧸ 𝔭) := (Ideal.absNorm_ne_zero_iff 𝔭).mp
    (mt Ideal.absNorm_eq_zero_iff.mp h𝔭)
  let _ : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
  have hcard : Fintype.card (𝓞 K ⧸ 𝔭) = 𝔭.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard, FiniteField.pow_card, sub_self]

/-- **Ideal-norm divisibility bound** (Lemma 3.2, divisibility form): if `p 𝓞 K ∣ b 𝓞 K`
for a natural number `p`, then `p ∣ (Ideal.span {b}).absNorm`. -/
theorem dvd_absNorm_of_span_dvd {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} {p : ℕ} (hdvd : Ideal.span {(p : 𝓞 K)} ∣ Ideal.span {b}) :
    p ∣ (Ideal.span {b}).absNorm := by
  have hle : Ideal.span {b} ≤ Ideal.span {(p : 𝓞 K)} := Ideal.le_of_dvd hdvd
  have hnorm : (Ideal.span {(p : 𝓞 K)}).absNorm ∣ (Ideal.span {b}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hnorm
  have hpos : 0 < Module.finrank ℤ (𝓞 K) := by
    rw [NumberField.RingOfIntegers.rank]
    exact Module.finrank_pos
  exact (dvd_pow_self p (Nat.ne_of_gt hpos)).trans hnorm

/-- **Effective prime bound** (Lemma 3.2, magnitude bound): if `b : 𝓞 K` is nonzero and
`p 𝓞 K ∣ b 𝓞 K`, then `p ≤ (Ideal.span {b}).absNorm`. -/
theorem le_absNorm_of_span_dvd {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (hb : b ≠ 0) {p : ℕ} (hdvd : Ideal.span {(p : 𝓞 K)} ∣ Ideal.span {b}) :
    p ≤ (Ideal.span {b}).absNorm := by
  have hdvd_norm : p ∣ (Ideal.span {b}).absNorm := dvd_absNorm_of_span_dvd hdvd
  have hne : (Ideal.span {b}).absNorm ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hb
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_norm

/-- **Finiteness of rational prime divisors** (Lemma 3.2): for any nonzero `b : 𝓞 K`,
only finitely many rational primes `p` satisfy `p 𝓞 K ∣ b 𝓞 K`. -/
theorem finite_primes_span_dvd {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (hb : b ≠ 0) :
    {p : ℕ | p.Prime ∧ Ideal.span {(p : 𝓞 K)} ∣ Ideal.span {b}}.Finite := by
  refine (Set.finite_Iic (Ideal.span {b}).absNorm).subset ?_
  intro p ⟨_, hdvd⟩
  exact le_absNorm_of_span_dvd hb hdvd

end Papers.arxiv_2006_07432
