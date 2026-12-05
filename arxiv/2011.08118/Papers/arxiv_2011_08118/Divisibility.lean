module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sh. Tlyusten, V. B. Tlyachev, "On Cross
   Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator",
   arXiv:2011.08118 (v1), https://arxiv.org/abs/2011.08118v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2011_08118.Hyperoperator

/-!
# Cross-Rank Divisibility, `r`-Primes, and Biprimes

This module formalizes Section 2 ("The rank's cross over divisibility") of V. Sh. Tlyusten and
V. B. Tlyachev, *On Cross Hyperoperatorial Migration of Properties, Related to Natural Number
Division Operator* (`arXiv:2011.08118v1`), under standard Lean axioms.

Starting from the Goodstein-style hyperoperator hierarchy `hyperop` of rank `r` and its rank signum
seed `sgn`, we define `r`-decomposability (`r`-compoundness), `r`-primality, and their rank-`2`
specializations (`IsBiDecomposable` and `IsBiprime`), followed by common `r`-divisors, `r`-coprime
pairs, `r`-divisors, and `r`-quotients. We establish the exact characterizations at ranks
`r = 0, 1, 2` (recovering `M = 1` at rank `0`, `Nat.Prime` and `Nat.Coprime` at rank `1`, and
perfect-power indecomposability at rank `2`), together with all concrete examples from Section 2 and
zero-boundary sharpness checks reflecting the source convention $\mathbb{N} = \{1, 2, \dots\}$
inside Lean's `ℕ`.

## Main declarations

* `Papers.arxiv_2011_08118.IsRDecomposable`, `Papers.arxiv_2011_08118.IsRPrime`:
  rank-`r` decomposability and `r`-primality of a natural number `M > sgn r`.
* `Papers.arxiv_2011_08118.IsBiDecomposable`, `Papers.arxiv_2011_08118.IsBiprime`:
  exponential (`r = 2`) decomposability and biprimality (`2`-primality).
* `Papers.arxiv_2011_08118.IsCommonRDivisor`, `Papers.arxiv_2011_08118.AreRCoprime`:
  common `r`-divisors and `r`-coprimality of natural numbers.
* `Papers.arxiv_2011_08118.IsRDivisor`, `Papers.arxiv_2011_08118.rQuotient`:
  `r`-divisibility and the unique `r`-quotient via `hyperopInv`.

## Source correspondence

* Rank-`r` decomposability, `r`-primality, bi-decomposability, and biprimes (Definition 2,
  ): `IsRDecomposable`, `IsRPrime`, `IsBiDecomposable`, `IsBiprime`,
  `isRDecomposable_iff_exists`, `isRPrime_iff_not_isRDecomposable`, `isRPrime_or_isRDecomposable`.
* Specializations at `r = 0, 1, 2` and worked examples for Definition 2: `isRPrime_zero_iff`,
  `isRDecomposable_zero_iff`, `isRPrime_one_iff_prime`, `isRDecomposable_one_iff`,
  `isBiDecomposable_iff_exists_pow`, `isBiprime_iff_forall_pow_ne`, `isRDecomposable_four`,
  `isBiprime_of_prime`, `pow_eq_six_iff`, `isBiprime_six`, `isBiDecomposable_nine`,
  `exists_isBiprime_and_not_prime`.
* Common `r`-divisors, `r`-coprimes, `r`-divisors, and `r`-quotients (Definition 3,
  ): `IsCommonRDivisor`, `AreRCoprime`, `IsRDivisor`, `rQuotient`,
  `isCommonRDivisor_self_right_iff`, `AreRCoprime.ne_of_sgn_lt`,
  `IsRDivisor.existsUnique_quotient`, `IsRDivisor.hyperop_rQuotient`, `rQuotient_hyperop`.
* Worked `r`-divisibility examples (`3` dividing `5`, `6`, `9` at ranks `0, 1, 2`) and low-rank
  characterizations: `isRDivisor_zero_three_five`, `rQuotient_zero_three_five`,
  `isRDivisor_one_three_six`, `rQuotient_one_three_six`, `isRDivisor_two_three_nine`,
  `rQuotient_two_three_nine`, `isRDivisor_zero_iff`, `isRDivisor_one_iff`, `isRDivisor_two_iff`,
  `not_areRCoprime_zero`, `areRCoprime_one_iff_coprime`, `areRCoprime_two_iff`,
  `areRCoprime_two_of_isBiprime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08118

/-! ### `r`-decomposability, `r`-primality, bi-decomposability, and biprimes -/

/-- A natural number `M` is `r`-decomposable (`r`-compound) if `sgn r < M` and the equation
`hyperop r a x = M` admits a solution `(a, x)` with `sgn r < a` and `sgn r < x`. -/
def IsRDecomposable (r M : ℕ) : Prop :=
  sgn r < M ∧ ∃ a > sgn r, ∃ x > sgn r, hyperop r a x = M

/-- A natural number `M` is `r`-prime if `sgn r < M` and there exist no natural numbers
`a > sgn r` and `x > sgn r` satisfying `hyperop r a x = M`. -/
def IsRPrime (r M : ℕ) : Prop :=
  sgn r < M ∧ ¬ ∃ a > sgn r, ∃ x > sgn r, hyperop r a x = M

/-- A natural number `M` is bi-decomposable if it is `2`-decomposable, i.e., `1 < M` and
`hyperop 2 a x = M` for some `a > 1` and `x > 1`. -/
def IsBiDecomposable (M : ℕ) : Prop :=
  IsRDecomposable 2 M

/-- A natural number `M` is biprime (`2`-prime) if `1 < M` and `M` is not `2`-decomposable. -/
def IsBiprime (M : ℕ) : Prop :=
  IsRPrime 2 M

/-- Unfolding characterization of `IsRDecomposable`. -/
theorem isRDecomposable_def (r M : ℕ) :
    IsRDecomposable r M ↔ sgn r < M ∧ ∃ a > sgn r, ∃ x > sgn r, hyperop r a x = M :=
  Iff.rfl

/-- Unfolding characterization of `IsRPrime`. -/
theorem isRPrime_def (r M : ℕ) :
    IsRPrime r M ↔ sgn r < M ∧ ¬ ∃ a > sgn r, ∃ x > sgn r, hyperop r a x = M :=
  Iff.rfl

/-- Unfolding characterization of `IsBiDecomposable` as `IsRDecomposable 2`. -/
theorem isBiDecomposable_def (M : ℕ) : IsBiDecomposable M ↔ IsRDecomposable 2 M :=
  Iff.rfl

/-- Unfolding characterization of `IsBiprime` as `IsRPrime 2`. -/
theorem isBiprime_def (M : ℕ) : IsBiprime M ↔ IsRPrime 2 M :=
  Iff.rfl

/-- Because `sgn r < a` and `sgn r < x` automatically force `sgn r < hyperop r a x`, `M` is
`r`-decomposable if and only if `hyperop r a x = M` for some `a > sgn r` and `x > sgn r`. -/
@[simp, grind =]
theorem isRDecomposable_iff_exists {r M : ℕ} :
    IsRDecomposable r M ↔ ∃ a > sgn r, ∃ x > sgn r, hyperop r a x = M := by
  rw [isRDecomposable_def]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨a, ha, x, hx, rfl⟩
  exact sgn_lt_hyperop ha (Nat.le_of_lt hx)

/-- A natural number `M` is `r`-prime if and only if `sgn r < M` and `M` is not `r`-decomposable. -/
theorem isRPrime_iff_not_isRDecomposable {r M : ℕ} :
    IsRPrime r M ↔ sgn r < M ∧ ¬ IsRDecomposable r M := by
  rw [isRPrime_def, isRDecomposable_iff_exists]

/-- Every `r`-prime strictly exceeds `sgn r`. -/
theorem IsRPrime.sgn_lt {r M : ℕ} (h : IsRPrime r M) : sgn r < M :=
  h.1

/-- Every `r`-decomposable number strictly exceeds `sgn r`. -/
theorem IsRDecomposable.sgn_lt {r M : ℕ} (h : IsRDecomposable r M) : sgn r < M :=
  h.1

/-- An `r`-prime number is not `r`-decomposable. -/
theorem IsRPrime.not_isRDecomposable {r M : ℕ} (h : IsRPrime r M) : ¬ IsRDecomposable r M :=
  (isRPrime_iff_not_isRDecomposable.mp h).2

/-- An `r`-decomposable number is not `r`-prime. -/
theorem IsRDecomposable.not_isRPrime {r M : ℕ} (h : IsRDecomposable r M) : ¬ IsRPrime r M :=
  fun hp ↦ hp.not_isRDecomposable h

/-- Every natural number `M > sgn r` is either `r`-prime or `r`-decomposable. -/
theorem isRPrime_or_isRDecomposable {r M : ℕ} (hM : sgn r < M) :
    IsRPrime r M ∨ IsRDecomposable r M := by
  by_cases hd : IsRDecomposable r M
  · exact Or.inr hd
  · exact Or.inl (isRPrime_iff_not_isRDecomposable.mpr ⟨hM, hd⟩)

/-- Every biprime strictly exceeds `1`. -/
theorem IsBiprime.one_lt {M : ℕ} (h : IsBiprime M) : 1 < M := by
  rw [isBiprime_def] at h
  simpa only [sgn_succ] using h.sgn_lt

/-- Every bi-decomposable number strictly exceeds `1`. -/
theorem IsBiDecomposable.one_lt {M : ℕ} (h : IsBiDecomposable M) : 1 < M := by
  rw [isBiDecomposable_def] at h
  simpa only [sgn_succ] using h.sgn_lt

/-- A biprime number is not bi-decomposable. -/
theorem IsBiprime.not_isBiDecomposable {M : ℕ} (h : IsBiprime M) : ¬ IsBiDecomposable M :=
  h.not_isRDecomposable

/-- A bi-decomposable number is not biprime. -/
theorem IsBiDecomposable.not_isBiprime {M : ℕ} (h : IsBiDecomposable M) : ¬ IsBiprime M :=
  h.not_isRPrime

/-- A natural number `M` is biprime if and only if `1 < M` and `M` is not bi-decomposable. -/
theorem isBiprime_iff_not_isBiDecomposable {M : ℕ} :
    IsBiprime M ↔ 1 < M ∧ ¬ IsBiDecomposable M := by
  rw [isBiprime_def, isBiDecomposable_def, isRPrime_iff_not_isRDecomposable, sgn_succ]

/-- Every natural number `M > 1` is either biprime or bi-decomposable. -/
theorem isBiprime_or_isBiDecomposable {M : ℕ} (hM : 1 < M) :
    IsBiprime M ∨ IsBiDecomposable M := by
  have hM' : sgn 2 < M := by simpa only [sgn_succ] using hM
  exact isRPrime_or_isRDecomposable hM'

/-! ### Specializations of `r`-primality and `r`-decomposability at ranks `0`, `1`, and `2` -/

/-- At rank `0` (addition), `1` is the unique `0`-prime natural number. -/
@[simp, grind =]
theorem isRPrime_zero_iff {M : ℕ} : IsRPrime 0 M ↔ M = 1 := by
  rw [isRPrime_def, sgn_zero]
  refine ⟨fun ⟨hpos, hno⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact hno ⟨1, by omega, M - 1, by omega, by rw [hyperop_zero]; omega⟩
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rintro ⟨a, ha, x, hx, heq⟩
    rw [hyperop_zero] at heq
    omega

/-- At rank `0` (addition), a natural number `M` is `0`-decomposable if and only if `1 < M`. -/
@[simp high, grind =]
theorem isRDecomposable_zero_iff {M : ℕ} : IsRDecomposable 0 M ↔ 1 < M := by
  rw [isRDecomposable_iff_exists, sgn_zero]
  refine ⟨?_, fun hM ↦ ⟨1, by omega, M - 1, by omega, by rw [hyperop_zero]; omega⟩⟩
  rintro ⟨a, ha, x, hx, rfl⟩
  rw [hyperop_zero]
  omega

/-- At rank `1` (multiplication), `1`-primality coincides with ordinary primality `Nat.Prime`. -/
@[simp, grind =]
theorem isRPrime_one_iff_prime {M : ℕ} : IsRPrime 1 M ↔ Nat.Prime M := by
  rw [isRPrime_def, sgn_succ]
  refine ⟨fun ⟨hM, hno⟩ ↦ ?_, fun hp ↦ ⟨hp.one_lt, ?_⟩⟩
  · by_contra hnp
    obtain ⟨a, ⟨x, rfl⟩, ha2, hlt⟩ := Nat.exists_dvd_of_not_prime2 hM hnp
    have hx1 : 1 < x := by
      rcases x with _ | _ | k
      · simp at hM
      · simp at hlt
      · omega
    exact hno ⟨a, ha2, x, hx1, hyperop_one_eq_mul a (by omega)⟩
  · rintro ⟨a, ha, x, hx, heq⟩
    rw [hyperop_one_eq_mul a (by omega)] at heq
    exact Nat.not_prime_of_mul_eq heq (by omega) (by omega) hp

/-- At rank `1` (multiplication), `1`-decomposability coincides with being composite (`1 < M` and
not prime). -/
theorem isRDecomposable_one_iff {M : ℕ} : IsRDecomposable 1 M ↔ 1 < M ∧ ¬ Nat.Prime M := by
  refine ⟨fun h ↦ ?_, fun ⟨hM, hnp⟩ ↦ ?_⟩
  · have hM : 1 < M := by simpa only [sgn_succ] using h.sgn_lt
    exact ⟨hM, fun hp ↦ h.not_isRPrime (isRPrime_one_iff_prime.mpr hp)⟩
  · have hM' : sgn 1 < M := by simpa only [sgn_succ] using hM
    rcases isRPrime_or_isRDecomposable hM' with hp | hd
    · exact absurd (isRPrime_one_iff_prime.mp hp) hnp
    · exact hd

/-- A natural number `M` is bi-decomposable if and only if `M = a ^ x` for some `a > 1` and
`x > 1`. -/
theorem isBiDecomposable_iff_exists_pow {M : ℕ} :
    IsBiDecomposable M ↔ ∃ a > 1, ∃ x > 1, a ^ x = M := by
  rw [isBiDecomposable_def, isRDecomposable_iff_exists, sgn_succ]
  refine ⟨fun ⟨a, ha, x, hx, heq⟩ ↦ ⟨a, ha, x, hx, ?_⟩,
    fun ⟨a, ha, x, hx, heq⟩ ↦ ⟨a, ha, x, hx, ?_⟩⟩
  · rwa [← hyperop_two_eq_pow (by omega) x]
  · rwa [hyperop_two_eq_pow (by omega) x]

/-- A natural number `M` is biprime if and only if `1 < M` and `a ^ x ≠ M` for all `a > 1` and
`x > 1`. -/
theorem isBiprime_iff_forall_pow_ne {M : ℕ} :
    IsBiprime M ↔ 1 < M ∧ ∀ a > 1, ∀ x > 1, a ^ x ≠ M := by
  rw [isBiprime_iff_not_isBiDecomposable, isBiDecomposable_iff_exists_pow]
  push Not
  rfl

/-- If `M` is biprime and `a ^ x = M` with `1 < a`, then the exponent `x` must equal `1`. -/
theorem IsBiprime.eq_one_of_pow_eq {M a x : ℕ} (hM : IsBiprime M) (ha : 1 < a) (heq : a ^ x = M) :
    x = 1 := by
  rcases x with _ | _ | k
  · subst heq
    exact absurd hM.one_lt (by simp)
  · rfl
  · exfalso
    exact (isBiprime_iff_forall_pow_ne.mp hM).2 a ha (k + 2) (by omega) heq

/-- If `M` is biprime and `a ^ x = M` with `1 < a`, then the base `a` must equal `M`. -/
theorem IsBiprime.base_eq_of_pow_eq {M a x : ℕ} (hM : IsBiprime M) (ha : 1 < a)
    (heq : a ^ x = M) : a = M := by
  have hx : x = 1 := hM.eq_one_of_pow_eq ha heq
  subst hx
  simpa using heq

/-! ### Concrete examples of biprimes and bi-decomposable numbers -/

/-- The number `4` is `r`-decomposable at every positive rank `r` via `hyperop r 2 2 = 4`. -/
theorem isRDecomposable_four {r : ℕ} (hr : 0 < r) : IsRDecomposable r 4 := by
  rw [isRDecomposable_iff_exists, sgn_of_pos hr]
  exact ⟨2, by omega, 2, by omega, hyperop_two_two hr⟩

/-- The number `4` is not `r`-prime at any positive rank `r`. -/
theorem not_isRPrime_four {r : ℕ} (hr : 0 < r) : ¬ IsRPrime r 4 :=
  (isRDecomposable_four hr).not_isRPrime

/-- Every prime number is biprime. -/
theorem isBiprime_of_prime {p : ℕ} (hp : Nat.Prime p) : IsBiprime p := by
  rw [isBiprime_iff_forall_pow_ne]
  refine ⟨hp.one_lt, fun a _ x hx heq ↦ ?_⟩
  have hx1 : x = 1 := (hp.pow_eq_iff.mp heq).2
  omega

/-- The prime `2` is biprime. -/
theorem isBiprime_two : IsBiprime 2 :=
  isBiprime_of_prime Nat.prime_two

/-- The prime `3` is biprime. -/
theorem isBiprime_three : IsBiprime 3 :=
  isBiprime_of_prime Nat.prime_three

/-- Over `ℕ`, the exponential equation `x ^ y = 6` has the unique solution `(x, y) = (6, 1)`. -/
theorem pow_eq_six_iff {x y : ℕ} : x ^ y = 6 ↔ x = 6 ∧ y = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp at h
    rcases eq_or_ne y 1 with rfl | hy1
    · exact ⟨by simpa using h, rfl⟩
    exfalso
    have hy2 : 2 ≤ y := by omega
    rcases lt_trichotomy x 2 with hx1 | rfl | hx3
    · have hle : x ^ y ≤ 1 ^ y := Nat.pow_le_pow_left (by omega) y
      rw [one_pow] at hle
      omega
    · rcases eq_or_ne y 2 with rfl | hy_ne2
      · revert h; decide
      · have hge : 8 ≤ 2 ^ y :=
          calc
            8 = 2 ^ 3 := rfl
            _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · have hge : 9 ≤ x ^ y :=
        calc
          9 = 3 ^ 2 := rfl
          _ ≤ x ^ 2 := Nat.pow_le_pow_left hx3 2
          _ ≤ x ^ y := Nat.pow_le_pow_right (by omega) hy2
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The composite number `6` is biprime. -/
theorem isBiprime_six : IsBiprime 6 := by
  rw [isBiprime_iff_forall_pow_ne]
  refine ⟨by omega, fun a _ x hx heq ↦ ?_⟩
  have hx1 : x = 1 := (pow_eq_six_iff.mp heq).2
  omega

/-- The number `4 = 2 ^ 2` is bi-decomposable. -/
theorem isBiDecomposable_four : IsBiDecomposable 4 :=
  isRDecomposable_four (by omega)

/-- The number `9 = 3 ^ 2` is bi-decomposable. -/
theorem isBiDecomposable_nine : IsBiDecomposable 9 := by
  rw [isBiDecomposable_iff_exists_pow]
  exact ⟨3, by omega, 2, by omega, rfl⟩

/-- Not every biprime number is prime (witnessed by `6`). -/
theorem exists_isBiprime_and_not_prime : ∃ M : ℕ, IsBiprime M ∧ ¬ Nat.Prime M :=
  ⟨6, isBiprime_six, Nat.not_prime_of_mul_eq (a := 2) (b := 3) rfl (by omega) (by omega)⟩

/-! ### Common `r`-divisors, `r`-coprimes, `r`-divisors, and `r`-quotients -/

/-- A natural number `d` is a common `r`-divisor of `a` and `b` if `sgn r < d` and there exist
`x ≥ sgn r` and `y ≥ sgn r` with `hyperop r d x = a` and `hyperop r d y = b`. -/
def IsCommonRDivisor (r d a b : ℕ) : Prop :=
  sgn r < d ∧ ∃ x ≥ sgn r, ∃ y ≥ sgn r, hyperop r d x = a ∧ hyperop r d y = b

/-- Natural numbers `a` and `b` are `r`-coprime if they admit no common `r`-divisor. -/
def AreRCoprime (r a b : ℕ) : Prop :=
  ¬ ∃ d : ℕ, IsCommonRDivisor r d a b

/-- A natural number `d` is an `r`-divisor of `a` if `sgn r < d` and `hyperop r d x = a` for some
`x ≥ sgn r`. -/
def IsRDivisor (r d a : ℕ) : Prop :=
  sgn r < d ∧ ∃ x ≥ sgn r, hyperop r d x = a

/-- The `r`-quotient of `a` by `d`, defined as `hyperopInv r d a`. -/
noncomputable def rQuotient (r d a : ℕ) : ℕ :=
  hyperopInv r d a

/-- Unfolding characterization of `IsCommonRDivisor`. -/
theorem isCommonRDivisor_def (r d a b : ℕ) :
    IsCommonRDivisor r d a b ↔
      sgn r < d ∧ ∃ x ≥ sgn r, ∃ y ≥ sgn r, hyperop r d x = a ∧ hyperop r d y = b := by
  rfl

/-- Unfolding characterization of `AreRCoprime`. -/
theorem areRCoprime_def (r a b : ℕ) :
    AreRCoprime r a b ↔ ¬ ∃ d : ℕ, IsCommonRDivisor r d a b := by
  rfl

/-- Unfolding characterization of `IsRDivisor`. -/
theorem isRDivisor_def (r d a : ℕ) :
    IsRDivisor r d a ↔ sgn r < d ∧ ∃ x ≥ sgn r, hyperop r d x = a := by
  rfl

/-- Unfolding equation for `rQuotient` in terms of `hyperopInv`. -/
theorem rQuotient_def (r d a : ℕ) : rQuotient r d a = hyperopInv r d a := by
  rfl

@[simp, grind =]
theorem not_areRCoprime_iff {r a b : ℕ} :
    ¬ AreRCoprime r a b ↔ ∃ d, IsCommonRDivisor r d a b := by
  rw [areRCoprime_def, Classical.not_not]

/-- Symmetry of common `r`-divisors in the two dividend arguments. -/
theorem isCommonRDivisor_comm {r d a b : ℕ} :
    IsCommonRDivisor r d a b ↔ IsCommonRDivisor r d b a :=
  ⟨fun ⟨hd, x, hx, y, hy, ha, hb⟩ ↦ ⟨hd, y, hy, x, hx, hb, ha⟩,
    fun ⟨hd, y, hy, x, hx, hb, ha⟩ ↦ ⟨hd, x, hx, y, hy, ha, hb⟩⟩

/-- Symmetry of `r`-coprimality. -/
theorem areRCoprime_comm {r a b : ℕ} : AreRCoprime r a b ↔ AreRCoprime r b a := by
  simp only [areRCoprime_def, isCommonRDivisor_comm]

/-- A number `d` is a common `r`-divisor of `a` and `b` if and only if `d` is an `r`-divisor of
both `a` and `b`. -/
theorem isCommonRDivisor_iff_isRDivisor_and {r d a b : ℕ} :
    IsCommonRDivisor r d a b ↔ IsRDivisor r d a ∧ IsRDivisor r d b :=
  ⟨fun ⟨hd, x, hx, y, hy, ha, hb⟩ ↦ ⟨⟨hd, x, hx, ha⟩, ⟨hd, y, hy, hb⟩⟩,
    fun ⟨⟨hd, x, hx, ha⟩, ⟨_, y, hy, hb⟩⟩ ↦ ⟨hd, x, hx, y, hy, ha, hb⟩⟩

/-- Specializing the second dividend to `d` itself (with second witness `y = sgn r` satisfying
`hyperop r d (sgn r) = d`), `d` is a common `r`-divisor of `a` and `d` if and only if `d` is an
`r`-divisor of `a`. -/
@[simp, grind =]
theorem isCommonRDivisor_self_right_iff {r d a : ℕ} :
    IsCommonRDivisor r d a d ↔ IsRDivisor r d a := by
  rw [isCommonRDivisor_iff_isRDivisor_and, and_iff_left_iff_imp]
  intro h
  exact ⟨h.1, sgn r, le_rfl, hyperop_sgn_right r d⟩

/-- Any two `r`-coprime numbers `a` and `b` with `sgn r < a` are necessarily distinct. -/
theorem AreRCoprime.ne_of_sgn_lt {r a b : ℕ} (h : AreRCoprime r a b) (ha : sgn r < a) : a ≠ b := by
  rintro rfl
  exact h ⟨a, isCommonRDivisor_self_right_iff.mpr ⟨ha, sgn r, le_rfl, hyperop_sgn_right r a⟩⟩

/-- Whenever `d` is an `r`-divisor of `a`, there exists a unique `x ≥ sgn r` such that
`hyperop r d x = a`. -/
theorem IsRDivisor.existsUnique_quotient {r d a : ℕ} (h : IsRDivisor r d a) :
    ∃! x : ℕ, sgn r ≤ x ∧ hyperop r d x = a := by
  rcases h with ⟨hd, x, hx, rfl⟩
  exact ⟨x, ⟨hx, rfl⟩, fun _ ⟨_, hy⟩ ↦ hyperop_right_injective hd hy⟩

/-- Left-inverse property of `rQuotient` on `hyperop r d x` whenever `sgn r < d`. -/
@[simp, grind =]
theorem rQuotient_hyperop {r d : ℕ} (hd : sgn r < d) (x : ℕ) :
    rQuotient r d (hyperop r d x) = x := by
  rw [rQuotient_def, hyperopInv_hyperop hd x]

/-- When `d` is an `r`-divisor of `a`, the `r`-quotient `rQuotient r d a` is at least `sgn r`. -/
theorem IsRDivisor.sgn_le_rQuotient {r d a : ℕ} (h : IsRDivisor r d a) :
    sgn r ≤ rQuotient r d a := by
  rcases h with ⟨hd, x, hx, rfl⟩
  rwa [rQuotient_hyperop hd x]

/-- When `d` is an `r`-divisor of `a`, applying `hyperop r d` to `rQuotient r d a` recovers `a`. -/
@[simp, grind =]
theorem IsRDivisor.hyperop_rQuotient {r d a : ℕ} (h : IsRDivisor r d a) :
    hyperop r d (rQuotient r d a) = a := by
  rcases h with ⟨hd, x, _, rfl⟩
  rw [rQuotient_hyperop hd x]

/-! ### Worked examples and low-rank characterizations of `r`-divisibility and `r`-coprimality -/

/-- Worked example at rank `0`: `3` is a `0`-divisor of `5` since `3 + 2 = 5`. -/
theorem isRDivisor_zero_three_five : IsRDivisor 0 3 5 :=
  ⟨by simp, 2, by simp, by rw [hyperop_zero]⟩

/-- Worked example at rank `0`: the `0`-quotient of `5` by `3` equals `2`. -/
theorem rQuotient_zero_three_five : rQuotient 0 3 5 = 2 := by
  have h5 : 5 = hyperop 0 3 2 := by rw [hyperop_zero]
  rw [h5, rQuotient_hyperop (by simp) 2]

/-- Worked example at rank `1`: `3` is a `1`-divisor of `6` since `3 * 2 = 6`. -/
theorem isRDivisor_one_three_six : IsRDivisor 1 3 6 :=
  ⟨by simp, 2, by simp, by rw [hyperop_one_eq_mul 3 (by omega)]⟩

/-- Worked example at rank `1`: the `1`-quotient of `6` by `3` equals `2`. -/
theorem rQuotient_one_three_six : rQuotient 1 3 6 = 2 := by
  have h6 : 6 = hyperop 1 3 2 := by rw [hyperop_one_eq_mul 3 (by omega)]
  rw [h6, rQuotient_hyperop (by simp) 2]

/-- Worked example at rank `2`: `3` is a `2`-divisor of `9` since `3 ^ 2 = 9`. -/
theorem isRDivisor_two_three_nine : IsRDivisor 2 3 9 :=
  ⟨by simp, 2, by simp, by rw [hyperop_two_eq_pow (by omega) 2]; rfl⟩

/-- Worked example at rank `2`: the `2`-quotient of `9` by `3` equals `2`. -/
theorem rQuotient_two_three_nine : rQuotient 2 3 9 = 2 := by
  have h9 : 9 = hyperop 2 3 2 := by rw [hyperop_two_eq_pow (by omega) 2]; rfl
  rw [h9, rQuotient_hyperop (by simp) 2]

/-- At rank `0` (addition), `d` is a `0`-divisor of `a` if and only if `0 < d` and `d ≤ a`. -/
theorem isRDivisor_zero_iff {d a : ℕ} : IsRDivisor 0 d a ↔ 0 < d ∧ d ≤ a := by
  rw [isRDivisor_def, sgn_zero]
  refine ⟨fun ⟨hd, x, _, heq⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hle⟩ ↦ ⟨hd, a - d, Nat.zero_le _, ?_⟩⟩
  · rw [hyperop_zero] at heq
    omega
  · rw [hyperop_zero]
    omega

/-- At rank `1` (multiplication), `d` is a `1`-divisor of `a` if and only if `1 < d`, `0 < a`,
and `d ∣ a`. -/
theorem isRDivisor_one_iff {d a : ℕ} : IsRDivisor 1 d a ↔ 1 < d ∧ 0 < a ∧ d ∣ a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hd, x, hx, rfl⟩
    rw [sgn_succ] at hd hx
    rw [hyperop_one_eq_mul d hx]
    exact ⟨hd, Nat.mul_pos (by omega) hx, dvd_mul_right d x⟩
  · rintro ⟨hd, ha, x, rfl⟩
    have hx : 1 ≤ x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp at ha
      · omega
    refine ⟨by simpa only [sgn_succ] using hd, x, by simpa only [sgn_succ] using hx, ?_⟩
    exact hyperop_one_eq_mul d hx

/-- Zero-boundary sharpness for `isRDivisor_one_iff`: `2 ∣ 0` in `ℕ`, yet `2` is not a `1`-divisor
of `0`. -/
theorem not_isRDivisor_one_two_zero : ¬ IsRDivisor 1 2 0 := by
  rw [isRDivisor_one_iff]
  omega

/-- At rank `2` (exponentiation), `d` is a `2`-divisor of `a` if and only if `1 < d` and
`d ^ x = a` for some `x ≥ 1`. -/
theorem isRDivisor_two_iff {d a : ℕ} : IsRDivisor 2 d a ↔ 1 < d ∧ ∃ x ≥ 1, d ^ x = a := by
  rw [isRDivisor_def, sgn_succ]
  refine ⟨fun ⟨hd, x, hx, heq⟩ ↦ ⟨hd, x, hx, ?_⟩, fun ⟨hd, x, hx, heq⟩ ↦ ⟨hd, x, hx, ?_⟩⟩
  · rwa [← hyperop_two_eq_pow (by omega) x]
  · rwa [hyperop_two_eq_pow (by omega) x]

/-- At rank `0`, no two positive natural numbers are `0`-coprime, since `1` is a common
`0`-divisor of both. -/
theorem not_areRCoprime_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ¬ AreRCoprime 0 a b := by
  rw [not_areRCoprime_iff]
  refine ⟨1, ?_⟩
  rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_zero_iff, isRDivisor_zero_iff]
  omega

/-- Zero-boundary sharpness for `not_areRCoprime_zero`: `0` and `1` are `0`-coprime on `ℕ` because
no `d > 0` satisfies `d ≤ 0`. -/
theorem areRCoprime_zero_zero_one : AreRCoprime 0 0 1 := by
  rw [areRCoprime_def]
  rintro ⟨d, hd⟩
  rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_zero_iff] at hd
  omega

/-- At rank `1`, two positive natural numbers `a` and `b` are `1`-coprime if and only if they are
coprime in the ordinary sense (`Nat.Coprime a b`). -/
theorem areRCoprime_one_iff_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    AreRCoprime 1 a b ↔ Nat.Coprime a b := by
  rw [← not_iff_not, not_areRCoprime_iff, Nat.Prime.not_coprime_iff_dvd]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_one_iff, isRDivisor_one_iff] at hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    exact ⟨p, hp, hpd.trans hd.1.2.2, hpd.trans hd.2.2.2⟩
  · rintro ⟨p, hp, hpa, hpb⟩
    refine ⟨p, ?_⟩
    rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_one_iff, isRDivisor_one_iff]
    exact ⟨⟨hp.one_lt, ha, hpa⟩, ⟨hp.one_lt, hb, hpb⟩⟩

/-- Zero-boundary sharpness for `areRCoprime_one_iff_coprime`: `0` and `2` satisfy
`AreRCoprime 1 0 2` (since `0` has no `1`-divisors) even though `¬ Nat.Coprime 0 2`. -/
theorem areRCoprime_one_zero_two_and_not_coprime : AreRCoprime 1 0 2 ∧ ¬ Nat.Coprime 0 2 := by
  refine ⟨?_, by decide⟩
  rw [areRCoprime_def]
  rintro ⟨d, hd⟩
  rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_one_iff] at hd
  omega

/-- At rank `2` (exponentiation), `a` and `b` are `2`-coprime if and only if they are not positive
powers of a common base `d > 1`. -/
theorem areRCoprime_two_iff {a b : ℕ} :
    AreRCoprime 2 a b ↔ ¬ ∃ d > 1, ∃ x ≥ 1, ∃ y ≥ 1, d ^ x = a ∧ d ^ y = b := by
  rw [areRCoprime_def]
  refine not_congr ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd, x, hx, y, hy, ha, hb⟩ ↦ ⟨d, ?_⟩⟩
  · rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_two_iff, isRDivisor_two_iff] at hd
    rcases hd with ⟨⟨hd1, x, hx, ha⟩, ⟨_, y, hy, hb⟩⟩
    exact ⟨d, hd1, x, hx, y, hy, ha, hb⟩
  · rw [isCommonRDivisor_iff_isRDivisor_and, isRDivisor_two_iff, isRDivisor_two_iff]
    exact ⟨⟨hd, x, hx, ha⟩, ⟨hd, y, hy, hb⟩⟩

/-- Any two distinct biprimes are `2`-coprime. -/
theorem areRCoprime_two_of_isBiprime {a b : ℕ} (ha : IsBiprime a) (hb : IsBiprime b)
    (hab : a ≠ b) : AreRCoprime 2 a b := by
  rw [areRCoprime_two_iff]
  rintro ⟨d, hd, _, _, _, _, hda, hdb⟩
  have hda' : d = a := ha.base_eq_of_pow_eq hd hda
  have hdb' : d = b := hb.base_eq_of_pow_eq hd hdb
  exact hab (hda'.symm.trans hdb')

end Papers.arxiv_2011_08118
