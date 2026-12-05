module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "Constituents of graded
   Lie algebras of maximal class and chain lengths of thin Lie algebras", arXiv:2011.04110 (v1),
   https://arxiv.org/abs/2011.04110v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Preliminaries: Iterated Lie Brackets and Binomial Congruences

Basic Lie-theoretic and arithmetic preliminaries for graded Lie algebras of maximal class and
thin Lie algebras:

1. **Iterated right-adjoint Lie brackets (`iterBracket`)**: left-normed brackets $[v z^n]$, their
   recurrence, additivity, linearity, grading compatibility, and zero-propagation lemmas.
2. **Generalized Jacobi identity (`generalized_jacobi`)**: expansion of $[v [y z^j]]$ as an
   alternating binomial sum of brackets $[v z^i y z^{j - i}]$.
3. **Polynomial prime-power criteria**: characterizing prime powers $n = p^e$ from
   $(X + 1)^n = X^n + 1$ and from vanishing of $\binom{2n}{j}$ modulo $p$ for $0 < j < n$.
4. **First-chain binomial congruence (`first_chain_odd_cases`)**: classifying odd integers
   $2n + 1$ satisfying $\binom{2n + 1}{j + 1} \equiv n \binom{2n + 1}{j} \pmod{p}$ for
   $0 < j < n - 1$.
5. **Triangular symmetry of signed binomial coefficients (`signed_choose_symm_prime_pow`)**:
   symmetry of $(-1)^a \binom{a}{b} \pmod{p}$ on $0 \le b \le a < p^e$, together with helper
   congruences for $\binom{j + p^e}{i}$ and $\binom{2 p^e - 1}{p^e}$.

## Main declarations

* `Papers.arxiv_2011_04110.iterBracket`: left-normed iterated bracket $[v z^n]$.
* `Papers.arxiv_2011_04110.generalized_jacobi`: generalized Jacobi identity.
* `Papers.arxiv_2011_04110.isPrimePow_of_X_add_one_pow_eq`,
  `Papers.arxiv_2011_04110.isPrimePow_of_choose_two_mul_eq_zero`: prime-power criteria.
* `Papers.arxiv_2011_04110.first_chain_odd_cases`: classification of odd integers satisfying
  the first-chain binomial congruence.
* `Papers.arxiv_2011_04110.signed_choose_symm_prime_pow`,
  `Papers.arxiv_2011_04110.choose_add_prime_pow_zmod`,
  `Papers.arxiv_2011_04110.choose_two_mul_prime_pow_sub_one_zmod`: prime-power binomial
  congruences.

## Source correspondence

Formalizes Section 2 of `Chain_lengths.tex`
(`arXiv:2011.04110v1`):

* Section 2 (lines 229–233): `iterBracket` and its basic API (`iterBracket_def`,
  `iterBracket_zero`, `iterBracket_succ`, `iterBracket_one`, `iterBracket_add`,
  `iterBracket_zero_left`, `iterBracket_neg_left`, `iterBracket_add_left`,
  `iterBracket_sub_left`, `iterBracket_smul_left`, `iterBracket_mem_graded`,
  `iterBracket_eq_zero_of_le`, `iterBracket_eq_smul_of_bracket_eq_smul`).
* `\eqref{eq:iterated-Jacobi}`: `generalized_jacobi`.
* Section 2 (lines 257–279): `isPrimePow_of_X_add_one_pow_eq`,
  `isPrimePow_of_choose_two_mul_eq_zero`.
* `Lemma~\ref{lemma:first_chain}` / `\eqref{eq:congr_2n+1}`: `first_chain_odd_cases`.
* `\eqref{eq:binomial}` (lines 363–393): `signed_choose_symm_prime_pow`,
  `choose_add_prime_pow_zmod`, `choose_two_mul_prime_pow_sub_one_zmod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

section IterBracket

/-- Left-normed iterated right-adjoint Lie bracket $[v z^n] = [\dots[[v, z], z]\dots, z]$
(`n` copies of `z`), defined via powers of `-ad z`. -/
@[expose] def iterBracket (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v z : L) (n : ℕ) : L :=
  ((-LieAlgebra.ad R L z) ^ n) v

/-- Unfolding formula for the left-normed iterated bracket `iterBracket`. -/
theorem iterBracket_def (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v z : L) (n : ℕ) :
    iterBracket R v z n = ((-LieAlgebra.ad R L z) ^ n) v :=
  rfl

/-- Iterating zero right-adjoint brackets leaves the element unchanged. -/
@[simp]
theorem iterBracket_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (v z : L) :
    iterBracket R v z 0 = v := by
  rw [iterBracket, pow_zero, one_apply_eq_self]

/-- Successive step for the left-normed iterated bracket: $[v z^{n + 1}] = [[v z^n], z]$. -/
@[simp]
theorem iterBracket_succ {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v z : L) (n : ℕ) :
    iterBracket R v z (n + 1) = ⁅iterBracket R v z n, z⁆ := by
  rw [iterBracket, pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, LieAlgebra.ad_apply,
    lie_skew]
  rfl

/-- Iterating one right-adjoint bracket is the single Lie bracket `[v, z]`. -/
theorem iterBracket_one {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (v z : L) :
    iterBracket R v z 1 = ⁅v, z⁆ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, iterBracket_succ, iterBracket_zero]

/-- Composition law for iterated right-adjoint brackets: $[v z^{m + n}] = [[v z^m] z^n]$. -/
theorem iterBracket_add {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v z : L) (m n : ℕ) :
    iterBracket R v z (m + n) = iterBracket R (iterBracket R v z m) z n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, iterBracket_succ, ih, iterBracket_succ]

/-- Iterated brackets with `0` on the left vanish. -/
@[simp]
theorem iterBracket_zero_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (z : L) (n : ℕ) :
    iterBracket R 0 z n = 0 := by
  rw [iterBracket, map_zero]

/-- Iterated brackets commute with negation in the first argument. -/
@[simp]
theorem iterBracket_neg_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v z : L) (n : ℕ) :
    iterBracket R (-v) z n = -iterBracket R v z n := by
  rw [iterBracket, iterBracket, map_neg]

/-- Iterated brackets distribute over addition in the first argument. -/
@[simp]
theorem iterBracket_add_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v₁ v₂ z : L) (n : ℕ) :
    iterBracket R (v₁ + v₂) z n = iterBracket R v₁ z n + iterBracket R v₂ z n := by
  rw [iterBracket, iterBracket, iterBracket, map_add]

/-- Iterated brackets distribute over subtraction in the first argument. -/
@[simp]
theorem iterBracket_sub_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v₁ v₂ z : L) (n : ℕ) :
    iterBracket R (v₁ - v₂) z n = iterBracket R v₁ z n - iterBracket R v₂ z n := by
  rw [iterBracket, iterBracket, iterBracket, map_sub]

/-- Iterated brackets are $R$-linear in the first argument. -/
@[simp]
theorem iterBracket_smul_left {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : R) (v z : L) (n : ℕ) :
    iterBracket R (c • v) z n = c • iterBracket R v z n := by
  rw [iterBracket, iterBracket, map_smul]

/-- In a $\mathbb{N}$-graded Lie algebra, if $v \in \mathcal{L}_d$ and $z \in \mathcal{L}_1$, then
$[v z^n] \in \mathcal{L}_{d + n}$. -/
theorem iterBracket_mem_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [SetLike.GradedBracket ℒ ℒ] {v z : L} {d n : ℕ}
    (hv : v ∈ ℒ d) (hz : z ∈ ℒ 1) :
    iterBracket F v z n ∈ ℒ (d + n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [iterBracket_succ, ← add_assoc]
    simpa [vadd_eq_add] using SetLike.GradedBracket.bracket_mem ih hz

/-- Once `[v z^m] = 0`, all higher iterated brackets `[v z^n]` (`m ≤ n`) also vanish. -/
theorem iterBracket_eq_zero_of_le {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {v z : L} {m n : ℕ} (h : iterBracket R v z m = 0) (hle : m ≤ n) :
    iterBracket R v z n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterBracket_add, h, iterBracket_zero_left]

/-- If `[v, z₁] = c • [v, z₂]`, then for `1 ≤ i` we have
`[v z₁^i] = c • [[v, z₂] z₁^(i - 1)]`. -/
theorem iterBracket_eq_smul_of_bracket_eq_smul {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {v z₁ z₂ : L} {c : R} {i : ℕ}
    (h : ⁅v, z₁⁆ = c • ⁅v, z₂⁆) (hi : 1 ≤ i) :
    iterBracket R v z₁ i = c • iterBracket R ⁅v, z₂⁆ z₁ (i - 1) := by
  cases i with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel, show k + 1 = 1 + k by omega, iterBracket_add, iterBracket_one, h,
      iterBracket_smul_left]

end IterBracket

section GeneralizedJacobi

/-- The generalized Jacobi identity for left-normed iterated Lie brackets:
$[v [y z^j]] = \sum_{i = 0}^{j} (-1)^i \binom{j}{i} [v z^i y z^{j - i}]$. -/
theorem generalized_jacobi {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v y z : L) (j : ℕ) :
    ⁅v, iterBracket R y z j⁆ =
      ∑ i ∈ Finset.range (j + 1),
        ((-1 : R) ^ i * (j.choose i : R)) • iterBracket R ⁅iterBracket R v z i, y⁆ z (j - i) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [iterBracket_succ, leibniz_lie, ← lie_skew (iterBracket R y z j) ⁅v, z⁆,
      ← sub_eq_add_neg, sub_eq_add_neg]
    let f : ℕ → L := fun k ↦ iterBracket R ⁅iterBracket R v z k, y⁆ z (j + 1 - k)
    have had (w : L) : (-LieAlgebra.ad R L z) w = ⁅w, z⁆ := by
      rw [LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew]
    have h1 : ⁅⁅v, iterBracket R y z j⁆, z⁆ =
        ∑ i ∈ Finset.range (j + 1), ((-1 : R) ^ i * (j.choose i : R)) • f i := by
      rw [ih v, ← had, _root_.map_sum (-LieAlgebra.ad R L z)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [map_smul, had, ← iterBracket_succ, show j - i + 1 = j + 1 - i by omega]
    have h2 : -⁅⁅v, z⁆, iterBracket R y z j⁆ =
        ∑ i ∈ Finset.range (j + 1), ((-1 : R) ^ (i + 1) * (j.choose i : R)) • f (i + 1) := by
      rw [ih ⁅v, z⁆, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← neg_smul, ← neg_mul, pow_succ', neg_one_mul,
        show iterBracket R ⁅v, z⁆ z i = iterBracket R v z (i + 1) by
          rw [show i + 1 = 1 + i by omega, iterBracket_add, iterBracket_one]]
      dsimp only [f]
      rw [Nat.succ_sub_succ]
    have hs1 : (∑ i ∈ Finset.range (j + 1), ((-1 : R) ^ i * (j.choose i : R)) • f i) =
        ∑ k ∈ Finset.range (j + 2), ((-1 : R) ^ k * (j.choose k : R)) • f k := by
      conv_rhs =>
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_smul,
          add_zero]
    have hs2 :
        (∑ i ∈ Finset.range (j + 1), ((-1 : R) ^ (i + 1) * (j.choose i : R)) • f (i + 1)) =
          ∑ k ∈ Finset.range (j + 2),
            (if k = 0 then (0 : L) else ((-1 : R) ^ k * (j.choose (k - 1) : R)) • f k) := by
      conv_rhs => rw [show j + 2 = (j + 1) + 1 from rfl, Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        ite_true, add_zero]
    rw [h1, h2, hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero =>
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_smul, ite_true,
        add_zero]
      rfl
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [← add_smul, ← mul_add, ← Nat.cast_add, add_comm (j.choose (m + 1)),
        ← Nat.choose_succ_succ]

end GeneralizedJacobi

section PolynomialCriteria

/-- If $p$ is prime, $n > 0$, and $(X + 1)^n = X^n + 1$ in $(\mathbb{Z}/p\mathbb{Z})[X]$, then
$n = p^e$ for some $e \in \mathbb{N}$. -/
theorem isPrimePow_of_X_add_one_pow_eq {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ n = Polynomial.X ^ n + 1) :
    ∃ e : ℕ, n = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨multiplicity p n, Choose.eq_pow_multiplicity_of_choose_modEq_zero hn fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff i) h
  rw [Polynomial.coeff_X_add_one_pow] at hcoeff
  have hi0 : i ≠ 0 := by omega
  have hin : i ≠ n := by omega
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hin, ite_false, Polynomial.coeff_one,
    hi0, add_zero] at hcoeff
  exact Int.modEq_zero_iff_dvd.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (n.choose i : ℤ) p).mp (by simpa using hcoeff))

/-- If $p$ is prime, $n > 0$, and $\binom{2n}{j} \equiv 0 \pmod{p}$ for all $0 < j < n$, then
$n = p^e$ for some $e \in \mathbb{N}$ and $\binom{2n}{n} \equiv 2 (-1)^{n + 1} \pmod{p}$. -/
theorem isPrimePow_of_choose_two_mul_eq_zero {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : ∀ j : ℕ, 0 < j → j < n → ((2 * n).choose j : ZMod p) = 0) :
    (∃ e : ℕ, n = p ^ e) ∧
      ((2 * n).choose n : ZMod p) = (-1 : ZMod p) ^ (n + 1) * 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hX1 : (Polynomial.X - 1 : Polynomial (ZMod p)) = Polynomial.X + Polynomial.C (-1) := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg]
  let a : ZMod p := (-1 : ZMod p) ^ n * ((2 * n).choose n : ZMod p)
  have hpoly : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ (2 * n) =
      Polynomial.X ^ (2 * n) + Polynomial.C a * Polynomial.X ^ n + 1 := by
    ext k
    rw [hX1, Polynomial.coeff_X_add_C_pow]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_one]
    by_cases h0 : k = 0
    · rw [h0, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, pow_mul, neg_one_sq,
        one_pow]
      ring
    · by_cases hkn : k = n
      · rw [hkn, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          show 2 * n - n = n by omega]
        dsimp only [a]; ring
      · by_cases hk2n : k = 2 * n
        · rw [hk2n, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
            ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
        · rw [ite_eq_right hk2n, ite_eq_right hkn, ite_eq_right h0]
          have hc : ((2 * n).choose k : ZMod p) = 0 := by
            by_cases hlt : k < 2 * n
            · by_cases hlt1 : k < n
              · exact h k (by omega) hlt1
              · rw [← Nat.choose_symm hlt.le]
                exact h (2 * n - k) (by omega) (by omega)
            · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          simp [hc]
  have heval := congrArg (Polynomial.eval (1 : ZMod p)) hpoly
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, zero_pow (by omega : 2 * n ≠ 0), Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, one_pow, mul_one] at heval
  have ha : a = -2 := by
    rw [eq_neg_iff_add_eq_zero]
    calc a + 2 = 1 + a + 1 := by ring
      _ = 0 := heval.symm
  have hmid : ((2 * n).choose n : ZMod p) = (-1 : ZMod p) ^ (n + 1) * 2 := by
    calc ((2 * n).choose n : ZMod p)
        = (-1 : ZMod p) ^ n * a := by
          simp [a, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      _ = (-1 : ZMod p) ^ n * (-2) := by rw [ha]
      _ = (-1 : ZMod p) ^ (n + 1) * 2 := by rw [pow_succ]; ring
  have hsq : ((Polynomial.X - 1 : Polynomial (ZMod p)) ^ n) ^ 2 =
      (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, hpoly, ha]
    have hpow : (Polynomial.X : Polynomial (ZMod p)) ^ (2 * n) = (Polynomial.X ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [hpow, map_neg, map_ofNat]
    ring
  have hsub : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ n = Polynomial.X ^ n - 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hpos
    · rcases hp.eq_two_or_odd' with rfl | hodd
      · rw [hneg]
        ext k
        rw [Polynomial.coeff_neg, ZMod.neg_eq_self_mod_two]
      · exfalso
        have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff n) hneg
        rw [hX1, Polynomial.coeff_X_add_C_pow, Nat.sub_self, pow_zero, one_mul, Nat.choose_self,
          Nat.cast_one, Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          ite_eq_left rfl, Polynomial.coeff_one, ite_eq_right hn.ne', sub_zero] at hc
        exact ZMod.ne_neg_self hodd one_ne_zero hc
  refine ⟨⟨multiplicity p n, Choose.eq_pow_multiplicity_of_choose_modEq_zero hn fun j hj ↦ ?_⟩,
      hmid⟩
  rw [Finset.mem_Icc] at hj
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff j) hsub
  rw [hX1, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (by omega : j ≠ n), Polynomial.coeff_one,
    ite_eq_right (by omega : j ≠ 0), sub_zero] at hcoeff
  have hzero : (n.choose j : ZMod p) = 0 :=
    ((isUnit_one.neg).pow _).mul_right_eq_zero.mp hcoeff
  exact Int.modEq_zero_iff_dvd.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (n.choose j : ℤ) p).mp (by simpa using hzero))

end PolynomialCriteria

section FirstChain

private lemma six_mul_choose_two (n : ℕ) :
    6 * (2 * n + 1).choose 2 = 3 * ((2 * n + 1) * (2 * n)) := by
  have h1 := Nat.choose_succ_right_eq (2 * n + 1) 1
  rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.choose_one_right, Nat.add_sub_cancel] at h1
  omega

private lemma six_mul_choose_three (n : ℕ) :
    6 * (2 * n + 1).choose 3 = (2 * n + 1) * (2 * n) * (2 * n - 1) := by
  have h1 := Nat.choose_succ_right_eq (2 * n + 1) 1
  have h2 := Nat.choose_succ_right_eq (2 * n + 1) 2
  rw [Nat.choose_one_right, Nat.add_sub_cancel] at h1
  rw [show 2 * n + 1 - 2 = 2 * n - 1 by omega] at h2
  calc 6 * (2 * n + 1).choose 3
      = 2 * ((2 * n + 1).choose 3 * 3) := by omega
    _ = ((2 * n + 1).choose 2 * 2) * (2 * n - 1) := by rw [h2]; ring
    _ = (2 * n + 1) * (2 * n) * (2 * n - 1) := by rw [h1]

private lemma choose_eq_zero_of_symm_vanish {p N l b k : ℕ}
    (hvan : ∀ j, l ≤ j → j < b → (N.choose j : ZMod p) = 0)
    (hk_lo : l ≤ k) (hk_not_mid : k < b ∨ N - b < k) (hk_hi : k ≤ N - l ∨ N < k) :
    (N.choose k : ZMod p) = 0 := by
  rcases hk_hi with hle | hgt
  · rcases hk_not_mid with hlt | hgt'
    · exact hvan k hk_lo hlt
    · rw [← Nat.choose_symm (by omega : k ≤ N)]
      exact hvan (N - k) (by omega) (by omega)
  · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]

private lemma first_chain_dvd_case {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n)
    (h : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ZMod p) = (n : ZMod p) * ((2 * n + 1).choose j : ZMod p))
    (hdvd : p ∣ 2 * n + 1) :
    ∃ e : ℕ, 2 * n + 1 = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  have h2n1 : ((2 * n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hvan : ∀ j : ℕ, 1 ≤ j → j < n → ((2 * n + 1).choose j : ZMod p) = 0 := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using h2n1
      | succ m =>
        rw [h (m + 1) (by omega) (by omega), ih (by omega) (by omega), mul_zero]
  let a : ZMod p := ((2 * n + 1).choose n : ZMod p)
  let rhs : Polynomial (ZMod p) :=
    Polynomial.X ^ (2 * n + 1) + Polynomial.C a * Polynomial.X ^ (n + 1) +
      Polynomial.C a * Polynomial.X ^ n + 1
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 1) = rhs := by
    ext k
    rw [Polynomial.coeff_X_add_one_pow]
    simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      ring
    · by_cases hkn : k = n
      · rw [hkn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by omega)]
        dsimp only [a]; ring
      · by_cases hkn1 : k = n + 1
        · rw [hkn1, ← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1),
            show 2 * n + 1 - (n + 1) = n by omega, ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [a]; ring
        · by_cases hk2n1 : k = 2 * n + 1
          · rw [hk2n1, Nat.choose_self, Nat.cast_one, ite_eq_left rfl, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            ring
          · rw [ite_eq_right hk2n1, ite_eq_right hkn1, ite_eq_right hkn, ite_eq_right hk0,
              choose_eq_zero_of_symm_vanish hvan (by omega) (by omega) (by omega)]
            ring
  have hlhs :
      Polynomial.derivative ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 1)) = 0 := by
    rw [Polynomial.derivative_pow_succ,
      show ((2 * n : ℕ) : ZMod p) + 1 = 0 by exact_mod_cast h2n1, map_zero, zero_mul, zero_mul]
  have hderiv : Polynomial.derivative rhs = 0 := by rw [← hpoly, hlhs]
  have hc_n : a * ((n : ZMod p) + 1) = 0 := by
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff n) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hr1 : rhs.coeff (n + 1) = a := by
      simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_one, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    rwa [hr1] at hc
  have hc_pred : a * (n : ZMod p) = 0 := by
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff (n - 1)) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, show n - 1 + 1 = n by omega,
      ← Nat.cast_add_one, show n - 1 + 1 = n by omega] at hc
    have hr0 : rhs.coeff n = a := by
      simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_one, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    rwa [hr0] at hc
  have ha : a = 0 := by
    calc a = a * ((n : ZMod p) + 1) - a * (n : ZMod p) := by ring
      _ = 0 := by rw [hc_n, hc_pred, sub_zero]
  have hpoly' : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 1) =
      Polynomial.X ^ (2 * n + 1) + 1 := by
    rw [hpoly]; simp [rhs, ha]
  exact isPrimePow_of_X_add_one_pow_eq hp (by omega) hpoly'

private lemma first_chain_succ_dvd_case {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n)
    (h : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ZMod p) = (n : ZMod p) * ((2 * n + 1).choose j : ZMod p))
    (hdvd : p ∣ n + 1) :
    ∃ e : ℕ, 2 * n + 1 = 2 * p ^ e - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hn_neg : (n : ZMod p) = -1 := eq_neg_of_add_eq_zero_left (by simpa using hn1)
  have h2n2 : ((2 * (n + 1) : ℕ) : ZMod p) = 0 := by
    push_cast; rw [show (n : ZMod p) + 1 = 0 by simpa using hn1, mul_zero]
  have hvan_lt : ∀ j : ℕ, 1 ≤ j → j < n → ((2 * n + 2).choose j : ZMod p) = 0 := by
    intro j hj1 hjn
    by_cases hj_eq : j = 1
    · subst hj_eq
      rw [Nat.choose_one_right, show 2 * n + 2 = 2 * (n + 1) by omega]
      exact h2n2
    · rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.choose_succ_left _ _ hj1, Nat.cast_add,
        show j = (j - 1) + 1 by omega, Nat.add_sub_cancel,
        h (j - 1) (by omega) (by omega), hn_neg]
      ring
  let a : ZMod p := ((2 * n + 2).choose n : ZMod p)
  let b : ZMod p := ((2 * n + 2).choose (n + 1) : ZMod p)
  let rhs : Polynomial (ZMod p) :=
    Polynomial.X ^ (2 * n + 2) + Polynomial.C a * Polynomial.X ^ (n + 2) +
      Polynomial.C b * Polynomial.X ^ (n + 1) + Polynomial.C a * Polynomial.X ^ n + 1
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 2) = rhs := by
    ext k
    rw [Polynomial.coeff_X_add_one_pow]
    simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      ring
    · by_cases hkn : k = n
      · rw [hkn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_right (by omega)]
        dsimp only [a]; ring
      · by_cases hkn1 : k = n + 1
        · rw [hkn1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [b]; ring
        · by_cases hkn2 : k = n + 2
          · rw [hkn2, ← Nat.choose_symm (by omega : n + 2 ≤ 2 * n + 2),
              show 2 * n + 2 - (n + 2) = n by omega, ite_eq_right (by omega), ite_eq_left rfl,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp only [a]; ring
          · by_cases hk2n2 : k = 2 * n + 2
            · rw [hk2n2, Nat.choose_self, Nat.cast_one, ite_eq_left rfl, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              ring
            · rw [ite_eq_right hk2n2, ite_eq_right hkn2, ite_eq_right hkn1, ite_eq_right hkn,
                ite_eq_right hk0, choose_eq_zero_of_symm_vanish hvan_lt (by omega) (by omega)
                  (by omega)]
              ring
  have hlhs :
      Polynomial.derivative ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 2)) = 0 := by
    have hzero : ((2 * n + 1 : ℕ) : ZMod p) + 1 = 0 := by
      rw [← Nat.cast_add_one, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
      exact h2n2
    rw [Polynomial.derivative_pow_succ, hzero, map_zero, zero_mul, zero_mul]
  have hderiv : Polynomial.derivative rhs = 0 := by rw [← hpoly, hlhs]
  have ha : a = 0 := by
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff (n + 1)) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hr2 : rhs.coeff (n + 1 + 1) = a := by
      rw [show n + 1 + 1 = n + 2 by omega]
      simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_one, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      ring
    have hn2 : ((n + 1 : ℕ) : ZMod p) + 1 = 1 := by rw [hn1, zero_add]
    rw [hr2, hn2, mul_one] at hc
    exact hc
  have hvan_n1 : ∀ j : ℕ, 0 < j → j < n + 1 → ((2 * (n + 1)).choose j : ZMod p) = 0 := by
    intro j hj0 hjn1
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn1) with hlt | rfl
    · exact hvan_lt j hj0 hlt
    · exact ha
  obtain ⟨e, he⟩ := (isPrimePow_of_choose_two_mul_eq_zero hp (by omega) hvan_n1).1
  exact ⟨e, by omega⟩

private lemma first_chain_zero_case {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n)
    (h : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ZMod p) = (n : ZMod p) * ((2 * n + 1).choose j : ZMod p))
    (hdvd : p ∣ n) :
    ∃ e : ℕ, 2 * n + 1 = 2 * p ^ e + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hvan : ∀ j : ℕ, 2 ≤ j → j < n → ((2 * n + 1).choose j : ZMod p) = 0 := by
    intro j hj2 hjn
    rw [show j = (j - 1) + 1 by omega, h (j - 1) (by omega) (by omega), hn0, zero_mul]
  let a : ZMod p := ((2 * n + 1).choose n : ZMod p)
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n + 1) =
      (Polynomial.X + 1) * (Polynomial.X ^ (2 * n) + Polynomial.C a * Polynomial.X ^ n + 1) := by
    have hrhs : (Polynomial.X + 1 : Polynomial (ZMod p)) *
        (Polynomial.X ^ (2 * n) + Polynomial.C a * Polynomial.X ^ n + 1) =
        Polynomial.X ^ (2 * n + 1) + Polynomial.X ^ (2 * n) +
          Polynomial.C a * Polynomial.X ^ (n + 1) + Polynomial.C a * Polynomial.X ^ n +
          Polynomial.X + 1 := by
      ring
    rw [hrhs]
    ext k
    rw [Polynomial.coeff_X_add_one_pow]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
      ring
    · by_cases hk1 : k = 1
      · rw [hk1, Nat.choose_one_right, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by omega)]
        push_cast; rw [hn0]; ring
      · by_cases hkn : k = n
        · rw [hkn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [a]; ring
        · by_cases hkn1 : k = n + 1
          · rw [hkn1, ← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1),
              show 2 * n + 1 - (n + 1) = n by omega, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp only [a]; ring
          · by_cases hk2n : k = 2 * n
            · rw [hk2n, ← Nat.choose_symm (by omega : 2 * n ≤ 2 * n + 1),
                show 2 * n + 1 - 2 * n = 1 by omega, Nat.choose_one_right, ite_eq_right (by omega),
                ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
              push_cast; rw [hn0]; ring
            · by_cases hk2n1 : k = 2 * n + 1
              · rw [hk2n1, Nat.choose_self, Nat.cast_one, ite_eq_left rfl,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
                ring
              · rw [ite_eq_right hk2n1, ite_eq_right hk2n, ite_eq_right hkn1, ite_eq_right hkn,
                  ite_eq_right (Ne.symm hk1), ite_eq_right hk0,
                  choose_eq_zero_of_symm_vanish hvan (by omega) (by omega) (by omega)]
                ring
  have hne : (Polynomial.X + 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one,
      ite_eq_right (by omega), add_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hpow : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (2 * n) =
      Polynomial.X ^ (2 * n) + Polynomial.C a * Polynomial.X ^ n + 1 := by
    apply mul_left_cancel₀ hne
    rw [← pow_succ', hpoly]
  have hvan2n : ∀ j : ℕ, 0 < j → j < n → ((2 * n).choose j : ZMod p) = 0 := by
    intro j hj0 hjn
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff j) hpow
    rw [Polynomial.coeff_X_add_one_pow] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_one] at hc
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hc
    simpa using hc
  obtain ⟨e, he⟩ := (isPrimePow_of_choose_two_mul_eq_zero hp (by omega) hvan2n).1
  exact ⟨e, by omega⟩

/-- Classification of odd integers $2n + 1 > 1$ satisfying the first-chain binomial congruence
$\binom{2n + 1}{j + 1} \equiv n \binom{2n + 1}{j} \pmod{p}$ for $0 < j < n - 1$:
$2n + 1 \in \{3, 5, 7\}$, or $p > 0$ and $2n + 1 \in \{p^e, 2p^e - 1, 2p^e + 1\}$. -/
theorem first_chain_odd_cases {p n : ℕ} (hp : p = 0 ∨ p.Prime) (hn : 0 < n)
    (h : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ℤ) ≡ (n : ℤ) * ((2 * n + 1).choose j : ℤ) [ZMOD p]) :
    2 * n + 1 = 3 ∨ 2 * n + 1 = 5 ∨ 2 * n + 1 = 7 ∨
      (0 < p ∧ ∃ e : ℕ, 2 * n + 1 = p ^ e ∨ 2 * n + 1 = 2 * p ^ e - 1 ∨
        2 * n + 1 = 2 * p ^ e + 1) := by
  by_cases hn3 : n ≤ 3
  · omega
  have hn4 : 4 ≤ n := by omega
  have h2 := (h 2 (by omega) (by omega)).mul_left 6
  have hdvdZ : (p : ℤ) ∣ ((2 * n * (2 * n + 1) * (n + 1) : ℕ) : ℤ) := by
    have hmod := Int.modEq_iff_dvd.mp h2
    have hc3 : (6 : ℤ) * ((2 * n + 1).choose 3 : ℤ) =
        (2 * n + 1 : ℤ) * (2 * n : ℤ) * (2 * n - 1 : ℤ) := by
      have hm := congrArg ((↑) : ℕ → ℤ) (six_mul_choose_three n)
      push_cast [show 1 ≤ 2 * n by omega] at hm
      exact hm
    have hc2 : (6 : ℤ) * ((2 * n + 1).choose 2 : ℤ) =
        3 * ((2 * n + 1 : ℤ) * (2 * n : ℤ)) := by
      have hm := congrArg ((↑) : ℕ → ℤ) (six_mul_choose_two n)
      push_cast at hm
      exact hm
    have heq : (n : ℤ) * (6 * ((2 * n + 1).choose 2 : ℤ)) -
        6 * ((2 * n + 1).choose 3 : ℤ) =
        ((2 * n * (2 * n + 1) * (n + 1) : ℕ) : ℤ) := by
      rw [hc3, hc2]
      push_cast
      ring
    rw [show (6 : ℤ) * ((n : ℤ) * ((2 * n + 1).choose 2 : ℤ)) -
        6 * ((2 * n + 1).choose 3 : ℤ) =
        (n : ℤ) * (6 * ((2 * n + 1).choose 2 : ℤ)) -
          6 * ((2 * n + 1).choose 3 : ℤ) by ring, heq] at hmod
    exact hmod
  have hdvd : p ∣ 2 * n * (2 * n + 1) * (n + 1) :=
    Int.natCast_dvd_natCast.mp hdvdZ
  rcases hp with rfl | hp_prime
  · rw [zero_dvd_iff] at hdvd
    exact absurd hdvd (by positivity)
  right; right; right
  refine ⟨hp_prime.pos, ?_⟩
  have hzmod : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ZMod p) = (n : ZMod p) * ((2 * n + 1).choose j : ZMod p) := by
    intro j hj1 hj2
    have hij := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (h j hj1 hj2)
    simpa using hij
  have hcases : p ∣ n ∨ p ∣ n + 1 ∨ p ∣ 2 * n + 1 := by
    rcases hp_prime.dvd_mul.mp hdvd with hd123 | h4
    · rcases hp_prime.dvd_mul.mp hd123 with hd12 | h3
      · rcases hp_prime.dvd_mul.mp hd12 with h1 | h2'
        · have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h1 |>.resolve_left hp_prime.ne_one
          subst hp2
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · left; exact ⟨m, by omega⟩
          · right; left; exact ⟨m + 1, by omega⟩
        · exact Or.inl h2'
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h4)
  rcases hcases with hd_n | hd_n1 | hd_2n1
  · obtain ⟨e, he⟩ := first_chain_zero_case hp_prime hn4 hzmod hd_n
    exact ⟨e, Or.inr (Or.inr he)⟩
  · obtain ⟨e, he⟩ := first_chain_succ_dvd_case hp_prime hn4 hzmod hd_n1
    exact ⟨e, Or.inr (Or.inl he)⟩
  · obtain ⟨e, he⟩ := first_chain_dvd_case hp_prime hn4 hzmod hd_2n1
    exact ⟨e, Or.inl he⟩

end FirstChain

section BinomialCongruences

private lemma neg_one_pow_prime_pow_sub_one {p e : ℕ} (hp : p.Prime) :
    (-1 : ZMod p) ^ (p ^ e - 1) = 1 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  · obtain ⟨m, hm⟩ := hodd.pow (n := e)
    exact Even.neg_one_pow ⟨m, by omega⟩

private lemma choose_prime_pow_sub_one_zmod {p n k : ℕ} (hp : p.Prime) (hk : k < p ^ n) :
    (((p ^ n - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : (-1 : ZMod p) ^ (p ^ n) = -1 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
    · exact Odd.neg_one_pow hodd.pow
  have hgeom : (1 + Polynomial.X : Polynomial (ZMod p)) *
      ∑ i ∈ Finset.range (p ^ n), (-Polynomial.X : Polynomial (ZMod p)) ^ i =
      1 + Polynomial.X ^ (p ^ n) := by
    have hg := geom_sum_mul_neg (-Polynomial.X : Polynomial (ZMod p)) (p ^ n)
    rw [mul_comm, show (1 - (-Polynomial.X : Polynomial (ZMod p))) = 1 + Polynomial.X by ring] at hg
    have hnp : (-1 : Polynomial (ZMod p)) ^ (p ^ n) = -1 := by
      rw [show (-1 : Polynomial (ZMod p)) = Polynomial.C (-1 : ZMod p) by simp, ← map_pow, hneg,
        map_neg, map_one]
    rw [hg, neg_eq_neg_one_mul, mul_pow, hnp]; ring
  have hfac : (1 + Polynomial.X : Polynomial (ZMod p)) *
      (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n - 1) =
      (1 + Polynomial.X : Polynomial (ZMod p)) *
        ∑ i ∈ Finset.range (p ^ n), (-Polynomial.X : Polynomial (ZMod p)) ^ i := by
    rw [show (1 + Polynomial.X : Polynomial (ZMod p)) *
        (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n - 1) =
        (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n) by
      rw [← _root_.pow_succ', Nat.sub_add_cancel (pow_pos hp.pos n)],
      add_pow_char_pow, one_pow, hgeom]
  have hne : (1 + Polynomial.X : Polynomial (ZMod p)) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff k) (mul_left_cancel₀ hne hfac)
  rw [Polynomial.coeff_one_add_X_pow] at hcoeff; refine hcoeff.trans ?_
  have hterm (b : ℕ) : ((-Polynomial.X : Polynomial (ZMod p)) ^ b).coeff k =
      if k = b then (-1 : ZMod p) ^ b else 0 := by
    rw [neg_eq_neg_one_mul, mul_pow,
      show (-1 : Polynomial (ZMod p)) ^ b = Polynomial.C ((-1 : ZMod p) ^ b) by simp,
      Polynomial.coeff_C_mul_X_pow]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp [hterm]
  · intro b _ hbk; simp [hterm, hbk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

/-- Triangular symmetry of signed binomial coefficients modulo a prime $p$:
$(-1)^a \binom{a}{b} \equiv (-1)^b \binom{p^e - 1 - b}{p^e - 1 - a} \pmod{p}$
for $0 \le b \le a < p^e$. -/
theorem signed_choose_symm_prime_pow {p e a b : ℕ} (hp : p.Prime) (hba : b ≤ a) (ha : a < p ^ e) :
    (-1 : ZMod p) ^ a * (a.choose b : ZMod p) =
      (-1 : ZMod p) ^ b * ((p ^ e - 1 - b).choose (p ^ e - 1 - a) : ZMod p) := by
  set q := p ^ e
  have hq : 1 ≤ q := pow_pos hp.pos e
  have hq1 : (-1 : ZMod p) ^ (q - 1) = 1 := neg_one_pow_prime_pow_sub_one hp
  suffices H : ∀ d a b : ℕ, d = q - 1 - a → b ≤ a → a < q →
      (-1 : ZMod p) ^ a * (a.choose b : ZMod p) =
        (-1 : ZMod p) ^ b * ((q - 1 - b).choose (q - 1 - a) : ZMod p) from
    H (q - 1 - a) a b rfl hba ha
  intro d
  induction d with
  | zero =>
    intro a b hd hba ha
    have haeq : a = q - 1 := by omega
    subst haeq
    have hlt : b < q := by omega
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
      choose_prime_pow_sub_one_zmod hp hlt, hq1, one_mul]
  | succ d ih =>
    intro a b hd hba ha
    induction b with
    | zero =>
      rw [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_zero,
        choose_prime_pow_sub_one_zmod hp (by omega : q - 1 - a < q)]
      have hsq : (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ (q - 1 - a) = 1 := by
        rw [← pow_add, show a + (q - 1 - a) = q - 1 by omega, hq1]
      calc (-1 : ZMod p) ^ a
          = (-1 : ZMod p) ^ a * ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ (q - 1 - a)) := by
            rw [hsq, mul_one]
        _ = ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ a) * (-1 : ZMod p) ^ (q - 1 - a) := by ring
        _ = (-1 : ZMod p) ^ (q - 1 - a) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    | succ b ihb =>
      have hba' : b ≤ a := by omega
      have hpas_l : ((a + 1).choose (b + 1) : ZMod p) =
          (a.choose b : ZMod p) + (a.choose (b + 1) : ZMod p) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have hpas_r : ((q - 1 - b).choose (q - 1 - a) : ZMod p) =
          ((q - 1 - (b + 1)).choose (q - 1 - (a + 1)) : ZMod p) +
            ((q - 1 - (b + 1)).choose (q - 1 - a) : ZMod p) := by
        rw [show q - 1 - b = (q - 1 - (b + 1)) + 1 by omega,
          show q - 1 - a = (q - 1 - (a + 1)) + 1 by omega,
          Nat.choose_succ_succ, Nat.cast_add]
      have houter := ih (a + 1) (b + 1) (by omega) (by omega) (by omega)
      have hinner := ihb hba'
      have hstep : (-1 : ZMod p) ^ a * (a.choose (b + 1) : ZMod p) =
          -((-1 : ZMod p) ^ (a + 1) * ((a + 1).choose (b + 1) : ZMod p)) -
            (-1 : ZMod p) ^ a * (a.choose b : ZMod p) := by
        rw [hpas_l, pow_succ']; ring
      rw [hstep, houter, hinner, hpas_r, pow_succ']
      ring

/-- Shifting the upper index of a binomial coefficient by $p^e$ preserves its residue modulo $p$
whenever the lower index is strictly less than $p^e$. -/
theorem choose_add_prime_pow_zmod {p e j i : ℕ} (hp : p.Prime) (hi : i < p ^ e) :
    ((j + p ^ e).choose i : ZMod p) = (j.choose i : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (j + p ^ e) =
      (Polynomial.X + 1) ^ j * Polynomial.X ^ (p ^ e) + (Polynomial.X + 1) ^ j := by
    rw [pow_add, add_pow_char_pow, one_pow, mul_add, mul_one]
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff i) hpoly
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_mul_X_pow', ite_eq_right (not_le_of_gt hi), zero_add] at hcoeff
  exact hcoeff

/-- For prime $p$ and $e \ge 1$, $\binom{2p^e - 1}{p^e - 1} \equiv 1 \pmod{p}$ and
$\binom{2p^e - 1}{p^e} \equiv 1 \pmod{p}$. -/
theorem choose_two_mul_prime_pow_sub_one_zmod {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((2 * p ^ e - 1).choose (p ^ e - 1) : ZMod p) = 1 ∧
      ((2 * p ^ e - 1).choose (p ^ e) : ZMod p) = 1 := by
  have hpos : 1 ≤ p ^ e := le_trans hp.one_lt.le (Nat.le_self_pow (by omega : e ≠ 0) p)
  have h1 : ((2 * p ^ e - 1).choose (p ^ e - 1) : ZMod p) = 1 := by
    rw [show 2 * p ^ e - 1 = (p ^ e - 1) + p ^ e by omega,
      choose_add_prime_pow_zmod hp (by omega : p ^ e - 1 < p ^ e), Nat.choose_self, Nat.cast_one]
  have h2 : ((2 * p ^ e - 1).choose (p ^ e) : ZMod p) = 1 := by
    rw [← Nat.choose_symm (by omega : p ^ e ≤ 2 * p ^ e - 1),
      show 2 * p ^ e - 1 - p ^ e = p ^ e - 1 by omega]
    exact h1
  exact ⟨h1, h2⟩

end BinomialCongruences

end Papers.arxiv_2011_04110
