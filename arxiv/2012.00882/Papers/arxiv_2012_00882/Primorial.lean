module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Raman, "The Generalized
   Superfactorial, Hyperfactorial and Primorial Functions", arXiv:2012.00882 (v1),
   https://arxiv.org/abs/2012.00882. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial

import TauCeti.NumberTheory.PrimeCounting

/-!
# The Generalized Primorial Function

Formalization of the index-based primorial, the generalized ($n$-th degree) primorial, and their
prime-factor counting functions $\alpha_{\mathfrak{p}}^{(n)}$ and
$\beta_{\mathfrak{p}}^{(n)}$ inside `namespace Papers.«arxiv-2012.00882»`.

Throughout, $P_k$ denotes the $k$-th prime number ($P_1 = 2, P_2 = 3, P_3 = 5, \dots$), represented
via Mathlib's zero-indexed prime enumeration as `Nat.nth Nat.Prime (k - 1)` for $k \ge 1$.

## Main declarations

- **Index-based primorial**:
  `nthPrimorial`, `nthPrimorial_def`, `nthPrimorial_zero`, `nthPrimorial_one`,
  `nthPrimorial_succ`, `nthPrimorial_eq_prod_range`,
  `primorial_eq_nthPrimorial_primeCounting`, `nthPrimorial_succ_eq_primorial_nth_prime`,
  `nthPrimorial_pos`, `nthPrimorial_ne_zero`, `squarefree_nthPrimorial`,
  `primeFactors_nthPrimorial`, `nthPrimorial_dvd_nthPrimorial`,
  `cardDistinctFactors_nthPrimorial`, `cardFactors_nthPrimorial`.
- **Generalized primorial**:
  `genPrimorial`, `genPrimorial_zero`, `genPrimorial_succ`,
  `genPrimorial_succ_eq_prod_range`, `genPrimorial_one`, `genPrimorial_succ_zero`,
  `genPrimorial_pos`, `genPrimorial_succ_pos`, `genPrimorial_succ_dvd_of_le`,
  `primeFactors_genPrimorial_succ`.
- **Distinct and total prime factor counts of generalized primorials**:
  `genPrimorialDistinctFactors`, `genPrimorialTotalFactors`,
  `genPrimorialDistinctFactors_def`, `genPrimorialTotalFactors_def`,
  `genPrimorialDistinctFactors_one`, `genPrimorialTotalFactors_one`,
  `genPrimorialDistinctFactors_pos`, `genPrimorialDistinctFactors_succ`,
  `genPrimorialDistinctFactors_one_two_ne_zero`,
  `genPrimorialDistinctFactors_eq_nth_prime_pred`,
  `genPrimorialDistinctFactors_eq_iterate_nth_prime`,
  `cardFactors_prod`, `cardFactors_prod_Icc`,
  `genPrimorialTotalFactors_eq_sum`, `genPrimorialTotalFactors_succ`.
- **Benchmark evaluations**:
  `nthPrimorial_two`, `nthPrimorial_three`, `nthPrimorial_five`,
  `genPrimorial_two_three`, `genPrimorialDistinctFactors_three_three`,
  `genPrimorialTotalFactors_two_three`.

## Source correspondence

From Vignesh Raman, *The Generalized Superfactorial, Hyperfactorial and Primorial Functions*,
`arXiv:2012.00882v1` (`AIOS.tex`, Section 6, lines 307–465):

- Definition 6.1 (lines 308–315): `nthPrimorial`, `nthPrimorial_def`,
  `nthPrimorial_zero`, `nthPrimorial_one`, `nthPrimorial_succ`,
  `nthPrimorial_eq_prod_range`, `primorial_eq_nthPrimorial_primeCounting`,
  `nthPrimorial_succ_eq_primorial_nth_prime`, `nthPrimorial_pos`,
  `nthPrimorial_ne_zero`, `squarefree_nthPrimorial`, `primeFactors_nthPrimorial`,
  `nthPrimorial_dvd_nthPrimorial`.
- Result (6.1) (lines 318–321, Eq. `(6.1)`): `cardDistinctFactors_nthPrimorial`,
  `cardFactors_nthPrimorial`.
- Definition 6.2 (lines 324–330, Eq. `(6.2)`): `genPrimorial`, `genPrimorial_zero`,
  `genPrimorial_succ`, `genPrimorial_succ_eq_prod_range`, `genPrimorial_one`,
  `genPrimorial_succ_zero`, `genPrimorial_pos`, `genPrimorial_succ_pos`,
  `genPrimorial_succ_dvd_of_le`, `primeFactors_genPrimorial_succ`.
- Definitions 6.3 and 6.4 (lines 331–338): `genPrimorialDistinctFactors`,
  `genPrimorialTotalFactors`, `genPrimorialDistinctFactors_def`,
  `genPrimorialTotalFactors_def`, `genPrimorialDistinctFactors_one`,
  `genPrimorialTotalFactors_one`, `genPrimorialDistinctFactors_pos`.
- Lemma 6.5 (lines 345–371): `genPrimorialDistinctFactors_succ` (with `1 ≤ n` and `1 ≤ x`)
  and boundary counterexample `genPrimorialDistinctFactors_one_two_ne_zero`.
- Theorem 6.6 (lines 376–418): `genPrimorialDistinctFactors_eq_nth_prime_pred` and
  `genPrimorialDistinctFactors_eq_iterate_nth_prime`.
- Theorem 6.7 (lines 424–440): `genPrimorialTotalFactors_eq_sum` (generalized to `1 ≤ n`)
  and `genPrimorialTotalFactors_succ`.
- Lemma 6.8 (lines 441–464): `cardFactors_prod` and `cardFactors_prod_Icc`.

## Formalization notes

In `arXiv:2012.00882v1` Section 6, Lemma 6.5 states
$\alpha_{\mathfrak{p}}^{(n+1)}(x) = \alpha_{\mathfrak{p}}^{(n)}(P_x)$ without the lower bound
$n \ge 1$ (used in its proof when expanding $\mathfrak{p}^{(n)}(P_x)$) or the positive-index
condition $x \ge 1$ for $P_x$. At $n = 0$ and $x = 2$,
$\alpha_{\mathfrak{p}}^{(1)}(2) = \omega(6) = 2 \ne 1 = \omega(3) =$
$\alpha_{\mathfrak{p}}^{(0)}(P_2)$, formalized in
`genPrimorialDistinctFactors_one_two_ne_zero`. Accordingly,
`genPrimorialDistinctFactors_succ` assumes `1 ≤ n` and `1 ≤ x`.
-/

@[expose] public section

namespace Papers.arxiv_2012_00882

open Nat Finset

section NthPrimorial

/-- The index-based primorial $\mathfrak{p}(x)$, defined as the product of the first `x` prime
numbers. -/
noncomputable def nthPrimorial (x : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 x, Nat.nth Nat.Prime (k - 1)

/-- Defining formula for `nthPrimorial`. -/
theorem nthPrimorial_def (x : ℕ) :
    nthPrimorial x = ∏ k ∈ Finset.Icc 1 x, Nat.nth Nat.Prime (k - 1) := rfl

@[simp, grind =]
theorem nthPrimorial_zero : nthPrimorial 0 = 1 := by
  simp [nthPrimorial_def]

@[simp, grind =]
theorem nthPrimorial_one : nthPrimorial 1 = 2 := by
  simp [nthPrimorial_def]

/-- Recurrence step for `nthPrimorial`: multiplying by the next prime `Nat.nth Nat.Prime x`. -/
theorem nthPrimorial_succ (x : ℕ) :
    nthPrimorial (x + 1) = nthPrimorial x * Nat.nth Nat.Prime x := by
  rw [nthPrimorial_def, nthPrimorial_def, Finset.prod_Icc_succ_top (by omega)]
  simp

/-- Zero-indexed `Finset.range` expression for `nthPrimorial`. -/
theorem nthPrimorial_eq_prod_range (x : ℕ) :
    nthPrimorial x = ∏ k ∈ Finset.range x, Nat.nth Nat.Prime k := by
  rw [nthPrimorial_def, ← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  exact Finset.prod_Ico_add_right_sub_eq 0 x 1

/-- Mathlib's bound-based `primorial n` equals `nthPrimorial (Nat.primeCounting n)`. -/
theorem primorial_eq_nthPrimorial_primeCounting (n : ℕ) :
    primorial n = nthPrimorial (Nat.primeCounting n) := by
  rw [primorial_eq_prod_primesLE, Nat.prod_primesLE_eq_prod_range_nth,
    ← nthPrimorial_eq_prod_range]

/-- `nthPrimorial (k + 1)` equals Mathlib's `primorial` at the `(k + 1)`-st prime
`Nat.nth Nat.Prime k`. -/
theorem nthPrimorial_succ_eq_primorial_nth_prime (k : ℕ) :
    nthPrimorial (k + 1) = primorial (Nat.nth Nat.Prime k) := by
  rw [primorial_eq_nthPrimorial_primeCounting, Nat.primeCounting_nth_prime]

/-- Every index-based primorial is positive. -/
theorem nthPrimorial_pos (x : ℕ) : 0 < nthPrimorial x := by
  rw [nthPrimorial_def]
  exact Finset.prod_pos fun k _ ↦ (Nat.prime_nth_prime (k - 1)).pos

/-- Every index-based primorial is nonzero. -/
theorem nthPrimorial_ne_zero (x : ℕ) : nthPrimorial x ≠ 0 :=
  (nthPrimorial_pos x).ne'

/-- Every index-based primorial is squarefree. -/
theorem squarefree_nthPrimorial (x : ℕ) : Squarefree (nthPrimorial x) := by
  cases x with
  | zero => simp
  | succ k =>
    rw [nthPrimorial_succ_eq_primorial_nth_prime]
    exact squarefree_primorial _

/-- The prime factors of `nthPrimorial x` are precisely the first `x` primes. -/
theorem primeFactors_nthPrimorial (x : ℕ) :
    (nthPrimorial x).primeFactors = (Finset.range x).image (Nat.nth Nat.Prime) := by
  cases x with
  | zero => simp
  | succ k =>
    rw [nthPrimorial_succ_eq_primorial_nth_prime, primeFactors_primorial,
      Nat.primesLE_eq_image_nth, Nat.primeCounting_nth_prime]

/-- Divisibility monotonicity of `nthPrimorial`. -/
theorem nthPrimorial_dvd_nthPrimorial {x y : ℕ} (hxy : x ≤ y) :
    nthPrimorial x ∣ nthPrimorial y := by
  rw [nthPrimorial_def, nthPrimorial_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hxy)

/-- The number of distinct prime factors of `nthPrimorial x` is `x`. -/
@[simp, grind =]
theorem cardDistinctFactors_nthPrimorial (x : ℕ) :
    ArithmeticFunction.cardDistinctFactors (nthPrimorial x) = x := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_nthPrimorial,
    Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
    Finset.card_range]

/-- The total number of prime factors (counted with multiplicity) of `nthPrimorial x` is `x`. -/
@[simp, grind =]
theorem cardFactors_nthPrimorial (x : ℕ) :
    ArithmeticFunction.cardFactors (nthPrimorial x) = x := by
  rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    (nthPrimorial_ne_zero x)).mpr (squarefree_nthPrimorial x), cardDistinctFactors_nthPrimorial]

end NthPrimorial

section GenPrimorial

/-- The $n$-th degree generalized primorial $\mathfrak{p}^{(n)}(x)$, defined recursively by
$\mathfrak{p}^{(0)}(x) = x$ and
$\mathfrak{p}^{(n+1)}(x) = \prod_{k=1}^{x} \mathfrak{p}^{(n)}(P_k)$. -/
noncomputable def genPrimorial : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => ∏ k ∈ Finset.Icc 1 x, genPrimorial n (Nat.nth Nat.Prime (k - 1))

@[simp, grind =]
theorem genPrimorial_zero (x : ℕ) : genPrimorial 0 x = x := rfl

/-- Recursive definition of `genPrimorial` at degree `n + 1`. -/
theorem genPrimorial_succ (n x : ℕ) :
    genPrimorial (n + 1) x = ∏ k ∈ Finset.Icc 1 x, genPrimorial n (Nat.nth Nat.Prime (k - 1)) :=
  rfl

/-- Zero-indexed `Finset.range` expression for `genPrimorial (n + 1) x`. -/
theorem genPrimorial_succ_eq_prod_range (n x : ℕ) :
    genPrimorial (n + 1) x = ∏ k ∈ Finset.range x, genPrimorial n (Nat.nth Nat.Prime k) := by
  rw [genPrimorial_succ, ← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  simpa [Nat.zero_add] using
    Finset.prod_Ico_add_right_sub_eq
      (f := fun k ↦ genPrimorial n (Nat.nth Nat.Prime k)) 0 x 1

@[simp, grind =]
theorem genPrimorial_one (x : ℕ) : genPrimorial 1 x = nthPrimorial x := by
  simp [genPrimorial_succ, nthPrimorial_def]

@[simp, grind =]
theorem genPrimorial_succ_zero (n : ℕ) : genPrimorial (n + 1) 0 = 1 := by
  simp [genPrimorial_succ]

/-- For `1 ≤ x`, every generalized primorial `genPrimorial n x` is positive. -/
theorem genPrimorial_pos : ∀ {n x : ℕ}, 1 ≤ x → 0 < genPrimorial n x
  | 0, _, hx => by rw [genPrimorial_zero]; omega
  | n + 1, _, _ => by
    rw [genPrimorial_succ]
    exact Finset.prod_pos fun k _ ↦ genPrimorial_pos (Nat.prime_nth_prime (k - 1)).one_le

/-- Every positive-degree generalized primorial `genPrimorial (n + 1) x` is positive for all
`x : ℕ`. -/
theorem genPrimorial_succ_pos (n x : ℕ) : 0 < genPrimorial (n + 1) x := by
  rw [genPrimorial_succ]
  exact Finset.prod_pos fun k _ ↦ genPrimorial_pos (Nat.prime_nth_prime (k - 1)).one_le

/-- Divisibility monotonicity of `genPrimorial (n + 1)` in its argument. -/
theorem genPrimorial_succ_dvd_of_le (n : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    genPrimorial (n + 1) x ∣ genPrimorial (n + 1) y := by
  rw [genPrimorial_succ, genPrimorial_succ]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hxy)

/-- For `1 ≤ n` and `1 ≤ x`, every factor in the defining product of `genPrimorial (n + 1) x`
divides the last factor `genPrimorial n (Nat.nth Nat.Prime (x - 1))`, so both have the exact same
set of prime factors. -/
theorem primeFactors_genPrimorial_succ {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    (genPrimorial (n + 1) x).primeFactors =
      (genPrimorial n (Nat.nth Nat.Prime (x - 1))).primeFactors := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hprod_ne : genPrimorial (m + 2) x ≠ 0 := (genPrimorial_succ_pos (m + 1) x).ne'
  have hlast_ne : genPrimorial (m + 1) (Nat.nth Nat.Prime (x - 1)) ≠ 0 :=
    (genPrimorial_succ_pos m _).ne'
  refine Finset.Subset.antisymm ?_ ?_
  · intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_prime, hp_dvd, -⟩
    rw [genPrimorial_succ] at hp_dvd
    obtain ⟨k, hk, hpk⟩ :=
      ((Nat.prime_iff.mp hp_prime).dvd_finsetProd_iff _).mp hp_dvd
    have hkx : k - 1 ≤ x - 1 := Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).2 1
    have hle : Nat.nth Nat.Prime (k - 1) ≤ Nat.nth Nat.Prime (x - 1) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hkx
    have hdvd_last :
        genPrimorial (m + 1) (Nat.nth Nat.Prime (k - 1)) ∣
          genPrimorial (m + 1) (Nat.nth Nat.Prime (x - 1)) :=
      genPrimorial_succ_dvd_of_le m hle
    exact hp_prime.mem_primeFactors (hpk.trans hdvd_last) hlast_ne
  · refine Nat.primeFactors_mono ?_ hprod_ne
    rw [genPrimorial_succ]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hx, le_rfl⟩)

end GenPrimorial

section FactorCounts

/-- The number of distinct prime factors $\alpha_{\mathfrak{p}}^{(n)}(x)$ of the $n$-th degree
generalized primorial $\mathfrak{p}^{(n)}(x)$. -/
noncomputable def genPrimorialDistinctFactors (n x : ℕ) : ℕ :=
  ArithmeticFunction.cardDistinctFactors (genPrimorial n x)

/-- The total number of prime divisors $\beta_{\mathfrak{p}}^{(n)}(x)$ (counted with multiplicity)
of the $n$-th degree generalized primorial $\mathfrak{p}^{(n)}(x)$. -/
noncomputable def genPrimorialTotalFactors (n x : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors (genPrimorial n x)

/-- Defining formula for `genPrimorialDistinctFactors`. -/
theorem genPrimorialDistinctFactors_def (n x : ℕ) :
    genPrimorialDistinctFactors n x =
      ArithmeticFunction.cardDistinctFactors (genPrimorial n x) := rfl

/-- Defining formula for `genPrimorialTotalFactors`. -/
theorem genPrimorialTotalFactors_def (n x : ℕ) :
    genPrimorialTotalFactors n x = ArithmeticFunction.cardFactors (genPrimorial n x) := rfl

@[simp, grind =]
theorem genPrimorialDistinctFactors_one (x : ℕ) : genPrimorialDistinctFactors 1 x = x := by
  rw [genPrimorialDistinctFactors_def, genPrimorial_one, cardDistinctFactors_nthPrimorial]

@[simp, grind =]
theorem genPrimorialTotalFactors_one (x : ℕ) : genPrimorialTotalFactors 1 x = x := by
  rw [genPrimorialTotalFactors_def, genPrimorial_one, cardFactors_nthPrimorial]

private lemma two_dvd_genPrimorial : ∀ {n x : ℕ}, 1 ≤ n → 1 ≤ x → 2 ∣ genPrimorial n x
  | 0, _, hn, _ => by omega
  | 1, x, _, hx => by
    rw [genPrimorial_one, nthPrimorial_def]
    simpa using Finset.dvd_prod_of_mem (fun k ↦ Nat.nth Nat.Prime (k - 1))
      (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩)
  | n + 2, x, _, hx => by
    rw [genPrimorial_succ]
    refine dvd_trans (two_dvd_genPrimorial (n := n + 1) (by omega)
      (Nat.prime_nth_prime 0).one_le) ?_
    simpa using Finset.dvd_prod_of_mem
      (fun k ↦ genPrimorial (n + 1) (Nat.nth Nat.Prime (k - 1)))
      (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩)

/-- For `1 ≤ n` and `1 ≤ x`, `genPrimorial n x` has at least one distinct prime factor. -/
theorem genPrimorialDistinctFactors_pos {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    1 ≤ genPrimorialDistinctFactors n x := by
  have h2dvd : 2 ∣ genPrimorial n x := two_dvd_genPrimorial hn hx
  have hpos : 0 < genPrimorial n x := genPrimorial_pos hx
  have hlt : 1 < genPrimorial n x := lt_of_lt_of_le (by omega) (Nat.le_of_dvd hpos h2dvd)
  rw [genPrimorialDistinctFactors_def]
  exact ArithmeticFunction.cardDistinctFactors_pos.mpr hlt

/-- Degree-reduction identity for distinct prime factors of the generalized primorial:
$\alpha_{\mathfrak{p}}^{(n+1)}(x) = \alpha_{\mathfrak{p}}^{(n)}(P_x)$ for `1 ≤ n` and
`1 ≤ x`. -/
theorem genPrimorialDistinctFactors_succ {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    genPrimorialDistinctFactors (n + 1) x =
      genPrimorialDistinctFactors n (Nat.nth Nat.Prime (x - 1)) := by
  rw [genPrimorialDistinctFactors_def, genPrimorialDistinctFactors_def,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    primeFactors_genPrimorial_succ hn hx]

/-- Boundary counterexample at `n = 0`, `x = 2`: `genPrimorialDistinctFactors 1 2 = 2` whereas
`genPrimorialDistinctFactors 0 (Nat.nth Nat.Prime (2 - 1)) = 1`. -/
theorem genPrimorialDistinctFactors_one_two_ne_zero :
    genPrimorialDistinctFactors 1 2 ≠
      genPrimorialDistinctFactors 0 (Nat.nth Nat.Prime (2 - 1)) := by
  rw [genPrimorialDistinctFactors_one, genPrimorialDistinctFactors_def, genPrimorial_zero]
  simp [ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]

private theorem genPrimorialDistinctFactors_add_two (m : ℕ) :
    ∀ {x : ℕ}, 1 ≤ x →
      genPrimorialDistinctFactors (m + 2) x =
        Nat.nth Nat.Prime (genPrimorialDistinctFactors (m + 1) x - 1) := by
  induction m with
  | zero =>
    intro x hx
    rw [zero_add, genPrimorialDistinctFactors_succ le_rfl hx,
      genPrimorialDistinctFactors_one, genPrimorialDistinctFactors_one]
  | succ m ih =>
    intro x hx
    rw [genPrimorialDistinctFactors_succ (by omega) hx,
      ih (Nat.prime_nth_prime (x - 1)).one_le,
      ← genPrimorialDistinctFactors_succ (by omega) hx]

/-- Recursive prime-index formula for $\alpha_{\mathfrak{p}}^{(n)}(x)$ when `2 ≤ n` and
`1 ≤ x`: `genPrimorialDistinctFactors n x` is the `genPrimorialDistinctFactors (n - 1) x`-th
prime. -/
theorem genPrimorialDistinctFactors_eq_nth_prime_pred {n x : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x) :
    genPrimorialDistinctFactors n x =
      Nat.nth Nat.Prime (genPrimorialDistinctFactors (n - 1) x - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa using genPrimorialDistinctFactors_add_two m hx

/-- Iterated prime-index tower formula for $\alpha_{\mathfrak{p}}^{(n)}(x)$ when `1 ≤ n` and
`1 ≤ x`: `genPrimorialDistinctFactors n x` equals `(n - 1)`-fold iteration of
`k ↦ Nat.nth Nat.Prime (k - 1)` applied to `x`. -/
theorem genPrimorialDistinctFactors_eq_iterate_nth_prime {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) :
    genPrimorialDistinctFactors n x =
      ((fun k ↦ Nat.nth Nat.Prime (k - 1))^[n - 1]) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply',
      genPrimorialDistinctFactors_eq_nth_prime_pred (by omega) hx]
    simpa [Nat.add_sub_cancel] using congrArg (fun t ↦ Nat.nth Nat.Prime (t - 1)) (ih (by omega))

/-- Complete additivity of `ArithmeticFunction.cardFactors` (`Ω`) over arbitrary finite products of
positive natural numbers. -/
theorem cardFactors_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := Nat.ne_of_gt (hf a (Finset.mem_insert_self a s))
    have hs_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ Nat.ne_of_gt (hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul ha_ne hs_ne,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Complete additivity of `ArithmeticFunction.cardFactors` (`Ω`) over finite products indexed by
`Finset.Icc 1 n` with positive factors. -/
theorem cardFactors_prod_Icc (n : ℕ) (x : ℕ → ℕ) (hx : ∀ i ∈ Finset.Icc 1 n, 1 ≤ x i) :
    ArithmeticFunction.cardFactors (∏ i ∈ Finset.Icc 1 n, x i) =
      ∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.cardFactors (x i) :=
  cardFactors_prod (Finset.Icc 1 n) x hx

/-- Sum recurrence for the total number of prime divisors of `genPrimorial (n + 1) x`. -/
theorem genPrimorialTotalFactors_succ (n x : ℕ) :
    genPrimorialTotalFactors (n + 1) x =
      ∑ k ∈ Finset.Icc 1 x, genPrimorialTotalFactors n (Nat.nth Nat.Prime (k - 1)) := by
  rw [genPrimorialTotalFactors_def, genPrimorial_succ]
  simp_rw [genPrimorialTotalFactors_def]
  exact cardFactors_prod_Icc x (fun k ↦ genPrimorial n (Nat.nth Nat.Prime (k - 1)))
    fun k _ ↦ genPrimorial_pos (Nat.prime_nth_prime (k - 1)).one_le

/-- Sum recurrence for $\beta_{\mathfrak{p}}^{(n)}(x)$ for all `1 ≤ n` and `x : ℕ`. -/
theorem genPrimorialTotalFactors_eq_sum {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    genPrimorialTotalFactors n x =
      ∑ k ∈ Finset.Icc 1 x, genPrimorialTotalFactors (n - 1) (Nat.nth Nat.Prime (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using genPrimorialTotalFactors_succ m x

end FactorCounts

section Benchmarks

/-- Benchmark value `nthPrimorial 2 = 6`. -/
theorem nthPrimorial_two : nthPrimorial 2 = 6 := by
  rw [nthPrimorial_succ, nthPrimorial_one, Nat.nth_prime_one_eq_three]

/-- Benchmark value `nthPrimorial 3 = 30`. -/
theorem nthPrimorial_three : nthPrimorial 3 = 30 := by
  rw [nthPrimorial_succ, nthPrimorial_two, Nat.nth_prime_two_eq_five]

/-- Benchmark value `nthPrimorial 5 = 2310`. -/
theorem nthPrimorial_five : nthPrimorial 5 = 2310 := by
  rw [nthPrimorial_succ, nthPrimorial_succ, nthPrimorial_three,
    Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

/-- Benchmark value `genPrimorial 2 3 = 415800`. -/
theorem genPrimorial_two_three : genPrimorial 2 3 = 415800 := by
  rw [genPrimorial_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.prod_singleton]
  simp [nthPrimorial_two, nthPrimorial_three, nthPrimorial_five]

/-- Benchmark value `genPrimorialDistinctFactors 3 3 = 11`. -/
theorem genPrimorialDistinctFactors_three_three : genPrimorialDistinctFactors 3 3 = 11 := by
  rw [genPrimorialDistinctFactors_eq_iterate_nth_prime (by omega) (by omega)]
  simp

/-- Benchmark value `genPrimorialTotalFactors 2 3 = 10`. -/
theorem genPrimorialTotalFactors_two_three : genPrimorialTotalFactors 2 3 = 10 := by
  rw [genPrimorialTotalFactors_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton]
  simp

end Benchmarks

end Papers.arxiv_2012_00882
