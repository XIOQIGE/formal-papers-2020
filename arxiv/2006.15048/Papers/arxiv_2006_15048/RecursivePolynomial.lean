module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "Arbitrary positive
   powers of semicirculant and r-circulant matrices", arXiv:2006.15048 (v1),
   https://arxiv.org/abs/2006.15048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Recursive Polynomial Sequences and Bell-Type Multinomial Coefficients

Formalization of Section 2 (along with the partition-tuple notation of Section 1) of
Mohammed Moucouf, *Arbitrary positive powers of semicirculant and r-circulant matrices*,
`arXiv:2006.15048v1`.

Over an arbitrary commutative ring `R` with identity, this module develops:
- the partition-tuple index sets `Δ(m, q, p)` (`deltaSet`) and `Δ(m, p)` (`deltaDiag`), their
  vanishing and support-truncation properties, and the truncation equivalence (`deltaSetSuccEquiv`,
  `sum_deltaSet_succ_eq_sum_deltaDiag`);
- the multinomial double sequence `L(i, p)` (`bellPolyCoeff`), its boundary and diagonal values,
  the univariate polynomial power expansion (`coeff_pow_sum_X_mul`,
  `pow_sum_X_mul_eq_sum_bellPolyCoeff`, `pow_sum_X_mul_eq_sum_bellPolyCoeff_trunc`), and the
  recurrence relation (`bellPolyCoeff_succ_succ`, `bellPolyCoeff_succ_succ'`);
- the shift operator `∇` (`shiftOp`) on `MvPolynomial ℕ R` and the explicit multinomial formula for
  recursive polynomial sequences (`recPoly`, `recPoly_eq_sum`) and general `R`-module sequences
  (`recModuleSeq`, `recModuleSeq_eq_sum`).

## Main declarations

- `deltaSet`, `deltaSet_def`, `mem_deltaSet`, `deltaDiag`, `deltaDiag_def`, `mem_deltaDiag`,
  `deltaSet_eq_empty_of_lt`, `deltaDiag_eq_empty_of_lt`, `eq_zero_of_sub_lt_of_mem_deltaSet`,
  `eq_zero_of_le_of_mem_deltaSet`, `deltaSetEquivDeltaDiag`, `deltaSetSuccEquiv`,
  `sum_deltaSet_eq_sum_deltaDiag`, `sum_deltaSet_succ_eq_sum_deltaDiag`:
  partition-tuple index sets and support-truncation equivalences.
- `bellPolyCoeff`, `bellPolyCoeff_def`, `bellPolyCoeff_zero_zero`, `bellPolyCoeff_zero_succ`,
  `bellPolyCoeff_succ_zero`, `bellPolyCoeff_one`, `bellPolyCoeff_self`,
  `bellPolyCoeff_eq_zero_of_lt`, `coeff_pow_sum_X_mul`, `pow_sum_X_mul_eq_sum_bellPolyCoeff`,
  `pow_sum_X_mul_eq_sum_bellPolyCoeff_trunc`, `bellPolyCoeff_succ_succ`,
  `bellPolyCoeff_succ_succ'`:
  Bell-type multinomial double sequence, polynomial power bridge, and triangular recurrence.
- `shiftOp`, `shiftOp_def`, `shiftOp_X`, `eval_shiftOp`:
  variable-shift algebra endomorphism on `MvPolynomial ℕ R`.
- `recModuleSeq`, `recModuleSeq_zero`, `recModuleSeq_succ`, `recModuleSeq_succ_eq_sum_Icc`,
  `recModuleSeq_eq_sum`, `recPoly`, `recPoly_zero`, `recPoly_succ`, `recPoly_succ_eq_sum_Icc`,
  `recPoly_eq_sum`, `recPoly_one`, `recPoly_two`:
  recursive sequences in an `R`-module and in `MvPolynomial ℕ R` and their explicit multinomial
  formulas.
- `exists_counterexample_deltaSet_sub_le`, `exists_counterexample_pow_sum_X_mul_untruncated`:
  counterexamples witnessing the index and truncation bounds in the proof of Lemma 2.2.

## Source correspondence

- `main.tex` (`arXiv:2006.15048v1`):
  - Section 1 (lines 180–190): `Δ(m, q, p)` (`deltaSet`) and `Δ(m, p)` (`deltaDiag`).
  - Section 2 (lines 200–228): shift operator `∇` (`shiftOp`), recursive sequence `{a_m}`
    (Eq. (2.1), `recPoly` / `recModuleSeq`), and Theorem 2.1 (Eq. (2.2),
    `recPoly_eq_sum` / `recModuleSeq_eq_sum`).
  - Section 2 (lines 231–233, 288–297): multinomial double sequence `L(i, p)` (`bellPolyCoeff`)
    and Lemma 2.2 (unnumbered triangular recurrence, `bellPolyCoeff_succ_succ`,
    `bellPolyCoeff_succ_succ'`).
  - Section 2 (lines 306–331, Eq. (2.6)): support truncation
    (`eq_zero_of_sub_lt_of_mem_deltaSet`, `eq_zero_of_le_of_mem_deltaSet`, `deltaSetSuccEquiv`,
    `sum_deltaSet_succ_eq_sum_deltaDiag`) and polynomial expansion bridge
    (`coeff_pow_sum_X_mul`, `pow_sum_X_mul_eq_sum_bellPolyCoeff`).

## Formalization notes

Two minor index/truncation discrepancies appear in the proof of Lemma 2.2 in
`main.tex` (`arXiv:2006.15048v1`, lines 308–310 and 327–331, 342);
neither affects the validity of Lemma 2.2 or Theorem 2.1:

1. In lines 308–310, subtracting `k_1 + ... + k_{m+1} = p` from
   `k_1 + 2 k_2 + ... + (m+1) k_{m+1} = q` gives coefficient `q - p` (not `q - p + 1`) on
   `k_{q-p+1}`, so `k_j = 0` holds for `j >= q - p + 2` (0-indexed `q - p < j.val`) rather than
   `j >= q - p + 1` (e.g., `(1, 1, 0) ∈ Δ(3, 3, 2)` has `k_2 = 1` at `j = 2 = 3 - 2 + 1`). The
   subsequent bound `k_j = 0` for `j >= q + 1` (0-indexed `q <= j.val`) and Eq. (2.6)
   remain valid.
2. In lines 327–331 and 342, identifying the `X^i`-coefficient of `(a_1 X + ... + a_n X^n)^p` with
   `L(i, p)` for `p <= i <= n p` requires `i <= n` (or `a_j = 0` for `j > n`): for `n = 2`,
   `p = 3`, and `a_j = 1` over `ℤ`, the `X^5`-coefficient of `(X + X^2)^3` is `3` whereas
   `L(5, 3) = 6`. Choosing `n >= m + 1` (or truncating `a` above `m + 1`) makes `i <= n` hold for
   all degrees `i <= m + 1` needed in Lemma 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2006_15048

/-! ### Partition-Tuple Index Sets `Δ(m, q, p)` and `Δ(m, p)` -/

/-- The finite set `Δ(m, q, p)` of `m`-tuples `k : Fin m → ℕ` satisfying
`∑ j : Fin m, k j = p` and `∑ j : Fin m, (j.val + 1) * k j = q`. -/
def deltaSet (m q p : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.finAntidiagonal m p).filter (fun k ↦ ∑ j : Fin m, (j.val + 1) * k j = q)

/-- Definitional unfolding of `deltaSet`. -/
lemma deltaSet_def (m q p : ℕ) :
    deltaSet m q p =
      (Finset.finAntidiagonal m p).filter (fun k ↦ ∑ j : Fin m, (j.val + 1) * k j = q) :=
  rfl

@[simp, grind =]
lemma mem_deltaSet {m q p : ℕ} {k : Fin m → ℕ} :
    k ∈ deltaSet m q p ↔
      (∑ j : Fin m, k j = p ∧ ∑ j : Fin m, (j.val + 1) * k j = q) := by
  simp [deltaSet]

/-- The diagonal partition-tuple set `Δ(m, p) = Δ(m, m, p)`. -/
def deltaDiag (m p : ℕ) : Finset (Fin m → ℕ) :=
  deltaSet m m p

/-- Definitional unfolding of `deltaDiag`. -/
lemma deltaDiag_def (m p : ℕ) : deltaDiag m p = deltaSet m m p :=
  rfl

@[simp, grind =]
lemma mem_deltaDiag {m p : ℕ} {k : Fin m → ℕ} :
    k ∈ deltaDiag m p ↔
      (∑ j : Fin m, k j = p ∧ ∑ j : Fin m, (j.val + 1) * k j = m) :=
  mem_deltaSet

/-- If `q < p`, then `Δ(m, q, p)` is empty because `∑ j, k j ≤ ∑ j, (j.val + 1) * k j`. -/
theorem deltaSet_eq_empty_of_lt {m q p : ℕ} (h : q < p) : deltaSet m q p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_deltaSet] at hk
  have hle : ∑ j : Fin m, k j ≤ ∑ j : Fin m, (j.val + 1) * k j :=
    Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (k j) (Nat.succ_pos j.val)
  omega

/-- If `i < p`, then `Δ(i, p)` is empty. -/
theorem deltaDiag_eq_empty_of_lt {i p : ℕ} (h : i < p) : deltaDiag i p = ∅ :=
  deltaSet_eq_empty_of_lt h

/-- Sharp coordinate vanishing on `Δ(m, q, p)`: every `k ∈ Δ(m, q, p)` satisfies `k j = 0`
for all `j : Fin m` with `q - p < j.val`. -/
theorem eq_zero_of_sub_lt_of_mem_deltaSet {m q p : ℕ} {k : Fin m → ℕ}
    (hk : k ∈ deltaSet m q p) {j : Fin m} (hj : q - p < j.val) : k j = 0 := by
  rw [mem_deltaSet] at hk
  have hdecomp : ∑ i : Fin m, (i.val + 1) * k i =
      (∑ i : Fin m, i.val * k i) + ∑ i : Fin m, k i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsingle : j.val * k j ≤ ∑ i : Fin m, i.val * k i :=
    Finset.single_le_sum (f := fun i : Fin m ↦ i.val * k i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  by_contra hkj
  have hpos : 1 ≤ k j := Nat.pos_of_ne_zero hkj
  have hmul : j.val ≤ j.val * k j := Nat.le_mul_of_pos_right j.val hpos
  omega

/-- Tail coordinate vanishing on `Δ(m, q, p)`: every `k ∈ Δ(m, q, p)` satisfies `k j = 0`
for all `j : Fin m` with `q ≤ j.val`. -/
theorem eq_zero_of_le_of_mem_deltaSet {m q p : ℕ} {k : Fin m → ℕ}
    (hk : k ∈ deltaSet m q p) {j : Fin m} (hj : q ≤ j.val) : k j = 0 := by
  rw [mem_deltaSet] at hk
  have hsingle : (j.val + 1) * k j ≤ ∑ i : Fin m, (i.val + 1) * k i :=
    Finset.single_le_sum (f := fun i : Fin m ↦ (i.val + 1) * k i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  by_contra hkj
  have hpos : 1 ≤ k j := Nat.pos_of_ne_zero hkj
  have hmul : j.val + 1 ≤ (j.val + 1) * k j := Nat.le_mul_of_pos_right (j.val + 1) hpos
  omega

private lemma sum_fin_castLE {M : Type*} [AddCommMonoid M]
    {n q : ℕ} (hqn : q ≤ n) (f : Fin n → M) (hf : ∀ j : Fin n, q ≤ j.val → f j = 0) :
    ∑ j : Fin n, f j = ∑ j : Fin q, f (Fin.castLE hqn j) := by
  have hsub : Finset.univ.map ⟨Fin.castLE hqn, Fin.castLE_injective hqn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub fun j _ hj ↦ hf j (Nat.le_of_not_lt fun hlt ↦
    hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)),
    Finset.sum_map]
  rfl

private lemma prod_fin_castLE {M : Type*} [CommMonoid M]
    {n q : ℕ} (hqn : q ≤ n) (f : Fin n → M) (hf : ∀ j : Fin n, q ≤ j.val → f j = 1) :
    ∏ j : Fin n, f j = ∏ j : Fin q, f (Fin.castLE hqn j) := by
  have hsub : Finset.univ.map ⟨Fin.castLE hqn, Fin.castLE_injective hqn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub fun j _ hj ↦ hf j (Nat.le_of_not_lt fun hlt ↦
    hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)),
    Finset.prod_map]
  rfl

/-- Support-truncation equivalence `Δ(n, q, p) ≃ Δ(q, p)` whenever `q ≤ n`. -/
def deltaSetEquivDeltaDiag {n q p : ℕ} (hqn : q ≤ n) :
    deltaSet n q p ≃ deltaDiag q p where
  toFun k := ⟨fun j ↦ k.1 (Fin.castLE hqn j), by
    rw [mem_deltaDiag]
    have hk := mem_deltaSet.mp k.2
    have hzero : ∀ j : Fin n, q ≤ j.val → k.1 j = 0 :=
      fun j hj ↦ eq_zero_of_le_of_mem_deltaSet k.2 hj
    refine ⟨?_, ?_⟩
    · rw [← sum_fin_castLE hqn k.1 hzero, hk.1]
    · have hsum2 : ∑ j : Fin q, (j.val + 1) * k.1 (Fin.castLE hqn j) =
          ∑ j : Fin q, ((Fin.castLE hqn j).val + 1) * k.1 (Fin.castLE hqn j) := by
        simp [Fin.val_castLE]
      rw [hsum2, ← sum_fin_castLE hqn (fun j ↦ (j.val + 1) * k.1 j)
        fun j hj ↦ by simp [hzero j hj]]
      exact hk.2⟩
  invFun k := ⟨fun j ↦ if h : j.val < q then k.1 ⟨j.val, h⟩ else 0, by
    rw [mem_deltaSet]
    have hk := mem_deltaDiag.mp k.2
    refine ⟨?_, ?_⟩
    · rw [sum_fin_castLE hqn _ fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)]
      simpa [Fin.val_castLE, dite_eq_left] using hk.1
    · rw [sum_fin_castLE hqn _ fun j hj ↦ by simp [dite_eq_right (Nat.not_lt.mpr hj)]]
      simpa [Fin.val_castLE, dite_eq_left] using hk.2⟩
  left_inv k := by
    ext j
    simp only
    split_ifs with hj
    · rfl
    · exact (eq_zero_of_le_of_mem_deltaSet k.2 (Nat.not_lt.mp hj)).symm
  right_inv k := by
    ext j
    simp [j.isLt]

/-- Support-truncation equivalence `Δ(m + 1, q, p) ≃ Δ(q, p)` whenever `q ≤ m`. -/
def deltaSetSuccEquiv {m q p : ℕ} (hqm : q ≤ m) :
    deltaSet (m + 1) q p ≃ deltaDiag q p :=
  deltaSetEquivDeltaDiag (hqm.trans (Nat.le_succ m))

/-- Reindexing a sum over `Δ(n, q, p)` to a sum over `Δ(q, p)` by zero-padding coordinates
above `q` when `q ≤ n`. -/
theorem sum_deltaSet_eq_sum_deltaDiag {M : Type*} [AddCommMonoid M]
    (n q p : ℕ) (hqn : q ≤ n) (f : (Fin n → ℕ) → M) :
    ∑ k ∈ deltaSet n q p, f k =
      ∑ k ∈ deltaDiag q p, f (fun j ↦ if h : j.val < q then k ⟨j.val, h⟩ else 0) := by
  rw [← Finset.sum_coe_sort (deltaSet n q p), ← Finset.sum_coe_sort (deltaDiag q p)]
  refine (Fintype.sum_equiv (deltaSetEquivDeltaDiag hqn).symm _ _ fun k ↦ ?_).symm
  rfl

/-- Reindexing a sum over `Δ(m + 1, q, p)` to a sum over `Δ(q, p)` by zero-padding coordinates
above `q` when `q ≤ m`. -/
theorem sum_deltaSet_succ_eq_sum_deltaDiag {M : Type*} [AddCommMonoid M]
    (m q p : ℕ) (hqm : q ≤ m) (f : (Fin (m + 1) → ℕ) → M) :
    ∑ k ∈ deltaSet (m + 1) q p, f k =
      ∑ k ∈ deltaDiag q p, f (fun j ↦ if h : j.val < q then k ⟨j.val, h⟩ else 0) :=
  sum_deltaSet_eq_sum_deltaDiag (m + 1) q p (hqm.trans (Nat.le_succ m)) f

/-! ### Bell-Type Multinomial Double Sequence `L(i, p)` -/

section BellPolyCoeff

variable {R : Type*} [CommRing R]

/-- The Bell-type multinomial double sequence
`L(i, p) = ∑ k ∈ Δ(i, p), multinomial(univ, k) * ∏ j : Fin i, a (j.val + 1) ^ k j`. -/
def bellPolyCoeff (a : ℕ → R) (i p : ℕ) : R :=
  ∑ k ∈ deltaDiag i p,
    (Nat.multinomial Finset.univ k : R) * ∏ j : Fin i, a (j.val + 1) ^ k j

/-- Definitional unfolding of `bellPolyCoeff`. -/
lemma bellPolyCoeff_def (a : ℕ → R) (i p : ℕ) :
    bellPolyCoeff a i p =
      ∑ k ∈ deltaDiag i p,
        (Nat.multinomial Finset.univ k : R) * ∏ j : Fin i, a (j.val + 1) ^ k j :=
  rfl

@[simp]
lemma bellPolyCoeff_zero_zero (a : ℕ → R) : bellPolyCoeff a 0 0 = 1 := by
  have h0 : deltaDiag 0 0 = {0} := by
    ext k
    simp [Subsingleton.elim k 0]
  simp [bellPolyCoeff, h0]

@[simp]
lemma bellPolyCoeff_zero_succ (a : ℕ → R) (p : ℕ) : bellPolyCoeff a 0 (p + 1) = 0 := by
  simp [bellPolyCoeff, deltaDiag_eq_empty_of_lt (Nat.succ_pos p)]

@[simp]
lemma bellPolyCoeff_succ_zero (a : ℕ → R) (m : ℕ) : bellPolyCoeff a (m + 1) 0 = 0 := by
  have hempty : deltaDiag (m + 1) 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_deltaDiag] at hk
    have hk0 : ∀ j : Fin (m + 1), k j = 0 := by
      intro j
      exact Nat.eq_zero_of_le_zero
        (hk.1 ▸ Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have hsum : ∑ j : Fin (m + 1), (j.val + 1) * k j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hk0 j]
    omega
  simp [bellPolyCoeff, hempty]

@[simp]
lemma bellPolyCoeff_one (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) : bellPolyCoeff a m 1 = a m := by
  let m₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hdiag : deltaDiag m 1 = {Pi.single m₀ 1} := by
    ext k
    rw [Finset.mem_singleton, mem_deltaDiag]
    constructor
    · rintro ⟨hk1, hk2⟩
      have hcomp : ∑ i : Fin m, (m - (i.val + 1)) * k i + ∑ i : Fin m, (i.val + 1) * k i =
          ∑ i : Fin m, m * k i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_mul, Nat.sub_add_cancel i.isLt]
      rw [hk2, ← Finset.mul_sum, hk1, mul_one] at hcomp
      have hzero_mul : ∑ i : Fin m, (m - (i.val + 1)) * k i = 0 := by omega
      have hne : ∀ i : Fin m, i ≠ m₀ → k i = 0 := by
        intro i hi
        have hterm : (m - (i.val + 1)) * k i = 0 :=
          Nat.eq_zero_of_le_zero
            (hzero_mul ▸ Finset.single_le_sum (f := fun j : Fin m ↦ (m - (j.val + 1)) * k j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        have hpos : 0 < m - (i.val + 1) := by
          have : i.val ≠ m - 1 := fun hval ↦ hi (Fin.ext hval)
          omega
        exact (Nat.mul_eq_zero.mp hterm).resolve_left (Nat.ne_of_gt hpos)
      have hm₀ : k m₀ = 1 := by
        rw [← hk1, Finset.sum_eq_single m₀ (fun i _ hi ↦ hne i hi) (by simp)]
      ext i
      by_cases hi : i = m₀
      · subst hi
        simp [hm₀]
      · simp [hi, hne i hi]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp
      · rw [Finset.sum_eq_single m₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp only [Pi.single_eq_same, mul_one, m₀]
        exact Nat.sub_add_cancel hm
  rw [bellPolyCoeff, hdiag, Finset.sum_singleton, Nat.multinomial_single, Nat.cast_one, one_mul]
  rw [Finset.prod_eq_single m₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp only [Pi.single_eq_same, pow_one, m₀, Nat.sub_add_cancel hm]

/-- Diagonal evaluation `L(m, m) = a_1 ^ m`. -/
theorem bellPolyCoeff_self (a : ℕ → R) (m : ℕ) : bellPolyCoeff a m m = a 1 ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    let z : Fin (n + 1) := 0
    have hdiag : deltaDiag (n + 1) (n + 1) = {Pi.single z (n + 1)} := by
      ext k
      rw [Finset.mem_singleton, mem_deltaDiag]
      constructor
      · intro hk
        have hkmem : k ∈ deltaDiag (n + 1) (n + 1) := mem_deltaDiag.mpr hk
        have hne : ∀ i : Fin (n + 1), i ≠ z → k i = 0 := by
          intro i hi
          have hpos : 0 < i.val := Nat.pos_of_ne_zero fun hval ↦ hi (Fin.ext hval)
          exact eq_zero_of_sub_lt_of_mem_deltaSet hkmem (by simpa using hpos)
        have hz : k z = n + 1 := by
          rw [← hk.1, Finset.sum_eq_single z (fun i _ hi ↦ hne i hi) (by simp)]
        ext i
        by_cases hi : i = z
        · subst hi
          simp [hz]
        · simp [hi, hne i hi]
      · rintro rfl
        refine ⟨by simp, ?_⟩
        rw [Finset.sum_eq_single z (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp [z]
    rw [bellPolyCoeff, hdiag, Finset.sum_singleton, Nat.multinomial_single, Nat.cast_one, one_mul]
    rw [Finset.prod_eq_single z (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp [z]

/-- Vanishing of `L(i, p)` when `i < p`. -/
theorem bellPolyCoeff_eq_zero_of_lt (a : ℕ → R) {i p : ℕ} (h : i < p) :
    bellPolyCoeff a i p = 0 := by
  simp [bellPolyCoeff, deltaDiag_eq_empty_of_lt h]

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j : Fin n, f (j.val + 1) := by
  refine (Finset.sum_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_ ?_).symm
  · intro j _
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_pos j.val, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hb.1⟩
  · intro _ _
    rfl

private lemma coeff_pow_sum_X_mul_aux (a : ℕ → R) (n p i : ℕ) :
    ((∑ j ∈ Finset.Icc 1 n, Polynomial.C (a j) * Polynomial.X ^ j) ^ p).coeff i =
      ∑ k ∈ deltaSet n i p,
        (Nat.multinomial Finset.univ k : R) * ∏ j : Fin n, a (j.val + 1) ^ k j := by
  rw [sum_Icc_one_eq_sum_fin]
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ
    (fun j : Fin n ↦ Polynomial.C (a (j.val + 1)) * Polynomial.X ^ (j.val + 1)) p]
  have hterm : ∀ k : Fin n → ℕ,
      (Nat.multinomial Finset.univ k : Polynomial R) *
          ∏ j : Fin n, (Polynomial.C (a (j.val + 1)) * Polynomial.X ^ (j.val + 1)) ^ k j =
        Polynomial.C ((Nat.multinomial Finset.univ k : R) * ∏ j : Fin n, a (j.val + 1) ^ k j) *
          Polynomial.X ^ (∑ j : Fin n, (j.val + 1) * k j) := by
    intro k
    have hprod : ∏ j : Fin n, (Polynomial.C (a (j.val + 1)) * Polynomial.X ^ (j.val + 1)) ^ k j =
        Polynomial.C (∏ j : Fin n, a (j.val + 1) ^ k j) *
          Polynomial.X ^ (∑ j : Fin n, (j.val + 1) * k j) := by
      simp_rw [mul_pow, ← Polynomial.C_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul]
  simp_rw [hterm, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [Finset.mem_piAntidiag, mem_deltaSet, eq_comm]

private lemma multinomial_mul_prod_extendZero (a : ℕ → R) {n m : ℕ} (hnm : n ≤ m)
    (k : Fin n → ℕ) :
    let kext : Fin m → ℕ := fun j ↦ if h : j.val < n then k ⟨j.val, h⟩ else 0
    (Nat.multinomial Finset.univ kext : R) * ∏ j : Fin m, a (j.val + 1) ^ kext j =
      (Nat.multinomial Finset.univ k : R) * ∏ j : Fin n, a (j.val + 1) ^ k j := by
  intro kext
  have hzero : ∀ j : Fin m, n ≤ j.val → kext j = 0 :=
    fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)
  have hcast : ∀ j : Fin n, kext (Fin.castLE hnm j) = k j :=
    fun j ↦ dite_eq_left j.isLt
  have hmult : Nat.multinomial Finset.univ kext = Nat.multinomial Finset.univ k := by
    simp only [Nat.multinomial]
    rw [sum_fin_castLE hnm kext hzero,
      prod_fin_castLE hnm (fun j ↦ Nat.factorial (kext j))
        fun j hj ↦ by simp [hzero j hj]]
    simp_rw [hcast]
  have hprod : ∏ j : Fin m, a (j.val + 1) ^ kext j = ∏ j : Fin n, a (j.val + 1) ^ k j := by
    rw [prod_fin_castLE hnm (fun j ↦ a (j.val + 1) ^ kext j)
      fun j hj ↦ by simp [hzero j hj]]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.val_castLE, hcast j]
  rw [hmult, hprod]

private lemma sum_deltaSet_eq_bellPolyCoeff_of_le (a : ℕ → R) {n i : ℕ} (p : ℕ) (hin : i ≤ n) :
    ∑ k ∈ deltaSet n i p,
        (Nat.multinomial Finset.univ k : R) * ∏ j : Fin n, a (j.val + 1) ^ k j =
      bellPolyCoeff a i p := by
  rw [bellPolyCoeff, sum_deltaSet_eq_sum_deltaDiag n i p hin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact multinomial_mul_prod_extendZero a hin k

private lemma sum_deltaSet_eq_of_le_of_eq_zero (a : ℕ → R) {n m : ℕ} (hnm : n ≤ m) (i p : ℕ)
    (ha : ∀ j, n < j → a j = 0) :
    ∑ k ∈ deltaSet m i p,
        (Nat.multinomial Finset.univ k : R) * ∏ j : Fin m, a (j.val + 1) ^ k j =
      ∑ k ∈ deltaSet n i p,
        (Nat.multinomial Finset.univ k : R) * ∏ j : Fin n, a (j.val + 1) ^ k j := by
  classical
  let P : (Fin m → ℕ) → Prop := fun k ↦ ∀ j : Fin m, n ≤ j.val → k j = 0
  rw [← Finset.sum_filter_add_sum_filter_not (deltaSet m i p) P]
  have hzero : ∑ k ∈ (deltaSet m i p).filter (fun k ↦ ¬ P k),
      (Nat.multinomial Finset.univ k : R) * ∏ j : Fin m, a (j.val + 1) ^ k j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hnot : ¬ ∀ j : Fin m, n ≤ j.val → k j = 0 := hk.2
    push Not at hnot
    obtain ⟨j₀, hj₀, hkj₀⟩ := hnot
    have haj₀ : a (j₀.val + 1) = 0 := ha (j₀.val + 1) (Nat.lt_succ_of_le hj₀)
    have hpow : a (j₀.val + 1) ^ k j₀ = 0 := by rw [haj₀, zero_pow hkj₀]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hpow, mul_zero]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun (k : Fin n → ℕ) _ (j : Fin m) ↦
      if h : j.val < n then k ⟨j.val, h⟩ else 0) ?_ ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_filter]
    refine ⟨?_, fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)⟩
    rw [mem_deltaSet] at hk ⊢
    refine ⟨?_, ?_⟩
    · rw [sum_fin_castLE hnm _ fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)]
      simpa [Fin.val_castLE, dite_eq_left] using hk.1
    · rw [sum_fin_castLE hnm _ fun j hj ↦ by simp [dite_eq_right (Nat.not_lt.mpr hj)]]
      simpa [Fin.val_castLE, dite_eq_left] using hk.2
  · intro k₁ _ k₂ _ h
    ext j
    have := congr_fun h (Fin.castLE hnm j)
    simpa [j.isLt] using this
  · intro k' hk'
    rw [Finset.mem_filter] at hk'
    refine ⟨fun j ↦ k' (Fin.castLE hnm j), ?_, ?_⟩
    · rw [mem_deltaSet]
      have hk'mem := mem_deltaSet.mp hk'.1
      refine ⟨?_, ?_⟩
      · rw [← sum_fin_castLE hnm k' hk'.2, hk'mem.1]
      · have hsum2 : ∑ j : Fin n, (j.val + 1) * k' (Fin.castLE hnm j) =
            ∑ j : Fin n, ((Fin.castLE hnm j).val + 1) * k' (Fin.castLE hnm j) := by
          simp [Fin.val_castLE]
        rw [hsum2, ← sum_fin_castLE hnm (fun j ↦ (j.val + 1) * k' j)
          fun j hj ↦ by simp [hk'.2 j hj]]
        exact hk'mem.2
    · ext j
      simp only
      split_ifs with hj
      · rfl
      · exact (hk'.2 j (Nat.not_lt.mp hj)).symm
  · intro k _
    exact (multinomial_mul_prod_extendZero a hnm k).symm

/-- Coefficient extraction for `(∑ j ∈ Icc 1 n, C (a j) * X ^ j) ^ p` at any degree `i ≤ n`. -/
theorem coeff_pow_sum_X_mul (a : ℕ → R) {n i : ℕ} (p : ℕ) (hin : i ≤ n) :
    ((∑ j ∈ Finset.Icc 1 n, Polynomial.C (a j) * Polynomial.X ^ j) ^ p).coeff i =
      bellPolyCoeff a i p := by
  rw [coeff_pow_sum_X_mul_aux, sum_deltaSet_eq_bellPolyCoeff_of_le a p hin]

/-- Univariate polynomial expansion `(∑ j ∈ Icc 1 n, C (a j) * X ^ j) ^ p =
∑ i ∈ Icc p (n * p), C (L(i, p)) * X ^ i` when `a j = 0` for all `j > n`. -/
theorem pow_sum_X_mul_eq_sum_bellPolyCoeff (a : ℕ → R) (n p : ℕ)
    (ha : ∀ j, n < j → a j = 0) :
    (∑ j ∈ Finset.Icc 1 n, Polynomial.C (a j) * Polynomial.X ^ j) ^ p =
      ∑ i ∈ Finset.Icc p (n * p), Polynomial.C (bellPolyCoeff a i p) * Polynomial.X ^ i := by
  ext i
  rw [coeff_pow_sum_X_mul_aux, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ Finset.Icc p (n * p)
  · rw [Finset.sum_eq_single i (fun b _ hb ↦ ite_eq_right hb.symm) (fun hni ↦ absurd hi hni),
      ite_eq_left rfl]
    rw [← sum_deltaSet_eq_bellPolyCoeff_of_le a p (le_max_right n i),
      sum_deltaSet_eq_of_le_of_eq_zero a (le_max_left n i) i p ha]
  · have hsum_zero : ∑ x ∈ Finset.Icc p (n * p),
        (if i = x then bellPolyCoeff a x p else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right ?_
      rintro rfl
      exact hi hx
    rw [hsum_zero]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hip | hnp
    · rw [deltaSet_eq_empty_of_lt hip, Finset.sum_empty]
    · have hempty : deltaSet n i p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rw [mem_deltaSet] at hk
        have hle : ∑ j : Fin n, (j.val + 1) * k j ≤ ∑ j : Fin n, n * k j :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (k j) j.isLt
        rw [← Finset.mul_sum, hk.1] at hle
        omega
      rw [hempty, Finset.sum_empty]

/-- Unconditional univariate polynomial expansion using the truncated coefficient sequence
`fun j ↦ if j ≤ n then a j else 0`. -/
theorem pow_sum_X_mul_eq_sum_bellPolyCoeff_trunc (a : ℕ → R) (n p : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, Polynomial.C (a j) * Polynomial.X ^ j) ^ p =
      ∑ i ∈ Finset.Icc p (n * p),
        Polynomial.C (bellPolyCoeff (fun j ↦ if j ≤ n then a j else 0) i p) *
          Polynomial.X ^ i := by
  have hpoly : ∑ j ∈ Finset.Icc 1 n, Polynomial.C (a j) * Polynomial.X ^ j =
      ∑ j ∈ Finset.Icc 1 n, Polynomial.C (if j ≤ n then a j else 0) * Polynomial.X ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_left hj.2]
  rw [hpoly]
  exact pow_sum_X_mul_eq_sum_bellPolyCoeff (fun j ↦ if j ≤ n then a j else 0) n p
    fun j hj ↦ ite_eq_right (Nat.not_le.mpr hj)

/-- Triangular recurrence for the Bell-type multinomial double sequence:
`L(m + 1, p + 1) = ∑ i ∈ Icc 1 (m - p + 1), L(m - i + 1, p) * a i` for `1 ≤ p ≤ m`. -/
theorem bellPolyCoeff_succ_succ (a : ℕ → R) {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    bellPolyCoeff a (m + 1) (p + 1) =
      ∑ i ∈ Finset.Icc 1 (m - p + 1), bellPolyCoeff a (m - i + 1) p * a i := by
  let Q : Polynomial R := ∑ j ∈ Finset.Icc 1 (m + 1), Polynomial.C (a j) * Polynomial.X ^ j
  have hQ : ∀ y, Q.coeff y = if 1 ≤ y ∧ y ≤ m + 1 then a y else 0 := by
    intro y
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hy
    · rw [Finset.sum_eq_single y (fun b _ hb ↦ ite_eq_right hb.symm)
        (fun hny ↦ absurd (Finset.mem_Icc.mpr hy) hny), ite_eq_left rfl]
    · refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right ?_
      rintro rfl
      exact hy (Finset.mem_Icc.mp hb)
  rw [← coeff_pow_sum_X_mul a (p + 1) (le_refl (m + 1))]
  change (Q ^ (p + 1)).coeff (m + 1) = _
  rw [pow_succ, Polynomial.coeff_mul]
  let P : ℕ × ℕ → Prop := fun xy ↦ 1 ≤ xy.2 ∧ xy.2 ≤ m - p + 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (m + 1)) P]
  have hzero : ∑ xy ∈ (Finset.antidiagonal (m + 1)).filter (fun xy ↦ ¬ P xy),
      (Q ^ p).coeff xy.1 * Q.coeff xy.2 = 0 := by
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hxy
    rcases hxy with ⟨hadd, hnP⟩
    simp only [P, not_and_or, not_le] at hnP
    rcases hnP with hv0 | hvm
    · have hvz : xy.2 = 0 := Nat.lt_one_iff.mp hv0
      rw [hvz, hQ 0]
      simp
    · by_cases hvm1 : xy.2 ≤ m + 1
      · have hup : xy.1 < p := by omega
        have hu_le : xy.1 ≤ m + 1 := by omega
        rw [coeff_pow_sum_X_mul a p hu_le, bellPolyCoeff_eq_zero_of_lt a hup, zero_mul]
      · rw [hQ xy.2, ite_eq_right (fun h ↦ hvm1 h.2), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun xy _ ↦ xy.2) ?_ ?_ ?_ ?_
  · intro xy hxy
    rw [Finset.mem_filter] at hxy
    exact Finset.mem_Icc.mpr hxy.2
  · intro xy₁ hxy₁ xy₂ hxy₂ h
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hxy₁ hxy₂
    ext
    · omega
    · exact h
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(m - i + 1, i), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, hi⟩, rfl⟩
    omega
  · intro xy hxy
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hxy
    rcases hxy with ⟨hadd, hP⟩
    have h1 : xy.1 = m - xy.2 + 1 := by omega
    have h2 : xy.1 ≤ m + 1 := by omega
    have h3 : 1 ≤ xy.2 ∧ xy.2 ≤ m + 1 := ⟨hP.1, by omega⟩
    rw [coeff_pow_sum_X_mul a p h2, h1, hQ xy.2, ite_eq_left h3]

/-- Reindexed triangular recurrence for `L(m + 1, p + 1)`:
`L(m + 1, p + 1) = ∑ i ∈ Icc p m, L(i, p) * a (m - i + 1)` for `1 ≤ p ≤ m`. -/
theorem bellPolyCoeff_succ_succ' (a : ℕ → R) {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    bellPolyCoeff a (m + 1) (p + 1) =
      ∑ i ∈ Finset.Icc p m, bellPolyCoeff a i p * a (m - i + 1) := by
  rw [bellPolyCoeff_succ_succ a hp hpm]
  refine Finset.sum_bij (fun i _ ↦ m - i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨m - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hsub : m - (m - i + 1) + 1 = i := by omega
    rw [hsub]

end BellPolyCoeff

/-! ### Shift Operator `∇`, Recursive Sequences, and Explicit Multinomial Formula -/

section RecursiveSequence

/-- The variable-shift `R`-algebra endomorphism `∇ : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R`
sending `X m` to `X (m + 1)`. -/
noncomputable def shiftOp (R : Type*) [CommRing R] :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval (fun m ↦ MvPolynomial.X (m + 1))

/-- Definitional unfolding of `shiftOp`. -/
lemma shiftOp_def (R : Type*) [CommRing R] :
    shiftOp R = MvPolynomial.aeval (fun m ↦ MvPolynomial.X (m + 1)) :=
  rfl

@[simp]
lemma shiftOp_X (R : Type*) [CommRing R] (m : ℕ) :
    shiftOp R (MvPolynomial.X m) = MvPolynomial.X (m + 1) :=
  MvPolynomial.aeval_X _ m

variable {R : Type*} [CommRing R]

/-- Evaluation of `shiftOp R f` at `x : ℕ → R` shifts the evaluation sequence to
`fun m ↦ x (m + 1)`. -/
theorem eval_shiftOp (x : ℕ → R) (f : MvPolynomial ℕ R) :
    MvPolynomial.eval x (shiftOp R f) = MvPolynomial.eval (fun m ↦ x (m + 1)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

/-- Recursive sequence in an `R`-module `M` driven by an `R`-linear shift `nabla : M →ₗ[R] M`
and coefficient sequence `a : ℕ → R`, starting at `x₀ : M`. -/
def recModuleSeq {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ → R) (nabla : M →ₗ[R] M) (x₀ : M) : ℕ → M
  | 0 => x₀
  | m + 1 => ∑ i ∈ Finset.range (m + 1),
      (a (i + 1) * a 0 ^ i) • nabla (recModuleSeq a nabla x₀ (m - i))

@[simp]
lemma recModuleSeq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ → R) (nabla : M →ₗ[R] M) (x₀ : M) :
    recModuleSeq a nabla x₀ 0 = x₀ :=
  recModuleSeq.eq_1 a nabla x₀

/-- One-step recurrence unfolding of `recModuleSeq` at `m + 1`. -/
lemma recModuleSeq_succ {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ → R) (nabla : M →ₗ[R] M) (x₀ : M) (m : ℕ) :
    recModuleSeq a nabla x₀ (m + 1) =
      ∑ i ∈ Finset.range (m + 1),
        (a (i + 1) * a 0 ^ i) • nabla (recModuleSeq a nabla x₀ (m - i)) :=
  recModuleSeq.eq_2 a nabla x₀ m

/-- Reindexed recurrence for `recModuleSeq` separating the `p = 0` term from `p ∈ Icc 1 m`. -/
theorem recModuleSeq_succ_eq_sum_Icc {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ → R) (nabla : M →ₗ[R] M) (x₀ : M) (m : ℕ) :
    recModuleSeq a nabla x₀ (m + 1) =
      (a (m + 1) * a 0 ^ m) • nabla x₀ +
        ∑ p ∈ Finset.Icc 1 m,
          (a 0 ^ (m - p) * a (m - p + 1)) • nabla (recModuleSeq a nabla x₀ p) := by
  rw [recModuleSeq_succ, Finset.sum_range_succ, Nat.sub_self, recModuleSeq_zero, add_comm]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro p hp
    rw [Finset.mem_Icc] at hp
    exact ⟨m - p, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have h1 : m - (m - i) = i := by omega
    have h2 : m - (m - i) + 1 = i + 1 := by omega
    rw [h2, h1, mul_comm (a (i + 1)) (a 0 ^ i)]

private lemma sum_Icc_triangular_swap {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → ℕ → M) :
    ∑ p ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 p, f p i =
      ∑ i ∈ Finset.Icc 1 m, ∑ p ∈ Finset.Icc i m, f p i := by
  have h1 : ∀ p ∈ Finset.Icc 1 m,
      ∑ i ∈ Finset.Icc 1 p, f p i = ∑ i ∈ Finset.Icc 1 m, if i ≤ p then f p i else 0 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Explicit multinomial formula for `recModuleSeq`:
for any sequence `x : ℕ → M` with `∀ n, nabla (x n) = x (n + 1)` and any `m ≥ 1`,
`recModuleSeq a nabla (x 0) m = ∑ p ∈ Icc 1 m, (a 0 ^ (m - p) * L(m, p)) • x p`. -/
theorem recModuleSeq_eq_sum {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ → R) (nabla : M →ₗ[R] M) (x : ℕ → M) (hx : ∀ n, nabla (x n) = x (n + 1))
    {m : ℕ} (hm : 1 ≤ m) :
    recModuleSeq a nabla (x 0) m =
      ∑ p ∈ Finset.Icc 1 m, (a 0 ^ (m - p) * bellPolyCoeff a m p) • x p := by
  let Q : ℕ → M := fun n ↦
    if n = 0 then x 0 else ∑ p ∈ Finset.Icc 1 n, (a 0 ^ (n - p) * bellPolyCoeff a n p) • x p
  have hQ : ∀ n, recModuleSeq a nabla (x 0) n = Q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [Q]
      | succ k =>
        rw [recModuleSeq_succ_eq_sum_Icc]
        have hterm0 : (a (k + 1) * a 0 ^ k) • nabla (x 0) =
            (a 0 ^ (k + 1 - 1) * bellPolyCoeff a (k + 1) 1) • x 1 := by
          rw [hx 0, Nat.add_sub_cancel, bellPolyCoeff_one a (Nat.succ_pos k), mul_comm]
        have hdouble :
            ∑ p ∈ Finset.Icc 1 k,
              (a 0 ^ (k - p) * a (k - p + 1)) • nabla (recModuleSeq a nabla (x 0) p) =
            ∑ p ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 p,
              (a 0 ^ (k - i) * (bellPolyCoeff a p i * a (k - p + 1))) • x (i + 1) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_Icc] at hp
          rw [ih p (Nat.lt_succ_of_le hp.2)]
          simp only [Q, Nat.ne_of_gt hp.1, ↓reduceIte, map_sum, map_smul, hx, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [smul_smul]
          congr 1
          have hexp : k - p + (p - i) = k - i := by omega
          calc
            (a 0 ^ (k - p) * a (k - p + 1)) * (a 0 ^ (p - i) * bellPolyCoeff a p i)
              = (a 0 ^ (k - p) * a 0 ^ (p - i)) *
                  (bellPolyCoeff a p i * a (k - p + 1)) := by ring
            _ = a 0 ^ (k - i) * (bellPolyCoeff a p i * a (k - p + 1)) := by
              rw [← pow_add, hexp]
        rw [hterm0, hdouble, sum_Icc_triangular_swap]
        have hreidx :
            ∑ i ∈ Finset.Icc 1 k,
              ∑ p ∈ Finset.Icc i k,
                (a 0 ^ (k - i) * (bellPolyCoeff a p i * a (k - p + 1))) • x (i + 1) =
            ∑ q ∈ Finset.Icc 2 (k + 1),
              (a 0 ^ (k + 1 - q) * bellPolyCoeff a (k + 1) q) • x q := by
          have hinner : ∀ i ∈ Finset.Icc 1 k,
              ∑ p ∈ Finset.Icc i k,
                (a 0 ^ (k - i) * (bellPolyCoeff a p i * a (k - p + 1))) • x (i + 1) =
              (a 0 ^ (k - i) * bellPolyCoeff a (k + 1) (i + 1)) • x (i + 1) := by
            intro i hi
            rw [Finset.mem_Icc] at hi
            rw [← Finset.sum_smul, ← Finset.mul_sum,
              ← bellPolyCoeff_succ_succ' a hi.1 hi.2]
          rw [Finset.sum_congr rfl hinner]
          refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi ⊢
            omega
          · intro i₁ _ i₂ _ h
            exact Nat.succ.inj h
          · intro q hq
            rw [Finset.mem_Icc] at hq
            exact ⟨q - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩
          · intro i hi
            rw [Finset.mem_Icc] at hi
            have hexp : k - i = k + 1 - (i + 1) := by omega
            rw [hexp]
        rw [hreidx]
        have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
          ext q
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by
          simp only [Finset.mem_Icc]
          omega
        simp only [Q, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [hsplit, Finset.sum_insert hnotmem]
  rw [hQ m]
  simp [Q, Nat.ne_of_gt hm]

/-- The recursive polynomial sequence `{a_m}_{m ≥ 0}` in `MvPolynomial ℕ R` defined by
`a_0 = X_0` and `a_{m+1} = ∑ i ∈ range (m + 1), (a (i + 1) * a 0 ^ i) • ∇(a_{m-i})`. -/
noncomputable def recPoly (a : ℕ → R) : ℕ → MvPolynomial ℕ R :=
  recModuleSeq a (shiftOp R).toLinearMap (MvPolynomial.X 0)

@[simp]
lemma recPoly_zero (a : ℕ → R) : recPoly a 0 = MvPolynomial.X 0 :=
  recModuleSeq_zero a (shiftOp R).toLinearMap (MvPolynomial.X 0)

/-- One-step recurrence unfolding of `recPoly` at `m + 1`. -/
lemma recPoly_succ (a : ℕ → R) (m : ℕ) :
    recPoly a (m + 1) =
      ∑ i ∈ Finset.range (m + 1),
        (a (i + 1) * a 0 ^ i) • shiftOp R (recPoly a (m - i)) :=
  recModuleSeq_succ a (shiftOp R).toLinearMap (MvPolynomial.X 0) m

/-- Reindexed recurrence for `recPoly` separating the `X_1` term from `p ∈ Icc 1 m`. -/
theorem recPoly_succ_eq_sum_Icc (a : ℕ → R) (m : ℕ) :
    recPoly a (m + 1) =
      (a (m + 1) * a 0 ^ m) • MvPolynomial.X 1 +
        ∑ p ∈ Finset.Icc 1 m,
          (a 0 ^ (m - p) * a (m - p + 1)) • shiftOp R (recPoly a p) := by
  have h := recModuleSeq_succ_eq_sum_Icc a (shiftOp R).toLinearMap (MvPolynomial.X 0) m
  simpa [recPoly, shiftOp_X] using h

/-- Explicit multinomial formula for the recursive polynomial sequence:
for all `m ≥ 1`, `recPoly a m = ∑ p ∈ Icc 1 m, (a 0 ^ (m - p) * L(m, p)) • X p`. -/
theorem recPoly_eq_sum (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    recPoly a m =
      ∑ p ∈ Finset.Icc 1 m, (a 0 ^ (m - p) * bellPolyCoeff a m p) • MvPolynomial.X p :=
  recModuleSeq_eq_sum a (shiftOp R).toLinearMap MvPolynomial.X (shiftOp_X R) hm

/-- Explicit evaluation `recPoly a 1 = a 1 • X 1`. -/
theorem recPoly_one (a : ℕ → R) : recPoly a 1 = a 1 • MvPolynomial.X 1 := by
  rw [recPoly_eq_sum a le_rfl, Finset.Icc_self, Finset.sum_singleton]
  simp

/-- Explicit evaluation `recPoly a 2 = (a 0 * a 2) • X 1 + a 1 ^ 2 • X 2`. -/
theorem recPoly_two (a : ℕ → R) :
    recPoly a 2 = (a 0 * a 2) • MvPolynomial.X 1 + a 1 ^ 2 • MvPolynomial.X 2 := by
  rw [recPoly_eq_sum a (by decide)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [bellPolyCoeff_self]

end RecursiveSequence

/-! ### Counterexamples for Proof Remarks in Lemma 2.2 -/

/-- Counterexample showing that `k ∈ Δ(m + 1, q, p)` does not imply `k j = 0` at `j.val = q - p`
(1-indexed `j = q - p + 1`): for `m = 2`, `q = 3`, `p = 2`, the tuple `(1, 1, 0) ∈ Δ(3, 3, 2)`
has `k 1 = 1 ≠ 0` while `q - p = 1 ≤ 1`. -/
theorem exists_counterexample_deltaSet_sub_le :
    ∃ (k : Fin 3 → ℕ) (j : Fin 3), k ∈ deltaSet 3 3 2 ∧ 3 - 2 ≤ j.val ∧ k j ≠ 0 := by
  refine ⟨![1, 1, 0], ⟨1, by decide⟩, ?_, by decide, by decide⟩
  rw [mem_deltaSet]
  refine ⟨?_, ?_⟩ <;> decide

/-- Counterexample showing that `(∑ j ∈ Icc 1 n, C (a j) * X ^ j) ^ p =
∑ i ∈ Icc p (n * p), C (L(i, p)) * X ^ i` fails without truncating `a` above `n`:
for `n = 2`, `p = 3`, and `a = fun _ ↦ (1 : ℤ)`, the `X^5`-coefficient of `(X + X^2)^3` is `3`,
whereas `L(5, 3) = 6`. -/
theorem exists_counterexample_pow_sum_X_mul_untruncated :
    let a : ℕ → ℤ := fun _ ↦ 1
    ((∑ j ∈ Finset.Icc 1 2, Polynomial.C (a j) * Polynomial.X ^ j) ^ 3).coeff 5 ≠
      (∑ i ∈ Finset.Icc 3 (2 * 3),
        Polynomial.C (bellPolyCoeff a i 3) * Polynomial.X ^ i).coeff 5 := by
  intro a
  have h1 : ((∑ j ∈ Finset.Icc 1 2, Polynomial.C (a j) * Polynomial.X ^ j) ^ 3).coeff 5 = 3 := by
    have hsum : ∑ j ∈ Finset.Icc 1 2, Polynomial.C (a j) * Polynomial.X ^ j =
        Polynomial.X + Polynomial.X ^ 2 := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp [a]
    rw [hsum]
    have hexp : (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ 3 =
        Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      ring
    rw [hexp]
    simp [Polynomial.coeff_X_pow]
  have h2 : (∑ i ∈ Finset.Icc 3 (2 * 3),
      Polynomial.C (bellPolyCoeff a i 3) * Polynomial.X ^ i).coeff 5 = 6 := by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 5 (fun b _ hb ↦ ite_eq_right hb.symm) (by decide), ite_eq_left rfl]
    have hdiag : deltaDiag 5 3 = {![1, 2, 0, 0, 0], ![2, 0, 1, 0, 0]} := by
      decide
    rw [bellPolyCoeff, hdiag, Finset.sum_pair (by decide)]
    have hm1 : Nat.multinomial Finset.univ (![1, 2, 0, 0, 0] : Fin 5 → ℕ) = 3 := by decide
    have hm2 : Nat.multinomial Finset.univ (![2, 0, 1, 0, 0] : Fin 5 → ℕ) = 3 := by decide
    simp only [a, one_pow, Finset.prod_const_one, mul_one, hm1, hm2]
    norm_num
  rw [h1, h2]
  decide

end Papers.arxiv_2006_15048
