module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiland Schmale, "A nice involution for
   multivariable polynomial rings", arXiv:2011.14921, https://arxiv.org/abs/2011.14921. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2011_14921.ToeplitzMatrix

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Recursive Relations for Principal Toeplitz Minors and Variables

This module proves the first-column determinant expansion for banded Toeplitz matrices and the
mutual recursive formulas relating the principal minors `m_k` and variables `x_k`, formalized in
standard Lean axioms.

## Main declarations

- `det_firstColToeplitzMat`: determinant expansion for `firstColToeplitzMat x a k` (`1 ≤ k`).
- `det_updateCol_toeplitzMat_zero`: determinant of `toeplitzMat x k` with column `0` replaced.
- `det_toeplitzMat_eq_sum`: recursive formula for `(toeplitzMat x k).det` over any `[CommRing A]`.
- `seq_eq_sum_det_toeplitzMat`: inverse recursion for `x k` assuming `x 0 = 1`.
- `det_firstColMatrix`, `det_updateCol_toeplitzMatrix_zero`, `minorPoly_eq_sum`, `varSeq_eq_sum`:
  specializations to `MvPolynomial (Fin n) R`.
- `minorPoly_zero_ne_sum_Icc_zero`, `varSeq_zero_ne_sum_Icc_zero`,
  `exists_seq_ne_sum_of_zero_ne_one`: sharpness witnesses for `1 ≤ k` and `x 0 = 1`.

## Source correspondence

Corresponds to the recursive relations for `m_k` and `x_k` and their inductive first-column
determinant proof in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14921

section ScalarRecursions

/-- First-column determinant expansion for `firstColToeplitzMat x a k` when `1 ≤ k`, proved by
induction on `k` via Laplace expansion along row `0`. -/
theorem det_firstColToeplitzMat {A : Type*} [CommRing A] (x a : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    (firstColToeplitzMat x a k).det =
      ∑ i ∈ Finset.Icc 1 k, (-1 : A) ^ (i - 1) * a i * (toeplitzMat x (k - i)).det := by
  obtain ⟨m, hk'⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hk'
  suffices h : ∀ (n : ℕ) (b : ℕ → A),
      (firstColToeplitzMat x b (n + 1)).det =
        ∑ i ∈ Finset.Icc 1 (n + 1),
          (-1 : A) ^ (i - 1) * b i * (toeplitzMat x (n + 1 - i)).det from
    h m a
  intro n
  induction n with
  | zero =>
    intro b
    rw [det_firstColToeplitzMat_one, Finset.Icc_self, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro b
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 :
        (-1 : A) ^ ((0 : Fin (n + 2)) : ℕ) * firstColToeplitzMat x b (n + 2) 0 0 *
          ((firstColToeplitzMat x b (n + 2)).submatrix Fin.succ (Fin.succAbove 0)).det =
          b 1 * (toeplitzMat x (n + 1)).det := by
      rw [Fin.val_zero, pow_zero, one_mul, firstColToeplitzMat_apply_zero_zero,
        submatrix_firstColToeplitzMat_succ_zero]
    have h1 :
        (-1 : A) ^ (((0 : Fin (n + 1)).succ : Fin (n + 2)) : ℕ) *
          firstColToeplitzMat x b (n + 2) 0 (0 : Fin (n + 1)).succ *
          ((firstColToeplitzMat x b (n + 2)).submatrix
            Fin.succ ((0 : Fin (n + 1)).succ).succAbove).det =
          -(firstColToeplitzMat x (fun r ↦ b (r + 1)) (n + 1)).det := by
      have hs0 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := Fin.ext (by simp)
      rw [hs0, Fin.val_one, pow_one, firstColToeplitzMat_apply_zero_one,
        submatrix_firstColToeplitzMat_succ_one]
      ring
    have hrest :
        (∑ j : Fin n,
          (-1 : A) ^ (((j.succ : Fin (n + 1)).succ : Fin (n + 2)) : ℕ) *
            firstColToeplitzMat x b (n + 2) 0 j.succ.succ *
            ((firstColToeplitzMat x b (n + 2)).submatrix
              Fin.succ j.succ.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : 2 ≤ ((j.succ.succ : Fin (n + 2)) : ℕ) := by simp
      rw [firstColToeplitzMat_apply_zero_of_two_le x b j.succ.succ hj, mul_zero, zero_mul]
    have hrhs :
        (∑ i ∈ Finset.Icc 1 (n + 1 + 1),
          (-1 : A) ^ (i - 1) * b i * (toeplitzMat x (n + 1 + 1 - i)).det) =
          b 1 * (toeplitzMat x (n + 1)).det +
            ∑ i ∈ Finset.Ico (1 + 1) (n + 1 + 1 + 1),
              (-1 : A) ^ (i - 1) * b i * (toeplitzMat x (n + 1 + 1 - i)).det := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    rw [h0, h1, hrest, add_zero, ih (fun r ↦ b (r + 1)), hrhs, add_right_inj]
    rw [← Finset.sum_Ico_add' _ 1 (n + 1 + 1) 1, ← Finset.Ico_add_one_right_eq_Icc]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hi1 : 1 ≤ i := hi.1
    have hsub1 : i + 1 - 1 = (i - 1) + 1 := by omega
    have hsub2 : n + 1 + 1 - (i + 1) = n + 1 - i := by omega
    rw [hsub1, hsub2, pow_succ]
    ring

/-- Determinant of `toeplitzMat x k` with column `0` replaced by `b : Fin k → A` for `0 < k`. -/
theorem det_updateCol_toeplitzMat_zero {A : Type*} [CommRing A] (x : ℕ → A)
    {k : ℕ} (hk : 0 < k) (b : Fin k → A) :
    ((toeplitzMat x k).updateCol ⟨0, hk⟩ b).det =
      ∑ i : Fin k, (-1 : A) ^ (i : ℕ) * b i * (toeplitzMat x (k - 1 - (i : ℕ))).det := by
  let a : ℕ → A := fun r ↦ if h : 1 ≤ r ∧ r ≤ k then b ⟨r - 1, by omega⟩ else 0
  rw [updateCol_toeplitzMat_zero x hk b]
  change (firstColToeplitzMat x a k).det = _
  rw [det_firstColToeplitzMat x a hk]
  refine (Finset.sum_bij (fun (i : Fin k) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
    refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    have hrange : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ k := ⟨by omega, i.isLt⟩
    have ha : a ((i : ℕ) + 1) = b i := by
      dsimp only [a]
      split_ifs
      rfl
    rw [ha, Nat.add_sub_cancel, Nat.sub_add_eq, Nat.sub_right_comm]

/-- Recursive formula for `(toeplitzMat x k).det` in terms of smaller principal determinants
when `1 ≤ k`. -/
theorem det_toeplitzMat_eq_sum {A : Type*} [CommRing A] (x : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    (toeplitzMat x k).det =
      ∑ i ∈ Finset.Icc 1 k, (-1 : A) ^ (i - 1) * x i * (toeplitzMat x (k - i)).det := by
  rw [← firstColToeplitzMat_self, det_firstColToeplitzMat x x hk]

/-- Inverse recursion expressing `x k` in terms of principal Toeplitz determinants when `x 0 = 1`
and `1 ≤ k`. -/
theorem seq_eq_sum_det_toeplitzMat {A : Type*} [CommRing A] {x : ℕ → A}
    (hx0 : x 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    x k = ∑ i ∈ Finset.Icc 1 k, (-1 : A) ^ (i - 1) * (toeplitzMat x i).det * x (k - i) := by
  have hdet := det_toeplitzMat_eq_sum x hk
  obtain ⟨m, hk'⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hk'
  rw [Finset.sum_Icc_succ_top (by omega)] at hdet
  rw [Nat.sub_self, det_toeplitzMat_zero, mul_one] at hdet
  have hlead :
      (-1 : A) ^ (m + 1 - 1) * x (m + 1) =
        (toeplitzMat x (m + 1)).det -
          ∑ i ∈ Finset.Icc 1 m,
            (-1 : A) ^ (i - 1) * x i * (toeplitzMat x (m + 1 - i)).det := by
    rw [hdet]
    ring
  have hsq : (-1 : A) ^ m * (-1 : A) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hsolve :
      x (m + 1) =
        (-1 : A) ^ m * (toeplitzMat x (m + 1)).det * x 0 +
          ∑ i ∈ Finset.Icc 1 m,
            (-1 : A) ^ (m + i) * x i * (toeplitzMat x (m + 1 - i)).det := by
    have hmul := congrArg (fun t ↦ (-1 : A) ^ m * t) hlead
    rw [Nat.add_sub_cancel, ← mul_assoc, hsq, one_mul] at hmul
    rw [hmul, hx0, mul_one, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hi.1
    have hexp : m + i = m + (i - 1) + 1 := by omega
    rw [hexp, pow_succ, pow_add]
    ring
  rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Nat.sub_self]
  rw [hsolve, add_comm ((-1 : A) ^ m * (toeplitzMat x (m + 1)).det * x 0)]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have hrefl := Finset.sum_Ico_reflect
    (fun j ↦ (-1 : A) ^ (j - 1) * (toeplitzMat x j).det * x (m + 1 - j)) 1
    (by omega : m + 1 ≤ m + 1 + 1)
  rw [show m + 1 + 1 - (m + 1) = 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega] at hrefl
  rw [← hrefl]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hi1 : 1 ≤ i := hi.1
  have him : i ≤ m := by omega
  have hsub : m + 1 - (m + 1 - i) = i := by omega
  have hpow : (-1 : A) ^ (m + i) = (-1 : A) ^ (m + 1 - i - 1) := by
    have heq : m + i = (m + 1 - i - 1) + 2 * i := by omega
    rw [heq, pow_add, pow_mul]
    simp
  rw [hsub, hpow]
  ring

end ScalarRecursions

section PolynomialRecursions

/-- First-column determinant expansion over `MvPolynomial (Fin n) R` when `1 ≤ k`. -/
theorem det_firstColMatrix {n : ℕ} {R : Type*} [CommRing R]
    (a : ℕ → MvPolynomial (Fin n) R) {k : ℕ} (hk : 1 ≤ k) :
    (firstColMatrix n R a k).det =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1) * a i * minorPoly n R (k - i) := by
  rw [firstColMatrix_def, det_firstColToeplitzMat (varSeq n R) a hk]
  simp_rw [minorPoly_def, toeplitzMatrix_def]

/-- Determinant of `toeplitzMatrix n R k` with column `0` replaced by `b` for `0 < k`. -/
theorem det_updateCol_toeplitzMatrix_zero {n : ℕ} {R : Type*} [CommRing R]
    {k : ℕ} (hk : 0 < k) (b : Fin k → MvPolynomial (Fin n) R) :
    ((toeplitzMatrix n R k).updateCol ⟨0, hk⟩ b).det =
      ∑ i : Fin k,
        (-1 : MvPolynomial (Fin n) R) ^ (i : ℕ) * b i * minorPoly n R (k - 1 - (i : ℕ)) := by
  rw [toeplitzMatrix_def, det_updateCol_toeplitzMat_zero (varSeq n R) hk b]
  simp_rw [minorPoly_def, toeplitzMatrix_def]

/-- Recursive formula expressing `minorPoly n R k` in terms of `varSeq` and lower-order minors
for `1 ≤ k`. -/
theorem minorPoly_eq_sum {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    minorPoly n R k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1) * varSeq n R i * minorPoly n R (k - i) := by
  rw [minorPoly_def, ← firstColMatrix_self, det_firstColMatrix (varSeq n R) hk]

/-- Inverse recursion expressing `varSeq n R k` in terms of `minorPoly` and lower-index
variables for `1 ≤ k`. -/
theorem varSeq_eq_sum {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    varSeq n R k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1) * minorPoly n R i * varSeq n R (k - i) := by
  rw [seq_eq_sum_det_toeplitzMat (varSeq_zero n R) hk]
  simp_rw [minorPoly_def, toeplitzMatrix_def]

end PolynomialRecursions

section SharpnessWitnesses

/-- The hypothesis `1 ≤ k` in `minorPoly_eq_sum` is sharp: at `k = 0`, the empty sum equals `0`
while `minorPoly n R 0 = 1`. -/
theorem minorPoly_zero_ne_sum_Icc_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    minorPoly n R 0 ≠
      ∑ i ∈ Finset.Icc 1 0,
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1) * varSeq n R i * minorPoly n R (0 - i) := by
  rw [minorPoly_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  exact one_ne_zero

/-- The hypothesis `1 ≤ k` in `varSeq_eq_sum` is sharp: at `k = 0`, the empty sum equals `0`
while `varSeq n R 0 = 1`. -/
theorem varSeq_zero_ne_sum_Icc_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    varSeq n R 0 ≠
      ∑ i ∈ Finset.Icc 1 0,
        (-1 : MvPolynomial (Fin n) R) ^ (i - 1) * minorPoly n R i * varSeq n R (0 - i) := by
  rw [varSeq_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  exact one_ne_zero

/-- The hypothesis `x 0 = 1` in `seq_eq_sum_det_toeplitzMat` is sharp. -/
theorem exists_seq_ne_sum_of_zero_ne_one :
    ∃ x : ℕ → ℤ,
      x 0 ≠ 1 ∧
      x 1 ≠ ∑ i ∈ Finset.Icc 1 1, (-1 : ℤ) ^ (i - 1) * (toeplitzMat x i).det * x (1 - i) := by
  refine ⟨fun _ ↦ 2, by decide, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton, det_toeplitzMat_one]
  decide

end SharpnessWitnesses

end Papers.arxiv_2011_14921
