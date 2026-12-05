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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Tactic.Ring

/-!
# Toeplitz Matrices and Principal Minors

This file sets up the Toeplitz matrices `T(k)`, modified first-column Toeplitz matrices, and
principal minors `m_k = \det(T(k))` over multivariable polynomial rings `MvPolynomial (Fin n) R`,
formalized under standard Lean axioms.

## Main declarations

- `toeplitzEntry`: entry rule `x_{i - j + 1}` with `x_0 = 1` and `x_d = 0` for `d ≤ -1`.
- `toeplitzMat`: general `k × k` Toeplitz matrix over arbitrary `[Zero A] [One A]` scalars.
- `firstColToeplitzMat`: `k × k` Toeplitz matrix with column `0` replaced by `a_1, ..., a_k`.
- `varSeq`: padded variable sequence `x_0 = 1`, `x_k` for `1 ≤ k ≤ n`, and `0` for `k > n` in
  `MvPolynomial (Fin n) R`.
- `toeplitzMatrix`, `firstColMatrix`: the paper's matrices `T(k)` and first-column variants over
  `MvPolynomial (Fin n) R`.
- `minorPoly`: principal minors `m_k = \det(T(k))`, together with low-order formulas `m_0..m_3`.

## Source correspondence

Corresponds to the introductory definitions of `T(k)` and `m_k` and the modified first-column
matrices in `main.tex`, including `m_0 = 1`, `m_1 = x_1`, and
`m_2 = x_1^2 - x_2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14921

section ScalarMatrices

/-- The `(i, j)`-entry rule for the banded Toeplitz matrix indexed by `d = i - j + 1`:
returns `0` for `d < 0`, `1` for `d = 0`, and `x d.toNat` for `d > 0`. -/
def toeplitzEntry {A : Type*} [Zero A] [One A] (x : ℕ → A) (d : ℤ) : A :=
  if d < 0 then 0 else if d = 0 then 1 else x d.toNat

/-- Definitional equation for `toeplitzEntry`. -/
theorem toeplitzEntry_def {A : Type*} [Zero A] [One A] (x : ℕ → A) (d : ℤ) :
    toeplitzEntry x d = if d < 0 then 0 else if d = 0 then 1 else x d.toNat :=
  rfl

/-- Entries with negative index difference `d < 0` vanish. -/
@[simp, grind =]
theorem toeplitzEntry_of_neg {A : Type*} [Zero A] [One A] (x : ℕ → A) {d : ℤ} (hd : d < 0) :
    toeplitzEntry x d = 0 := by
  simp [toeplitzEntry, hd]

/-- Entry at index difference `0` equals `1`. -/
@[simp, grind =]
theorem toeplitzEntry_zero {A : Type*} [Zero A] [One A] (x : ℕ → A) :
    toeplitzEntry x 0 = 1 := by
  simp [toeplitzEntry]

/-- Entries with positive index difference `0 < d` evaluate `x d.toNat`. -/
@[simp, grind =]
theorem toeplitzEntry_of_pos {A : Type*} [Zero A] [One A] (x : ℕ → A) {d : ℤ} (hd : 0 < d) :
    toeplitzEntry x d = x d.toNat := by
  have h1 : ¬ d < 0 := by omega
  have h2 : d ≠ 0 := by omega
  simp [toeplitzEntry, h1, h2]

/-- Entry at a non-negative integer `(k : ℤ)` equals `1` if `k = 0` and `x k` otherwise. -/
@[simp, grind =]
theorem toeplitzEntry_natCast {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    toeplitzEntry x (k : ℤ) = if k = 0 then 1 else x k := by
  cases k with
  | zero => simp
  | succ k =>
    have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
    rw [toeplitzEntry_of_pos x hk]
    simp

/-- Ring homomorphisms commute with `toeplitzEntry`. -/
theorem map_toeplitzEntry {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (x : ℕ → A) (d : ℤ) :
    f (toeplitzEntry x d) = toeplitzEntry (f ∘ x) d := by
  rw [toeplitzEntry_def, toeplitzEntry_def]
  split_ifs <;> simp

/-- The `k × k` Toeplitz matrix with `(i, j)` entry `toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1)`
in `0`-based `Fin k` indexing. -/
def toeplitzMat {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun i j : Fin k ↦ toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1)

/-- Definitional equation for `toeplitzMat`. -/
theorem toeplitzMat_def {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    toeplitzMat x k = Matrix.of fun i j : Fin k ↦ toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- Entry formula for `toeplitzMat`. -/
@[simp, grind =]
theorem toeplitzMat_apply {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) (i j : Fin k) :
    toeplitzMat x k i j = toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- Top-left entry of a nonempty `toeplitzMat` equals `x 1`. -/
theorem toeplitzMat_apply_zero_zero {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    toeplitzMat x (k + 1) 0 0 = x 1 := by
  rw [toeplitzMat_apply]
  have h0 : ((0 : Fin (k + 1)) : ℤ) - ((0 : Fin (k + 1)) : ℤ) + 1 = 1 := rfl
  rw [h0, toeplitzEntry_of_pos x (by decide)]
  rfl

/-- Superdiagonal entry `(0, 1)` of `toeplitzMat` for size `k + 2` equals `1`. -/
theorem toeplitzMat_apply_zero_one {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    toeplitzMat x (k + 2) 0 1 = 1 := by
  rw [toeplitzMat_apply]
  have h0 : ((0 : Fin (k + 2)) : ℤ) = 0 := rfl
  have h1 : ((1 : Fin (k + 2)) : ℤ) = 1 := by simp
  rw [h0, h1]
  simp

/-- Entries in row `0` at column `j ≥ 2` vanish in `toeplitzMat`. -/
theorem toeplitzMat_apply_zero_of_two_le {A : Type*} [Zero A] [One A] (x : ℕ → A)
    {k : ℕ} (j : Fin (k + 1)) (hj : 2 ≤ (j : ℕ)) :
    toeplitzMat x (k + 1) 0 j = 0 := by
  rw [toeplitzMat_apply]
  have hneg : ((0 : Fin (k + 1)) : ℤ) - (j : ℤ) + 1 < 0 := by
    change (0 : ℤ) - (j : ℤ) + 1 < 0
    omega
  exact toeplitzEntry_of_neg x hneg

/-- Leading principal submatrices of `toeplitzMat` are smaller `toeplitzMat`s. -/
@[simp, grind =]
theorem submatrix_castLE_toeplitzMat {A : Type*} [Zero A] [One A] (x : ℕ → A)
    {k m : ℕ} (h : k ≤ m) :
    (toeplitzMat x m).submatrix (Fin.castLE h) (Fin.castLE h) = toeplitzMat x k := by
  ext i j
  simp

/-- Entrywise application of a ring homomorphism to `toeplitzMat`. -/
@[simp, grind =]
theorem map_toeplitzMat {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (x : ℕ → A) (k : ℕ) :
    (toeplitzMat x k).map f = toeplitzMat (f ∘ x) k := by
  ext i j
  simp [map_toeplitzEntry]

/-- The `k × k` Toeplitz matrix whose first column is replaced by `a 1, ..., a k`. -/
def firstColToeplitzMat {A : Type*} [Zero A] [One A] (x a : ℕ → A) (k : ℕ) :
    Matrix (Fin k) (Fin k) A :=
  Matrix.of fun i j : Fin k ↦
    if (j : ℕ) = 0 then a ((i : ℕ) + 1) else toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1)

/-- Definitional equation for `firstColToeplitzMat`. -/
theorem firstColToeplitzMat_def {A : Type*} [Zero A] [One A] (x a : ℕ → A) (k : ℕ) :
    firstColToeplitzMat x a k = Matrix.of fun i j : Fin k ↦
      if (j : ℕ) = 0 then a ((i : ℕ) + 1) else toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- Entry formula for `firstColToeplitzMat`. -/
@[simp, grind =]
theorem firstColToeplitzMat_apply {A : Type*} [Zero A] [One A] (x a : ℕ → A) (k : ℕ)
    (i j : Fin k) :
    firstColToeplitzMat x a k i j =
      if (j : ℕ) = 0 then a ((i : ℕ) + 1) else toeplitzEntry x ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- Replacing the first column of `toeplitzMat x k` with `x` recovers `toeplitzMat x k`. -/
theorem firstColToeplitzMat_self {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    firstColToeplitzMat x x k = toeplitzMat x k := by
  ext i j
  simp only [firstColToeplitzMat_apply, toeplitzMat_apply]
  split_ifs with hj
  · have hpos : (0 : ℤ) < (i : ℤ) - (j : ℤ) + 1 := by omega
    rw [toeplitzEntry_of_pos x hpos]
    congr 1
    omega
  · rfl

/-- `firstColToeplitzMat` expressed via `Matrix.updateCol` on column `0`. -/
theorem firstColToeplitzMat_eq_updateCol {A : Type*} [Zero A] [One A] (x a : ℕ → A)
    {k : ℕ} (hk : 0 < k) :
    firstColToeplitzMat x a k =
      (toeplitzMat x k).updateCol ⟨0, hk⟩ (fun i ↦ a ((i : ℕ) + 1)) := by
  ext i j
  by_cases hj : j = ⟨0, hk⟩
  · subst hj
    simp [Matrix.updateCol_self]
  · have hj0 : (j : ℕ) ≠ 0 := by
      intro h0
      apply hj
      ext
      exact h0
    simp [Matrix.updateCol_ne hj, hj0]

/-- Updating column `0` of `toeplitzMat x k` by `b` produces a `firstColToeplitzMat`. -/
theorem updateCol_toeplitzMat_zero {A : Type*} [Zero A] [One A] (x : ℕ → A)
    {k : ℕ} (hk : 0 < k) (b : Fin k → A) :
    (toeplitzMat x k).updateCol ⟨0, hk⟩ b =
      firstColToeplitzMat x (fun r ↦ if h : 1 ≤ r ∧ r ≤ k then b ⟨r - 1, by omega⟩ else 0) k := by
  ext i j
  by_cases hj : j = ⟨0, hk⟩
  · subst hj
    have hrange : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ k := ⟨by omega, i.isLt⟩
    simp [Matrix.updateCol_self, hrange]
  · have hj0 : (j : ℕ) ≠ 0 := by
      intro h0
      apply hj
      ext
      exact h0
    simp [Matrix.updateCol_ne hj, hj0]

/-- Entrywise application of a ring homomorphism to `firstColToeplitzMat`. -/
@[simp, grind =]
theorem map_firstColToeplitzMat {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (x a : ℕ → A) (k : ℕ) :
    (firstColToeplitzMat x a k).map f = firstColToeplitzMat (f ∘ x) (f ∘ a) k := by
  ext i j
  simp only [Matrix.map_apply, firstColToeplitzMat_apply]
  split_ifs
  · rfl
  · exact map_toeplitzEntry f x _

/-- Deleting row `0` and column `0` from `firstColToeplitzMat x a (k + 1)` yields
`toeplitzMat x k`. -/
theorem submatrix_firstColToeplitzMat_succ_zero {A : Type*} [Zero A] [One A]
    (x a : ℕ → A) (k : ℕ) :
    (firstColToeplitzMat x a (k + 1)).submatrix Fin.succ (Fin.succAbove 0) = toeplitzMat x k := by
  ext i j
  rw [Matrix.submatrix_apply, Fin.succAbove_zero, firstColToeplitzMat_apply, toeplitzMat_apply]
  have hj : ((Fin.succ j : Fin (k + 1)) : ℕ) ≠ 0 := by simp
  rw [ite_eq_right hj]
  congr 1
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  omega

/-- Deleting row `0` and column `0` from `toeplitzMat x (k + 1)` yields `toeplitzMat x k`. -/
theorem submatrix_toeplitzMat_succ_zero {A : Type*} [Zero A] [One A] (x : ℕ → A) (k : ℕ) :
    (toeplitzMat x (k + 1)).submatrix Fin.succ (Fin.succAbove 0) = toeplitzMat x k := by
  rw [← firstColToeplitzMat_self, submatrix_firstColToeplitzMat_succ_zero]

/-- Deleting row `0` and column `1` from `firstColToeplitzMat x a (k + 2)` yields
`firstColToeplitzMat x (fun r ↦ a (r + 1)) (k + 1)`. -/
theorem submatrix_firstColToeplitzMat_succ_one {A : Type*} [Zero A] [One A]
    (x a : ℕ → A) (k : ℕ) :
    (firstColToeplitzMat x a (k + 2)).submatrix Fin.succ (Fin.succAbove 1) =
      firstColToeplitzMat x (fun r ↦ a (r + 1)) (k + 1) := by
  ext i j
  rw [Matrix.submatrix_apply, firstColToeplitzMat_apply, firstColToeplitzMat_apply]
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have hlt : (0 : Fin (k + 1)).castSucc < (1 : Fin (k + 2)) := by simp
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp [Nat.add_assoc]
  · have hle : (1 : Fin (k + 2)) ≤ j'.succ.castSucc := by
      simp [Fin.le_def]
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have h1 : ((j'.succ.succ : Fin (k + 2)) : ℕ) ≠ 0 := by simp
    have h2 : ((j'.succ : Fin (k + 1)) : ℕ) ≠ 0 := by simp
    rw [ite_eq_right h1, ite_eq_right h2]
    congr 1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega

/-- Top-left entry `(0, 0)` of `firstColToeplitzMat x a (k + 1)` equals `a 1`. -/
theorem firstColToeplitzMat_apply_zero_zero {A : Type*} [Zero A] [One A] (x a : ℕ → A) (k : ℕ) :
    firstColToeplitzMat x a (k + 1) 0 0 = a 1 := by
  simp

/-- Superdiagonal entry `(0, 1)` of `firstColToeplitzMat x a (k + 2)` equals `1`. -/
theorem firstColToeplitzMat_apply_zero_one {A : Type*} [Zero A] [One A] (x a : ℕ → A) (k : ℕ) :
    firstColToeplitzMat x a (k + 2) 0 1 = 1 := by
  rw [firstColToeplitzMat_apply]
  have hne : ((1 : Fin (k + 2)) : ℕ) ≠ 0 := by simp
  rw [ite_eq_right hne]
  have h0 : ((0 : Fin (k + 2)) : ℤ) = 0 := rfl
  have h1z : ((1 : Fin (k + 2)) : ℤ) = 1 := by simp
  rw [h0, h1z]
  simp

/-- Entries in row `0` at column `j ≥ 2` vanish in `firstColToeplitzMat`. -/
theorem firstColToeplitzMat_apply_zero_of_two_le {A : Type*} [Zero A] [One A] (x a : ℕ → A)
    {k : ℕ} (j : Fin (k + 1)) (hj : 2 ≤ (j : ℕ)) :
    firstColToeplitzMat x a (k + 1) 0 j = 0 := by
  rw [firstColToeplitzMat_apply]
  have hj0 : (j : ℕ) ≠ 0 := by omega
  rw [ite_eq_right hj0]
  have hneg : ((0 : Fin (k + 1)) : ℤ) - (j : ℤ) + 1 < 0 := by
    change (0 : ℤ) - (j : ℤ) + 1 < 0
    omega
  exact toeplitzEntry_of_neg x hneg

/-- Determinant of the `0 × 0` Toeplitz matrix is `1`. -/
theorem det_toeplitzMat_zero {A : Type*} [CommRing A] (x : ℕ → A) :
    (toeplitzMat x 0).det = 1 :=
  Matrix.det_fin_zero

/-- Determinant of the `1 × 1` Toeplitz matrix is `x 1`. -/
theorem det_toeplitzMat_one {A : Type*} [CommRing A] (x : ℕ → A) :
    (toeplitzMat x 1).det = x 1 := by
  rw [Matrix.det_fin_one, toeplitzMat_apply_zero_zero]

/-- Determinant of the `2 × 2` Toeplitz matrix is `x 1 ^ 2 - x 2`. -/
theorem det_toeplitzMat_two {A : Type*} [CommRing A] (x : ℕ → A) :
    (toeplitzMat x 2).det = x 1 ^ 2 - x 2 := by
  rw [Matrix.det_fin_two]
  simp only [toeplitzMat_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  have h00 : toeplitzEntry x ((0 : ℤ) - 0 + 1) = x 1 := by
    rw [show (0 : ℤ) - 0 + 1 = 1 from rfl, toeplitzEntry_of_pos x (by decide)]; rfl
  have h01 : toeplitzEntry x ((0 : ℤ) - 1 + 1) = 1 := by
    rw [show (0 : ℤ) - 1 + 1 = 0 from rfl, toeplitzEntry_zero]
  have h10 : toeplitzEntry x ((1 : ℤ) - 0 + 1) = x 2 := by
    rw [show (1 : ℤ) - 0 + 1 = 2 from rfl, toeplitzEntry_of_pos x (by decide)]; rfl
  have h11 : toeplitzEntry x ((1 : ℤ) - 1 + 1) = x 1 := by
    rw [show (1 : ℤ) - 1 + 1 = 1 from rfl, toeplitzEntry_of_pos x (by decide)]; rfl
  rw [h00, h01, h10, h11]
  ring

/-- Determinant of the `3 × 3` Toeplitz matrix is `x 1 ^ 3 - 2 * x 1 * x 2 + x 3`. -/
theorem det_toeplitzMat_three {A : Type*} [CommRing A] (x : ℕ → A) :
    (toeplitzMat x 3).det = x 1 ^ 3 - 2 * x 1 * x 2 + x 3 := by
  rw [Matrix.det_fin_three]
  simp only [toeplitzMat_apply]
  have hv0 : ((0 : Fin 3) : ℤ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℤ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℤ) = 2 := rfl
  rw [hv0, hv1, hv2]
  have hm1 : toeplitzEntry x (-1) = 0 := toeplitzEntry_of_neg x (by decide)
  have h1 : toeplitzEntry x 1 = x 1 := by
    rw [toeplitzEntry_of_pos x (by decide)]; rfl
  have h2 : toeplitzEntry x 2 = x 2 := by
    rw [toeplitzEntry_of_pos x (by decide)]; rfl
  have h3 : toeplitzEntry x 3 = x 3 := by
    rw [toeplitzEntry_of_pos x (by decide)]; rfl
  have h00 : (0 : ℤ) - 0 + 1 = 1 := rfl
  have h01 : (0 : ℤ) - 1 + 1 = 0 := rfl
  have h02 : (0 : ℤ) - 2 + 1 = -1 := rfl
  have h10 : (1 : ℤ) - 0 + 1 = 2 := rfl
  have h11 : (1 : ℤ) - 1 + 1 = 1 := rfl
  have h12 : (1 : ℤ) - 2 + 1 = 0 := rfl
  have h20 : (2 : ℤ) - 0 + 1 = 3 := rfl
  have h21 : (2 : ℤ) - 1 + 1 = 2 := rfl
  have h22 : (2 : ℤ) - 2 + 1 = 1 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  rw [toeplitzEntry_zero, hm1, h1, h2, h3]
  ring

/-- Determinant of the `1 × 1` modified first-column matrix is `a 1`. -/
theorem det_firstColToeplitzMat_one {A : Type*} [CommRing A] (x a : ℕ → A) :
    (firstColToeplitzMat x a 1).det = a 1 := by
  rw [Matrix.det_fin_one, firstColToeplitzMat_apply_zero_zero]

end ScalarMatrices

section PolynomialRing

/-- Padded variable sequence in `MvPolynomial (Fin n) R`: `1` at `k = 0`,
`MvPolynomial.X ⟨k - 1, _⟩` for `1 ≤ k ≤ n`, and `0` for `k > n`. -/
noncomputable def varSeq (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) : MvPolynomial (Fin n) R :=
  if h0 : k = 0 then 1
  else if hk : k ≤ n then MvPolynomial.X ⟨k - 1, by omega⟩
  else 0

/-- Definitional equation for `varSeq`. -/
theorem varSeq_def (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    varSeq n R k =
      if h0 : k = 0 then 1
      else if hk : k ≤ n then MvPolynomial.X ⟨k - 1, by omega⟩
      else 0 :=
  rfl

/-- At index `0`, `varSeq n R 0 = 1`. -/
@[simp, grind =]
theorem varSeq_zero (n : ℕ) (R : Type*) [CommSemiring R] :
    varSeq n R 0 = 1 := by
  simp [varSeq]

/-- At index `(i : ℕ) + 1` with `i : Fin n`, `varSeq n R ((i : ℕ) + 1) = MvPolynomial.X i`. -/
@[simp, grind =]
theorem varSeq_succ_fin {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    varSeq n R ((i : ℕ) + 1) = MvPolynomial.X i := by
  have hle : (i : ℕ) + 1 ≤ n := i.isLt
  simp [varSeq, hle]

/-- For `0 < k` and `k ≤ n`, `varSeq n R k` is the `k`-th variable `MvPolynomial.X ⟨k - 1, _⟩`. -/
theorem varSeq_of_pos_le {n : ℕ} {R : Type*} [CommSemiring R] {k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) :
    varSeq n R k = MvPolynomial.X ⟨k - 1, by omega⟩ := by
  have hne : k ≠ 0 := Nat.ne_of_gt hk0
  simp [varSeq, hne, hkn]

/-- For `n < k`, `varSeq n R k = 0`. -/
@[simp, grind =]
theorem varSeq_of_gt {n : ℕ} {R : Type*} [CommSemiring R] {k : ℕ} (hk : n < k) :
    varSeq n R k = 0 := by
  have hne : k ≠ 0 := by omega
  have hnot : ¬ k ≤ n := by omega
  simp [varSeq, hne, hnot]

/-- The `k × k` Toeplitz matrix `T(k)` over `MvPolynomial (Fin n) R`. -/
noncomputable def toeplitzMatrix (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R) :=
  toeplitzMat (varSeq n R) k

/-- Definitional equation for `toeplitzMatrix`. -/
theorem toeplitzMatrix_def (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    toeplitzMatrix n R k = toeplitzMat (varSeq n R) k :=
  rfl

/-- Entry formula for `toeplitzMatrix`. -/
@[simp, grind =]
theorem toeplitzMatrix_apply (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) (i j : Fin k) :
    toeplitzMatrix n R k i j = toeplitzEntry (varSeq n R) ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- `toeplitzMatrix n R k` is the `k × k` leading principal submatrix of `toeplitzMatrix n R n`
whenever `k ≤ n`. -/
theorem toeplitzMatrix_eq_submatrix_castLE {n : ℕ} {R : Type*} [CommSemiring R] {k : ℕ}
    (hk : k ≤ n) :
    toeplitzMatrix n R k = (toeplitzMatrix n R n).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  rw [toeplitzMatrix_def, toeplitzMatrix_def, submatrix_castLE_toeplitzMat]

/-- Entrywise application of a ring homomorphism to `toeplitzMatrix`. -/
@[simp, grind =]
theorem map_toeplitzMatrix {n : ℕ} {R B : Type*} [CommSemiring R] [NonAssocSemiring B]
    (f : MvPolynomial (Fin n) R →+* B) (k : ℕ) :
    (toeplitzMatrix n R k).map f = toeplitzMat (f ∘ varSeq n R) k := by
  rw [toeplitzMatrix_def, map_toeplitzMat]

/-- The `k × k` modified first-column matrix over `MvPolynomial (Fin n) R`. -/
noncomputable def firstColMatrix (n : ℕ) (R : Type*) [CommSemiring R]
    (a : ℕ → MvPolynomial (Fin n) R) (k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R) :=
  firstColToeplitzMat (varSeq n R) a k

/-- Definitional equation for `firstColMatrix`. -/
theorem firstColMatrix_def (n : ℕ) (R : Type*) [CommSemiring R]
    (a : ℕ → MvPolynomial (Fin n) R) (k : ℕ) :
    firstColMatrix n R a k = firstColToeplitzMat (varSeq n R) a k :=
  rfl

/-- Entry formula for `firstColMatrix`. -/
@[simp, grind =]
theorem firstColMatrix_apply (n : ℕ) (R : Type*) [CommSemiring R]
    (a : ℕ → MvPolynomial (Fin n) R) (k : ℕ) (i j : Fin k) :
    firstColMatrix n R a k i j =
      if (j : ℕ) = 0 then a ((i : ℕ) + 1)
      else toeplitzEntry (varSeq n R) ((i : ℤ) - (j : ℤ) + 1) :=
  rfl

/-- Taking `a = varSeq n R` in `firstColMatrix` recovers `toeplitzMatrix n R k`. -/
theorem firstColMatrix_self (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    firstColMatrix n R (varSeq n R) k = toeplitzMatrix n R k :=
  firstColToeplitzMat_self (varSeq n R) k

/-- Entrywise application of a ring homomorphism to `firstColMatrix`. -/
@[simp, grind =]
theorem map_firstColMatrix {n : ℕ} {R B : Type*} [CommSemiring R] [NonAssocSemiring B]
    (f : MvPolynomial (Fin n) R →+* B) (a : ℕ → MvPolynomial (Fin n) R) (k : ℕ) :
    (firstColMatrix n R a k).map f = firstColToeplitzMat (f ∘ varSeq n R) (f ∘ a) k := by
  rw [firstColMatrix_def, map_firstColToeplitzMat]

/-- The `k`-th principal minor `m_k = \det(T(k))` in `MvPolynomial (Fin n) R`. -/
noncomputable def minorPoly (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin n) R :=
  (toeplitzMatrix n R k).det

/-- Definitional equation for `minorPoly`. -/
theorem minorPoly_def (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    minorPoly n R k = (toeplitzMatrix n R k).det :=
  rfl

/-- Convention `m_0 = 1`. -/
@[simp, grind =]
theorem minorPoly_zero (n : ℕ) (R : Type*) [CommRing R] :
    minorPoly n R 0 = 1 := by
  rw [minorPoly_def, toeplitzMatrix_def, det_toeplitzMat_zero]

/-- For `k ≤ n`, `minorPoly n R k` is the determinant of the leading `k × k` submatrix of
`toeplitzMatrix n R n`. -/
theorem minorPoly_eq_det_submatrix_castLE {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ n) :
    minorPoly n R k =
      ((toeplitzMatrix n R n).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [minorPoly_def, toeplitzMatrix_eq_submatrix_castLE hk]

/-- Applying a ring homomorphism to `minorPoly n R k` yields the determinant of the mapped
Toeplitz matrix. -/
theorem map_minorPoly {n : ℕ} {R B : Type*} [CommRing R] [CommRing B]
    (f : MvPolynomial (Fin n) R →+* B) (k : ℕ) :
    f (minorPoly n R k) = (toeplitzMat (f ∘ varSeq n R) k).det := by
  rw [minorPoly_def, RingHom.map_det, RingHom.mapMatrix_apply, map_toeplitzMatrix]

/-- First principal minor `m_1` in terms of `varSeq`. -/
theorem minorPoly_one (n : ℕ) (R : Type*) [CommRing R] :
    minorPoly n R 1 = varSeq n R 1 := by
  rw [minorPoly_def, toeplitzMatrix_def, det_toeplitzMat_one]

/-- For `1 ≤ n`, `m_1 = x_1`. -/
theorem minorPoly_one_eq_X {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    minorPoly n R 1 = MvPolynomial.X ⟨0, hn⟩ := by
  rw [minorPoly_one, varSeq_of_pos_le (by omega) hn]

/-- Second principal minor `m_2` in terms of `varSeq`. -/
theorem minorPoly_two (n : ℕ) (R : Type*) [CommRing R] :
    minorPoly n R 2 = varSeq n R 1 ^ 2 - varSeq n R 2 := by
  rw [minorPoly_def, toeplitzMatrix_def, det_toeplitzMat_two]

/-- For `2 ≤ n`, `m_2 = x_1^2 - x_2`. -/
theorem minorPoly_two_eq_X {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    minorPoly n R 2 = MvPolynomial.X ⟨0, by omega⟩ ^ 2 - MvPolynomial.X ⟨1, hn⟩ := by
  rw [minorPoly_two, varSeq_of_pos_le (by omega) (by omega), varSeq_of_pos_le (by omega) hn]

/-- Third principal minor `m_3` in terms of `varSeq`. -/
theorem minorPoly_three (n : ℕ) (R : Type*) [CommRing R] :
    minorPoly n R 3 =
      varSeq n R 1 ^ 3 - 2 * varSeq n R 1 * varSeq n R 2 + varSeq n R 3 := by
  rw [minorPoly_def, toeplitzMatrix_def, det_toeplitzMat_three]

/-- For `3 ≤ n`, `m_3 = x_1^3 - 2 x_1 x_2 + x_3`. -/
theorem minorPoly_three_eq_X {n : ℕ} {R : Type*} [CommRing R] (hn : 3 ≤ n) :
    minorPoly n R 3 =
      MvPolynomial.X ⟨0, by omega⟩ ^ 3 -
        2 * MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ +
        MvPolynomial.X ⟨2, hn⟩ := by
  rw [minorPoly_three, varSeq_of_pos_le (by omega) (by omega),
    varSeq_of_pos_le (by omega) (by omega), varSeq_of_pos_le (by omega) hn]

end PolynomialRing

end Papers.arxiv_2011_14921
