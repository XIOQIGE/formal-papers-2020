module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yerlan Amanbek, Yogi
   Erlangga, "A proof of Anđelić–Fonseca conjectures on the determinant of some Toeplitz matrices
   and their generalization", arXiv:2004.01186 (v1), https://arxiv.org/abs/2004.01186. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2004_01186.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Two-Parameter Nonsymmetric Toeplitz Determinants and Benchmarks

This module proves the general two-parameter Toeplitz determinant formula of Kurmanbek, Amanbek,
and Erlangga (`arXiv:2004.01186v1`), together with all auxiliary cofactor-minor determinant
identities, residue-class specializations, real-valued benchmark evaluations, and small-dimension
boundary sharpness witnesses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2004_01186.det_matG`: explicit formula
  `(matG n a).det = (matC R (n - 1)).det - (matC R (n - 2)).det + a * (-1) ^ (n + 1)` for `3 ≤ n`.
- `Papers.arxiv_2004_01186.det_matT_of_five_le`, `Papers.arxiv_2004_01186.det_matT`: explicit
  formula for `(matT n a).det` in terms of `(matC R k).det` for `5 ≤ n` (sharp threshold) and
  `6 ≤ n` (source statement).
- `Papers.arxiv_2004_01186.det_matP`: explicit formula
  `(matP n a).det = (matC R (n - 1)).det * (1 + a * (-1) ^ (n + 1)) - (matC R (n - 2)).det +
  (matC R (n - 3)).det` for `3 ≤ n`.
- `Papers.arxiv_2004_01186.det_matB_eq_last_col_expansion`,
  `Papers.arxiv_2004_01186.det_matB_eq_det_matC_comb_of_four_le`,
  `Papers.arxiv_2004_01186.det_matB_eq_det_matC_comb`: last-column cofactor decomposition and
  banded-determinant linear combination for `(matB n a b).det`.
- `Papers.arxiv_2004_01186.det_matB_of_four_le`, `Papers.arxiv_2004_01186.det_matB`,
  `Papers.arxiv_2004_01186.det_matB_real`: closed 4-periodic polynomial formula for
  `(matB n a b).det` over commutative rings (`4 ≤ n` and `5 ≤ n`) and over `ℝ`, plus residue-class
  and `(0, 1)` / `(1, 0)` specialization corollaries.
- `Papers.arxiv_2004_01186.det_matG_two_sharpness`,
  `Papers.arxiv_2004_01186.det_matP_two_sharpness`,
  `Papers.arxiv_2004_01186.det_matB_one_sharpness`,
  `Papers.arxiv_2004_01186.det_matB_two_sharpness`,
  `Papers.arxiv_2004_01186.det_matB_three_sharpness`, and concrete `ℝ` evaluations at
  `n = 5, 6, 7, 8, 10000`: small-dimension sharpness witnesses and numerical benchmark checks.

## Source correspondence

Corresponds to Sections 3 and 4 of `arXiv:2004.01186v1`:
- Lemma 7 (Section 3): `det_matG` (with `det_matG_two_sharpness`).
- Lemma 8 (Section 3): `det_matT_of_five_le`, `det_matT`.
- Lemma 9 (Section 3): `det_matP` (with `det_matP_two_sharpness`).
- Theorem 6 (Section 3): `det_matB_eq_last_col_expansion`, `det_matB_eq_det_matC_comb`,
  `det_matB_of_four_le`, `det_matB`, `det_matB_real`, `det_matB_of_mod_four_eq_zero`,
  `det_matB_of_mod_four_eq_one`, `det_matB_of_mod_four_eq_two`, `det_matB_of_mod_four_eq_three`,
  `det_matB_zero_one`, `det_matB_one_zero`.
- Section 4 (Numerical Examples) and threshold sharpness: `det_matB_zero`, `det_matB_one`,
  `det_matB_two`, `det_matB_three`, `det_matB_one_sharpness`, `det_matB_two_sharpness`,
  `det_matB_three_sharpness`, `det_matB_real_five`, `det_matB_real_six`, `det_matB_real_seven`,
  `det_matB_real_eight`, `det_matB_real_ten_thousand_zero_one`,
  `det_matB_real_ten_thousand_one_zero`.
-/

public section

namespace Papers.arxiv_2004_01186

open scoped Matrix

/-! ### 1. Internal Cofactor and Sign Helpers -/

section Helpers

private lemma val_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    ((p.succAbove i : Fin (m + 1)) : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rw [Fin.succAbove]
  split_ifs with hlt h1 h2
  · exact Fin.val_castSucc i
  · rw [Fin.lt_def, Fin.val_castSucc] at hlt
    exact absurd hlt h1
  · rw [Fin.lt_def, Fin.val_castSucc] at hlt
    exact absurd h2 hlt
  · exact Fin.val_succ i

private lemma succAbove_one_succ {m : ℕ} (j : Fin m) :
    (Fin.succ (0 : Fin (m + 1))).succAbove j.succ = j.succ.succ := by
  rw [Fin.succAbove]
  split_ifs with h
  · exfalso
    simp [Fin.lt_def] at h
  · rfl

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_add_two (k : ℕ) : (-1 : R) ^ (k + 2) = (-1 : R) ^ k := by
  rw [pow_add]
  ring

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : R) ^ (2 * k + 1) = -1 := by
  rw [pow_add, pow_one, neg_one_pow_two_mul, one_mul]

private lemma det_col_zero_single {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h0 : ∀ i : Fin m, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : (∑ i : Fin m, (-1 : R) ^ (i.succ : ℕ) * A i.succ 0 *
      (A.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero, zero_mul]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hrest, add_zero]

private lemma det_row_zero_single {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h0 : ∀ j : Fin m, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : (∑ j : Fin m, (-1 : R) ^ (j.succ : ℕ) * A 0 j.succ *
      (A.submatrix Fin.succ j.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, mul_zero, zero_mul]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hrest, add_zero]

private lemma det_row_last_single {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h0 : ∀ j : Fin m, A (Fin.last m) j.castSucc = 0) :
    A.det = A (Fin.last m) (Fin.last m) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have hrest : (∑ j : Fin m, (-1 : R) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
      A (Fin.last m) j.castSucc *
      (A.submatrix (Fin.last m).succAbove j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, mul_zero, zero_mul]
  have hsign : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [Fin.val_last, show m + m = 2 * m by omega, neg_one_pow_two_mul]
  rw [hrest, zero_add, hsign, one_mul, Fin.succAbove_last]

private lemma det_col_zero_two_terms {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (h0 : ∀ i : Fin m, A i.succ.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A (Fin.succ 0) 0 * (A.submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ i : Fin m, (-1 : R) ^ (i.succ.succ : ℕ) * A i.succ.succ 0 *
      (A.submatrix i.succ.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero, zero_mul]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero,
    Nat.zero_add, pow_one, hrest, add_zero]
  ring

private lemma det_col_last_two_terms {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (h0 : ∀ i : Fin m, A i.castSucc.castSucc (Fin.last (m + 1)) = 0) :
    A.det = A (Fin.last (m + 1)) (Fin.last (m + 1)) *
        (A.submatrix Fin.castSucc Fin.castSucc).det -
      A (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) *
        (A.submatrix (Fin.succAbove (Fin.castSucc (Fin.last m))) Fin.castSucc).det := by
  rw [Matrix.det_succ_column _ (Fin.last (m + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hrest : (∑ i : Fin m,
      (-1 : R) ^ ((i.castSucc.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
        A i.castSucc.castSucc (Fin.last (m + 1)) *
        (A.submatrix i.castSucc.castSucc.succAbove (Fin.last (m + 1)).succAbove).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero, zero_mul]
  have hs1 : (-1 : R) ^ (((Fin.last m).castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) = -1 := by
    rw [Fin.val_castSucc, Fin.val_last, Fin.val_last, show m + (m + 1) = 2 * m + 1 by omega,
      neg_one_pow_two_mul_add_one]
  have hs2 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, show (m + 1) + (m + 1) = 2 * (m + 1) by omega, neg_one_pow_two_mul]
  rw [hrest, zero_add, hs1, hs2, Fin.succAbove_last]
  ring

private lemma det_row_zero_three_terms {m : ℕ} (A : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
    (h0 : ∀ j : Fin m, A 0 j.castSucc.succ.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 (Fin.succ 0) * (A.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det +
      (-1 : R) ^ (m + 4) * A 0 (Fin.last (m + 2)) * (A.submatrix Fin.succ Fin.castSucc).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hrest : (∑ j : Fin m, (-1 : R) ^ (j.castSucc.succ.succ : ℕ) * A 0 j.castSucc.succ.succ *
      (A.submatrix Fin.succ j.castSucc.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, mul_zero, zero_mul]
  have hlast : (Fin.last m).succ.succ = Fin.last (m + 2) := Fin.ext (by simp)
  have hs : (-1 : R) ^ (Fin.last (m + 2) : ℕ) = (-1 : R) ^ (m + 4) := by
    rw [Fin.val_last, ← neg_one_pow_add_two (m + 2)]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero,
    Nat.zero_add, pow_one, hrest, zero_add, hlast, hs, Fin.succAbove_last]
  ring

private lemma det_col_last_four_terms {m : ℕ} (A : Matrix (Fin (m + 4)) (Fin (m + 4)) R)
    (h0 : ∀ i : Fin m, A i.castSucc.castSucc.succ.succ (Fin.last (m + 3)) = 0) :
    A.det = (-1 : R) ^ (m + 5) * A 0 (Fin.last (m + 3)) *
        (A.submatrix Fin.succ Fin.castSucc).det +
      (-1 : R) ^ (m + 6) * A (Fin.succ 0) (Fin.last (m + 3)) *
        (A.submatrix (Fin.succAbove (Fin.succ 0)) Fin.castSucc).det -
      A (Fin.succ (Fin.succ (Fin.castSucc (Fin.last m)))) (Fin.last (m + 3)) *
        (A.submatrix (Fin.succAbove (Fin.succ (Fin.succ (Fin.castSucc (Fin.last m)))))
          Fin.castSucc).det +
      A (Fin.last (m + 3)) (Fin.last (m + 3)) *
        (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column _ (Fin.last (m + 3)), Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hrest : (∑ i : Fin m,
      (-1 : R) ^ ((i.castSucc.castSucc.succ.succ : ℕ) + (Fin.last (m + 3) : ℕ)) *
        A i.castSucc.castSucc.succ.succ (Fin.last (m + 3)) *
        (A.submatrix i.castSucc.castSucc.succ.succ.succAbove
          (Fin.last (m + 3)).succAbove).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero, zero_mul]
  have hlast : (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) := Fin.ext (by simp)
  have hs0 : (-1 : R) ^ (((0 : Fin (m + 4)) : ℕ) + (Fin.last (m + 3) : ℕ)) =
      (-1 : R) ^ (m + 5) := by
    rw [Fin.val_zero, Nat.zero_add, Fin.val_last, ← neg_one_pow_add_two (m + 3)]
  have hs1 : (-1 : R) ^ (((Fin.succ 0 : Fin (m + 4)) : ℕ) + (Fin.last (m + 3) : ℕ)) =
      (-1 : R) ^ (m + 6) := by
    rw [Fin.val_succ, Fin.val_zero, Fin.val_last, show 1 + (m + 3) = m + 4 by omega,
      ← neg_one_pow_add_two (m + 4)]
  have hsp : (-1 : R) ^ (((Fin.last m).castSucc.succ.succ : ℕ) + (Fin.last (m + 3) : ℕ)) = -1 := by
    rw [Fin.val_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_last,
      show m + 1 + 1 + (m + 3) = 2 * (m + 2) + 1 by omega, neg_one_pow_two_mul_add_one]
  have hsl : (-1 : R) ^ ((Fin.last (m + 3) : ℕ) + (Fin.last (m + 3) : ℕ)) = 1 := by
    rw [Fin.val_last, show (m + 3) + (m + 3) = 2 * (m + 3) by omega, neg_one_pow_two_mul]
  rw [hrest, zero_add, Fin.succAbove_zero, Fin.succAbove_last, hlast, Fin.succAbove_last, hs0, hs1,
    hsp, hsl]
  ring

end Helpers

/-! ### 2. Determinant of the Auxiliary Minors `G_n(a)`, `T_n(a)`, and `P_n(a)` -/

section AuxiliaryMinorDeterminants

variable {R : Type*} [CommRing R]

private lemma submatrix_matG_succ_succ (n : ℕ) (a : R) :
    (matG (n + 1) a).submatrix Fin.succ Fin.succ = (matC R n)ᵀ := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.transpose_apply, matG_apply, matC_apply, Fin.val_succ,
    Fin.val_succ]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

private lemma det_submatrix_matG_zero_one (m : ℕ) (a : R) :
    ((matG (m + 3) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
      (matC R (m + 1)).det := by
  let M := (matG (m + 3) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))
  change M.det = (matC R (m + 1)).det
  have hcol0 : ∀ i : Fin (m + 1), M i.succ 0 = 0 := by
    intro i
    change matG (m + 3) a i.succ.succ (Fin.succAbove (Fin.succ 0) 0) = 0
    have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 2))) 0 = 0 := rfl
    rw [h0, matG_apply, Fin.val_succ, Fin.val_succ, Fin.val_zero]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hM00 : M 0 0 = 1 := by
    change matG (m + 3) a (Fin.succ 0) (Fin.succAbove (Fin.succ 0) 0) = 1
    have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 2))) 0 = 0 := rfl
    rw [h0, matG_apply, Fin.val_succ, Fin.val_zero]
    simp
  have hsub : M.submatrix Fin.succ Fin.succ = (matC R (m + 1))ᵀ := by
    ext i j
    change matG (m + 3) a i.succ.succ ((Fin.succ 0).succAbove j.succ) = (matC R (m + 1))ᵀ i j
    rw [succAbove_one_succ, Matrix.transpose_apply, matG_apply, matC_apply]
    simp only [Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [det_col_zero_single M hcol0, hM00, one_mul, hsub, Matrix.det_transpose]

private lemma det_submatrix_matG_zero_last (m : ℕ) (a : R) :
    ((matG (m + 3) a).submatrix Fin.succ Fin.castSucc).det = 1 := by
  let U := (matG (m + 3) a).submatrix Fin.succ Fin.castSucc
  change U.det = 1
  have hupper : U.IsUpperTriangular := by
    intro i j hij
    change matG (m + 3) a i.succ j.castSucc = 0
    have hlt : (j : ℕ) < (i : ℕ) := hij
    rw [matG_apply, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change matG (m + 3) a i.succ i.castSucc = 1
  rw [matG_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

/-- Determinant of the auxiliary minor `matG n a` for `3 ≤ n`:
`(matG n a).det = (matC R (n - 1)).det - (matC R (n - 2)).det + a * (-1) ^ (n + 1)`. -/
theorem det_matG {n : ℕ} (hn : 3 ≤ n) (a : R) :
    (matG n a).det = (matC R (n - 1)).det - (matC R (n - 2)).det + a * (-1) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmid : ∀ j : Fin m, matG (m + 3) a 0 j.castSucc.succ.succ = 0 := by
    intro j
    have hj : (j : ℕ) < m := j.isLt
    rw [matG_apply]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h00 : matG (m + 3) a 0 0 = 1 := by simp [matG_apply]
  have h01 : matG (m + 3) a 0 (Fin.succ 0) = 1 := by simp [matG_apply]
  have h0l : matG (m + 3) a 0 (Fin.last (m + 2)) = a := by
    rw [matG_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [det_row_zero_three_terms (matG (m + 3) a) hmid, h00, h01, h0l, submatrix_matG_succ_succ,
    Matrix.det_transpose, det_submatrix_matG_zero_one, det_submatrix_matG_zero_last,
    show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl]
  ring

/-- Parameter-free `k × k` minor obtained by deleting row `0` and column `0` of `matT (k + 1) a`. -/
private def matTM (R : Type*) [Zero R] [One R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) + 1 = k then (if k ≤ (j : ℕ) + 2 then 1 else 0)
    else (if -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 2 then 1 else 0)

private lemma matTM_apply (R : Type*) [Zero R] [One R] (k : ℕ) (i j : Fin k) :
    matTM R k i j =
      if (i : ℕ) + 1 = k then (if k ≤ (j : ℕ) + 2 then 1 else 0)
      else (if -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 2 then 1 else 0) :=
  rfl

private lemma submatrix_matT_succ_succ (k : ℕ) (a : R) :
    (matT (k + 1) a).submatrix Fin.succ Fin.succ = matTM R k := by
  ext i j
  rw [Matrix.submatrix_apply, matT_apply, matTM_apply, Fin.val_succ, Fin.val_succ]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

private lemma det_matTM_add_two (m : ℕ) :
    (matTM R (m + 2)).det = (matC R (m + 1)).det - (matC R m).det := by
  cases m with
  | zero =>
    rw [Matrix.det_fin_two, det_matC_one, det_matC_zero, sub_self]
    have h00 : matTM R 2 0 0 = 1 := by simp [matTM_apply]
    have h01 : matTM R 2 0 1 = 1 := by simp [matTM_apply]
    have h10 : matTM R 2 1 0 = 1 := by simp [matTM_apply]
    have h11 : matTM R 2 1 1 = 1 := by simp [matTM_apply]
    rw [h00, h01, h10, h11, sub_self]
  | succ d =>
    have htop : ∀ i : Fin (d + 1), matTM R (d + 3) i.castSucc.castSucc (Fin.last (d + 2)) = 0 := by
      intro i
      have hi : (i : ℕ) < d + 1 := i.isLt
      rw [matTM_apply, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    have hll : matTM R (d + 3) (Fin.last (d + 2)) (Fin.last (d + 2)) = 1 := by
      rw [matTM_apply, Fin.val_last]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hpl : matTM R (d + 3) (Fin.castSucc (Fin.last (d + 1))) (Fin.last (d + 2)) = 1 := by
      rw [matTM_apply, Fin.val_castSucc, Fin.val_last, Fin.val_last]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    have hsub_ll : (matTM R (d + 3)).submatrix Fin.castSucc Fin.castSucc = matC R (d + 2) := by
      ext i j
      have hi : (i : ℕ) < d + 2 := i.isLt
      rw [Matrix.submatrix_apply, matTM_apply, matC_apply, Fin.val_castSucc, Fin.val_castSucc]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    let W := (matTM R (d + 3)).submatrix
      (Fin.succAbove (Fin.castSucc (Fin.last (d + 1)))) Fin.castSucc
    have hW_det : W.det = (matC R (d + 1)).det := by
      have hW_row : ∀ j : Fin (d + 1), W (Fin.last (d + 1)) j.castSucc = 0 := by
        intro j
        have hj : (j : ℕ) < d + 1 := j.isLt
        change matTM R (d + 3) (Fin.succAbove (Fin.castSucc (Fin.last (d + 1))) (Fin.last (d + 1)))
          j.castSucc.castSucc = 0
        have hsa := val_succAbove (Fin.castSucc (Fin.last (d + 1))) (Fin.last (d + 1))
        simp only [Fin.val_castSucc, Fin.val_last] at hsa
        rw [matTM_apply, hsa, Fin.val_castSucc, Fin.val_castSucc]
        split_ifs <;> first | rfl | (exfalso; omega)
      have hW_ll : W (Fin.last (d + 1)) (Fin.last (d + 1)) = 1 := by
        change matTM R (d + 3) (Fin.succAbove (Fin.castSucc (Fin.last (d + 1))) (Fin.last (d + 1)))
          (Fin.last (d + 1)).castSucc = 1
        have hsa := val_succAbove (Fin.castSucc (Fin.last (d + 1))) (Fin.last (d + 1))
        simp only [Fin.val_castSucc, Fin.val_last] at hsa
        rw [matTM_apply, hsa, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> first | rfl | (exfalso; omega)
      have hW_sub : W.submatrix Fin.castSucc Fin.castSucc = matC R (d + 1) := by
        ext i j
        have hi : (i : ℕ) < d + 1 := i.isLt
        change matTM R (d + 3) (Fin.succAbove (Fin.castSucc (Fin.last (d + 1))) i.castSucc)
          j.castSucc.castSucc = matC R (d + 1) i j
        have hsa := val_succAbove (Fin.castSucc (Fin.last (d + 1))) i.castSucc
        simp only [Fin.val_castSucc, Fin.val_last] at hsa
        rw [matTM_apply, matC_apply, hsa, Fin.val_castSucc, Fin.val_castSucc]
        split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
      rw [det_row_last_single W hW_row, hW_ll, one_mul, hW_sub]
    rw [det_col_last_two_terms (matTM R (d + 3)) htop, hll, hpl, hsub_ll, hW_det]
    ring

private lemma det_submatrix_matT_zero_last (m : ℕ) (a : R) :
    ((matT (m + 3) a).submatrix Fin.succ Fin.castSucc).det = (matC R (m + 1)).det := by
  let V := (matT (m + 3) a).submatrix Fin.succ Fin.castSucc
  change V.det = (matC R (m + 1)).det
  have hrow : ∀ j : Fin (m + 1), V (Fin.last (m + 1)) j.castSucc = 0 := by
    intro j
    have hj : (j : ℕ) < m + 1 := j.isLt
    change matT (m + 3) a (Fin.last (m + 1)).succ j.castSucc.castSucc = 0
    rw [matT_apply, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hll : V (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
    change matT (m + 3) a (Fin.last (m + 1)).succ (Fin.last (m + 1)).castSucc = 1
    rw [matT_apply, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hsub : V.submatrix Fin.castSucc Fin.castSucc = (matC R (m + 1))ᵀ := by
    ext i j
    have hi : (i : ℕ) < m + 1 := i.isLt
    change matT (m + 3) a i.castSucc.succ j.castSucc.castSucc = (matC R (m + 1))ᵀ i j
    rw [Matrix.transpose_apply, matT_apply, matC_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [det_row_last_single V hrow, hll, one_mul, hsub, Matrix.det_transpose]

private lemma det_submatrix_matT_zero_one (m : ℕ) (a : R) :
    ((matT (m + 5) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
      (matTM R (m + 3)).det - (matTM R (m + 2)).det := by
  let N := (matT (m + 5) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))
  change N.det = (matTM R (m + 3)).det - (matTM R (m + 2)).det
  have hcol0 : ∀ i : Fin (m + 2), N i.succ.succ 0 = 0 := by
    intro i
    change matT (m + 5) a i.succ.succ.succ ((Fin.succ 0).succAbove 0) = 0
    have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 4))) 0 = 0 := rfl
    rw [h0, matT_apply, Fin.val_succ, Fin.val_succ, Fin.val_succ, Fin.val_zero]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have h00 : N 0 0 = 1 := by
    change matT (m + 5) a (Fin.succ 0) ((Fin.succ 0).succAbove 0) = 1
    have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 4))) 0 = 0 := rfl
    rw [h0, matT_apply, Fin.val_succ, Fin.val_zero, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h10 : N (Fin.succ 0) 0 = 1 := by
    change matT (m + 5) a (Fin.succ (Fin.succ 0)) ((Fin.succ 0).succAbove 0) = 1
    have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 4))) 0 = 0 := rfl
    rw [h0, matT_apply, Fin.val_succ, Fin.val_succ, Fin.val_zero, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hsub0 : N.submatrix Fin.succ Fin.succ = matTM R (m + 3) := by
    ext i j
    change matT (m + 5) a i.succ.succ ((Fin.succ 0).succAbove j.succ) = matTM R (m + 3) i j
    rw [succAbove_one_succ, matT_apply, matTM_apply]
    simp only [Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  let N2 := N.submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ
  have hN2_det : N2.det = (matTM R (m + 2)).det := by
    have hrow0 : ∀ j : Fin (m + 2), N2 0 j.succ = 0 := by
      intro j
      change matT (m + 5) a (Fin.succ ((Fin.succ 0).succAbove 0))
        ((Fin.succ 0).succAbove j.succ.succ) = 0
      have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 3))) 0 = 0 := rfl
      rw [h0, succAbove_one_succ, matT_apply, Fin.val_succ, Fin.val_zero, Fin.val_succ,
        Fin.val_succ, Fin.val_succ]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    have hN2_00 : N2 0 0 = 1 := by
      change matT (m + 5) a (Fin.succ ((Fin.succ 0).succAbove 0))
        ((Fin.succ 0).succAbove (Fin.succ 0)) = 1
      have h0 : Fin.succAbove (Fin.succ (0 : Fin (m + 3))) 0 = 0 := rfl
      rw [h0, succAbove_one_succ, matT_apply, Fin.val_succ, Fin.val_zero, Fin.val_succ,
        Fin.val_succ, Fin.val_zero]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hN2_sub : N2.submatrix Fin.succ Fin.succ = matTM R (m + 2) := by
      ext i j
      change matT (m + 5) a (Fin.succ ((Fin.succ 0).succAbove i.succ))
        ((Fin.succ 0).succAbove j.succ.succ) = matTM R (m + 2) i j
      rw [succAbove_one_succ, succAbove_one_succ, matT_apply, matTM_apply]
      simp only [Fin.val_succ]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    rw [det_row_zero_single N2 hrow0, hN2_00, one_mul, hN2_sub]
  rw [det_col_zero_two_terms N hcol0, h00, h10, hsub0, hN2_det]
  ring

private lemma det_matT_row_zero (m : ℕ) (a : R) :
    (matT (m + 3) a).det = (matTM R (m + 2)).det -
      ((matT (m + 3) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det +
      (-1 : R) ^ (m + 4) * a * (matC R (m + 1)).det := by
  have hmid : ∀ j : Fin m, matT (m + 3) a 0 j.castSucc.succ.succ = 0 := by
    intro j
    have hj : (j : ℕ) < m := j.isLt
    rw [matT_apply]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h00 : matT (m + 3) a 0 0 = 1 := by simp [matT_apply]
  have h01 : matT (m + 3) a 0 (Fin.succ 0) = 1 := by simp [matT_apply]
  have h0l : matT (m + 3) a 0 (Fin.last (m + 2)) = a := by
    rw [matT_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [det_row_zero_three_terms (matT (m + 3) a) hmid, h00, h01, h0l, submatrix_matT_succ_succ,
    det_submatrix_matT_zero_last]
  ring

private lemma det_matT_three (a : R) : (matT 3 a).det = a - 1 := by
  rw [det_matT_row_zero 0 a, det_matTM_add_two 0, det_matC_one, det_matC_zero]
  let N := (matT 3 a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))
  have hN : N.det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : N 0 0 = 1 := by simp [N, matT_apply]
    have h10 : N 1 0 = 0 := by simp [N, matT_apply]
    have h11 : N 1 1 = 1 := by simp [N, matT_apply]
    rw [h00, h10, h11]
    ring
  change (1 : R) - 1 - N.det + (-1 : R) ^ 4 * a * 1 = a - 1
  rw [hN]
  ring

private lemma det_matT_four (a : R) : (matT 4 a).det = 0 := by
  rw [det_matT_row_zero 1 a, det_matC_two]
  have hsub : (matT 4 a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) = matTM R 3 := by
    ext i j
    have hi : (i : ℕ) < 3 := i.isLt
    have hj : (j : ℕ) < 3 := j.isLt
    have hsa := val_succAbove (Fin.succ (0 : Fin 3)) j
    simp only [Fin.val_succ, Fin.val_zero] at hsa
    rw [Matrix.submatrix_apply, matT_apply, matTM_apply, Fin.val_succ, hsa]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [hsub]
  ring

/-- Sharp determinant formula for `matT n a` valid for all `5 ≤ n`:
`(matT n a).det = (matC R (n - 2)).det * (1 + a * (-1) ^ (n + 1)) - 2 * (matC R (n - 3)).det +
2 * (matC R (n - 4)).det - (matC R (n - 5)).det`. -/
theorem det_matT_of_five_le {n : ℕ} (hn : 5 ≤ n) (a : R) :
    (matT n a).det =
      (matC R (n - 2)).det * (1 + a * (-1) ^ (n + 1)) -
      2 * (matC R (n - 3)).det +
      2 * (matC R (n - 4)).det -
      (matC R (n - 5)).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hrow := det_matT_row_zero (m + 2) a
  change (matT (m + 5) a).det = (matTM R (m + 4)).det -
    ((matT (m + 5) a).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det +
    (-1 : R) ^ (m + 6) * a * (matC R (m + 3)).det at hrow
  rw [hrow, det_submatrix_matT_zero_one, det_matTM_add_two (m + 2), det_matTM_add_two (m + 1),
    det_matTM_add_two m, show m + 2 + 1 = m + 3 from rfl, show m + 5 - 2 = m + 3 from rfl,
    show m + 5 - 3 = m + 2 from rfl, show m + 5 - 4 = m + 1 from rfl,
    show m + 5 - 5 = m from rfl]
  ring

/-- Determinant of the auxiliary minor `matT n a` for `6 ≤ n`:
`(matT n a).det = (matC R (n - 2)).det * (1 + a * (-1) ^ (n + 1)) - 2 * (matC R (n - 3)).det +
2 * (matC R (n - 4)).det - (matC R (n - 5)).det`. -/
theorem det_matT {n : ℕ} (hn : 6 ≤ n) (a : R) :
    (matT n a).det =
      (matC R (n - 2)).det * (1 + a * (-1) ^ (n + 1)) -
      2 * (matC R (n - 3)).det +
      2 * (matC R (n - 4)).det -
      (matC R (n - 5)).det :=
  det_matT_of_five_le (by omega) a

private lemma submatrix_succ_matP_eq_matC {m n : ℕ} (a : R) (g : Fin m → Fin (n + 1)) :
    (matP (n + 1) a).submatrix Fin.succ g = (matC R (n + 1)).submatrix Fin.succ g := by
  ext i j
  have hg : (g j : ℕ) < n + 1 := (g j).isLt
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, matP_apply, matC_apply, Fin.val_succ]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

/-- Determinant of the one-parameter Toeplitz matrix `matP n a` for `3 ≤ n`:
`(matP n a).det = (matC R (n - 1)).det * (1 + a * (-1) ^ (n + 1)) - (matC R (n - 2)).det +
(matC R (n - 3)).det`. -/
theorem det_matP {n : ℕ} (hn : 3 ≤ n) (a : R) :
    (matP n a).det =
      (matC R (n - 1)).det * (1 + a * (-1) ^ (n + 1)) -
      (matC R (n - 2)).det +
      (matC R (n - 3)).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmidP : ∀ j : Fin m, matP (m + 3) a 0 j.castSucc.succ.succ = 0 := by
    intro j
    have hj : (j : ℕ) < m := j.isLt
    rw [matP_apply, Fin.val_zero, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hmidC : ∀ j : Fin m, matC R (m + 3) 0 j.castSucc.succ.succ = 0 := by
    intro j
    rw [matC_apply, Fin.val_zero, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hP00 : matP (m + 3) a 0 0 = 1 := by simp [matP_apply]
  have hP01 : matP (m + 3) a 0 (Fin.succ 0) = 1 := by simp [matP_apply]
  have hP0l : matP (m + 3) a 0 (Fin.last (m + 2)) = a := by
    rw [matP_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hC00 : matC R (m + 3) 0 0 = 1 := by simp [matC_apply]
  have hC01 : matC R (m + 3) 0 (Fin.succ 0) = 1 := by simp [matC_apply]
  have hC0l : matC R (m + 3) 0 (Fin.last (m + 2)) = 0 := by
    rw [matC_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hCexp := det_row_zero_three_terms (matC R (m + 3)) hmidC
  rw [hC00, hC01, hC0l, mul_zero, zero_mul, add_zero] at hCexp
  rw [det_row_zero_three_terms (matP (m + 3) a) hmidP, hP00, hP01, hP0l,
    submatrix_succ_matP_eq_matC, submatrix_succ_matP_eq_matC,
    submatrix_matP_zero_last (by omega : 2 ≤ m + 2), Matrix.det_transpose]
  have hlin : 1 * ((matC R (m + 3)).submatrix Fin.succ Fin.succ).det -
      1 * ((matC R (m + 3)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
      (matC R (m + 3)).det := hCexp.symm
  rw [show 1 * ((matC R (m + 3)).submatrix Fin.succ Fin.succ).det -
      1 * ((matC R (m + 3)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det +
      (-1 : R) ^ (m + 4) * a * (matC R (m + 2)).det =
      (1 * ((matC R (m + 3)).submatrix Fin.succ Fin.succ).det -
        1 * ((matC R (m + 3)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det) +
      (-1 : R) ^ (m + 4) * a * (matC R (m + 2)).det by ring,
    hlin, det_matC_add_three, show m + 3 - 1 = m + 2 from rfl,
    show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
  ring

end AuxiliaryMinorDeterminants

/-! ### 3. General Two-Parameter Toeplitz Determinant Formula -/

section GeneralDeterminant

variable {R : Type*} [CommRing R]

/-- Cofactor expansion of `matB n a b` along its last column for `4 ≤ n`, expressing
`(matB n a b).det` in terms of `(matC R (n - 1)).det`, `(matG (n - 1) a).det`,
`(matT (n - 1) a).det`, and `(matP (n - 1) a).det`. -/
theorem det_matB_eq_last_col_expansion {n : ℕ} (hn : 4 ≤ n) (a b : R) :
    (matB n a b).det =
      b * (-1) ^ (n + 1) * (matC R (n - 1)).det +
      a * (-1) ^ (n + 2) * (matG (n - 1) a).det -
      (matT (n - 1) a).det +
      (matP (n - 1) a).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hmid : ∀ i : Fin m,
      matB (m + 4) a b i.castSucc.castSucc.succ.succ (Fin.last (m + 3)) = 0 := by
    intro i
    have hi : (i : ℕ) < m := i.isLt
    rw [matB_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have h0 : matB (m + 4) a b 0 (Fin.last (m + 3)) = b := by
    rw [matB_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have h1 : matB (m + 4) a b (Fin.succ 0) (Fin.last (m + 3)) = a := by
    rw [matB_apply, Fin.val_succ, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hp : matB (m + 4) a b (Fin.succ (Fin.succ (Fin.castSucc (Fin.last m))))
      (Fin.last (m + 3)) = 1 := by
    rw [matB_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hl : matB (m + 4) a b (Fin.last (m + 3)) (Fin.last (m + 3)) = 1 := by
    rw [matB_apply, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have heq1 : (Fin.succ 0 : Fin (m + 4)) = ⟨1, by omega⟩ := rfl
  have heqp : Fin.succ (Fin.succ (Fin.castSucc (Fin.last m))) =
      (⟨(m + 3) - 1, by omega⟩ : Fin (m + 4)) := Fin.ext (by simp)
  rw [det_col_last_four_terms (matB (m + 4) a b) hmid, h0, h1, hp, hl,
    submatrix_matB_zero_last (by omega : 3 ≤ m + 3), Matrix.det_transpose,
    heq1, submatrix_matB_one_last (by omega : 3 ≤ m + 3),
    heqp, submatrix_matB_pred_last (by omega : 3 ≤ m + 3),
    submatrix_matB_last_last, show m + 4 - 1 = m + 3 from rfl]
  ring

/-- Expression of `(matB n a b).det` as a linear combination of consecutive `(matC R k).det`
values, valid for all `4 ≤ n`. -/
theorem det_matB_eq_det_matC_comb_of_four_le {n : ℕ} (hn : 4 ≤ n) (a b : R) :
    (matB n a b).det =
      3 * (matC R n).det +
      (matC R (n - 1)).det * (b * (-1) ^ (n + 1) - 2) +
      2 * ((matC R (n - 2)).det - (matC R (n - 3)).det) * (1 + a * (-1) ^ n) +
      a ^ 2 := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
  · rw [det_matB_eq_last_col_expansion (by omega) a b, show 4 - 1 = 3 from rfl,
      show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, det_matG (by omega) a, det_matT_three a,
      det_matP (by omega) a, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      show 3 - 3 = 0 from rfl, det_matC_four, det_matC_three, det_matC_two, det_matC_one,
      det_matC_zero]
    ring
  · have hC5 : (matC R 5).det = 1 := det_matC_mul_four_add_one 1
    rw [det_matB_eq_last_col_expansion (by omega) a b, show 5 - 1 = 4 from rfl,
      show 5 - 2 = 3 from rfl, show 5 - 3 = 2 from rfl, det_matG (by omega) a, det_matT_four a,
      det_matP (by omega) a, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, hC5, det_matC_four, det_matC_three, det_matC_two, det_matC_one]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [det_matB_eq_last_col_expansion (by omega) a b, show m + 6 - 1 = m + 5 from rfl,
      show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
      det_matG (by omega) a, det_matT_of_five_le (by omega) a, det_matP (by omega) a,
      show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl,
      show m + 5 - 3 = m + 2 from rfl, show m + 5 - 4 = m + 1 from rfl,
      show m + 5 - 5 = m from rfl]
    have hc4 : (matC R (m + 2)).det = (matC R (m + 6)).det := (det_matC_add_four (m + 2)).symm
    have hc5 : (matC R (m + 1)).det = (matC R (m + 5)).det := (det_matC_add_four (m + 1)).symm
    have hc6 : (matC R m).det = (matC R (m + 4)).det := (det_matC_add_four m).symm
    have hp8 : (-1 : R) ^ (m + 8) = (-1 : R) ^ (m + 6) := neg_one_pow_add_two (m + 6)
    have hsq : (-1 : R) ^ (m + 6) * (-1 : R) ^ (m + 6) = 1 := by
      rw [← pow_add, show (m + 6) + (m + 6) = 2 * (m + 6) by omega, neg_one_pow_two_mul]
    rw [hc6, hc5, hc4, hp8]
    linear_combination a ^ 2 * hsq

/-- Expression of `(matB n a b).det` as a linear combination of consecutive `(matC R k).det`
values for `7 ≤ n`. -/
theorem det_matB_eq_det_matC_comb {n : ℕ} (hn : 7 ≤ n) (a b : R) :
    (matB n a b).det =
      3 * (matC R n).det +
      (matC R (n - 1)).det * (b * (-1) ^ (n + 1) - 2) +
      2 * ((matC R (n - 2)).det - (matC R (n - 3)).det) * (1 + a * (-1) ^ n) +
      a ^ 2 :=
  det_matB_eq_det_matC_comb_of_four_le (by omega) a b

/-- Sharp closed 4-periodic formula for `(matB n a b).det` valid for all `4 ≤ n` over any
commutative ring `R`. -/
theorem det_matB_of_four_le {n : ℕ} (hn : 4 ≤ n) (a b : R) :
    (matB n a b).det =
      if n % 4 = 0 then (a - 1) ^ 2
      else if n % 4 = 1 then a ^ 2 + b + 1
      else if n % 4 = 2 then a ^ 2 + 2 * a - b
      else a ^ 2 := by
  rw [det_matB_eq_det_matC_comb_of_four_le hn a b]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let q := m / 4
  have hdiv : 4 * q + m % 4 = m := Nat.div_add_mod m 4
  rw [det_matC, det_matC, det_matC, det_matC]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h0 | h1 | h2 | h3
  · rw [show (m + 4) % 4 = 0 by omega, show (m + 4 - 1) % 4 = 3 by omega,
      show (m + 4 - 2) % 4 = 2 by omega, show (m + 4 - 3) % 4 = 1 by omega,
      show m + 4 + 1 = 2 * (2 * q + 2) + 1 by omega, show m + 4 = 2 * (2 * q + 2) by omega,
      neg_one_pow_two_mul, neg_one_pow_two_mul_add_one]
    simp; ring
  · rw [show (m + 4) % 4 = 1 by omega, show (m + 4 - 1) % 4 = 0 by omega,
      show (m + 4 - 2) % 4 = 3 by omega, show (m + 4 - 3) % 4 = 2 by omega,
      show m + 4 + 1 = 2 * (2 * q + 3) by omega, show m + 4 = 2 * (2 * q + 2) + 1 by omega,
      neg_one_pow_two_mul, neg_one_pow_two_mul_add_one]
    simp; ring
  · rw [show (m + 4) % 4 = 2 by omega, show (m + 4 - 1) % 4 = 1 by omega,
      show (m + 4 - 2) % 4 = 0 by omega, show (m + 4 - 3) % 4 = 3 by omega,
      show m + 4 + 1 = 2 * (2 * q + 3) + 1 by omega, show m + 4 = 2 * (2 * q + 3) by omega,
      neg_one_pow_two_mul, neg_one_pow_two_mul_add_one]
    simp; ring
  · rw [show (m + 4) % 4 = 3 by omega, show (m + 4 - 1) % 4 = 2 by omega,
      show (m + 4 - 2) % 4 = 1 by omega, show (m + 4 - 3) % 4 = 0 by omega,
      show m + 4 + 1 = 2 * (2 * q + 4) by omega, show m + 4 = 2 * (2 * q + 3) + 1 by omega,
      neg_one_pow_two_mul, neg_one_pow_two_mul_add_one]
    simp

/-- Closed 4-periodic formula for `(matB n a b).det` for `5 ≤ n` over any commutative ring `R`. -/
theorem det_matB {n : ℕ} (hn : 5 ≤ n) (a b : R) :
    (matB n a b).det =
      if n % 4 = 0 then (a - 1) ^ 2
      else if n % 4 = 1 then a ^ 2 + b + 1
      else if n % 4 = 2 then a ^ 2 + 2 * a - b
      else a ^ 2 :=
  det_matB_of_four_le (by omega) a b

/-- Residue-class evaluation `(matB n a b).det = (a - 1) ^ 2` when `4 ≤ n` and `n % 4 = 0`. -/
theorem det_matB_of_mod_four_eq_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) (a b : R) :
    (matB n a b).det = (a - 1) ^ 2 := by
  simp [det_matB_of_four_le hn a b, hmod]

/-- Residue-class evaluation `(matB n a b).det = a ^ 2 + b + 1` when `4 ≤ n` and `n % 4 = 1`. -/
theorem det_matB_of_mod_four_eq_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 1) (a b : R) :
    (matB n a b).det = a ^ 2 + b + 1 := by
  simp [det_matB_of_four_le hn a b, hmod]

/-- Residue-class evaluation `(matB n a b).det = a ^ 2 + 2 * a - b` when `4 ≤ n` and
`n % 4 = 2`. -/
theorem det_matB_of_mod_four_eq_two {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) (a b : R) :
    (matB n a b).det = a ^ 2 + 2 * a - b := by
  simp [det_matB_of_four_le hn a b, hmod]

/-- Residue-class evaluation `(matB n a b).det = a ^ 2` when `4 ≤ n` and `n % 4 = 3`. -/
theorem det_matB_of_mod_four_eq_three {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 3) (a b : R) :
    (matB n a b).det = a ^ 2 := by
  simp [det_matB_of_four_le hn a b, hmod]

/-- Real-parameter specialization of `(matB n a b).det` for `5 ≤ n` and `a b : ℝ`. -/
theorem det_matB_real {n : ℕ} (hn : 5 ≤ n) (a b : ℝ) :
    (matB n a b).det =
      if n % 4 = 0 then (a - 1) ^ 2
      else if n % 4 = 1 then a ^ 2 + b + 1
      else if n % 4 = 2 then a ^ 2 + 2 * a - b
      else a ^ 2 :=
  det_matB hn a b

/-- Specialization of `det_matB_of_four_le` at `(a, b) = (0, 1)`, recovering the 4-periodic
determinant values `(1, 2, -1, 0)` for `4 ≤ n`. -/
theorem det_matB_zero_one {n : ℕ} (hn : 4 ≤ n) :
    (matB n (0 : R) 1).det =
      if n % 4 = 0 then 1
      else if n % 4 = 1 then 2
      else if n % 4 = 2 then -1
      else 0 := by
  rw [det_matB_of_four_le hn (0 : R) 1]
  split_ifs <;> ring

/-- Specialization of `det_matB_of_four_le` at `(a, b) = (1, 0)`, recovering the 4-periodic
determinant values `(0, 2, 3, 1)` for `4 ≤ n`. -/
theorem det_matB_one_zero {n : ℕ} (hn : 4 ≤ n) :
    (matB n (1 : R) 0).det =
      if n % 4 = 0 then 0
      else if n % 4 = 1 then 2
      else if n % 4 = 2 then 3
      else 1 := by
  rw [det_matB_of_four_le hn (1 : R) 0]
  split_ifs <;> ring

end GeneralDeterminant

/-! ### 4. Small-Dimension Evaluations, Boundary Sharpness, and Real Benchmarks -/

section SmallDimensionsAndBenchmarks

variable {R : Type*} [CommRing R]

/-- Base value `(matB 0 a b).det = 1` for the empty `0 × 0` Toeplitz matrix. -/
theorem det_matB_zero (a b : R) : (matB 0 a b).det = 1 :=
  Matrix.det_fin_zero

/-- Small-dimension value `(matB 1 a b).det = 1` (both corner parameters are masked by the main
diagonal). -/
theorem det_matB_one (a b : R) : (matB 1 a b).det = 1 := by
  rw [Matrix.det_fin_one]
  simp [matB_apply]

/-- Small-dimension value `(matB 2 a b).det = 0` (all four entries lie inside the band
`-1 ≤ i - j ≤ 2`). -/
theorem det_matB_two (a b : R) : (matB 2 a b).det = 0 := by
  rw [Matrix.det_fin_two]
  have h00 : matB 2 a b 0 0 = 1 := by simp [matB_apply]
  have h01 : matB 2 a b 0 1 = 1 := by simp [matB_apply]
  have h10 : matB 2 a b 1 0 = 1 := by simp [matB_apply]
  have h11 : matB 2 a b 1 1 = 1 := by simp [matB_apply]
  rw [h00, h01, h10, h11, sub_self]

/-- Small-dimension value `(matB 3 a b).det = 0` (`a` at offset `-1` is masked by the superdiagonal
of ones, making rows `1` and `2` equal to `(1, 1, 1)`). -/
theorem det_matB_three (a b : R) : (matB 3 a b).det = 0 := by
  have hrow12 : ∀ j : Fin 3, matB 3 a b 1 j = matB 3 a b 2 j := by
    intro j
    have hj : (j : ℕ) < 3 := j.isLt
    rw [matB_apply, matB_apply]
    have hv1 : ((1 : Fin 3) : ℤ) = 1 := rfl
    have hv2 : ((2 : Fin 3) : ℤ) = 2 := rfl
    rw [hv1, hv2]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2) (funext hrow12)

/-- Sharpness of `3 ≤ n` in `det_matG`: at `n = 2` and `a = 3 : ℝ`, `(matG 2 3).det = 0`, whereas
`(matC ℝ 1).det - (matC ℝ 0).det + 3 * (-1) ^ 3 = -3`. -/
theorem det_matG_two_sharpness :
    (matG 2 (3 : ℝ)).det = 0 ∧
      (matG 2 (3 : ℝ)).det ≠ (matC ℝ 1).det - (matC ℝ 0).det + (3 : ℝ) * (-1) ^ (2 + 1) := by
  have hdet : (matG 2 (3 : ℝ)).det = 0 := by
    rw [Matrix.det_fin_two]
    have h00 : matG 2 (3 : ℝ) 0 0 = 1 := by simp [matG_apply]
    have h01 : matG 2 (3 : ℝ) 0 1 = 1 := by simp [matG_apply]
    have h10 : matG 2 (3 : ℝ) 1 0 = 1 := by simp [matG_apply]
    have h11 : matG 2 (3 : ℝ) 1 1 = 1 := by simp [matG_apply]
    rw [h00, h01, h10, h11, sub_self]
  refine ⟨hdet, ?_⟩
  rw [hdet, det_matC_one, det_matC_zero]
  norm_num

/-- Sharpness of `3 ≤ n` in `det_matP`: at `n = 2` and `a = 3 : ℝ`, `(matP 2 3).det = 0`, whereas
the `Nat.sub`-truncated right-hand side of Lemma 9 evaluates to `-2`. -/
theorem det_matP_two_sharpness :
    (matP 2 (3 : ℝ)).det = 0 ∧
      (matP 2 (3 : ℝ)).det ≠
        (matC ℝ (2 - 1)).det * (1 + (3 : ℝ) * (-1) ^ (2 + 1)) -
          (matC ℝ (2 - 2)).det + (matC ℝ (2 - 3)).det := by
  have hdet : (matP 2 (3 : ℝ)).det = 0 := by
    rw [Matrix.det_fin_two]
    have h00 : matP 2 (3 : ℝ) 0 0 = 1 := by simp [matP_apply]
    have h01 : matP 2 (3 : ℝ) 0 1 = 1 := by simp [matP_apply]
    have h10 : matP 2 (3 : ℝ) 1 0 = 1 := by simp [matP_apply]
    have h11 : matP 2 (3 : ℝ) 1 1 = 1 := by simp [matP_apply]
    rw [h00, h01, h10, h11, sub_self]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  simp_rw [det_matC]
  norm_num

/-- Sharpness of `4 ≤ n` in `det_matB_of_four_le` at `n = 1` (`1 % 4 = 1`):
`(matB 1 (2 : ℝ) 3).det = 1 ≠ 2 ^ 2 + 3 + 1`. -/
theorem det_matB_one_sharpness :
    (matB 1 (2 : ℝ) 3).det = 1 ∧ (matB 1 (2 : ℝ) 3).det ≠ (2 : ℝ) ^ 2 + 3 + 1 := by
  rw [det_matB_one]
  exact ⟨rfl, by norm_num⟩

/-- Sharpness of `4 ≤ n` in `det_matB_of_four_le` at `n = 2` (`2 % 4 = 2`):
`(matB 2 (2 : ℝ) 3).det = 0 ≠ 2 ^ 2 + 2 * 2 - 3`. -/
theorem det_matB_two_sharpness :
    (matB 2 (2 : ℝ) 3).det = 0 ∧ (matB 2 (2 : ℝ) 3).det ≠ (2 : ℝ) ^ 2 + 2 * 2 - 3 := by
  rw [det_matB_two]
  exact ⟨rfl, by norm_num⟩

/-- Sharpness of `4 ≤ n` in `det_matB_of_four_le` at `n = 3` (`3 % 4 = 3`):
`(matB 3 (3 : ℝ) 7).det = 0 ≠ 3 ^ 2`. -/
theorem det_matB_three_sharpness :
    (matB 3 (3 : ℝ) 7).det = 0 ∧ (matB 3 (3 : ℝ) 7).det ≠ (3 : ℝ) ^ 2 := by
  rw [det_matB_three]
  exact ⟨rfl, by norm_num⟩

/-- Concrete non-degenerate real evaluation at `n = 5` (`5 % 4 = 1`) with `a = 3, b = -5`:
`(matB 5 (3 : ℝ) (-5)).det = 5`. -/
theorem det_matB_real_five : (matB 5 (3 : ℝ) (-5)).det = 5 := by
  rw [det_matB_real (by omega) 3 (-5)]
  norm_num

/-- Concrete non-degenerate real evaluation at `n = 6` (`6 % 4 = 2`) with `a = 3, b = -5`:
`(matB 6 (3 : ℝ) (-5)).det = 20`. -/
theorem det_matB_real_six : (matB 6 (3 : ℝ) (-5)).det = 20 := by
  rw [det_matB_real (by omega) 3 (-5)]
  norm_num

/-- Concrete non-degenerate real evaluation at `n = 7` (`7 % 4 = 3`) with `a = 3, b = -5`:
`(matB 7 (3 : ℝ) (-5)).det = 9`. -/
theorem det_matB_real_seven : (matB 7 (3 : ℝ) (-5)).det = 9 := by
  rw [det_matB_real (by omega) 3 (-5)]
  norm_num

/-- Concrete non-degenerate real evaluation at `n = 8` (`8 % 4 = 0`) with `a = 3, b = -5`:
`(matB 8 (3 : ℝ) (-5)).det = 4`. -/
theorem det_matB_real_eight : (matB 8 (3 : ℝ) (-5)).det = 4 := by
  rw [det_matB_real (by omega) 3 (-5)]
  norm_num

/-- High-dimension real benchmark at `n = 10000` (`10000 % 4 = 0`) for the first benchmark setting
`(a, b) = (0, 1)`. -/
theorem det_matB_real_ten_thousand_zero_one : (matB 10000 (0 : ℝ) 1).det = 1 := by
  rw [det_matB_zero_one (by omega)]
  norm_num

/-- High-dimension real benchmark at `n = 10000` (`10000 % 4 = 0`) for the second benchmark setting
`(a, b) = (1, 0)`. -/
theorem det_matB_real_ten_thousand_one_zero : (matB 10000 (1 : ℝ) 0).det = 0 := by
  rw [det_matB_one_zero (by omega)]
  norm_num

end SmallDimensionsAndBenchmarks

end Papers.arxiv_2004_01186
