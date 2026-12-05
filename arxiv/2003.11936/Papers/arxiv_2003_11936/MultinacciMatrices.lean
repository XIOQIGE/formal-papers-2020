module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato,
   "Cryptography using generalized Fibonacci matrices with Affine-Hill cipher", arXiv:2003.11936
   (v1), https://arxiv.org/abs/2003.11936v1, DOI: https://doi.org/10.1080/09720529.2020.1838744.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2003_11936.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci ($Q_\lambda$) Matrix Powers, Determinants, and Inverses

This module formalizes Section 3 of Kalika Prasad and Hrishikesh Mahato, *Cryptography using
generalized Fibonacci matrices with Affine-Hill cipher* (`arXiv:2003.11936v1`), establishing
the algebraic properties of the $\lambda$-th order generalized Fibonacci (multinacci) matrix
$Q_\lambda$ and its bilateral integer powers $Q_\lambda^k$ under standard Lean axioms.

## Main declarations

* Order $\lambda = 2$: `multinacciQ_two`, `multinacciInvQ_two`, `multinacci_two_neg_natCast`,
  `multinacciEntryMatrix_two`, `multinacciEntryMatrix_two_neg`, `intFib_cassini`,
  `intFib_cassini_natCast`, `multinacci_two_cassini`, `det_multinacciEntryMatrix_two`,
  `isUnit_multinacciEntryMatrix_two`.
* Order $\lambda = 3$: `multinacciQ_three`, `multinacciInvQ_three`, `multinacciEntryMatrix_three`,
  `multinacciEntryMatrix_three_neg`, `printed_tribonacci_neg_col_two_ne_invQ`.
* Determinants and one-step inverse: `multinacciQ_mul_invQ`, `multinacciInvQ_mul_Q`,
  `det_multinacciQ`, `isUnit_det_multinacciQ`, `det_multinacciQ_pow`, `det_multinacciQ_zpow`,
  `det_multinacciQ_zpow_negOnePow`, `isUnit_multinacciQ_zpow`.
* Entry-matrix recurrences and powers: `multinacciEntryMatrix_zero`, `multinacciEntryMatrix_one`,
  `multinacciEntryMatrix_neg_one`, `multinacciEntryMatrix_mul_Q`,
  `multinacciInvQ_mul_entryMatrix`, `multinacciQ_int_zpow`, `multinacciQ_pow`,
  `multinacciQ_zpow`, `printed_genFeb_row0_col1_ne`, `printed_genFeb_lastRow_col1_ne`.
* Modular determinants and inverses: `det_multinacciKeyMod_zmod`,
  `det_multinacciEntryMatrix_emod`, `multinacciEntryMatrix_mul_neg`,
  `multinacciEntryMatrix_neg_mul`, `multinacciKeyMod_mul_neg`, `multinacciKeyMod_neg_mul`,
  `inv_multinacciEntryMatrix`, `inv_multinacciKeyMod`, `inv_multinacciQ_zpow`.

## Source correspondence

* `KalikaFibonacciAffine.tex`, Section 3, lines 139-183: `multinacciQ_two`, `multinacciInvQ_two`,
  `multinacci_two_neg_natCast`, `multinacciEntryMatrix_two`, `multinacciEntryMatrix_two_neg`,
  `intFib_cassini`, `intFib_cassini_natCast`, `multinacci_two_cassini`,
  `det_multinacciEntryMatrix_two`, `isUnit_multinacciEntryMatrix_two`.
* `KalikaFibonacciAffine.tex`, Section 3, lines 185-216: `multinacciQ_three`,
  `multinacciInvQ_three`, `multinacciEntryMatrix_three`, `multinacciEntryMatrix_three_neg`.
* `KalikaFibonacciAffine.tex`, Section 3.1, lines 218-339 (, ,
  Remark 1, Lemma 3.1): `det_multinacciQ`, `det_multinacciQ_pow`, `det_multinacciQ_zpow`,
  `multinacciEntryMatrix_mul_Q`, `multinacciQ_pow`, `multinacciQ_zpow`,
  `det_multinacciKeyMod_zmod`, `det_multinacciEntryMatrix_emod`.
* `KalikaFibonacciAffine.tex`, Section 3.1, lines 341-446 (,
  , Theorem 3.2): `multinacciQ_mul_invQ`, `multinacciInvQ_mul_entryMatrix`,
  `multinacciEntryMatrix_mul_neg`, `multinacciKeyMod_mul_neg`, `inv_multinacciEntryMatrix`,
  `inv_multinacciKeyMod`, `inv_multinacciQ_zpow`.

## Formalization Notes

* Equation (3.6) (lines 202-207) prints the third column of $Q_3^{-n}$ as
  $[f_{-n}, f_{-n-1}, f_{-n-2}]^T$ rather than $[f_{-n+1}, f_{-n}, f_{-n-1}]^T$; disproved at
  $n = 1$ in `printed_tribonacci_neg_col_two_ne_invQ` and repaired in
  `multinacciEntryMatrix_three_neg`.
* Equation (3.8) (, lines 256-265) shifts intermediate column-sum lower bounds;
  disproved at $\lambda = 3$, $k = 4$ in `printed_genFeb_row0_col1_ne` and
  `printed_genFeb_lastRow_col1_ne`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2003_11936

open Matrix BigOperators PaperLib

/-! ### General one-step inverse and determinant of $Q_\lambda$ -/

/-- Right inverse identity $Q_\lambda Q_\lambda^{-1} = I_\lambda$ over any commutative ring `R`
for $\lambda \ge 1$. -/
theorem multinacciQ_mul_invQ (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    multinacciQ R lam * multinacciInvQ R lam = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) = 0
  · simp_rw [show ∀ x : Fin lam, multinacciQ R lam i x = 1 from
      fun x ↦ by simp [multinacciQ_apply, hi], one_mul]
    let xLast : Fin lam := ⟨lam - 1, Nat.sub_lt hlam Nat.one_pos⟩
    have hnlt : ¬ ((xLast : ℕ) + 1 < lam) := by dsimp [xLast]; omega
    by_cases hj : (j : ℕ) = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [hij, ↓reduceIte]; rw [Finset.sum_eq_single xLast]
      · simp [multinacciInvQ_apply, hnlt, hj]
      · intro x _ hx
        have hlt : (x : ℕ) + 1 < lam := by
          have := x.isLt; have : (x : ℕ) ≠ lam - 1 := fun h ↦ hx (Fin.ext h); omega
        simp [multinacciInvQ_apply, hlt, hj]
      · simp
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      let x0 : Fin lam := ⟨(j : ℕ) - 1, by omega⟩
      have hx0_ne : x0 ≠ xLast := fun h ↦ by
        have hv := congrArg Fin.val h; have := j.isLt; dsimp [x0, xLast] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx0_ne.symm, Finset.mem_univ xLast⟩)]
      have hx0_lt : (x0 : ℕ) + 1 < lam := by dsimp [x0]; have := j.isLt; omega
      have hx0_eq : (j : ℕ) = (x0 : ℕ) + 1 := by dsimp [x0]; omega
      have hrest : ∑ x ∈ (Finset.univ.erase x0).erase xLast, multinacciInvQ R lam x j = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxL : (x : ℕ) ≠ lam - 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hx0' : (x : ℕ) ≠ (j : ℕ) - 1 :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hlt : (x : ℕ) + 1 < lam := by have := x.isLt; omega
        simp [multinacciInvQ_apply, hlt, show (j : ℕ) ≠ (x : ℕ) + 1 by omega]
      rw [show multinacciInvQ R lam x0 j = 1 by simp [multinacciInvQ_apply, hx0_lt, hx0_eq],
        show multinacciInvQ R lam xLast j = -1 by simp [multinacciInvQ_apply, hnlt, hj], hrest]
      ring
  · let x1 : Fin lam := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single x1]
    · have hx1_eq : (x1 : ℕ) + 1 = (i : ℕ) := by dsimp [x1]; omega
      rw [multinacciQ_apply, multinacciInvQ_apply]
      simp only [hi, hx1_eq, Fin.is_lt, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hij (Fin.ext h.symm)]
    · intro x _ hx
      simp [multinacciQ_apply, hi,
        show (x : ℕ) + 1 ≠ (i : ℕ) from fun h ↦ hx (Fin.ext (by dsimp [x1]; omega))]
    · simp

/-- For $\lambda \ge 1$, the determinant of $Q_\lambda$ over any commutative ring `R` is
$(-1)^{\lambda - 1}$. -/
theorem det_multinacciQ (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    (multinacciQ R lam).det = (-1 : R) ^ (lam - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlam)
  rw [Matrix.det_succ_column (multinacciQ R (m + 1)) (Fin.last m),
    Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hsub : (multinacciQ R (m + 1)).submatrix (0 : Fin (m + 1)).succAbove
        (Fin.last m).succAbove = (1 : Matrix (Fin m) (Fin m) R) := by
      ext a b; rw [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        Matrix.one_apply, multinacciQ_apply]; split_ifs <;> simp_all [Fin.ext_iff]
    rw [show multinacciQ R (m + 1) 0 (Fin.last m) = 1 by simp [multinacciQ_apply], hsub,
      Matrix.det_one]; simp
  · intro i _ hi0
    have hQ : multinacciQ R (m + 1) i (Fin.last m) = 0 := by
      rw [multinacciQ_apply]; have := i.isLt
      split_ifs with h1 h2
      · exact absurd (Fin.ext h1) hi0
      · dsimp [Fin.last] at h2; omega
      · rfl
    rw [hQ]; ring
  · simp

/-- For $\lambda \ge 1$, the determinant of `multinacciQ R lam` is a unit in `R`. -/
theorem isUnit_det_multinacciQ (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    IsUnit (multinacciQ R lam).det := by
  rw [det_multinacciQ R hlam]; exact isUnit_one.neg.pow (lam - 1)

/-- The explicit inverse of `multinacciQ R lam` is `multinacciInvQ R lam`. -/
theorem inv_multinacciQ (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    (multinacciQ R lam)⁻¹ = multinacciInvQ R lam :=
  Matrix.inv_eq_right_inv (multinacciQ_mul_invQ R hlam)

/-- Left inverse identity $Q_\lambda^{-1} Q_\lambda = I_\lambda$ over any commutative ring `R`
for $\lambda \ge 1$. -/
theorem multinacciInvQ_mul_Q (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    multinacciInvQ R lam * multinacciQ R lam = 1 := by
  rw [← inv_multinacciQ R hlam, Matrix.nonsing_inv_mul _ (isUnit_det_multinacciQ R hlam)]

/-- Determinant of natural powers: $\det(Q_\lambda^k) = ((-1)^{\lambda - 1})^k =
(-1)^{(\lambda - 1) k}$ for all $k \in \mathbb{N}$ and $\lambda \ge 1$. -/
theorem det_multinacciQ_pow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℕ) :
    (multinacciQ R lam ^ k).det = ((-1 : R) ^ (lam - 1)) ^ k ∧
      (multinacciQ R lam ^ k).det = (-1 : R) ^ ((lam - 1) * k) := by
  rw [Matrix.det_pow, det_multinacciQ R hlam, ← pow_mul]; exact ⟨rfl, rfl⟩

/-- Determinant of bilateral integer powers: for all $k \in \mathbb{Z}$ and $\lambda \ge 1$,
$\det(Q_\lambda^k)$ equals $(((-1)^{\lambda - 1})^k : R)$ in $R^\times$ and
$((-1)^{(\lambda - 1) k} : R)$. -/
theorem det_multinacciQ_zpow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciQ R lam ^ k).det = ((((-1 : Rˣ) ^ (lam - 1)) ^ k : Rˣ) : R) ∧
      (multinacciQ R lam ^ k).det = (((-1 : Rˣ) ^ (((lam - 1 : ℕ) : ℤ) * k) : Rˣ) : R) := by
  have hmul : (((-1 : Rˣ) ^ (lam - 1)) ^ k : Rˣ) = (-1 : Rˣ) ^ (((lam - 1 : ℕ) : ℤ) * k) := by
    rw [← zpow_natCast (-1 : Rˣ) (lam - 1), ← _root_.zpow_mul]
  have hdet_invQ : (multinacciInvQ R lam).det = (-1 : R) ^ (lam - 1) := by
    have hd := congrArg Matrix.det (multinacciQ_mul_invQ R hlam)
    rw [Matrix.det_mul, Matrix.det_one, det_multinacciQ R hlam] at hd
    calc (multinacciInvQ R lam).det
        = ((-1 : R) ^ (lam - 1) * (-1 : R) ^ (lam - 1)) * (multinacciInvQ R lam).det := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : R) ^ (lam - 1) * ((-1 : R) ^ (lam - 1) * (multinacciInvQ R lam).det) := by ring
      _ = (-1 : R) ^ (lam - 1) := by rw [hd, mul_one]
  have h1 : (multinacciQ R lam ^ k).det = ((((-1 : Rˣ) ^ (lam - 1)) ^ k : Rˣ) : R) := by
    rcases k with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Matrix.det_pow,
        det_multinacciQ R hlam, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one]
    · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, Matrix.zpow_neg_natCast,
        ← Matrix.inv_pow', inv_multinacciQ R hlam, Matrix.det_pow, hdet_invQ, _root_.zpow_neg,
        ← _root_.inv_zpow, zpow_natCast,
        show ((-1 : Rˣ) ^ (lam - 1))⁻¹ = (-1 : Rˣ) ^ (lam - 1) by rw [← inv_pow, inv_neg, inv_one],
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact ⟨h1, hmul ▸ h1⟩

/-- Sign-character form of the determinant identity:
$\det(Q_\lambda^k) = (((\lambda - 1) k).\mathrm{negOnePow} : R)$ for $\lambda \ge 1$ and
$k \in \mathbb{Z}$. -/
theorem det_multinacciQ_zpow_negOnePow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) :
    (multinacciQ R lam ^ k).det = ((((lam - 1 : ℕ) : ℤ) * k).negOnePow : R) := by
  rw [(det_multinacciQ_zpow R hlam k).2, Int.coe_negOnePow]
  rcases ((lam - 1 : ℕ) : ℤ) * k with m | m
  · simp [Units.val_pow_eq_pow_val]
  · rw [show (Int.negSucc m).natAbs = m + 1 from rfl,
      show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega, _root_.zpow_neg, ← _root_.inv_zpow,
      inv_neg, inv_one, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- Every integer power `multinacciQ R lam ^ k` is a unit when `0 < lam`. -/
theorem isUnit_multinacciQ_zpow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    IsUnit (multinacciQ R lam ^ k) := by
  rw [Matrix.isUnit_iff_isUnit_det]; exact (isUnit_det_multinacciQ R hlam).det_zpow k

/-! ### General multinacci entry matrix recurrences, powers, modular determinants, and inverses -/

private theorem multinacci_neg_one_of_pos {lam : ℕ} (hlam : 0 < lam) :
    multinacci lam (-1) = 1 := by
  rw [multinacci_eq_sub_sum hlam (-1), show (-1 : ℤ) + lam = lam - 1 by ring,
    multinacci_sub_one hlam]
  suffices ∑ m ∈ Finset.Ico 1 lam, multinacci lam (-1 + (m : ℤ)) = 0 by rw [this, sub_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm; rw [show (-1 : ℤ) + m = ((m - 1 : ℕ) : ℤ) by omega]
  exact multinacci_eq_zero_of_lt (by omega)

private theorem multinacci_neg_two_of_two_le {lam : ℕ} (hlam : 2 ≤ lam) :
    multinacci lam (-2) = -1 := by
  have hpos : 0 < lam := by omega
  rw [multinacci_eq_sub_sum hpos (-2), show (-2 : ℤ) + lam = ((lam - 2 : ℕ) : ℤ) by omega,
    multinacci_eq_zero_of_lt (by omega)]
  have hIco : Finset.Ico 1 lam = insert 1 (Finset.Ico 2 lam) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), show (-2 : ℤ) + ((1 : ℕ) : ℤ) = -1 by norm_num,
    multinacci_neg_one_of_pos hpos]
  suffices ∑ m ∈ Finset.Ico 2 lam, multinacci lam (-2 + (m : ℕ)) = 0 by rw [this]; ring
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm; rw [show (-2 : ℤ) + m = ((m - 2 : ℕ) : ℤ) by omega]
  exact multinacci_eq_zero_of_lt (by omega)

private theorem multinacci_neg_nat_eq_zero {lam r : ℕ} (hr3 : 3 ≤ r) (hrlam : r ≤ lam) :
    multinacci lam (-(r : ℤ)) = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [multinacci_eq_sub_sum (by omega) (-(r : ℤ)),
      show -(r : ℤ) + lam = ((lam - r : ℕ) : ℤ) by omega, multinacci_eq_zero_of_lt (by omega)]
    have hm1 : r - 2 ∈ Finset.Ico 1 lam := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hm2 : r - 1 ∈ (Finset.Ico 1 lam).erase (r - 2) := by
      rw [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
      show -(r : ℤ) + ((r - 2 : ℕ) : ℤ) = -2 by omega,
      show -(r : ℤ) + ((r - 1 : ℕ) : ℤ) = -1 by omega,
      multinacci_neg_two_of_two_le (by omega), multinacci_neg_one_of_pos (by omega)]
    suffices ∑ m ∈ ((Finset.Ico 1 lam).erase (r - 2)).erase (r - 1),
        multinacci lam (-(r : ℤ) + (m : ℤ)) = 0 by rw [this]; ring
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_ne1 : m ≠ r - 1 := (Finset.mem_erase.mp hm).1
    have hm_ne2 : m ≠ r - 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    have hm_ico := Finset.mem_Ico.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    by_cases hmr : m < r
    · rw [show -(r : ℤ) + m = -((r - m : ℕ) : ℤ) by omega]
      exact ih (r - m) (by omega) (by omega) (by omega)
    · rw [show -(r : ℤ) + m = ((m - r : ℕ) : ℤ) by omega]
      exact multinacci_eq_zero_of_lt (by omega)

private theorem multinacci_window {lam : ℕ} (hlam : 0 < lam) {t : ℤ}
    (hlo : -(lam : ℤ) ≤ t) (hhi : t ≤ (lam : ℤ) - 2) :
    multinacci lam t = if t = -1 then 1 else if t = -2 then -1 else 0 := by
  split_ifs with ht1 ht2
  · exact ht1 ▸ multinacci_neg_one_of_pos hlam
  · exact ht2 ▸ multinacci_neg_two_of_two_le (by omega)
  · by_cases hnn : 0 ≤ t
    · lift t to ℕ using hnn; exact multinacci_eq_zero_of_lt (by omega)
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
      exact multinacci_neg_nat_eq_zero (by omega) (by omega)

/-- At exponent $k = 0$, `multinacciEntryMatrix lam 0` equals the identity matrix. -/
@[simp]
theorem multinacciEntryMatrix_zero (lam : ℕ) : multinacciEntryMatrix lam 0 = 1 := by
  rcases eq_or_ne lam 0 with rfl | h0
  · ext i; exact Fin.elim0 i
  · have hlam : 0 < lam := Nat.pos_of_ne_zero h0
    ext i j; rw [multinacciEntryMatrix_apply, Matrix.one_apply]
    have hcongr : ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (0 - 1 - (i : ℕ) + (m : ℤ)) =
        ∑ m ∈ Finset.Ico (j : ℕ) lam,
          (if m = (i : ℕ) then (1 : ℤ) else if m + 1 = (i : ℕ) then -1 else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm; have := i.isLt
      rw [multinacci_window hlam (by omega) (by omega)]; split_ifs <;> omega
    rw [hcongr]; split_ifs with hij
    · subst hij; rw [Finset.sum_eq_single (i : ℕ)]
      · simp
      · intro m hm hmi; rw [Finset.mem_Ico] at hm; simp [hmi, show m + 1 ≠ (i : ℕ) by omega]
      · intro hi_mem; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, i.isLt⟩) hi_mem
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · have hm1 : (i : ℕ) ∈ Finset.Ico (j : ℕ) lam := Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
        have hm2 : (i : ℕ) - 1 ∈ (Finset.Ico (j : ℕ) lam).erase (i : ℕ) := by
          rw [Finset.mem_erase, Finset.mem_Ico]; have := i.isLt; omega
        rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
        have hrest : ∑ m ∈ ((Finset.Ico (j : ℕ) lam).erase (i : ℕ)).erase ((i : ℕ) - 1),
            (if m = (i : ℕ) then (1 : ℤ) else if m + 1 = (i : ℕ) then -1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have h1 : m ≠ (i : ℕ) - 1 := (Finset.mem_erase.mp hm).1
          have h2 : m ≠ (i : ℕ) := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          split_ifs <;> omega
        rw [hrest]; split_ifs <;> omega
      · refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm; have : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        split_ifs <;> omega

/-- Forward recurrence step $Q_\lambda^k Q_\lambda = Q_\lambda^{k+1}$ on explicit multinacci entry
matrices. -/
theorem multinacciEntryMatrix_mul_Q {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciEntryMatrix lam k * multinacciQ ℤ lam = multinacciEntryMatrix lam (k + 1) := by
  ext i j; rw [Matrix.mul_apply]
  let x0 : Fin lam := ⟨0, hlam⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
    show multinacciEntryMatrix lam k i x0 * multinacciQ ℤ lam x0 j =
      multinacci lam (k + lam - 1 - (i : ℕ)) by
      rw [multinacciEntryMatrix_col_zero hlam k i]; simp [multinacciQ_apply, x0]]
  by_cases hj : (j : ℕ) + 1 < lam
  · let x1 : Fin lam := ⟨(j : ℕ) + 1, hj⟩
    have hx1_mem : x1 ∈ Finset.univ.erase x0 :=
      Finset.mem_erase.mpr ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [x1, x0] at hv; omega,
        Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem x1 hx1_mem]
    · rw [show multinacciQ ℤ lam x1 j = 1 by simp [multinacciQ_apply, x1], mul_one,
        multinacciEntryMatrix_apply, multinacciEntryMatrix_apply]; dsimp [x1]
      have hbij : ∑ m ∈ Finset.Ico ((j : ℕ) + 1) lam, multinacci lam (k - 1 - (i : ℕ) + (m : ℤ)) =
          ∑ m' ∈ Finset.Ico (j : ℕ) (lam - 1),
            multinacci lam (k + 1 - 1 - (i : ℕ) + (m' : ℤ)) :=
        Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
          (fun a ha b hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
          (fun m' hm' ↦ by
            rw [Finset.mem_Ico] at hm'
            exact ⟨m' + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm; congr 1; omega)
      have hsplit : Finset.Ico (j : ℕ) lam = insert (lam - 1) (Finset.Ico (j : ℕ) (lam - 1)) := by
        ext m'; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hbij, hsplit, Finset.sum_insert (by simp)]; congr 2; omega
    · intro x hx hxx1
      have hx0' : (x : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp [multinacciQ_apply, hx0', show (j : ℕ) + 1 ≠ (x : ℕ) from fun h ↦ hxx1 (Fin.ext h.symm)]
  · have hj_eq : j = ⟨lam - 1, Nat.sub_lt hlam Nat.one_pos⟩ := by
      have := j.isLt; exact Fin.ext (by dsimp; omega)
    have hrest : ∑ x ∈ Finset.univ.erase x0,
        multinacciEntryMatrix lam k i x * multinacciQ ℤ lam x j = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0' : (x : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have := x.isLt
      simp [multinacciQ_apply, hx0', show (j : ℕ) + 1 ≠ (x : ℕ) by omega]
    rw [hrest, add_zero, hj_eq, multinacciEntryMatrix_col_last hlam (k + 1) i]; congr 1; ring

/-- Backward recurrence step $Q_\lambda^{-1} Q_\lambda^k = Q_\lambda^{k-1}$ on explicit multinacci
entry matrices, proved directly from the backward recurrence. -/
theorem multinacciInvQ_mul_entryMatrix {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciInvQ ℤ lam * multinacciEntryMatrix lam k = multinacciEntryMatrix lam (k - 1) := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < lam
  · let x1 : Fin lam := ⟨(i : ℕ) + 1, hi⟩
    rw [Finset.sum_eq_single x1]
    · simp only [multinacciInvQ_apply, hi, ↓reduceIte, x1, one_mul, multinacciEntryMatrix_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
    · intro x _ hx
      simp [multinacciInvQ_apply, hi, show (x : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hx (Fin.ext h)]
    · simp
  · have hi_eq : (i : ℕ) = lam - 1 := by have := i.isLt; omega
    let x0 : Fin lam := ⟨0, hlam⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
    have hx0 : multinacciInvQ ℤ lam i x0 * multinacciEntryMatrix lam k x0 j =
        ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (k - 1 + (m : ℤ)) := by
      rw [show multinacciInvQ ℤ lam i x0 = 1 by simp [multinacciInvQ_apply, hi, x0], one_mul,
        multinacciEntryMatrix_apply]; dsimp [x0]; simp
    have hrest :
        ∑ x ∈ Finset.univ.erase x0, multinacciInvQ ℤ lam i x * multinacciEntryMatrix lam k x j =
          -∑ x ∈ Finset.univ.erase x0,
            ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (k - 1 - (x : ℕ) + (m : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_ne0 : (x : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      rw [show multinacciInvQ ℤ lam i x = -1 by simp [multinacciInvQ_apply, hi, hx_ne0],
        neg_one_mul, multinacciEntryMatrix_apply]
    rw [hx0, hrest, Finset.sum_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      multinacciEntryMatrix_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbij : ∑ x ∈ Finset.univ.erase x0, multinacci lam (k - 1 - (x : ℕ) + (m : ℤ)) =
        ∑ r ∈ Finset.Ico 1 lam, multinacci lam ((k - 1 - (lam : ℤ) + (m : ℤ)) + (r : ℤ)) :=
      Finset.sum_bij (fun x _ ↦ lam - (x : ℕ))
        (fun x hx ↦ by
          have : (x : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have := x.isLt; rw [Finset.mem_Ico]; omega)
        (fun a _ b _ _ ↦ by have := a.isLt; have := b.isLt; exact Fin.ext (by omega))
        (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          refine ⟨⟨lam - r, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
            by dsimp; omega⟩
          have hv := congrArg Fin.val h; dsimp [x0] at hv; omega)
        (fun x _ ↦ by have := x.isLt; congr 1; omega)
    rw [hbij, show k - 1 - 1 - (i : ℕ) + (m : ℤ) = k - 1 - (lam : ℤ) + (m : ℤ) by omega]
    have hrec := multinacci_eq_sub_sum hlam (k - 1 - (lam : ℤ) + (m : ℤ))
    rw [show (k - 1 - (lam : ℤ) + (m : ℤ)) + (lam : ℤ) = k - 1 + (m : ℤ) by ring] at hrec
    exact hrec.symm

/-- Negative-exponent shift $Q_\lambda^{-1} Q_\lambda^{-k} = Q_\lambda^{-(k+1)}$ on explicit
multinacci entry matrices. -/
theorem multinacciInvQ_mul_entryMatrix_neg {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciInvQ ℤ lam * multinacciEntryMatrix lam (-k) =
      multinacciEntryMatrix lam (-(k + 1)) := by
  simpa [show -k - 1 = -(k + 1) by ring] using multinacciInvQ_mul_entryMatrix hlam (-k)

/-- At exponent $k = 1$, `multinacciEntryMatrix lam 1` equals `multinacciQ ℤ lam`. -/
@[simp]
theorem multinacciEntryMatrix_one (lam : ℕ) :
    multinacciEntryMatrix lam 1 = multinacciQ ℤ lam := by
  rcases eq_or_ne lam 0 with rfl | h0
  · ext i; exact Fin.elim0 i
  · simpa using (multinacciEntryMatrix_mul_Q (Nat.pos_of_ne_zero h0) 0).symm

/-- At exponent $k = -1$, `multinacciEntryMatrix lam (-1)` equals `multinacciInvQ ℤ lam` for
$\lambda \ge 1$. -/
@[simp]
theorem multinacciEntryMatrix_neg_one {lam : ℕ} (hlam : 0 < lam) :
    multinacciEntryMatrix lam (-1) = multinacciInvQ ℤ lam := by
  simpa using (multinacciInvQ_mul_entryMatrix hlam 0).symm

/-- Right inverse identity `multinacciEntryMatrix lam k * multinacciEntryMatrix lam (-k) = 1` for
all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciEntryMatrix_mul_neg {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciEntryMatrix lam k * multinacciEntryMatrix lam (-k) = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc multinacciEntryMatrix lam ((m : ℤ) + 1) * multinacciEntryMatrix lam (-((m : ℤ) + 1))
        = (multinacciEntryMatrix lam (m : ℤ) * multinacciQ ℤ lam) *
            (multinacciInvQ ℤ lam * multinacciEntryMatrix lam (-(m : ℤ))) := by
          rw [multinacciEntryMatrix_mul_Q hlam, multinacciInvQ_mul_entryMatrix_neg hlam]
      _ = multinacciEntryMatrix lam (m : ℤ) * (multinacciQ ℤ lam * multinacciInvQ ℤ lam) *
            multinacciEntryMatrix lam (-(m : ℤ)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [multinacciQ_mul_invQ ℤ hlam, Matrix.mul_one, ih]
  | pred m ih =>
    have hstep : multinacciEntryMatrix lam (-(m : ℤ) - 1) * multinacciQ ℤ lam =
        multinacciEntryMatrix lam (-(m : ℤ)) := by
      simpa [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] using
        multinacciEntryMatrix_mul_Q hlam (-(m : ℤ) - 1)
    have hstep2 : multinacciInvQ ℤ lam * multinacciEntryMatrix lam ((m : ℤ) + 1) =
        multinacciEntryMatrix lam (m : ℤ) := by
      simpa using multinacciInvQ_mul_entryMatrix hlam ((m : ℤ) + 1)
    calc multinacciEntryMatrix lam (-(m : ℤ) - 1) * multinacciEntryMatrix lam (-(-(m : ℤ) - 1))
        = (multinacciEntryMatrix lam (-(m : ℤ) - 1) * (multinacciQ ℤ lam * multinacciInvQ ℤ lam)) *
            multinacciEntryMatrix lam ((m : ℤ) + 1) := by
          rw [show -(-(m : ℤ) - 1) = (m : ℤ) + 1 by ring, multinacciQ_mul_invQ ℤ hlam,
            Matrix.mul_one]
      _ = (multinacciEntryMatrix lam (-(m : ℤ) - 1) * multinacciQ ℤ lam) *
            (multinacciInvQ ℤ lam * multinacciEntryMatrix lam ((m : ℤ) + 1)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hstep, hstep2]; simpa using ih

/-- Left inverse identity `multinacciEntryMatrix lam (-k) * multinacciEntryMatrix lam k = 1` for
all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciEntryMatrix_neg_mul {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciEntryMatrix lam (-k) * multinacciEntryMatrix lam k = 1 := by
  simpa using multinacciEntryMatrix_mul_neg hlam (-k)

/-- Explicit matrix inverse `(multinacciEntryMatrix lam k)⁻¹ = multinacciEntryMatrix lam (-k)`
for $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem inv_multinacciEntryMatrix {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciEntryMatrix lam k)⁻¹ = multinacciEntryMatrix lam (-k) :=
  Matrix.inv_eq_right_inv (multinacciEntryMatrix_mul_neg hlam k)

private theorem map_intCast_multinacciQ (R : Type*) [CommRing R] (lam : ℕ) :
    (Int.castRingHom R).mapMatrix (multinacciQ ℤ lam) = multinacciQ R lam := by
  ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, multinacciQ_apply, multinacciQ_apply]
  split_ifs <;> simp

private theorem map_intCast_multinacciEntryMatrix (R : Type*) [CommRing R] (lam : ℕ) (k : ℤ) :
    (Int.castRingHom R).mapMatrix (multinacciEntryMatrix lam k) = multinacciKeyMod R lam k := by
  rw [multinacciKeyMod_def]; rfl

/-- Right inverse identity `multinacciKeyMod R lam k * multinacciKeyMod R lam (-k) = 1` over any
commutative ring `R` for $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciKeyMod_mul_neg (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciKeyMod R lam k * multinacciKeyMod R lam (-k) = 1 := by
  rw [← map_intCast_multinacciEntryMatrix, ← map_intCast_multinacciEntryMatrix, ← map_mul,
    multinacciEntryMatrix_mul_neg hlam k, map_one]

/-- Left inverse identity `multinacciKeyMod R lam (-k) * multinacciKeyMod R lam k = 1` over any
commutative ring `R` for $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciKeyMod_neg_mul (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciKeyMod R lam (-k) * multinacciKeyMod R lam k = 1 := by
  simpa using multinacciKeyMod_mul_neg R hlam (-k)

/-- Explicit matrix inverse `(multinacciKeyMod R lam k)⁻¹ = multinacciKeyMod R lam (-k)` over any
commutative ring `R` for $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem inv_multinacciKeyMod (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciKeyMod R lam k)⁻¹ = multinacciKeyMod R lam (-k) :=
  Matrix.inv_eq_right_inv (multinacciKeyMod_mul_neg R hlam k)

/-- Integer power formula $Q_\lambda^k = \mathrm{multinacciEntryMatrix}\;\lambda\;k$ over
$\mathbb{Z}$ for $\lambda \ge 1$ and all $k \in \mathbb{Z}$. -/
theorem multinacciQ_int_zpow {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciQ ℤ lam ^ k = multinacciEntryMatrix lam k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Matrix.zpow_add_one (isUnit_det_multinacciQ ℤ hlam), ih, multinacciEntryMatrix_mul_Q hlam]
  | pred m ih =>
    rw [Matrix.zpow_sub_one (isUnit_det_multinacciQ ℤ hlam), ih, inv_multinacciQ ℤ hlam]
    have hmul := congrArg (· * multinacciInvQ ℤ lam)
      (multinacciEntryMatrix_mul_Q hlam (-(m : ℤ) - 1))
    rw [Matrix.mul_assoc, multinacciQ_mul_invQ ℤ hlam, Matrix.mul_one,
      show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hmul
    exact hmul.symm

/-- Natural-exponent power identity $Q_\lambda^k = \mathrm{multinacciKeyMod}\;R\;\lambda\;k$ over
any commutative ring `R` for $\lambda \ge 1$ and $k \in \mathbb{N}$. -/
theorem multinacciQ_pow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℕ) :
    multinacciQ R lam ^ k = multinacciKeyMod R lam k := by
  have hint : multinacciQ ℤ lam ^ k = multinacciEntryMatrix lam k := by
    rw [← zpow_natCast, multinacciQ_int_zpow hlam]
  calc multinacciQ R lam ^ k
      = ((Int.castRingHom R).mapMatrix (multinacciQ ℤ lam)) ^ k := by rw [map_intCast_multinacciQ]
    _ = (Int.castRingHom R).mapMatrix (multinacciQ ℤ lam ^ k) := (map_pow _ _ _).symm
    _ = multinacciKeyMod R lam k := by rw [hint, map_intCast_multinacciEntryMatrix]

/-- Bilateral integer-exponent power identity $Q_\lambda^k =
\mathrm{multinacciKeyMod}\;R\;\lambda\;k$ over any commutative ring `R` for $\lambda \ge 1$ and
all $k \in \mathbb{Z}$. -/
theorem multinacciQ_zpow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciQ R lam ^ k = multinacciKeyMod R lam k := by
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, multinacciQ_pow R hlam n]
  · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, Matrix.zpow_neg_natCast,
      multinacciQ_pow R hlam (n + 1), inv_multinacciKeyMod R hlam]

/-- Power-inverse identity $(Q_\lambda^k)^{-1} = Q_\lambda^{-k}$ over any commutative ring `R`
for $\lambda \ge 1$ and all $k \in \mathbb{Z}$. -/
theorem inv_multinacciQ_zpow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciQ R lam ^ k)⁻¹ = multinacciQ R lam ^ (-k) := by
  rw [multinacciQ_zpow R hlam k, multinacciQ_zpow R hlam (-k), inv_multinacciKeyMod R hlam]

private theorem det_map_intCast_zmod (p lam : ℕ) (K : Matrix (Fin lam) (Fin lam) ℤ) :
    (K.map (Int.castRingHom (ZMod p))).det = (K.det : ZMod p) := by
  simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom (ZMod p)) K).symm

/-- Modular determinant identity over `ZMod p`: the determinant of
`multinacciKeyMod (ZMod p) lam k` coincides with `((multinacciEntryMatrix lam k).det : ZMod p)`. -/
theorem det_multinacciKeyMod_zmod (p lam : ℕ) (k : ℤ) :
    (multinacciKeyMod (ZMod p) lam k).det = ((multinacciEntryMatrix lam k).det : ZMod p) := by
  rw [multinacciKeyMod_def, det_map_intCast_zmod]

private theorem det_emod_eq_det_map_emod (p lam : ℕ) (K : Matrix (Fin lam) (Fin lam) ℤ) :
    K.det % (p : ℤ) = (K.map fun x ↦ x % (p : ℤ)).det % (p : ℤ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [← ZMod.intCast_eq_intCast_iff', ← det_map_intCast_zmod, ← det_map_intCast_zmod]
    congr 1; ext i j; simp [Matrix.map_apply, ZMod.intCast_mod]

/-- Integer remainder form of the modular determinant identity for generalized Fibonacci matrices:
$\det(Q_\lambda^k) \bmod p = \det(Q_\lambda^k \bmod p) \bmod p$ for every modulus `p : ℕ`. -/
theorem det_multinacciEntryMatrix_emod (p lam : ℕ) (k : ℤ) :
    (multinacciEntryMatrix lam k).det % (p : ℤ) =
      ((multinacciEntryMatrix lam k).map fun x ↦ x % (p : ℤ)).det % (p : ℤ) :=
  det_emod_eq_det_map_emod p lam (multinacciEntryMatrix lam k)

/-! ### Order $\lambda = 2$: Fibonacci $Q_2$ matrix and Cassini's identity -/

/-- Explicit $2 \times 2$ form of the Fibonacci companion matrix $Q_2$. -/
theorem multinacciQ_two (R : Type*) [CommRing R] :
    multinacciQ R 2 = Matrix.of ![![1, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [multinacciQ_apply]

/-- Explicit $2 \times 2$ form of the inverse Fibonacci matrix $Q_2^{-1}$. -/
theorem multinacciInvQ_two (R : Type*) [CommRing R] :
    multinacciInvQ R 2 = Matrix.of ![![0, 1], ![1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [multinacciInvQ_apply]

/-- Negative Fibonacci reflection identity $f_{-n} = (-1)^{n+1} f_n$ for all $n \in \mathbb{N}$. -/
theorem multinacci_two_neg_natCast (n : ℕ) :
    multinacci 2 (-(n : ℤ)) = (-1) ^ (n + 1) * multinacci 2 n := by
  rw [multinacci_two_eq_intFib, multinacci_two_eq_intFib, Int.fib_neg_natCast, Int.fib_natCast]

/-- Explicit $2 \times 2$ Fibonacci entry formula for `multinacciEntryMatrix 2 n`. -/
theorem multinacciEntryMatrix_two (n : ℤ) :
    multinacciEntryMatrix 2 n =
      Matrix.of ![![Int.fib (n + 1), Int.fib n], ![Int.fib n, Int.fib (n - 1)]] := by
  ext i j; fin_cases j <;> dsimp
  · have h := multinacciEntryMatrix_col_zero (by decide : 0 < 2) n i
    change multinacciEntryMatrix 2 n i 0 = _ at h
    rw [h, multinacci_two_eq_intFib]; fin_cases i <;> dsimp <;> (congr 1; ring)
  · have h := multinacciEntryMatrix_col_last (by decide : 0 < 2) n i
    change multinacciEntryMatrix 2 n i 1 = _ at h
    rw [h, multinacci_two_eq_intFib]; fin_cases i <;> dsimp <;> (congr 1; ring)

/-- Integer power $Q_2^n$ in terms of `Int.fib` for all $n \in \mathbb{Z}$. -/
theorem multinacciQ_two_int_zpow (n : ℤ) :
    multinacciQ ℤ 2 ^ n =
      Matrix.of ![![Int.fib (n + 1), Int.fib n], ![Int.fib n, Int.fib (n - 1)]] := by
  rw [multinacciQ_int_zpow (by decide : 0 < 2), multinacciEntryMatrix_two]

/-- Explicit $2 \times 2$ inverse Fibonacci matrix `multinacciEntryMatrix 2 (-n)` for all
$n \in \mathbb{Z}$. -/
theorem multinacciEntryMatrix_two_neg (n : ℤ) :
    multinacciEntryMatrix 2 (-n) =
      Matrix.of ![![Int.fib (-n + 1), Int.fib (-n)], ![Int.fib (-n), Int.fib (-n - 1)]] :=
  multinacciEntryMatrix_two (-n)

/-- Explicit inverse $(Q_2^n)^{-1}$ in terms of negative-index Fibonacci numbers. -/
theorem inv_multinacciQ_two_int_zpow (n : ℤ) :
    (multinacciQ ℤ 2 ^ n)⁻¹ =
      Matrix.of ![![Int.fib (-n + 1), Int.fib (-n)], ![Int.fib (-n), Int.fib (-n - 1)]] := by
  rw [inv_multinacciQ_zpow ℤ (by decide : 0 < 2), multinacciQ_int_zpow (by decide : 0 < 2),
    multinacciEntryMatrix_two_neg]

/-- Determinant expression $\det(Q_2^n) = f_{n+1} f_{n-1} - f_n^2$ for all $n \in \mathbb{Z}$. -/
theorem det_multinacciEntryMatrix_two_eq_fib (n : ℤ) :
    (multinacciEntryMatrix 2 n).det = Int.fib (n + 1) * Int.fib (n - 1) - Int.fib n ^ 2 := by
  rw [multinacciEntryMatrix_two, Matrix.det_fin_two]; simp [sq]

/-- Cassini's identity on all integers: $f_{n-1} f_{n+1} - f_n^2 = (-1)^n$ for every
$n \in \mathbb{Z}$. -/
theorem intFib_cassini (n : ℤ) :
    Int.fib (n - 1) * Int.fib (n + 1) - Int.fib n ^ 2 = (n.negOnePow : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hf1 : Int.fib ((m : ℤ) - 1) = Int.fib ((m : ℤ) + 1) - Int.fib (m : ℤ) := by
      have h := Int.fib_add_two ((m : ℤ) - 1)
      rw [show (m : ℤ) - 1 + 2 = (m : ℤ) + 1 by ring,
        show (m : ℤ) - 1 + 1 = (m : ℤ) by ring] at h; linarith
    rw [hf1] at ih
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring,
      Int.fib_add_two (m : ℤ), Int.negOnePow_succ, Units.val_neg, ← ih]; ring
  | pred m ih =>
    have hf2 : Int.fib (-(m : ℤ) + 1) = Int.fib (-(m : ℤ) - 1) + Int.fib (-(m : ℤ)) := by
      have h := Int.fib_add_two (-(m : ℤ) - 1)
      rwa [show -(m : ℤ) - 1 + 2 = -(m : ℤ) + 1 by ring,
        show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h
    have hf1 : Int.fib (-(m : ℤ) - 2) = Int.fib (-(m : ℤ)) - Int.fib (-(m : ℤ) - 1) := by
      have h := Int.fib_add_two (-(m : ℤ) - 2)
      rw [show -(m : ℤ) - 2 + 2 = -(m : ℤ) by ring,
        show -(m : ℤ) - 2 + 1 = -(m : ℤ) - 1 by ring] at h; linarith
    have hs : ((-(m : ℤ) - 1).negOnePow : ℤ) = -((-(m : ℤ)).negOnePow : ℤ) := by
      have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.negOnePow_succ (-(m : ℤ) - 1))
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h
      change ((-(m : ℤ)).negOnePow : ℤ) = -((-(m : ℤ) - 1).negOnePow : ℤ) at h; linarith
    rw [hf2] at ih
    rw [show -(m : ℤ) - 1 - 1 = -(m : ℤ) - 2 by ring,
      show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, hf1, hs, ← ih]; ring

/-- Natural-index specialization of Cassini's identity: $f_{n-1} f_{n+1} - f_n^2 = (-1)^n$. -/
theorem intFib_cassini_natCast (n : ℕ) :
    Int.fib ((n : ℤ) - 1) * Int.fib ((n : ℤ) + 1) - Int.fib (n : ℤ) ^ 2 = (-1) ^ n := by
  rw [intFib_cassini, Int.coe_negOnePow_natCast]

/-- Cassini's identity stated directly on `multinacci 2` for all $n \in \mathbb{Z}$. -/
theorem multinacci_two_cassini (n : ℤ) :
    multinacci 2 (n - 1) * multinacci 2 (n + 1) - multinacci 2 n ^ 2 = (n.negOnePow : ℤ) := by
  simp only [multinacci_two_eq_intFib]; exact intFib_cassini n

/-- Determinant identity $\det(Q_2^n) = (-1)^n$ deduced from Cassini's identity for all
$n \in \mathbb{Z}$. -/
theorem det_multinacciEntryMatrix_two (n : ℤ) :
    (multinacciEntryMatrix 2 n).det = (n.negOnePow : ℤ) := by
  rw [det_multinacciEntryMatrix_two_eq_fib, mul_comm, intFib_cassini]

/-- Non-singularity of $Q_2^n$ over $\mathbb{Z}$ for all $n \in \mathbb{Z}$. -/
theorem isUnit_multinacciEntryMatrix_two (n : ℤ) :
    IsUnit (multinacciEntryMatrix 2 n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_multinacciEntryMatrix_two]; exact Units.isUnit n.negOnePow

/-! ### Order $\lambda = 3$: Tribonacci $Q_3$ matrix and entry-formula counterexamples -/

/-- Explicit $3 \times 3$ form of the Tribonacci matrix $Q_3$. -/
theorem multinacciQ_three (R : Type*) [CommRing R] :
    multinacciQ R 3 = Matrix.of ![![1, 1, 1], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [multinacciQ_apply]

/-- Explicit $3 \times 3$ form of the inverse Tribonacci matrix $Q_3^{-1}$. -/
theorem multinacciInvQ_three (R : Type*) [CommRing R] :
    multinacciInvQ R 3 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, -1, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [multinacciInvQ_apply]

/-- Explicit $3 \times 3$ Tribonacci entry formula for $Q_3^n$ at all $n \in \mathbb{Z}$. -/
theorem multinacciEntryMatrix_three (n : ℤ) :
    multinacciEntryMatrix 3 n =
      Matrix.of
        ![![multinacci 3 (n + 2), multinacci 3 (n + 1) + multinacci 3 n, multinacci 3 (n + 1)],
          ![multinacci 3 (n + 1), multinacci 3 n + multinacci 3 (n - 1), multinacci 3 n],
          ![multinacci 3 n, multinacci 3 (n - 1) + multinacci 3 (n - 2),
            multinacci 3 (n - 1)]] := by
  have hIco1 : Finset.Ico 1 3 = {1, 2} := rfl
  ext i j; fin_cases j <;> dsimp
  · have h := multinacciEntryMatrix_col_zero (by decide : 0 < 3) n i
    change multinacciEntryMatrix 3 n i 0 = _ at h
    rw [h]; fin_cases i <;> dsimp <;> (congr 1; ring)
  · rw [multinacciEntryMatrix_apply]; dsimp
    rw [hIco1, Finset.sum_insert (by decide), Finset.sum_singleton, add_comm]
    fin_cases i <;> dsimp <;>
      [ (congr 1 <;> [ (congr 1; ring); (congr 1; ring) ]);
        (congr 1 <;> [ (congr 1; ring); (congr 1; ring) ]);
        (congr 1 <;> [ (congr 1; ring); (congr 1; ring) ]) ]
  · have h := multinacciEntryMatrix_col_last (by decide : 0 < 3) n i
    change multinacciEntryMatrix 3 n i 2 = _ at h
    rw [h]; fin_cases i <;> dsimp <;> (congr 1; ring)

/-- Explicit $3 \times 3$ entry formula for $Q_3^{-n}$ with third column
$[f_{-n+1}, f_{-n}, f_{-n-1}]^T$ for all $n \in \mathbb{Z}$. -/
theorem multinacciEntryMatrix_three_neg (n : ℤ) :
    multinacciEntryMatrix 3 (-n) =
      Matrix.of
        ![![multinacci 3 (-n + 2), multinacci 3 (-n + 1) + multinacci 3 (-n),
            multinacci 3 (-n + 1)],
          ![multinacci 3 (-n + 1), multinacci 3 (-n) + multinacci 3 (-n - 1),
            multinacci 3 (-n)],
          ![multinacci 3 (-n), multinacci 3 (-n - 1) + multinacci 3 (-n - 2),
            multinacci 3 (-n - 1)]] :=
  multinacciEntryMatrix_three (-n)

/-- At $n = 1$, the shifted vector $[f_{-1}, f_{-2}, f_{-3}]^T$ equals $[1, -1, 0]^T$, whereas the
third column of $Q_3^{-1}$ equals $[0, 1, -1]^T$, so the two vectors are distinct. -/
theorem printed_tribonacci_neg_col_two_ne_invQ :
    ![multinacci 3 (-1), multinacci 3 (-2), multinacci 3 (-3)] = ![1, -1, 0] ∧
      (fun i : Fin 3 ↦ multinacciInvQ ℤ 3 i 2) = ![0, 1, -1] ∧
      ![multinacci 3 (-1), multinacci 3 (-2), multinacci 3 (-3)] ≠
        fun i : Fin 3 ↦ multinacciInvQ ℤ 3 i 2 := by
  have hm1 : multinacci 3 (-1) = 1 := multinacci_neg_one_of_pos (by decide)
  have hm2 : multinacci 3 (-2) = -1 := multinacci_neg_two_of_two_le (by decide)
  have hm3 : multinacci 3 (-3) = 0 := multinacci_neg_nat_eq_zero (r := 3) (by decide) (by decide)
  refine ⟨by ext i; fin_cases i <;> simp [hm1, hm2, hm3],
    by ext i; fin_cases i <;> simp [multinacciInvQ_apply], fun h ↦ ?_⟩
  have h0 := congrFun h 0; simp [hm1, multinacciInvQ_apply] at h0

/-- At $\lambda = 3$ and $k = 4$, the $(0, 1)$-entry of $Q_3^4$ equals $6$, whereas the three-term
sum $\sum_{m=3}^5 f_m$ equals $7$. -/
theorem printed_genFeb_row0_col1_ne :
    (multinacciQ ℤ 3 ^ (4 : ℕ)) 0 1 = 6 ∧
      ∑ m ∈ Finset.Icc (3 : ℤ) 5, multinacci 3 m = 7 ∧
      (multinacciQ ℤ 3 ^ (4 : ℕ)) 0 1 ≠ ∑ m ∈ Finset.Icc (3 : ℤ) 5, multinacci 3 m := by
  have hf3 : multinacci 3 3 = 1 := by simpa [Nat.tribonacci_three] using multinacci_three_natCast 3
  have hf4 : multinacci 3 4 = 2 := by simpa [Nat.tribonacci_four] using multinacci_three_natCast 4
  have hf5 : multinacci 3 5 = 4 := by simpa [Nat.tribonacci_five] using multinacci_three_natCast 5
  have hentry : (multinacciQ ℤ 3 ^ (4 : ℕ)) 0 1 = 6 := by
    rw [← zpow_natCast, multinacciQ_int_zpow (by decide : 0 < 3), multinacciEntryMatrix_three]
    norm_num [hf4, hf5]
  have hIcc : Finset.Icc (3 : ℤ) 5 = {3, 4, 5} := by decide
  exact ⟨hentry, by rw [hIcc]; simp [hf3, hf4, hf5], by rw [hIcc]; simp [hentry, hf3, hf4, hf5]⟩

/-- At $\lambda = 3$ and $k = 4$, the $(2, 1)$-entry of $Q_3^4$ equals $2$, whereas the five-term
sum $\sum_{m=-1}^3 f_m$ equals $3$. -/
theorem printed_genFeb_lastRow_col1_ne :
    (multinacciQ ℤ 3 ^ (4 : ℕ)) 2 1 = 2 ∧
      ∑ m ∈ Finset.Icc (-1 : ℤ) 3, multinacci 3 m = 3 ∧
      (multinacciQ ℤ 3 ^ (4 : ℕ)) 2 1 ≠ ∑ m ∈ Finset.Icc (-1 : ℤ) 3, multinacci 3 m := by
  have hfm1 : multinacci 3 (-1) = 1 := multinacci_neg_one_of_pos (by decide)
  have hf0 : multinacci 3 0 = 0 := by simpa [Nat.tribonacci_zero] using multinacci_three_natCast 0
  have hf1 : multinacci 3 1 = 0 := by simpa [Nat.tribonacci_one] using multinacci_three_natCast 1
  have hf2 : multinacci 3 2 = 1 := by simpa [Nat.tribonacci_two] using multinacci_three_natCast 2
  have hf3 : multinacci 3 3 = 1 := by simpa [Nat.tribonacci_three] using multinacci_three_natCast 3
  have hentry : (multinacciQ ℤ 3 ^ (4 : ℕ)) 2 1 = 2 := by
    rw [← zpow_natCast, multinacciQ_int_zpow (by decide : 0 < 3), multinacciEntryMatrix_three]
    norm_num [hf2, hf3]
  have hIcc : Finset.Icc (-1 : ℤ) 3 = {-1, 0, 1, 2, 3} := by decide
  have hsum : ∑ m ∈ Finset.Icc (-1 : ℤ) 3, multinacci 3 m = 3 := by
    rw [hIcc]; simp [hfm1, hf0, hf1, hf2, hf3]
  exact ⟨hentry, hsum, by omega⟩

end Papers.arxiv_2003_11936
