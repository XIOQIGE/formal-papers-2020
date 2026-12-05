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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proofs of the Anđelić–Fonseca Toeplitz Determinant Conjectures

This module formalizes Section 2 of Kurmanbek, Amanbek, and Erlangga (`arXiv:2004.01186v1`),
proving the closed-form 4-periodic determinant formulas for the nonsymmetric Toeplitz matrix
families `A_n = \mathrm{matA}\;R\;n` and `M_n = \mathrm{matM}\;R\;n` over any commutative ring `R`
(together with real specializations and sharp small-dimension boundary witnesses) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2004_01186.det_matA_eq_det_matC_add`, `Papers.arxiv_2004_01186.det_matA`,
  `Papers.arxiv_2004_01186.det_matA_of_five_le`, `Papers.arxiv_2004_01186.det_matA_real`, and
  `det_matA_of_mod_four_eq_*`: determinant decomposition of `matA R n` in terms of `matC` and
  closed-form mod-4 evaluation for `3 ≤ n` (resolving Conjecture 6.1 of Anđelić and Fonseca).
- `Papers.arxiv_2004_01186.det_matK`, `Papers.arxiv_2004_01186.det_matL`: determinant identities
  for the auxiliary cofactor-minor families `matK R n` (`4 ≤ n`) and `matL R n` (`5 ≤ n`) in terms
  of `matC`.
- `Papers.arxiv_2004_01186.det_matM_eq_sub_add`,
  `Papers.arxiv_2004_01186.det_matM_eq_det_matC_comb`, `Papers.arxiv_2004_01186.det_matM`,
  `Papers.arxiv_2004_01186.det_matM_of_five_le`, `Papers.arxiv_2004_01186.det_matM_real`, and
  `det_matM_of_mod_four_eq_*`: first-column cofactor decomposition, banded Toeplitz reduction, and
  closed-form mod-4 evaluation of `(matM R n).det` for `4 ≤ n` (resolving Conjecture 6.2 of
  Anđelić and Fonseca).
- `Papers.arxiv_2004_01186.det_matA_one_real`, `Papers.arxiv_2004_01186.det_matA_two_real`,
  `Papers.arxiv_2004_01186.det_matM_one_real`, `Papers.arxiv_2004_01186.det_matM_two_real`,
  `Papers.arxiv_2004_01186.det_matM_three_real`, `Papers.arxiv_2004_01186.det_matK_three_sharpness`,
  `Papers.arxiv_2004_01186.det_matL_four_sharpness`: concrete real-matrix witnesses showing that
  the dimension thresholds `3 ≤ n` (`matA`), `4 ≤ n` (`matM`, `matK`), and `5 ≤ n` (`matL`) are
  sharp.

## Source correspondence

Corresponds to Section 2 of `arXiv:2004.01186v1`:
- Theorem 1 (Section 2.1): `det_matA_eq_det_matC_add`, `det_matA`, `det_matA_of_five_le`,
  `det_matA_of_mod_four_eq_zero`, `det_matA_of_mod_four_eq_one`, `det_matA_of_mod_four_eq_two`,
  `det_matA_of_mod_four_eq_three`, `det_matA_real`.
- Lemma 4 (Section 2.2): `det_matK`, `det_matK_three_sharpness`.
- Lemma 5 (Section 2.2): `det_matL`, `det_matL_four_sharpness`.
- Theorem 2 (Section 2.2): `det_matM_eq_sub_add`, `det_matM_eq_det_matC_comb`, `det_matM`,
  `det_matM_of_five_le`, `det_matM_of_mod_four_eq_zero`, `det_matM_of_mod_four_eq_one`,
  `det_matM_of_mod_four_eq_two`, `det_matM_of_mod_four_eq_three`, `det_matM_real`.
-/

public section

namespace Papers.arxiv_2004_01186

open scoped Matrix

/-! ### 1. Internal Summation, Parity, and Cofactor Expansion Helpers -/

section InternalHelpers

private lemma val_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    ((p.succAbove i : Fin (m + 1)) : ℕ) =
      if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private lemma sum_univ_pair {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact h x hx.2.1 hx.1
  rw [h0, add_zero]

private lemma sum_univ_triple {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hbc.symm,
      Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩)]
  have h0 : ∑ x ∈ ((Finset.univ.erase a).erase b).erase c, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hx
    exact h x hx.2.2.1 hx.2.1 hx.1
  rw [h0, add_zero, add_assoc]

section CommRingHelpers

variable {R : Type*} [CommRing R]

private lemma neg_one_pow_even (k : ℕ) : (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_odd (k : ℕ) : (-1 : R) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_even]
  ring

private lemma neg_one_pow_add_two (k : ℕ) : (-1 : R) ^ (k + 2) = (-1 : R) ^ k := by
  rw [pow_add]
  norm_num

private lemma det_row_zero_two {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    {p : Fin (m + 1)} (hp : (0 : Fin (m + 1)) ≠ p)
    (hz : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ p → A 0 j = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det +
      (-1 : R) ^ (p : ℕ) * A 0 p * (A.submatrix Fin.succ p.succAbove).det := by
  rw [Matrix.det_succ_row_zero A]
  rw [sum_univ_pair _ hp fun j hj0 hjp ↦ by rw [hz j hj0 hjp, mul_zero, zero_mul]]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]

private lemma det_col_last_two {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hz : ∀ i : Fin (m + 2), i ≠ ⟨m, by omega⟩ → i ≠ Fin.last (m + 1) →
      A i (Fin.last (m + 1)) = 0) :
    A.det =
      A (Fin.last (m + 1)) (Fin.last (m + 1)) * (A.submatrix Fin.castSucc Fin.castSucc).det -
        A ⟨m, by omega⟩ (Fin.last (m + 1)) *
          (A.submatrix (Fin.succAbove ⟨m, by omega⟩) Fin.castSucc).det := by
  let p : Fin (m + 2) := ⟨m, by omega⟩
  let q : Fin (m + 2) := Fin.last (m + 1)
  have hqp : q ≠ p := fun h ↦ by
    have hv : m + 1 = m := congr_arg Fin.val h
    omega
  rw [Matrix.det_succ_column A q]
  rw [sum_univ_pair _ hqp fun i hiq hip ↦ by rw [hz i hip hiq, mul_zero, zero_mul]]
  have hsq : (-1 : R) ^ ((q : ℕ) + (q : ℕ)) = 1 := by
    change (-1 : R) ^ ((m + 1) + (m + 1)) = 1
    rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, neg_one_pow_even]
  have hsp : (-1 : R) ^ ((p : ℕ) + (q : ℕ)) = -1 := by
    change (-1 : R) ^ (m + (m + 1)) = -1
    rw [show m + (m + 1) = 2 * m + 1 by omega, neg_one_pow_odd]
  rw [hsq, hsp, Fin.succAbove_last]
  ring

private lemma det_row_last_one {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hz : ∀ j : Fin (m + 1), j ≠ Fin.last m → A (Fin.last m) j = 0) :
    A.det = A (Fin.last m) (Fin.last m) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  let q : Fin (m + 1) := Fin.last m
  rw [Matrix.det_succ_row A q]
  rw [Finset.sum_eq_single q (fun j _ hjq ↦ by rw [hz j hjq, mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  have hsq : (-1 : R) ^ ((q : ℕ) + (q : ℕ)) = 1 := by
    change (-1 : R) ^ (m + m) = 1
    rw [show m + m = 2 * m by omega, neg_one_pow_even]
  rw [hsq, one_mul, Fin.succAbove_last]

private lemma det_col_zero_two {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hz : ∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.succ 0 → A i 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A (Fin.succ 0) 0 * (A.submatrix (Fin.succ 0).succAbove Fin.succ).det := by
  rw [Matrix.det_succ_column_zero A]
  rw [sum_univ_pair _ (Fin.succ_ne_zero 0).symm fun i hi0 hi1 ↦ by
    rw [hz i hi0 hi1, mul_zero, zero_mul]]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero,
    Nat.zero_add, pow_one]
  ring

private lemma det_col_zero_three {m : ℕ} (A : Matrix (Fin (m + 3)) (Fin (m + 3)) R)
    (hz : ∀ i : Fin (m + 3), (i : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → (i : ℕ) ≠ 2 → A i 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A ⟨1, by omega⟩ 0 * (A.submatrix (Fin.succAbove ⟨1, by omega⟩) Fin.succ).det +
      A ⟨2, by omega⟩ 0 * (A.submatrix (Fin.succAbove ⟨2, by omega⟩) Fin.succ).det := by
  let p0 : Fin (m + 3) := 0
  let p1 : Fin (m + 3) := ⟨1, by omega⟩
  let p2 : Fin (m + 3) := ⟨2, by omega⟩
  have h01 : p0 ≠ p1 := fun h ↦ by have hv : 0 = 1 := congr_arg Fin.val h; omega
  have h02 : p0 ≠ p2 := fun h ↦ by have hv : 0 = 2 := congr_arg Fin.val h; omega
  have h12 : p1 ≠ p2 := fun h ↦ by have hv : 1 = 2 := congr_arg Fin.val h; omega
  rw [Matrix.det_succ_column_zero A]
  rw [sum_univ_triple _ h01 h02 h12 fun i hi0 hi1 hi2 ↦ by
    rw [hz i (fun hv ↦ hi0 (Fin.ext hv)) (fun hv ↦ hi1 (Fin.ext hv))
      (fun hv ↦ hi2 (Fin.ext hv)), mul_zero, zero_mul]]
  change (-1 : R) ^ (0 : ℕ) * A 0 0 * (A.submatrix (Fin.succAbove 0) Fin.succ).det +
    (-1 : R) ^ (1 : ℕ) * A p1 0 * (A.submatrix p1.succAbove Fin.succ).det +
    (-1 : R) ^ (2 : ℕ) * A p2 0 * (A.submatrix p2.succAbove Fin.succ).det = _
  rw [Fin.succAbove_zero]
  norm_num [p1, p2]
  ring

private lemma det_of_upperTriangular_ones :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) R),
      (∀ i : Fin m, A i i = 1) →
      (∀ i j : Fin m, (j : ℕ) < (i : ℕ) → A i j = 0) →
      A.det = 1
  | 0, _, _, _ => Matrix.det_fin_zero
  | m + 1, A, hdiag, hlow => by
      rw [Matrix.det_succ_column_zero A]
      rw [Finset.sum_eq_single 0
        (fun i _ hi0 ↦ by
          have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
          rw [hlow i 0 hpos, mul_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
      rw [Fin.val_zero, pow_zero, one_mul, hdiag 0, one_mul, Fin.succAbove_zero]
      exact det_of_upperTriangular_ones (A.submatrix Fin.succ Fin.succ)
        (fun i ↦ hdiag i.succ)
        (fun i j hij ↦ hlow i.succ j.succ (by simpa [Fin.val_succ] using hij))

end CommRingHelpers

end InternalHelpers

/-! ### 2. First Anđelić–Fonseca Conjecture: Determinant of `matA` -/

section DetMatA

variable {R : Type*} [CommRing R]

private lemma submatrix_matA_succ_eq_matC {m : ℕ} (j : Fin (m + 3)) :
    (matA R (m + 3)).submatrix Fin.succ j.succAbove =
      (matC R (m + 3)).submatrix Fin.succ j.succAbove := by
  ext r c
  have hc : ((j.succAbove c : Fin (m + 3)) : ℕ) < m + 3 := (j.succAbove c).isLt
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, matA_apply, matC_apply, Fin.val_succ]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

/-- Decomposition of `(matA R n).det` into `(matC R n).det + (-1) ^ (n + 1) * (matC R (n - 1)).det`
for `3 ≤ n` via first-row cofactor expansion. -/
theorem det_matA_eq_det_matC_add {n : ℕ} (hn : 3 ≤ n) :
    (matA R n).det = (matC R n).det + (-1) ^ (n + 1) * (matC R (n - 1)).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  change (matA R (m + 3)).det = (matC R (m + 3)).det + (-1) ^ (m + 4) * (matC R (m + 2)).det
  suffices hdiff :
      (matA R (m + 3)).det - (matC R (m + 3)).det = (-1) ^ (m + 4) * (matC R (m + 2)).det by
    linear_combination hdiff
  rw [Matrix.det_succ_row_zero (matA R (m + 3)), Matrix.det_succ_row_zero (matC R (m + 3)),
    ← Finset.sum_sub_distrib]
  let q : Fin (m + 3) := Fin.last (m + 2)
  rw [Finset.sum_eq_single q
    (fun j _ hjq ↦ by
      have hj_lt : (j : ℕ) < m + 2 := by
        have hlt := j.isLt
        have hne : (j : ℕ) ≠ m + 2 := fun hv ↦ hjq (Fin.ext hv)
        omega
      have h0j : matA R (m + 3) 0 j = matC R (m + 3) 0 j := by
        rw [matA_apply, matC_apply, Fin.val_zero]
        split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
      rw [h0j, submatrix_matA_succ_eq_matC, sub_self])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  have hA0q : matA R (m + 3) 0 q = 1 := by
    rw [matA_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hC0q : matC R (m + 3) 0 q = 0 := by
    rw [matC_apply, Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hpow : (-1 : R) ^ (q : ℕ) = (-1 : R) ^ (m + 4) := by
    rw [Fin.val_last]
    exact (neg_one_pow_add_two (m + 2)).symm
  rw [hA0q, hC0q, mul_zero, zero_mul, sub_zero, mul_one, hpow]
  have hsub : (matA R (m + 3)).submatrix Fin.succ q.succAbove = (matC R (m + 2))ᵀ := by
    rw [show q.succAbove = Fin.castSucc from Fin.succAbove_last]
    exact submatrix_matA_zero_last R (by omega)
  rw [hsub, Matrix.det_transpose]

/-- Closed-form mod-4 evaluation of `(matA R n).det` for `3 ≤ n`, resolving the first
Anđelić–Fonseca Toeplitz determinant conjecture over any commutative ring. -/
theorem det_matA {n : ℕ} (hn : 3 ≤ n) :
    (matA R n).det =
      if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then -1 else 0 := by
  rw [det_matA_eq_det_matC_add hn, det_matC, det_matC]
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · have hm1 : (n - 1) % 4 = 3 := by omega
    simp only [h0, hm1]; norm_num
  · have hm1 : (n - 1) % 4 = 0 := by omega
    have hpow : (-1 : R) ^ (n + 1) = 1 := by
      rw [show n + 1 = 2 * (2 * (n / 4) + 1) by omega, neg_one_pow_even]
    simp only [h1, hm1, hpow]; norm_num
  · have hm1 : (n - 1) % 4 = 1 := by omega
    have hpow : (-1 : R) ^ (n + 1) = -1 := by
      rw [show n + 1 = 2 * (2 * (n / 4) + 1) + 1 by omega, neg_one_pow_odd]
    simp only [h2, hm1, hpow]; norm_num
  · have hm1 : (n - 1) % 4 = 2 := by omega
    simp only [h3, hm1]; norm_num

/-- Closed-form mod-4 evaluation of `(matA R n).det` under the hypothesis `5 ≤ n`. -/
theorem det_matA_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (matA R n).det =
      if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then -1 else 0 :=
  det_matA (by omega)

/-- Residue-class evaluation `(matA R n).det = 1` when `3 ≤ n` and `n % 4 = 0`. -/
theorem det_matA_of_mod_four_eq_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0) :
    (matA R n).det = 1 := by
  rw [det_matA hn, hmod]; simp

/-- Residue-class evaluation `(matA R n).det = 2` when `3 ≤ n` and `n % 4 = 1`. -/
theorem det_matA_of_mod_four_eq_one {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 1) :
    (matA R n).det = 2 := by
  rw [det_matA hn, hmod]; simp

/-- Residue-class evaluation `(matA R n).det = -1` when `3 ≤ n` and `n % 4 = 2`. -/
theorem det_matA_of_mod_four_eq_two {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 2) :
    (matA R n).det = -1 := by
  rw [det_matA hn, hmod]; simp

/-- Residue-class evaluation `(matA R n).det = 0` when `3 ≤ n` and `n % 4 = 3`. -/
theorem det_matA_of_mod_four_eq_three {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 3) :
    (matA R n).det = 0 := by
  rw [det_matA hn, hmod]; simp

end DetMatA

/-! ### 3. Auxiliary Minor Identities for `matK` and `matL` -/

section DetMatKAndMatL

variable {R : Type*} [CommRing R]

/-- Shared `(n × n)` cofactor minor (`R_n` / `D_n`) with ones at `(0, 0)` and `(0, n - 1)` in row
`0` and the `[-1, 2]` Toeplitz band on rows `1 ≤ i < n`. -/
private def matR (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n then 1 else 0)
    else (if -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 2 then 1 else 0)

/-- Shared `(n × n)` cofactor minor whose last row has ones only in the last two columns and whose
earlier rows carry the `[-1, 2]` Toeplitz band; its transpose also realizes the column-modified
minors `F_{n-2}` and `Q_{n-3}`. -/
private def matP1 (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) + 1 = n then (if n ≤ (j : ℕ) + 2 then 1 else 0)
    else (if -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 2 then 1 else 0)

/-- Second last-column cofactor minor of `matK R (n + 1)`. -/
private def matKMinorP (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n then 1 else 0)
    else if (i : ℕ) + 1 = n then (if n ≤ (j : ℕ) + 2 then 1 else 0)
    else (if -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 2 then 1 else 0)

/-- Second first-row cofactor minor of `matL R (n + 1)`. -/
private def matLMinorE (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = 0 then (if (j : ℕ) ≤ 1 ∨ (j : ℕ) + 1 = n then 1 else 0)
    else if (j : ℕ) + 1 = n then (if n ≤ (i : ℕ) + 2 then 1 else 0)
    else (if -2 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 1 then 1 else 0)

/-- Second first-column cofactor minor of `matLMinorE R (n + 1)`. -/
private def matLMinorH (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n then 1 else 0)
    else if (j : ℕ) + 1 = n then (if n ≤ (i : ℕ) + 2 then 1 else 0)
    else (if -2 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ 1 then 1 else 0)

private lemma det_matR (m : ℕ) :
    (matR R (m + 3)).det = (matC R (m + 2)).det * (1 + (-1) ^ (m + 4)) := by
  let q : Fin (m + 3) := Fin.last (m + 2)
  have h0q : (0 : Fin (m + 3)) ≠ q := fun h ↦ by
    have hv : 0 = m + 2 := congr_arg Fin.val h; omega
  rw [det_row_zero_two (matR R (m + 3)) h0q fun j hj0 hjq ↦ by
    have hv0 : (j : ℕ) ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    have hvq : (j : ℕ) ≠ m + 2 := fun hv ↦ hjq (Fin.ext hv)
    have hlt := j.isLt
    rw [matR, Matrix.of_apply, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)]
  have h00 : matR R (m + 3) 0 0 = 1 := by simp [matR]
  have h0last : matR R (m + 3) 0 q = 1 := by
    rw [matR, Matrix.of_apply, Fin.val_zero, Fin.val_last]; simp
  have hsub0 : (matR R (m + 3)).submatrix Fin.succ Fin.succ = matC R (m + 2) := by
    ext i j
    simp only [Matrix.submatrix_apply, matR, Matrix.of_apply, matC_apply, Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsubq : (matR R (m + 3)).submatrix Fin.succ q.succAbove = (matC R (m + 2))ᵀ := by
    rw [show q.succAbove = Fin.castSucc from Fin.succAbove_last]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, matR, Matrix.of_apply, matC_apply,
      Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hpow : (-1 : R) ^ (q : ℕ) = (-1 : R) ^ (m + 4) := by
    rw [Fin.val_last]
    exact (neg_one_pow_add_two (m + 2)).symm
  rw [h00, h0last, hsub0, hsubq, Matrix.det_transpose, hpow]
  ring

private lemma det_matP1 (m : ℕ) :
    (matP1 R (m + 2)).det = (matC R (m + 1)).det - (matC R m).det := by
  rw [det_col_last_two (matP1 R (m + 2)) fun i hip hiq ↦ by
    have hvp : (i : ℕ) ≠ m := fun hv ↦ hip (Fin.ext hv)
    have hvq : (i : ℕ) ≠ m + 1 := fun hv ↦ hiq (Fin.ext hv)
    have hlt := i.isLt
    simp only [matP1, Matrix.of_apply, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)]
  have hqq : matP1 R (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
    simp only [matP1, Matrix.of_apply, Fin.val_last]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hpq : matP1 R (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1)) = 1 := by
    simp only [matP1, Matrix.of_apply, Fin.val_last]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsub1 : (matP1 R (m + 2)).submatrix Fin.castSucc Fin.castSucc = matC R (m + 1) := by
    ext i j
    have hi := i.isLt
    simp only [Matrix.submatrix_apply, matP1, Matrix.of_apply, matC_apply, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  let B := (matP1 R (m + 2)).submatrix (Fin.succAbove ⟨m, by omega⟩) Fin.castSucc
  have hB : B.det = (matC R m).det := by
    rw [det_row_last_one B fun j hj ↦ by
      have hvj : (j : ℕ) ≠ m := fun hv ↦ hj (Fin.ext hv)
      have hlt := j.isLt
      change matP1 R (m + 2) (Fin.succAbove ⟨m, by omega⟩ (Fin.last m)) (Fin.castSucc j) = 0
      simp only [matP1, Matrix.of_apply, val_succAbove, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)]
    have hBlast : B (Fin.last m) (Fin.last m) = 1 := by
      change matP1 R (m + 2) (Fin.succAbove ⟨m, by omega⟩ (Fin.last m))
        (Fin.castSucc (Fin.last m)) = 1
      simp only [matP1, Matrix.of_apply, val_succAbove, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hBsub : B.submatrix Fin.castSucc Fin.castSucc = matC R m := by
      ext i j
      have hi := i.isLt
      change matP1 R (m + 2) (Fin.succAbove ⟨m, by omega⟩ (Fin.castSucc i))
        (Fin.castSucc (Fin.castSucc j)) = matC R m i j
      simp only [matP1, Matrix.of_apply, matC_apply, val_succAbove, Fin.val_castSucc]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    rw [hBlast, one_mul, hBsub]
  change _ * _ - _ * B.det = _
  rw [hqq, hpq, hsub1, hB]
  ring

private lemma det_matKMinorP (m : ℕ) :
    (matKMinorP R (m + 3)).det =
      (matC R (m + 1)).det - (matC R m).det + (-1) ^ (m + 4) * (matC R (m + 1)).det := by
  let q : Fin (m + 3) := Fin.last (m + 2)
  have h0q : (0 : Fin (m + 3)) ≠ q := fun h ↦ by
    have hv : 0 = m + 2 := congr_arg Fin.val h; omega
  rw [det_row_zero_two (matKMinorP R (m + 3)) h0q fun j hj0 hjq ↦ by
    have hv0 : (j : ℕ) ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    have hvq : (j : ℕ) ≠ m + 2 := fun hv ↦ hjq (Fin.ext hv)
    have hlt := j.isLt
    rw [matKMinorP, Matrix.of_apply, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)]
  have h00 : matKMinorP R (m + 3) 0 0 = 1 := by simp [matKMinorP]
  have h0q_val : matKMinorP R (m + 3) 0 q = 1 := by
    rw [matKMinorP, Matrix.of_apply, Fin.val_zero, Fin.val_last]; simp
  have hsub0 : (matKMinorP R (m + 3)).submatrix Fin.succ Fin.succ = matP1 R (m + 2) := by
    ext i j
    simp only [Matrix.submatrix_apply, matKMinorP, Matrix.of_apply, matP1, Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  let P2 := (matKMinorP R (m + 3)).submatrix Fin.succ q.succAbove
  have hP2 : P2.det = (matC R (m + 1)).det := by
    have hq_sa : q.succAbove = Fin.castSucc := Fin.succAbove_last
    rw [det_row_last_one P2 fun j hj ↦ by
      have hvj : (j : ℕ) ≠ m + 1 := fun hv ↦ hj (Fin.ext hv)
      have hlt := j.isLt
      change matKMinorP R (m + 3) (Fin.succ (Fin.last (m + 1))) (q.succAbove j) = 0
      simp only [hq_sa, matKMinorP, Matrix.of_apply, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)]
    have hP2last : P2 (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
      change matKMinorP R (m + 3) (Fin.succ (Fin.last (m + 1))) (q.succAbove (Fin.last (m + 1))) = 1
      simp only [hq_sa, matKMinorP, Matrix.of_apply, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hP2sub : P2.submatrix Fin.castSucc Fin.castSucc = (matC R (m + 1))ᵀ := by
      ext i j
      have hi := i.isLt
      change matKMinorP R (m + 3) (Fin.succ (Fin.castSucc i)) (q.succAbove (Fin.castSucc j)) =
        (matC R (m + 1))ᵀ i j
      simp only [hq_sa, Matrix.transpose_apply, matKMinorP, Matrix.of_apply, matC_apply,
        Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    rw [hP2last, one_mul, hP2sub, Matrix.det_transpose]
  have hpow : (-1 : R) ^ (q : ℕ) = (-1 : R) ^ (m + 4) := by
    rw [Fin.val_last]
    exact (neg_one_pow_add_two (m + 2)).symm
  change _ * _ + _ * _ * P2.det = _
  rw [h00, h0q_val, hsub0, det_matP1, hP2, hpow]
  ring

/-- Closed formula for the determinant of the `(1, 0)` cofactor minor `matK R n` (`4 ≤ n`) in
terms of banded Toeplitz determinants `matC`. -/
theorem det_matK {n : ℕ} (hn : 4 ≤ n) :
    (matK R n).det =
      ((matC R (n - 2)).det - (matC R (n - 3)).det) * (1 + (-1) ^ n) + (matC R (n - 4)).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  change (matK R (m + 4)).det =
    ((matC R (m + 2)).det - (matC R (m + 1)).det) * (1 + (-1) ^ (m + 4)) + (matC R m).det
  rw [det_col_last_two (matK R (m + 4)) fun i hip hiq ↦ by
    have hvp : (i : ℕ) ≠ m + 2 := fun hv ↦ hip (Fin.ext hv)
    have hvq : (i : ℕ) ≠ m + 3 := fun hv ↦ hiq (Fin.ext hv)
    have hlt := i.isLt; clear hip hiq
    rw [show (Fin.last (m + 2 + 1) : Fin (m + 4)) = ⟨m + 3, by omega⟩ from rfl, matK_apply]; dsimp
    split_ifs with h1 h2 h3
    · exfalso; rcases h2 with h2 | h2 <;> omega
    · rfl
    · exfalso; omega
    · rfl]
  have hqq : matK R (m + 4) (Fin.last (m + 3)) (Fin.last (m + 3)) = 1 := by
    rw [show (Fin.last (m + 3) : Fin (m + 4)) = ⟨m + 3, by omega⟩ from rfl, matK_apply]; dsimp
    split_ifs <;> first | rfl | (exfalso; omega)
  have hpq : matK R (m + 4) ⟨m + 2, by omega⟩ (Fin.last (m + 3)) = 1 := by
    rw [show (Fin.last (m + 3) : Fin (m + 4)) = ⟨m + 3, by omega⟩ from rfl, matK_apply]; dsimp
    split_ifs <;> first | rfl | (exfalso; omega)
  have hsubR : (matK R (m + 4)).submatrix Fin.castSucc Fin.castSucc = matR R (m + 3) := by
    ext i j; have hj := j.isLt
    simp only [Matrix.submatrix_apply, matK_apply, matR, Matrix.of_apply, Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsubP : (matK R (m + 4)).submatrix (Fin.succAbove ⟨m + 2, by omega⟩) Fin.castSucc =
      matKMinorP R (m + 3) := by
    ext i j; have hi := i.isLt; have hj := j.isLt
    simp only [Matrix.submatrix_apply, matK_apply, matKMinorP, Matrix.of_apply, val_succAbove,
      Fin.val_castSucc]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [hqq, hpq, hsubR, hsubP, det_matR, det_matKMinorP]; ring

private lemma det_matLMinorH (m : ℕ) :
    (matLMinorH R (m + 3)).det =
      (matC R (m + 1)).det - (matC R m).det + (-1) ^ (m + 2) := by
  let q : Fin (m + 3) := Fin.last (m + 2)
  have h0q : (0 : Fin (m + 3)) ≠ q := fun h ↦ by have hv : 0 = m + 2 := congr_arg Fin.val h; omega
  rw [det_row_zero_two (matLMinorH R (m + 3)) h0q fun j hj0 hjq ↦ by
    have hv0 : (j : ℕ) ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    have hvq : (j : ℕ) ≠ m + 2 := fun hv ↦ hjq (Fin.ext hv)
    have hlt := j.isLt
    rw [matLMinorH, Matrix.of_apply, Fin.val_zero]; split_ifs <;> first | rfl | (exfalso; omega)]
  have h00 : matLMinorH R (m + 3) 0 0 = 1 := by simp [matLMinorH]
  have h0q_val : matLMinorH R (m + 3) 0 q = 1 := by
    rw [matLMinorH, Matrix.of_apply, Fin.val_zero, Fin.val_last]; simp
  have hsub0 : (matLMinorH R (m + 3)).submatrix Fin.succ Fin.succ = (matP1 R (m + 2))ᵀ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, matLMinorH, Matrix.of_apply, matP1,
      Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  let U := (matLMinorH R (m + 3)).submatrix Fin.succ q.succAbove
  have hU : U.det = 1 := by
    have hq_sa : q.succAbove = Fin.castSucc := Fin.succAbove_last
    refine det_of_upperTriangular_ones U (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · have hi := i.isLt
      change matLMinorH R (m + 3) (Fin.succ i) (q.succAbove i) = 1
      simp only [hq_sa, matLMinorH, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
    · have hj := j.isLt
      change matLMinorH R (m + 3) (Fin.succ i) (q.succAbove j) = 0
      simp only [hq_sa, matLMinorH, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  change _ * _ + (-1 : R) ^ (q : ℕ) * _ * U.det = _
  rw [h00, h0q_val, hsub0, Matrix.det_transpose, det_matP1, hU, Fin.val_last]; ring

private lemma det_matLMinorE (m : ℕ) :
    (matLMinorE R (m + 4)).det =
      (matC R (m + 2)).det - 2 * (matC R (m + 1)).det + (matC R m).det - (-1) ^ (m + 2) := by
  rw [det_col_zero_two (matLMinorE R (m + 4)) fun i hi0 hi1 ↦ by
    have hv0 : (i : ℕ) ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
    have hv1 : (i : ℕ) ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
    clear hi0 hi1
    rw [show (0 : Fin (m + 2 + 2)) = ⟨0, by omega⟩ from rfl, matLMinorE, Matrix.of_apply]; dsimp
    split_ifs <;> first | rfl | (exfalso; omega)]
  have h00 : matLMinorE R (m + 4) 0 0 = 1 := by simp [matLMinorE]
  have h10 : matLMinorE R (m + 4) (Fin.succ 0) 0 = 1 := by
    rw [matLMinorE, Matrix.of_apply]; dsimp
  have hsubF : (matLMinorE R (m + 4)).submatrix Fin.succ Fin.succ = (matP1 R (m + 3))ᵀ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, matLMinorE, Matrix.of_apply, matP1,
      Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsubH : (matLMinorE R (m + 4)).submatrix (Fin.succ 0).succAbove Fin.succ =
      matLMinorH R (m + 3) := by
    ext i j; have hi := i.isLt; have hj := j.isLt
    have hs : (Fin.succ (0 : Fin (m + 3)) : Fin (m + 4)) = ⟨1, by omega⟩ := rfl
    rw [Matrix.submatrix_apply, hs]
    simp only [matLMinorE, Matrix.of_apply, matLMinorH, val_succAbove, Fin.val_succ]
    dsimp; split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [h00, h10, hsubF, hsubH, Matrix.det_transpose, det_matP1, det_matLMinorH]; ring

/-- Closed formula for the determinant of the `(2, 0)` cofactor minor `matL R n` (`5 ≤ n`) in
terms of banded Toeplitz determinants `matC`. -/
theorem det_matL {n : ℕ} (hn : 5 ≤ n) :
    (matL R n).det =
      (matC R (n - 2)).det * (1 + (-1) ^ n) +
        (-1) ^ n * ((matC R (n - 3)).det - 2 * (matC R (n - 4)).det + (matC R (n - 5)).det) +
        1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  change (matL R (m + 5)).det =
    (matC R (m + 3)).det * (1 + (-1) ^ (m + 5)) +
      (-1) ^ (m + 5) * ((matC R (m + 2)).det - 2 * (matC R (m + 1)).det + (matC R m).det) + 1
  let p : Fin (m + 5) := ⟨m + 3, by omega⟩
  have hz0 : ((0 : Fin (m + 5)) : ℕ) = 0 := rfl
  have hpv : (p : ℕ) = m + 3 := rfl
  have h0p : (0 : Fin (m + 5)) ≠ p := fun h ↦ by have hv : 0 = m + 3 := congr_arg Fin.val h; omega
  rw [det_row_zero_two (matL R (m + 5)) h0p fun j hj0 hjp ↦ by
    have hv0 : (j : ℕ) ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    have hvp : (j : ℕ) ≠ m + 3 := fun hv ↦ hjp (Fin.ext hv)
    rw [matL_apply, hz0]; split_ifs <;> first | rfl | (exfalso; omega)]
  have h00 : matL R (m + 5) 0 0 = 1 := by simp [matL_apply]
  have h0p_val : matL R (m + 5) 0 p = 1 := by
    rw [matL_apply, hz0, hpv]; split_ifs <;> first | rfl | (exfalso; omega)
  have hsubD : (matL R (m + 5)).submatrix Fin.succ Fin.succ = matR R (m + 4) := by
    ext i j; have hj := j.isLt
    simp only [Matrix.submatrix_apply, matL_apply, matR, Matrix.of_apply, Fin.val_succ]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsubE : (matL R (m + 5)).submatrix Fin.succ p.succAbove = matLMinorE R (m + 4) := by
    ext i j; have hi := i.isLt; have hj := j.isLt
    simp only [Matrix.submatrix_apply, matL_apply, matLMinorE, Matrix.of_apply, Fin.val_succ,
      val_succAbove, hpv]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hpow1 : (-1 : R) ^ (p : ℕ) = (-1 : R) ^ (m + 5) := (neg_one_pow_add_two (m + 3)).symm
  have hpow2 : (-1 : R) ^ (m + 5) * (-1 : R) ^ (m + 2) = -1 := by
    rw [← pow_add, show (m + 5) + (m + 2) = 2 * (m + 3) + 1 by omega, neg_one_pow_odd]
  rw [h00, h0p_val, hsubD, hsubE, det_matR (m + 1), det_matLMinorE, hpow1]
  linear_combination -hpow2

end DetMatKAndMatL

/-! ### 4. Second Anđelić–Fonseca Conjecture: Determinant of `matM` -/

section DetMatM

variable {R : Type*} [CommRing R]

/-- First-column cofactor decomposition `(matM R n).det = (matA R (n - 1)).det -
(matK R (n - 1)).det + (matL R (n - 1)).det` for `4 ≤ n`. -/
theorem det_matM_eq_sub_add {n : ℕ} (hn : 4 ≤ n) :
    (matM R n).det = (matA R (n - 1)).det - (matK R (n - 1)).det + (matL R (n - 1)).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  change (matM R (m + 4)).det =
    (matA R (m + 3)).det - (matK R (m + 3)).det + (matL R (m + 3)).det
  rw [det_col_zero_three (matM R (m + 4)) fun i h0 h1 h2 ↦ by
    have hi := i.isLt
    rw [show (0 : Fin ((m + 1) + 3)) = ⟨0, by omega⟩ from rfl, matM_apply]; dsimp
    split_ifs with h
    · exfalso; rcases h with h | h <;> omega
    · rfl]
  have hm0 : matM R (m + 4) 0 0 = 1 := by simp [matM_apply]
  have hm1 : matM R (m + 4) ⟨1, by omega⟩ 0 = 1 := by rw [matM_apply]; dsimp
  have hm2 : matM R (m + 4) ⟨2, by omega⟩ 0 = 1 := by rw [matM_apply]; dsimp
  rw [hm0, hm1, hm2, submatrix_matM_zero_zero, submatrix_matM_one_zero R (by omega),
    submatrix_matM_two_zero R (by omega)]; ring

private lemma det_matM_four : (matM R 4).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide)
    (funext fun k ↦ ?_)
  have hk := k.isLt
  simp only [matM_apply, Fin.val_one, Fin.val_two]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

private lemma det_matL_four : (matL R 4).det = 0 := by
  let p : Fin 4 := ⟨2, by omega⟩
  have h0p : (0 : Fin 4) ≠ p := by decide
  rw [det_row_zero_two (matL R 4) h0p fun j hj0 hjp ↦ by
    have hv0 : (j : ℕ) ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    have hvp : (j : ℕ) ≠ 2 := fun hv ↦ hjp (Fin.ext hv)
    have hlt := j.isLt
    simp only [matL_apply, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)]
  have hsub1 : ((matL R 4).submatrix Fin.succ Fin.succ).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
      (funext fun k ↦ ?_)
    have hk := k.isLt
    simp only [Matrix.submatrix_apply, matL_apply, Fin.val_succ, Fin.val_one, Fin.val_two]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  have hsub2 : ((matL R 4).submatrix Fin.succ p.succAbove).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
      (funext fun k ↦ ?_)
    have hk := k.isLt
    simp only [Matrix.submatrix_apply, matL_apply, Fin.val_succ, Fin.val_zero, Fin.val_one,
      val_succAbove, p]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  rw [hsub1, hsub2, mul_zero, mul_zero, add_zero]

/-- Reduction of `(matM R n).det` (`4 ≤ n`) to a linear combination of `(matC R n).det` and
`(matC R (n - 1)).det`. -/
theorem det_matM_eq_det_matC_comb {n : ℕ} (hn : 4 ≤ n) :
    (matM R n).det =
      (matC R n).det * (1 + 2 * (-1) ^ (n - 1)) -
        2 * (-1) ^ (n - 1) * (matC R (n - 1)).det + 1 := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
  · rw [det_matM_four, det_matC_four]
    change (0 : R) = 1 * (1 + 2 * (-1) ^ 3) - 2 * (-1) ^ 3 * (matC R 3).det + 1
    rw [det_matC_three]; ring
  · rw [det_matM_eq_sub_add (by omega)]
    change (matA R 4).det - (matK R 4).det + (matL R 4).det =
      (matC R 5).det * (1 + 2 * (-1) ^ 4) - 2 * (-1) ^ 4 * (matC R 4).det + 1
    have hC5 : (matC R 5).det = 1 := by simpa using det_matC_mul_four_add_one (R := R) 1
    rw [det_matA_of_mod_four_eq_zero (by omega) (by omega), det_matK (by omega), det_matL_four,
      hC5, det_matC_four]
    change (1 : R) - (((matC R 2).det - (matC R 1).det) * (1 + (-1) ^ 4) + (matC R 0).det) + 0 =
      1 * (1 + 2 * (-1) ^ 4) - 2 * (-1) ^ 4 * 1 + 1
    rw [det_matC_two, det_matC_one, det_matC_zero]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [det_matM_eq_sub_add (by omega)]
    change (matA R (k + 5)).det - (matK R (k + 5)).det + (matL R (k + 5)).det =
      (matC R (k + 6)).det * (1 + 2 * (-1) ^ (k + 5)) -
        2 * (-1) ^ (k + 5) * (matC R (k + 5)).det + 1
    rw [det_matA_eq_det_matC_add (by omega), det_matK (by omega), det_matL (by omega)]
    change (matC R (k + 5)).det + (-1) ^ (k + 6) * (matC R (k + 4)).det -
        (((matC R (k + 3)).det - (matC R (k + 2)).det) * (1 + (-1) ^ (k + 5)) +
          (matC R (k + 1)).det) +
        ((matC R (k + 3)).det * (1 + (-1) ^ (k + 5)) +
          (-1) ^ (k + 5) * ((matC R (k + 2)).det - 2 * (matC R (k + 1)).det + (matC R k).det) +
          1) =
      (matC R (k + 6)).det * (1 + 2 * (-1) ^ (k + 5)) -
        2 * (-1) ^ (k + 5) * (matC R (k + 5)).det + 1
    have hC4 : (matC R (k + 4)).det = (matC R k).det := det_matC_add_four k
    have hC5 : (matC R (k + 5)).det = (matC R (k + 1)).det := by
      simpa [Nat.add_assoc] using det_matC_add_four (R := R) (k + 1)
    have hC6 : (matC R (k + 6)).det = (matC R (k + 2)).det := by
      simpa [Nat.add_assoc] using det_matC_add_four (R := R) (k + 2)
    have hpow : (-1 : R) ^ (k + 6) = -((-1 : R) ^ (k + 5)) := by
      rw [show k + 6 = (k + 5) + 1 by omega, pow_succ]; ring
    rw [hC4, hC5, hC6, hpow]; ring

/-- Closed-form mod-4 evaluation of `(matM R n).det` for `4 ≤ n`, resolving the second
Anđelić–Fonseca Toeplitz determinant conjecture over any commutative ring. -/
theorem det_matM {n : ℕ} (hn : 4 ≤ n) :
    (matM R n).det =
      if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 1 := by
  rw [det_matM_eq_det_matC_comb hn, det_matC, det_matC]
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · have hm1 : (n - 1) % 4 = 3 := by omega
    have hpow : (-1 : R) ^ (n - 1) = -1 := by
      rw [show n - 1 = 2 * (2 * (n / 4) - 1) + 1 by omega, neg_one_pow_odd]
    simp only [h0, hm1, hpow]; norm_num
  · have hm1 : (n - 1) % 4 = 0 := by omega
    have hpow : (-1 : R) ^ (n - 1) = 1 := by
      rw [show n - 1 = 2 * (2 * (n / 4)) by omega, neg_one_pow_even]
    simp only [h1, hm1, hpow]; norm_num
  · have hm1 : (n - 1) % 4 = 1 := by omega
    have hpow : (-1 : R) ^ (n - 1) = -1 := by
      rw [show n - 1 = 2 * (2 * (n / 4)) + 1 by omega, neg_one_pow_odd]
    simp only [h2, hm1, hpow]; norm_num
  · have hm1 : (n - 1) % 4 = 2 := by omega
    simp only [h3, hm1]; norm_num

/-- Closed-form mod-4 evaluation of `(matM R n).det` under the hypothesis `5 ≤ n`. -/
theorem det_matM_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (matM R n).det =
      if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 1 :=
  det_matM (by omega)

/-- Residue-class evaluation `(matM R n).det = 0` when `4 ≤ n` and `n % 4 = 0`. -/
theorem det_matM_of_mod_four_eq_zero {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 0) :
    (matM R n).det = 0 := by
  rw [det_matM hn, hmod]; simp

/-- Residue-class evaluation `(matM R n).det = 2` when `4 ≤ n` and `n % 4 = 1`. -/
theorem det_matM_of_mod_four_eq_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 1) :
    (matM R n).det = 2 := by
  rw [det_matM hn, hmod]; simp

/-- Residue-class evaluation `(matM R n).det = 3` when `4 ≤ n` and `n % 4 = 2`. -/
theorem det_matM_of_mod_four_eq_two {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2) :
    (matM R n).det = 3 := by
  rw [det_matM hn, hmod]; simp

/-- Residue-class evaluation `(matM R n).det = 1` when `4 ≤ n` and `n % 4 = 3`. -/
theorem det_matM_of_mod_four_eq_three {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 3) :
    (matM R n).det = 1 := by
  rw [det_matM hn, hmod]; simp

end DetMatM

/-! ### 5. Real Specializations and Small-Dimension Boundary Sharpness -/

section SmallDimensions

variable {R : Type*} [CommRing R]

/-- Base value `(matA R 1).det = 1` where the corner offset `1 - n = 0` collides with the main
diagonal. -/
theorem det_matA_one : (matA R 1).det = 1 := by
  rw [Matrix.det_fin_one]; simp [matA_apply]

/-- Base value `(matA R 2).det = 0` where the corner offset `1 - n = -1` collides with the
superdiagonal. -/
theorem det_matA_two : (matA R 2).det = 0 := by
  rw [Matrix.det_fin_two]; simp [matA_apply]

/-- Base value `(matM R 1).det = 1` where the corner offset `2 - n = 1` collides with the
subdiagonal. -/
theorem det_matM_one : (matM R 1).det = 1 := by
  rw [Matrix.det_fin_one]; simp [matM_apply]

/-- Base value `(matM R 2).det = 0` where the corner offset `2 - n = 0` collides with the main
diagonal. -/
theorem det_matM_two : (matM R 2).det = 0 := by
  rw [Matrix.det_fin_two]; simp [matM_apply]

/-- Base value `(matM R 3).det = 0` where the corner offset `2 - n = -1` collides with the
superdiagonal. -/
theorem det_matM_three : (matM R 3).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
    (funext fun k ↦ ?_)
  have hk := k.isLt
  simp only [matM_apply, Fin.val_one, Fin.val_two]
  split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)

end SmallDimensions

section RealSpecializations

/-- Closed-form mod-4 evaluation of `(matA ℝ n).det` over `ℝ` for `3 ≤ n`. -/
theorem det_matA_real {n : ℕ} (hn : 3 ≤ n) :
    (matA ℝ n).det =
      if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then -1 else 0 :=
  det_matA hn

/-- Closed-form mod-4 evaluation of `(matM ℝ n).det` over `ℝ` for `4 ≤ n`. -/
theorem det_matM_real {n : ℕ} (hn : 4 ≤ n) :
    (matM ℝ n).det =
      if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 1 :=
  det_matM hn

/-- Boundary sharpness at `n = 1` for `matA ℝ`: `(matA ℝ 1).det = 1 ≠ 2`, showing `3 ≤ n` cannot
be lowered to `1 ≤ n`. -/
theorem det_matA_one_real : (matA ℝ 1).det = 1 ∧ (matA ℝ 1).det ≠ 2 := by
  rw [det_matA_one]; norm_num

/-- Boundary sharpness at `n = 2` for `matA ℝ`: `(matA ℝ 2).det = 0 ≠ -1`, showing `3 ≤ n` cannot
be lowered to `2 ≤ n`. -/
theorem det_matA_two_real : (matA ℝ 2).det = 0 ∧ (matA ℝ 2).det ≠ -1 := by
  rw [det_matA_two]; norm_num

/-- Boundary sharpness at `n = 1` for `matM ℝ`: `(matM ℝ 1).det = 1 ≠ 2`, showing `4 ≤ n` cannot
be lowered to `1 ≤ n`. -/
theorem det_matM_one_real : (matM ℝ 1).det = 1 ∧ (matM ℝ 1).det ≠ 2 := by
  rw [det_matM_one]; norm_num

/-- Boundary sharpness at `n = 2` for `matM ℝ`: `(matM ℝ 2).det = 0 ≠ 3`, showing `4 ≤ n` cannot
be lowered to `2 ≤ n`. -/
theorem det_matM_two_real : (matM ℝ 2).det = 0 ∧ (matM ℝ 2).det ≠ 3 := by
  rw [det_matM_two]; norm_num

/-- Boundary sharpness at `n = 3` for `matM ℝ`: `(matM ℝ 3).det = 0 ≠ 1`, showing `4 ≤ n` cannot
be lowered to `3 ≤ n`. -/
theorem det_matM_three_real : (matM ℝ 3).det = 0 ∧ (matM ℝ 3).det ≠ 1 := by
  rw [det_matM_three]; norm_num

/-- Boundary sharpness at `n = 3` for `det_matK`: `(matK ℝ 3).det = 0`, whereas the
`Nat.sub`-truncated right-hand side of Lemma 4 evaluates to `1`, showing `4 ≤ n` is sharp. -/
theorem det_matK_three_sharpness :
    (matK ℝ 3).det = 0 ∧
      (matK ℝ 3).det ≠
        ((matC ℝ (3 - 2)).det - (matC ℝ (3 - 3)).det) * (1 + (-1 : ℝ) ^ 3) +
          (matC ℝ (3 - 4)).det := by
  have hdet : (matK ℝ 3).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
      (funext fun k ↦ ?_)
    have hk := k.isLt
    simp only [matK_apply, Fin.val_one, Fin.val_two]
    split_ifs <;> push_cast at * <;> first | rfl | (exfalso; omega)
  refine ⟨hdet, ?_⟩
  rw [hdet]
  simp_rw [det_matC]
  norm_num

/-- Boundary sharpness at `n = 4` for `det_matL`: `(matL ℝ 4).det = 0`, whereas the
`Nat.sub`-truncated right-hand side of Lemma 5 evaluates to `1`, showing `5 ≤ n` is sharp. -/
theorem det_matL_four_sharpness :
    (matL ℝ 4).det = 0 ∧
      (matL ℝ 4).det ≠
        (matC ℝ (4 - 2)).det * (1 + (-1 : ℝ) ^ 4) +
          (-1 : ℝ) ^ 4 *
            ((matC ℝ (4 - 3)).det - 2 * (matC ℝ (4 - 4)).det + (matC ℝ (4 - 5)).det) + 1 := by
  refine ⟨det_matL_four, ?_⟩
  rw [det_matL_four]
  simp_rw [det_matC]
  norm_num

end RealSpecializations

end Papers.arxiv_2004_01186
