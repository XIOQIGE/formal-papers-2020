module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Data.Fintype.Fiber
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Spectral, Minor, and Inverse Properties of $G(n,k)$

Establishes the spectral and structural properties of the extremal matrices
$G(n,k) = \frac{k}{k-1} I - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$, along with spectral
transformation lemmas for `eigenvaluesInc`, `minEigenvalue`, `IsEigenvalueVec`, and
`IsAdmissibleObjective`.

## Main declarations

- `charpoly_genMat`, `det_genMat`: characteristic polynomial and determinant of $G(n,k)$.
- `posSemidef_genMat`, `isKLocallyPosSemidef_genMat`: $G(n,k)$ is PSD for $n \le k$ and lies in
  $\mathcal{S}^{n,k}$ for all $n$ ($k \ge 2$).
- `isEigenvalueVec_genMat`, `eigenvaluesInc_genMat`, `eigenvaluesInc_genMat_zero`,
  `eigenvaluesInc_genMat_of_pos`, `minEigenvalue_genMat`: eigenvalues of $G(n,k)$ are
  $\frac{k-n}{k-1}$ (multiplicity $1$) and $\frac{k}{k-1}$ (multiplicity $n - 1$).
- `IsAdmissibleObjective.genMat_pos`, `apply_normalizedGenMat`,
  `isKLocallyPosSemidef_normalizedGenMat`, `minEigenvalue_normalizedGenMat`: positivity,
  normalization, and minimum eigenvalue of $\tilde{G}(n,k)$.
- `isLocallySingular_genMat`, `isNLS_genMat`, `genMat_two_inv`,
  `isDiagonallyCongruent_genMat_two_inv`: $G(n,k)$ is NLS for $2 \le k < n$, and
  $G(n,2)^{-1} = \frac{n-3}{2(n-2)} G(n,n-2)$ for $n \ge 4$.

## Source correspondence

- Equation `(2)` (`eqn:g_n_k`) and Section 1.3 (`revision.tex` L240-250).
- Section 2.1 (`thm:min_eigen`, `revision.tex` L275-279, L599).
- Section 7.2 (`thm:kn-2`, `revision.tex` L969-972).

## Formalization Notes

None for these properties.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. Determinant of Rank-One Perturbations and $G(n,k)$ -/

private theorem det_smul_one_add_smul_ones {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + b • Matrix.of fun _ _ ↦ (1 : R)).det =
      (a + ((m + 1 : ℕ) : R) * b) * a ^ m := by
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then 1 else 0
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + b • Matrix.of fun _ _ ↦ (1 : R)
  have hP_low : P.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.le_def.mpr (Nat.zero_le i.1)) hlt)
    simp [P, hlt.ne, hj0]
  have hQ_low : Q.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.le_def.mpr (Nat.zero_le i.1)) hlt)
    simp [Q, hlt.ne, hj0]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hP_low]
    simp [P]
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Q hQ_low]
    simp [Q]
  have hPM : ∀ i j : Fin (m + 1),
      (P * M) i j = if i = 0 then (if 0 = j then a else 0) + b
        else (if i = j then a else 0) - (if 0 = j then a else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single 0]
      · simp [P, M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
      · intro k _ hk0
        simp [P, Ne.symm hk0, hk0]
      · simp
    · have hsub : ({i, 0} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsplit : ∑ k : Fin (m + 1), P i k * M k j = P i i * M i j + P i 0 * M 0 j := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hi]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hki : i ≠ k := fun h ↦ hk.1 h.symm
          simp [P, hki, hk.2]
      rw [hsplit]
      simp [P, M, hi, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
      ring
  have hPMQ : ∀ i j : Fin (m + 1),
      (P * M * Q) i j =
        if j = 0 then (if i = 0 then a + ((m + 1 : ℕ) : R) * b else 0)
        else (if i = 0 then b else if i = j then a else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      have hQ0 : ∀ k : Fin (m + 1), Q k 0 = 1 := fun k ↦ by
        by_cases hk : k = 0 <;> simp [Q, hk]
      simp only [hQ0, mul_one]
      have hsum : ∑ k : Fin (m + 1), (P * M) i k =
          if i = 0 then a + ((m + 1 : ℕ) : R) * b else 0 := by
        simp_rw [hPM]
        split_ifs with hi
        · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            sub_self]
      simpa using hsum
    · rw [Finset.sum_eq_single j]
      · simp only [Q, hj, ↓reduceIte, hPM]
        by_cases hi : i = 0
        · simp [hi, Ne.symm hj]
        · simp [hi, Ne.symm hj]
      · intro k _ hkj
        simp [Q, hkj, hj]
      · simp
  have hPMQ_up : (P * M * Q).IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := fun h ↦ by subst h; exact Nat.not_lt_zero _ hij
    rw [hPMQ]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, hi0]
    · simp only [hj, ↓reduceIte, hi0]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hij)
  have hdet : (P * M * Q).det = (a + ((m + 1 : ℕ) : R) * b) * a ^ m := by
    rw [Matrix.det_of_isUpperTriangular hPMQ_up, Fin.prod_univ_succ]
    have h0 : (P * M * Q) 0 0 = a + ((m + 1 : ℕ) : R) * b := by simp [hPMQ]
    have hsucc : ∀ r : Fin m, (P * M * Q) r.succ r.succ = a := fun r ↦ by
      simp [hPMQ, Fin.succ_ne_zero]
    simp [h0, hsucc, Finset.prod_const]
  rw [Matrix.det_mul, Matrix.det_mul, hP_det, hQ_det, one_mul, mul_one] at hdet
  exact hdet

private theorem monotone_eq_of_map_univ_eq {m : ℕ} {u w : Fin m → ℝ}
    (hu : Monotone u) (hw : Monotone w) (hmap : Finset.univ.val.map u = Finset.univ.val.map w) :
    u = w := by
  have hle : ∀ (a b : Fin m → ℝ), Monotone a → Monotone b →
      Finset.univ.val.map a = Finset.univ.val.map b → ∀ i : Fin m, a i ≤ b i := by
    intro a b ha hb hab i
    by_contra! hlt
    have hcount := congr_arg (fun s : Multiset ℝ ↦ (s.filter (· ≤ b i)).card) hab
    have hcard_a : ((Finset.univ.val.map a).filter (· ≤ b i)).card =
        (Finset.univ.filter (fun j : Fin m ↦ a j ≤ b i)).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    have hcard_b : ((Finset.univ.val.map b).filter (· ≤ b i)).card =
        (Finset.univ.filter (fun j : Fin m ↦ b j ≤ b i)).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hcard_a, hcard_b] at hcount
    have hsub_a : Finset.univ.filter (fun j : Fin m ↦ a j ≤ b i) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra! hij
      exact absurd (hj.2.trans_lt hlt) (not_lt.mpr (ha hij))
    have hsub_b : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin m ↦ b j ≤ b i) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, hb hj⟩
    have ha_le : (Finset.univ.filter (fun j : Fin m ↦ a j ≤ b i)).card ≤ i.1 :=
      (Finset.card_le_card hsub_a).trans (by simp [Fin.card_Iio])
    have hb_ge : i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ b j ≤ b i)).card :=
      (by simp [Fin.card_Iic] : i.1 + 1 ≤ (Finset.Iic i).card).trans
        (Finset.card_le_card hsub_b)
    omega
  ext i
  exact le_antisymm (hle u w hu hw hmap i) (hle w u hw hu hmap.symm i)

private theorem eigenvaluesInc_eq_of_charpoly_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {u : Fin n → ℝ} (hu : Monotone u)
    (hcp : M.charpoly = ∏ j : Fin n, (X - C (u j))) (i : Fin (Fintype.card (Fin n))) :
    hM.eigenvaluesInc i = u (Fin.cast (Fintype.card_fin n) i) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have he : Monotone e := fun _ _ h ↦ h
  let w : Fin n → ℝ := fun j ↦ hM.eigenvaluesInc (e j)
  have hw_mono : Monotone w := fun a b hab ↦ hM.eigenvaluesInc_mono (he hab)
  have hev_w : IsEigenvalueVec M w :=
    (isEigenvalueVec_iff_eigenvaluesInc w).mpr ⟨hM, 1, rfl⟩
  have hcp_w : M.charpoly = ∏ j : Fin n, (X - C (w j)) :=
    ((isEigenvalueVec_iff_charpoly w).mp hev_w).2
  have hprod : ∏ j : Fin n, (X - C (u j)) = ∏ j : Fin n, (X - C (w j)) := hcp.symm.trans hcp_w
  have hroots : Finset.univ.val.map u = Finset.univ.val.map w := by
    have h := congr_arg Polynomial.roots hprod
    rw [Polynomial.roots_prod_X_sub_C_map, Polynomial.roots_prod_X_sub_C_map] at h
    exact h
  have hvw := monotone_eq_of_map_univ_eq hu hw_mono hroots
  simpa [w, e] using (congrFun hvw (e.symm i)).symm

/-- Characteristic polynomial of $G(n,k)$ for $n \ge 1$ and $k \ge 2$:
$\det(t I - G(n,k)) = \left(t - \frac{k-n}{k-1}\right)\left(t - \frac{k}{k-1}\right)^{n-1}$. -/
theorem charpoly_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (genMat n k).charpoly =
      (X - C (((k : ℝ) - n) / ((k : ℝ) - 1))) *
        (X - C ((k : ℝ) / ((k : ℝ) - 1))) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hchar : (genMat (m + 1) k).charmatrix =
      (X - C ((k : ℝ) / ((k : ℝ) - 1))) •
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X]) +
        C ((1 : ℝ) / ((k : ℝ) - 1)) • Matrix.of fun _ _ ↦ (1 : ℝ[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, genMat_apply_diag hk,
        smul_eq_mul, mul_one, sub_eq_add_neg, add_assoc]
      congr 1
      rw [← map_neg, ← map_neg, ← map_add]
      congr 1
      have hsub_ne : (-1 : ℝ) + k ≠ 0 := by
        rw [add_comm, ← sub_eq_add_neg]
        exact hk1
      calc (-1 : ℝ)
          = -(((-1 : ℝ) + k) * ((-1 : ℝ) + k)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne]
        _ = -((k : ℝ) / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, show (k : ℝ) - 1 = (-1 : ℝ) + k by ring]
              ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, genMat_apply_ne hij,
        smul_eq_mul, mul_zero, zero_add, mul_one, zero_sub, ← map_neg]
      congr 1
      ring
  rw [Matrix.charpoly, hchar, det_smul_one_add_smul_ones]
  have hc : (X - C ((k : ℝ) / ((k : ℝ) - 1))) +
      ((m + 1 : ℕ) : ℝ[X]) * C ((1 : ℝ) / ((k : ℝ) - 1)) =
      X - C (((k : ℝ) - (m + 1 : ℕ)) / ((k : ℝ) - 1)) := by
    have hnat : ((m + 1 : ℕ) : ℝ[X]) = C ((m + 1 : ℕ) : ℝ) := by simp
    rw [hnat, ← map_mul, sub_add, ← map_sub]
    congr 2
    field_simp [hk1]
  rw [hc, Nat.succ_sub_one]

/-- Determinant of $G(n,k)$ for $n \ge 1$ and $k \ge 2$:
$\det G(n,k) = \frac{k-n}{k-1} \left(\frac{k}{k-1}\right)^{n-1}$. -/
theorem det_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (genMat n k).det =
      (((k : ℝ) - n) / ((k : ℝ) - 1)) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hmat : genMat (m + 1) k =
      ((k : ℝ) / ((k : ℝ) - 1)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
        (-(1 : ℝ) / ((k : ℝ) - 1)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    rw [genMat_def]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  rw [hmat, det_smul_one_add_smul_ones, Nat.succ_sub_one]
  congr 1
  field_simp [hk1]
  ring

/-! ### 2. PSD, $k$-Local PSD, and Spectral Properties of $G(n,k)$ -/

/-- $G(n,k)$ is positive semidefinite whenever $k \ge 2$ and $n \le k$. -/
theorem posSemidef_genMat {n k : ℕ} (hk : 2 ≤ k) (hnk : n ≤ k) : (genMat n k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_genMat n k, fun v ↦ ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hquad : star v ⬝ᵥ (genMat n k) *ᵥ v =
      (((k : ℝ) * ∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, v i) ^ 2) / ((k : ℝ) - 1) := by
    have hmul : ∀ i : Fin n,
        ((genMat n k) *ᵥ v) i =
          ((k : ℝ) / ((k : ℝ) - 1)) * v i - (1 / ((k : ℝ) - 1)) * ∑ j : Fin n, v j := by
      intro i
      rw [mulVec, dotProduct, genMat_def]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [star_trivial, dotProduct]
    simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
    have hsq : ∑ i : Fin n, v i * ((k : ℝ) / ((k : ℝ) - 1) * v i) =
        ((k : ℝ) / ((k : ℝ) - 1)) * ∑ i : Fin n, v i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum : ∑ i : Fin n, v i * (1 / ((k : ℝ) - 1) * ∑ j : Fin n, v j) =
        (∑ i : Fin n, v i) * (1 / ((k : ℝ) - 1) * ∑ j : Fin n, v j) :=
      (Finset.sum_mul Finset.univ v _).symm
    rw [hsq, hsum]
    ring
  rw [hquad]
  refine div_nonneg ?_ hk1.le
  have hcs : (∑ i : Fin n, v i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, v i ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := v))
  have hnk' : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
  have hsum_nn : 0 ≤ ∑ i : Fin n, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

private theorem genMat_submatrix_card_eq {n k : ℕ} (hk : 2 ≤ k) {s : Finset (Fin n)}
    (hs : s.card = k) :
    let φ : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    (genMat n k).submatrix (Subtype.val : s → Fin n) Subtype.val =
      (genMat k k).submatrix φ.symm φ.symm := by
  intro φ
  let e : Fin k ↪ Fin n := ⟨fun i ↦ (φ i).1, fun i j h ↦ φ.injective (Subtype.ext h)⟩
  ext a b
  have h1 : (genMat k k).submatrix φ.symm φ.symm a b =
      ((genMat n k).submatrix e e) (φ.symm a) (φ.symm b) := by
    rw [genMat_submatrix hk e]
    rfl
  rw [h1]
  change genMat n k a.1 b.1 = genMat n k (φ (φ.symm a)).1 (φ (φ.symm b)).1
  simp

/-- For every $n$ and $k \ge 2$, $G(n,k) \in \mathcal{S}^{n,k}$. -/
theorem isKLocallyPosSemidef_genMat (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    isKLocallyPosSemidef k (genMat n k) := by
  rw [isKLocallyPosSemidef_def]
  refine ⟨isHermitian_genMat n k, fun s hs ↦ ?_⟩
  rw [genMat_submatrix_card_eq hk hs]
  exact (posSemidef_genMat hk le_rfl).submatrix _

/-- Canonical eigenvalue vector of $G(n,k)$ ($n \ge 1$, $k \ge 2$). -/
theorem isEigenvalueVec_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    IsEigenvalueVec (genMat n k)
      (fun i : Fin n ↦ if i.1 = 0 then ((k : ℝ) - n) / ((k : ℝ) - 1)
        else (k : ℝ) / ((k : ℝ) - 1)) := by
  rw [isEigenvalueVec_iff_charpoly]
  refine ⟨isHermitian_genMat n k, ?_⟩
  rw [charpoly_genMat hn hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.prod_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, Fin.val_succ,
    Nat.succ_ne_zero, Nat.succ_sub_one, Finset.prod_const, Finset.card_fin]

/-- Complete ascending eigenvalue formula for $G(n,k)$ ($n \ge 1$, $k \ge 2$). -/
theorem eigenvaluesInc_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_genMat n k).eigenvaluesInc i =
      if i.1 = 0 then ((k : ℝ) - n) / ((k : ℝ) - 1) else (k : ℝ) / ((k : ℝ) - 1) := by
  let v : Fin n → ℝ :=
    fun j ↦ if j.1 = 0 then ((k : ℝ) - n) / ((k : ℝ) - 1) else (k : ℝ) / ((k : ℝ) - 1)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hv_mono : Monotone v := by
    intro a b hab
    dsimp [v]
    split_ifs with ha hb hb
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ hk1.le
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have hle : a.1 ≤ b.1 := Fin.le_def.mp hab
      omega
    · exact le_rfl
  have hcp := ((isEigenvalueVec_iff_charpoly v).mp (isEigenvalueVec_genMat hn hk)).2
  simpa [v] using eigenvaluesInc_eq_of_charpoly_eq (isHermitian_genMat n k) hv_mono hcp i

/-- Minimum ascending eigenvalue of $G(n,k)$ ($n \ge 1$, $k \ge 2$). -/
theorem eigenvaluesInc_genMat_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (isHermitian_genMat n k).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hn⟩ =
      ((k : ℝ) - n) / ((k : ℝ) - 1) := by
  simp [eigenvaluesInc_genMat hn hk]

/-- Remaining ascending eigenvalues of $G(n,k)$ ($n \ge 1$, $k \ge 2$, $i > 0$). -/
theorem eigenvaluesInc_genMat_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {i : Fin (Fintype.card (Fin n))} (hi : 0 < i.1) :
    (isHermitian_genMat n k).eigenvaluesInc i = (k : ℝ) / ((k : ℝ) - 1) := by
  simp [eigenvaluesInc_genMat hn hk, Nat.ne_of_gt hi]

/-- Minimum eigenvalue of $G(n,k)$ ($n \ge 1$, $k \ge 2$) equals $\frac{k-n}{k-1}$. -/
theorem minEigenvalue_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    minEigenvalue hn (isHermitian_genMat n k) = ((k : ℝ) - n) / ((k : ℝ) - 1) := by
  rw [minEigenvalue_def]
  exact eigenvaluesInc_genMat_zero hn hk

/-! ### 3. Spectral Scaling, Shifting, and Admissible Objective Properties -/

private theorem IsEigenvalueVec.exists_unitary_conj_diagonal {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : IsEigenvalueVec M v) :
    ∃ U : unitaryGroup (Fin n) ℝ,
      M = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal v *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isEigenvalueVec_def] at hv
  rcases hv with ⟨hM, σ, rfl⟩
  let P : Matrix (Fin n) (Fin n) ℝ := σ⁻¹.permMatrix ℝ
  have hPT : Pᵀ = σ.permMatrix ℝ := by
    simp [P, Matrix.transpose_permMatrix]
  have hP_mem : P ∈ unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change P * Pᵀ = 1
    rw [hPT]
    dsimp [P]
    rw [← Matrix.permMatrix_mul]
    simp
  have hdiag : Matrix.diagonal hM.eigenvalues =
      P * Matrix.diagonal (hM.eigenvalues ∘ σ) * Pᵀ := by
    have hmulVec : ∀ w : Fin n → ℝ,
        (P * Matrix.diagonal (hM.eigenvalues ∘ σ) * Pᵀ) *ᵥ w =
          (Matrix.diagonal hM.eigenvalues) *ᵥ w := fun w ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPT,
        Matrix.permMatrix_mulVec]
      dsimp [P]
      rw [Matrix.permMatrix_mulVec]
      ext i
      simp only [Function.comp_apply, Matrix.mulVec_diagonal, Equiv.apply_symm_apply]
    ext i j
    have hcol := congrFun (hmulVec (Pi.single j 1)) i
    by_cases hij : i = j <;>
      simpa [Matrix.mulVec_single, hij] using hcol.symm
  let V : unitaryGroup (Fin n) ℝ := ⟨P, hP_mem⟩
  refine ⟨hM.eigenvectorUnitary * V, ?_⟩
  have hspec : M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hM.eigenvalues * star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  calc M
      = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal hM.eigenvalues *
          star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := hspec
    _ = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (P * Matrix.diagonal (hM.eigenvalues ∘ σ) * Pᵀ) *
          star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by rw [hdiag]
    _ = ((hM.eigenvectorUnitary * V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (hM.eigenvalues ∘ σ) *
          star ((hM.eigenvectorUnitary * V : unitaryGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := by
          simp [V, Matrix.mul_assoc, star_eq_conjTranspose]

/-- Scaling a matrix by any scalar scales its eigenvalue vector. -/
theorem IsEigenvalueVec.smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : IsEigenvalueVec M v) (c : ℝ) : IsEigenvalueVec (c • M) (c • v) := by
  obtain ⟨hM, _⟩ := (isEigenvalueVec_iff_charpoly v).mp hv
  obtain ⟨U, hU⟩ := hv.exists_unitary_conj_diagonal
  have hsmul : c • M = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (c • v) *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    calc c • M
        = c • ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal v *
            star (U : Matrix (Fin n) (Fin n) ℝ)) := congrArg (c • ·) hU
      _ = (c • ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal v)) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := (smul_mul_assoc c _ _).symm
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (c • Matrix.diagonal v) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := by rw [mul_smul_comm]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (c • v) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := by
            congr 2
            ext a b
            by_cases hab : a = b <;> simp [hab]
  rw [isEigenvalueVec_iff_charpoly]
  refine ⟨hM.smul (IsSelfAdjoint.all c), ?_⟩
  rw [hsmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Adding `t • 1` shifts an eigenvalue vector by `t`. -/
theorem IsEigenvalueVec.add_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : IsEigenvalueVec M v) (t : ℝ) : IsEigenvalueVec (M + t • 1) (fun i ↦ v i + t) := by
  obtain ⟨hM, _⟩ := (isEigenvalueVec_iff_charpoly v).mp hv
  obtain ⟨U, hU⟩ := hv.exists_unitary_conj_diagonal
  have hU_one : (U : Matrix (Fin n) (Fin n) ℝ) * (t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      star (U : Matrix (Fin n) (Fin n) ℝ) = t • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
  have hadd : M + t • 1 = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun j ↦ v j + t) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have hD : Matrix.diagonal (fun j ↦ v j + t) =
        Matrix.diagonal v + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hD, Matrix.mul_add, Matrix.add_mul, hU_one, ← hU]
  rw [isEigenvalueVec_iff_charpoly]
  refine ⟨hM.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t)), ?_⟩
  rw [hadd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Nonnegative scalar multiplication scales `eigenvaluesInc` homogeneously. -/
theorem eigenvaluesInc_smul_of_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (i : Fin (Fintype.card (Fin n))) :
    (hM.smul (IsSelfAdjoint.all c)).eigenvaluesInc i = c * hM.eigenvaluesInc i := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have he : Monotone e := fun _ _ h ↦ h
  let v : Fin n → ℝ := fun j ↦ hM.eigenvaluesInc (e j)
  have hv : IsEigenvalueVec M v := (isEigenvalueVec_iff_eigenvaluesInc v).mpr ⟨hM, 1, rfl⟩
  have hcp := ((isEigenvalueVec_iff_charpoly (c • v)).mp (hv.smul c)).2
  have hu_mono : Monotone (c • v) := fun a b hab ↦
    mul_le_mul_of_nonneg_left (hM.eigenvaluesInc_mono (he hab)) hc
  simpa [v, e] using
    eigenvaluesInc_eq_of_charpoly_eq (hM.smul (IsSelfAdjoint.all c)) hu_mono hcp i

/-- Nonnegative scalar multiplication scales `minEigenvalue` homogeneously. -/
theorem minEigenvalue_smul_of_nonneg {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    minEigenvalue hn (hM.smul (IsSelfAdjoint.all c)) = c * minEigenvalue hn hM := by
  rw [minEigenvalue_def, minEigenvalue_def]
  exact eigenvaluesInc_smul_of_nonneg hM hc ⟨0, by rw [Fintype.card_fin]; exact hn⟩

/-- Adding `t • 1` shifts every ascending eigenvalue by `t`. -/
theorem eigenvaluesInc_add_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (t : ℝ) (i : Fin (Fintype.card (Fin n))) :
    (hM.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t))).eigenvaluesInc i =
      hM.eigenvaluesInc i + t := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have he : Monotone e := fun _ _ h ↦ h
  let v : Fin n → ℝ := fun j ↦ hM.eigenvaluesInc (e j)
  have hv : IsEigenvalueVec M v := (isEigenvalueVec_iff_eigenvaluesInc v).mpr ⟨hM, 1, rfl⟩
  have hcp := ((isEigenvalueVec_iff_charpoly (fun j ↦ v j + t)).mp (hv.add_smul_one t)).2
  have hu_mono : Monotone (fun j ↦ v j + t) := fun a b hab ↦
    add_le_add (hM.eigenvaluesInc_mono (he hab)) le_rfl
  simpa [v, e] using eigenvaluesInc_eq_of_charpoly_eq
    (hM.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t))) hu_mono hcp i

/-- Adding `t • 1` shifts `minEigenvalue` by `t`. -/
theorem minEigenvalue_add_smul_one {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (t : ℝ) :
    minEigenvalue hn (hM.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t))) =
      minEigenvalue hn hM + t := by
  rw [minEigenvalue_def, minEigenvalue_def]
  exact eigenvaluesInc_add_smul_one hM t ⟨0, by rw [Fintype.card_fin]; exact hn⟩

/-- A Hermitian matrix is PSD iff all its ascending eigenvalues are nonnegative. -/
theorem isHermitian_posSemidef_iff_eigenvaluesInc_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    M.PosSemidef ↔ ∀ i : Fin (Fintype.card (Fin n)), 0 ≤ hM.eigenvaluesInc i := by
  rw [← hM.negInertia_eq_zero_iff_posSemidef, hM.negInertia_eq_card_eigenvaluesInc,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_lt]

/-- For $n \ge 1$, a Hermitian matrix is PSD iff its minimum eigenvalue is nonnegative. -/
theorem isHermitian_posSemidef_iff_minEigenvalue_nonneg {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.PosSemidef ↔ 0 ≤ minEigenvalue hn hM := by
  rw [isHermitian_posSemidef_iff_eigenvaluesInc_nonneg hM, minEigenvalue_def]
  refine ⟨fun h ↦ h _, fun h i ↦ h.trans (hM.eigenvaluesInc_mono ?_)⟩
  exact Fin.le_def.mpr (Nat.zero_le i.1)

private theorem toEuclideanLin_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let UM : Matrix (Fin n) (Fin n) ℝ := U
    let E := EuclideanSpace ℝ (Fin n)
    Matrix.toEuclideanLin (UM * A * star UM) =
      (UnitaryGroup.toLinearIsometryEquiv U : E →ₗ[ℝ] E) ∘ₗ
        Matrix.toEuclideanLin A ∘ₗ
        (UnitaryGroup.toLinearIsometryEquiv (star U) : E →ₗ[ℝ] E) := by
  intro UM E
  have hU1 : (UnitaryGroup.toLinearIsometryEquiv U : E →ₗ[ℝ] E) =
      Matrix.toEuclideanLin UM := by
    ext1 y
    exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U y
  have hU2 : (UnitaryGroup.toLinearIsometryEquiv (star U) : E →ₗ[ℝ] E) =
      Matrix.toEuclideanLin (star UM) := by
    ext1 y
    exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply (star U) y
  rw [hU1, hU2]
  change Matrix.toLpLin 2 2 (UM * A * star UM) =
    Matrix.toLpLin 2 2 UM ∘ₗ Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 (star UM)
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]

/-- Any admissible objective $F \in \mathcal{F}$ depends only on the eigenvalue vector of a
symmetric matrix. -/
theorem IsAdmissibleObjective.apply_eq_diagonal {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsAdmissibleObjective F) {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : IsEigenvalueVec M v) : F M = F (Matrix.diagonal v) := by
  obtain ⟨U, hU⟩ := hv.exists_unitary_conj_diagonal
  rw [isAdmissibleObjective_def] at hF
  rcases hF with rfl | ⟨N, _, hN⟩
  · rw [hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem U.2, Matrix.one_mul]
  · rw [hN, hN, hU, toEuclideanLin_unitary_conj U (Matrix.diagonal v),
      N.map_linearIsometryEquiv_comp_comp]

/-- Permutation invariance of `v ↦ F (diagonal v)` for $F \in \mathcal{F}$. -/
theorem IsAdmissibleObjective.apply_diagonal_comp_perm {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsAdmissibleObjective F) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    F (Matrix.diagonal (v ∘ σ)) = F (Matrix.diagonal v) := by
  have h := hF.apply_eq_diagonal ((isEigenvalueVec_diagonal (v ∘ σ)).comp_perm σ.symm)
  have hsub : (v ∘ σ) ∘ σ.symm = v := by
    ext i
    simp
  rwa [hsub] at h

/-- Every admissible objective $F \in \mathcal{F}$ is strictly positive on $G(n,k)$ ($n \ge 1$,
$k \ge 2$). -/
theorem IsAdmissibleObjective.genMat_pos {n k : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsAdmissibleObjective F) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    0 < F (genMat n k) := by
  rw [isAdmissibleObjective_def] at hF
  rcases hF with rfl | ⟨N, hN_def, hN_eq⟩
  · have htr : (genMat n k).trace = n := by
      rw [Matrix.trace]
      simp [genMat_apply_diag hk]
    rw [htr]
    exact Nat.cast_pos.mpr hn
  · rw [hN_eq]
    refine lt_of_le_of_ne (apply_nonneg N _) (Ne.symm fun h0 ↦ ?_)
    have hlin0 : Matrix.toEuclideanLin (genMat n k) = 0 := hN_def _ h0
    have hmat0 : genMat n k = 0 := Matrix.toEuclideanLin.injective (by simpa using hlin0)
    have h11 : genMat n k ⟨0, hn⟩ ⟨0, hn⟩ = 1 := genMat_apply_diag hk ⟨0, hn⟩
    rw [hmat0, Matrix.zero_apply] at h11
    exact zero_ne_one h11

/-- Normalization $F(\tilde{G}(n,k)) = 1$ for $F \in \mathcal{F}$ ($n \ge 1$, $k \ge 2$). -/
theorem IsAdmissibleObjective.apply_normalizedGenMat {n k : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsAdmissibleObjective F) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    F (normalizedGenMat F k) = 1 := by
  have hpos := hF.genMat_pos hn hk
  rw [normalizedGenMat_def, hF.smul_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- $\tilde{G}(n,k) \in \mathcal{S}^{n,k}$ for $F \in \mathcal{F}$ ($n \ge 1$, $k \ge 2$). -/
theorem IsAdmissibleObjective.isKLocallyPosSemidef_normalizedGenMat {n k : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    isKLocallyPosSemidef k (normalizedGenMat F k) := by
  rw [normalizedGenMat_def]
  exact (isKLocallyPosSemidef_genMat n hk).smul (inv_nonneg.mpr (hF.genMat_pos hn hk).le)

/-- Minimum eigenvalue of $\tilde{G}(n,k)$ for $F \in \mathcal{F}$ ($n \ge 1$, $k \ge 2$). -/
theorem IsAdmissibleObjective.minEigenvalue_normalizedGenMat {n k : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    minEigenvalue hn ((isHermitian_genMat n k).smul
        (IsSelfAdjoint.all (F (genMat n k))⁻¹)) =
      (((k : ℝ) - n) / ((k : ℝ) - 1)) / F (genMat n k) := by
  rw [minEigenvalue_smul_of_nonneg hn (isHermitian_genMat n k)
    (inv_nonneg.mpr (hF.genMat_pos hn hk).le), minEigenvalue_genMat hn hk]
  ring

/-! ### 4. Local Singularity, NLS, and Inverse of $G(n,k)$ -/

/-- $G(n,k)$ is $(n,k)$-locally singular for $k \ge 2$. -/
theorem isLocallySingular_genMat {n k : ℕ} (hk : 2 ≤ k) :
    IsLocallySingular k (genMat n k) := by
  rw [isLocallySingular_def]
  refine ⟨isKLocallyPosSemidef_genMat n hk, fun s hs ↦ ?_⟩
  rw [Matrix.principalMinor_def, genMat_submatrix_card_eq hk hs]
  let φ : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  have hdet_eq : ((genMat k k).submatrix φ.symm φ.symm).det = (genMat k k).det := by
    change ((genMat k k).reindex φ φ).det = (genMat k k).det
    exact Matrix.det_reindex_self φ (genMat k k)
  rw [hdet_eq, det_genMat (by omega : 1 ≤ k) hk]
  simp

/-- $G(n,k)$ is NLS for $2 \le k < n$. -/
theorem isNLS_genMat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    IsNLS k (genMat n k) := by
  rw [isNLS_def]
  refine ⟨isLocallySingular_genMat hk, IsUnit.mk0 _ ?_⟩
  rw [det_genMat hn hk]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  have hkn' : (k : ℝ) - n ≠ 0 := by
    have : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  exact mul_ne_zero (div_ne_zero hkn' hk1) (pow_ne_zero _ (div_ne_zero hk0 hk1))

/-- For $n \ge 4$, $G(n,2)^{-1} = \frac{n-3}{2(n-2)} G(n,n-2)$. -/
theorem genMat_two_inv {n : ℕ} (hn : 4 ≤ n) :
    (genMat n 2)⁻¹ =
      (((n : ℝ) - 3) / (2 * ((n : ℝ) - 2))) • genMat n (n - 2) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJJ : J * J = (n : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hG2 : genMat n 2 = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - J := by
    rw [genMat_def]
    norm_num [J]
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have hsub : (n : ℝ) - 2 - 1 = (n : ℝ) - 3 := by ring
  have hGn2 : (((n : ℝ) - 3) / (2 * ((n : ℝ) - 2))) • genMat n (n - 2) =
      ((1 : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ((1 : ℝ) / (2 * ((n : ℝ) - 2))) • J := by
    rw [genMat_def, hcast, hsub, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp [hn2, hn3]
    · congr 1
      field_simp [hn2, hn3]
  have hprod : genMat n 2 * ((((n : ℝ) - 3) / (2 * ((n : ℝ) - 2))) • genMat n (n - 2)) = 1 := by
    rw [hG2, hGn2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJJ]
    have hcoeff : -((2 : ℝ) * (1 / (2 * ((n : ℝ) - 2)))) - 1 / 2 +
        1 / (2 * ((n : ℝ) - 2)) * n = 0 := by
      field_simp [hn2]
      ring
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J,
      Matrix.of_apply]
    have hring : ∀ x : ℝ,
        1 / 2 * (2 * x - 1) - 1 / (2 * ((n : ℝ) - 2)) * (2 * 1 - (n : ℝ) * 1) =
          x + (-(2 * (1 / (2 * ((n : ℝ) - 2)))) - 1 / 2 + 1 / (2 * ((n : ℝ) - 2)) * n) := by
      intro x
      ring
    rw [hring _, hcoeff, add_zero]
  exact Matrix.inv_eq_right_inv hprod

/-- For $n \ge 4$, $G(n,2)^{-1}$ is diagonally congruent to $G(n,n-2)$. -/
theorem isDiagonallyCongruent_genMat_two_inv {n : ℕ} (hn : 4 ≤ n) :
    IsDiagonallyCongruent (genMat n 2)⁻¹ (genMat n (n - 2)) := by
  have hn3 : 0 < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hc : 0 < ((n : ℝ) - 3) / (2 * ((n : ℝ) - 2)) := div_pos hn3 (by linarith)
  let c : ℝ := Real.sqrt (((n : ℝ) - 3) / (2 * ((n : ℝ) - 2)))
  rw [isDiagonallyCongruent_def]
  refine ⟨fun _ ↦ c, fun _ ↦ (Real.sqrt_pos.mpr hc).ne', ?_⟩
  rw [genMat_two_inv hn]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  have hsq : c * c = ((n : ℝ) - 3) / (2 * ((n : ℝ) - 2)) := Real.mul_self_sqrt hc.le
  calc (((n : ℝ) - 3) / (2 * ((n : ℝ) - 2))) * genMat n (n - 2) i j
      = (c * c) * genMat n (n - 2) i j := by rw [hsq]
    _ = c * genMat n (n - 2) i j * c := by ring

end Papers.arxiv_2012_04031
