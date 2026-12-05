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

public import Papers.arxiv_2012_04031.HyperbolicCone
public import Papers.arxiv_2012_04031.StructureThree

/-!
# Section 7.4 & Section 2.2: General NLS Structure Theorem and Strict Containment

Formalizes Section 7.4 and Section 2.2 of *Hyperbolic Relaxation of $k$-Locally Positive
Semidefinite Matrices* (`arXiv:2012.04031`) under standard Lean axioms:

- `thm_nls_general` (Section 7.4, `revision.tex` L1134–1163): for every $n \ge 5$ and
  $3 \le k \le n - 2$, every $(n, k)$-NLS matrix is diagonally congruent to $G(n, k)$.
- `thm_struc` (Section 2.2, Theorem `thm:struc`, `revision.tex` L360–363): if $n - 1 > k > 2$ or
  $(n, k) = (4, 2)$, every nonsingular $(n, k)$-locally singular matrix in $\mathcal{S}^{n,k}$ is
  diagonally congruent to $G(n, k)$.
- `cor_eigenvalueVec_strict_subset` (Section 2.2, Corollary L374–376): for $n - 1 > k \ge 2$, the
  set of eigenvalue vectors of matrices in $\mathcal{S}^{n,k}$ is strictly contained in
  $H(e_k^n)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset

/-! ### 1. Inertia, Eigenvalue, and Submatrix Helpers -/

/-- For $2 \le k < n$, $G(n, k)$ has negative inertia $1$. -/
theorem negInertia_genMat {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    (isHermitian_genMat n k).negInertia = 1 := by
  rw [(isHermitian_genMat n k).negInertia_eq_card_eigenvaluesInc]
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hset : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      (isHermitian_genMat n k).eigenvaluesInc i < 0) = {i0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = i0 := Fin.ext hi0
      subst hi_eq
      rw [eigenvaluesInc_genMat_zero (by omega : 1 ≤ n) hk]
      have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
      exact ⟨fun _ ↦ rfl, fun _ ↦ div_neg_of_neg_of_pos (by linarith) hk1⟩
    · rw [eigenvaluesInc_genMat_of_pos (by omega : 1 ≤ n) hk hipos]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      refine ⟨fun hlt ↦ absurd hlt (not_lt.mpr (div_nonneg hkpos.le hk1.le)), fun heq ↦ ?_⟩
      have : i.1 = 0 := congrArg Fin.val heq
      omega
  rw [hset, Finset.card_singleton]

/-- Negative inertia equals the number of negative entries of any eigenvalue vector. -/
theorem negInertia_eq_card_neg_of_isEigenvalueVec {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : IsEigenvalueVec M v) :
    (isEigenvalueVec_def M v).mp hv |>.1.negInertia = #{i : Fin n | v i < 0} := by
  rcases (isEigenvalueVec_def M v).mp hv with ⟨hM, σ, rfl⟩
  rw [hM.negInertia_def]
  symm
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ?_)
  refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
  simpa using (Finset.mem_filter.mp hj).2

/-- A symmetric matrix with no zero eigenvalues has invertible determinant. -/
theorem isUnit_det_of_isEigenvalueVec {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : IsEigenvalueVec M v)
    (hv0 : ∀ i : Fin n, v i ≠ 0) : IsUnit M.det := by
  obtain ⟨hM, σ, rfl⟩ := (isEigenvalueVec_def M v).mp hv
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hU : IsUnit U.det := by
    have h1 : (U * star U).det = 1 := by simp [U]
    rw [Matrix.det_mul] at h1
    exact IsUnit.mk0 U.det fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hUstar : IsUnit (star U).det := by
    rw [star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact hU.star
  have hdiag_unit : IsUnit (Matrix.diagonal hM.eigenvalues).det := by
    rw [Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    simpa using hv0 (σ.symm i)
  rw [hspec, Matrix.det_mul, Matrix.det_mul]
  exact (hU.mul hdiag_unit).mul hUstar

/-- Taking a principal submatrix preserves `(n, k)`-local singularity. -/
theorem isLocallySingular.submatrix {m n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLocallySingular k M) (e : Fin m ↪ Fin n) :
    IsLocallySingular k (M.submatrix e e) := by
  rw [isLocallySingular_def] at hM ⊢
  refine ⟨hM.1.submatrix e, fun s hs ↦ ?_⟩
  rw [Matrix.principalMinor_submatrix]
  exact hM.2 (s.map e) (by simpa using hs)

private theorem eigenvaluesInc_nonneg_of_negInertia_le {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hr : hA.negInertia ≤ r)
    (i : Fin (Fintype.card (Fin n))) (hi : r ≤ i.1) : 0 ≤ hA.eigenvaluesInc i := by
  by_contra! hlt
  rw [hA.negInertia_eq_card_eigenvaluesInc] at hr
  have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
      hA.eigenvaluesInc j < 0 := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hA.eigenvaluesInc_mono (Finset.mem_Iic.mp hj)).trans_lt hlt⟩
  have hcard := (Finset.card_le_card hsub).trans hr
  rw [Fin.card_Iic] at hcard
  omega

private theorem negInertia_le_of_eigenvaluesInc_nonneg {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hr : r < Fintype.card (Fin n)) (hnonneg : 0 ≤ hA.eigenvaluesInc ⟨r, hr⟩) :
    hA.negInertia ≤ r := by
  rw [hA.negInertia_eq_card_eigenvaluesInc]
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
      hA.eigenvaluesInc j < 0) ⊆ Finset.Iio ⟨r, hr⟩ := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Iio, Fin.lt_def]
    by_contra! hle
    exact absurd (hnonneg.trans (hA.eigenvaluesInc_mono (Fin.le_def.mpr hle))) (not_le.mpr hj.2)
  exact (Finset.card_le_card hsub).trans (by simp [Fin.card_Iio])

/-! ### 2. Inductive Step Helpers for Section 7.4 -/

private theorem castSucc_succAbove_sub_one {m : ℕ} (hm : 2 ≤ m) (q : Fin m) :
    q.castSucc.succAbove ⟨m - 1, by omega⟩ = Fin.last m := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · rw [Fin.val_castSucc]; dsimp; omega
  · rw [Fin.val_succ]; dsimp; omega

/-- If all single-entry Schur complements of an `(m + 1, k)`-NLS matrix ($3 \le k \le m - 1$) are
diagonally congruent to $G(m, k - 1)$, then every $m \times m$ principal submatrix is
$(m, k)$-NLS. -/
private theorem submatrix_isNLS_of_schurComp_congr_genMat {m k : ℕ} (hk3 : 3 ≤ k)
    (hkm : k + 1 ≤ m) {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsNLS k M)
    (hschur : ∀ i : Fin (m + 1), IsDiagonallyCongruent (schurComp M i) (genMat m (k - 1)))
    (e : Fin m ↪ Fin (m + 1)) : IsNLS k (M.submatrix e e) := by
  have hlt_orig : k - 1 < m - 1 := by omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hlt : k - 1 < m' := by simpa using hlt_orig
  let j₀ : Fin (m' + 1) := ⟨0, by omega⟩
  have hdiag : 0 < (M.submatrix e e) j₀ j₀ :=
    diag_pos_of_isNLS (by omega : 2 ≤ k) (by omega : k ≤ m' + 1 + 1) hM (e j₀)
  have hunit_schur : IsUnit ((schurComp M (e j₀)).submatrix
      (submatrixSchurEmb e j₀) (submatrixSchurEmb e j₀)).det := by
    let e' : Fin m' ↪ Fin (m' + 1) := submatrixSchurEmb e j₀
    have hcong := (hschur (e j₀)).submatrix e'
    rw [genMat_submatrix (by omega : 2 ≤ k - 1) e'] at hcong
    have hdet_gen : IsUnit (genMat m' (k - 1)).det := by
      rw [det_genMat (by omega : 1 ≤ m') (by omega : 2 ≤ k - 1)]
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2_ne : ((k - 1 : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
        linarith
      have hnum_ne : ((k - 1 : ℕ) : ℝ) - (m' : ℝ) ≠ 0 := by
        have : ((k - 1 : ℕ) : ℝ) < (m' : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      exact IsUnit.mk0 _ (mul_ne_zero (div_ne_zero hnum_ne hk2_ne)
        (pow_ne_zero _ (div_ne_zero hk1_ne hk2_ne)))
    exact hcong.isUnit_det_iff.mpr hdet_gen
  rw [schurComp_submatrix] at hunit_schur
  have hunit_sub : IsUnit (M.submatrix e e).det :=
    (isUnit_det_iff_schurComp hdiag.ne').mpr hunit_schur
  exact hM.submatrix_of_isUnit_det e hunit_sub

/-- Gluing step: if $m \ge 6$, $3 \le k \le m - 1$, $M$ is $(m + 1, k)$-NLS, and every
$m \times m$ principal submatrix of $M$ is diagonally congruent to $G(m, k)$, then $M$ is
diagonally congruent to $G(m + 1, k)$. -/
private theorem step_of_all_submatrix_n_sub_one {m k : ℕ} (hm : 6 ≤ m) (hk3 : 3 ≤ k)
    (hkm : k + 1 ≤ m) {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsNLS k M)
    (hall : ∀ e : Fin m ↪ Fin (m + 1), IsDiagonallyCongruent (M.submatrix e e) (genMat m k)) :
    IsDiagonallyCongruent M (genMat (m + 1) k) := by
  have hk2 : 2 ≤ k := by omega
  have hM_copy := hM; rw [isNLS_def, isLocallySingular_def] at hM_copy
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM_copy.1.1.isHermitian
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
    linarith
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := (isDiagonallyCongruent_def _ _).mp
    (hall Fin.castSuccEmb).symm
  let i₀ : Fin m := ⟨0, by omega⟩
  have hdiag_last : 0 < M (Fin.last m) (Fin.last m) :=
    diag_pos_of_isNLS hk2 (by omega : k ≤ m + 1) hM (Fin.last m)
  have hM_0last_ne : M i₀.castSucc (Fin.last m) ≠ 0 := by
    let q₁ : Fin m := ⟨1, by omega⟩
    obtain ⟨d₁, _, hd₁_eq⟩ := (isDiagonallyCongruent_def _ _).mp
      (hall q₁.castSucc.succAboveEmb).symm
    let a₀ : Fin m := ⟨0, by omega⟩
    let al : Fin m := ⟨m - 1, by omega⟩
    have ha₀ : q₁.castSucc.succAboveEmb a₀ = i₀.castSucc := by
      simp [q₁, a₀, i₀, Fin.succAbove, Fin.lt_def]
    have hal : q₁.castSucc.succAboveEmb al = Fin.last m :=
      castSucc_succAbove_sub_one (by omega) q₁
    have ha0l : a₀ ≠ al := by simp [a₀, al, Fin.ext_iff]; omega
    have hent := congrFun (congrFun hd₁_eq a₀) al
    simp only [genMat_apply_ne ha0l, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.submatrix_apply, ha₀, hal] at hent
    intro h0
    rw [h0, mul_zero, zero_mul] at hent
    exact (div_ne_zero (by norm_num) hk1_pos.ne') hent
  let sgn0 : ℝ := if 0 < d₀ i₀ * M i₀.castSucc (Fin.last m) then -1 else 1
  have hsgn0_sq : sgn0 ^ 2 = 1 := by dsimp [sgn0]; split_ifs <;> norm_num
  have hsgn0_ne : sgn0 ≠ 0 := by dsimp [sgn0]; split_ifs <;> norm_num
  let c : ℝ := sgn0 / Real.sqrt (M (Fin.last m) (Fin.last m))
  have hc_ne : c ≠ 0 := div_ne_zero hsgn0_ne (Real.sqrt_pos.mpr hdiag_last).ne'
  let d : Fin (m + 1) → ℝ := Fin.lastCases c d₀
  have hd : ∀ a : Fin (m + 1), d a ≠ 0 :=
    Fin.lastCases (motive := fun a ↦ d a ≠ 0) (by simpa [d] using hc_ne)
      (fun i ↦ by simpa [d] using hd₀ i)
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal d * M * Matrix.diagonal d
  have hM'_cong : IsDiagonallyCongruent M' M := (isDiagonallyCongruent_def _ _).mpr ⟨d, hd, rfl⟩
  have hM'_symm : M'.IsSymm :=
    isHermitian_iff_isSymm.mp (hM'_cong.isHermitian hM_copy.1.1.isHermitian)
  have hM'_top : ∀ i j : Fin m, M' i.castSucc j.castSucc = genMat m k i j := fun i j ↦ by
    have hij := congrFun (congrFun hd₀_eq i) j
    simpa [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d] using hij.symm
  have hM'_last : M' (Fin.last m) (Fin.last m) = 1 := by
    have hsq := Real.sq_sqrt hdiag_last.le
    have hsr := (Real.sqrt_pos.mpr hdiag_last).ne'
    simp only [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, Fin.lastCases_last, c]
    calc (sgn0 / Real.sqrt (M (Fin.last m) (Fin.last m))) * M (Fin.last m) (Fin.last m) *
          (sgn0 / Real.sqrt (M (Fin.last m) (Fin.last m)))
        = sgn0 ^ 2 *
            (M (Fin.last m) (Fin.last m) / Real.sqrt (M (Fin.last m) (Fin.last m)) ^ 2) := by
          ring
      _ = 1 * (Real.sqrt (M (Fin.last m) (Fin.last m)) ^ 2 /
            Real.sqrt (M (Fin.last m) (Fin.last m)) ^ 2) := by rw [hsgn0_sq, hsq]
      _ = 1 := by field_simp [hsr]
  have hM'_0last_neg : M' i₀.castSucc (Fin.last m) < 0 := by
    have hsr_pos : 0 < Real.sqrt (M (Fin.last m) (Fin.last m)) := Real.sqrt_pos.mpr hdiag_last
    have hprod_ne : d₀ i₀ * M i₀.castSucc (Fin.last m) ≠ 0 :=
      mul_ne_zero (hd₀ i₀) hM_0last_ne
    simp only [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, Fin.lastCases_castSucc,
      Fin.lastCases_last, c, sgn0]
    split_ifs with hpos
    · have h1 : (-1 : ℝ) * (d₀ i₀ * M i₀.castSucc (Fin.last m)) < 0 := by linarith
      calc d₀ i₀ * M i₀.castSucc (Fin.last m) * (-1 / Real.sqrt (M (Fin.last m) (Fin.last m)))
          = ((-1 : ℝ) * (d₀ i₀ * M i₀.castSucc (Fin.last m))) /
              Real.sqrt (M (Fin.last m) (Fin.last m)) := by ring
        _ < 0 := div_neg_of_neg_of_pos h1 hsr_pos
    · have hneg : d₀ i₀ * M i₀.castSucc (Fin.last m) < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hprod_ne
      calc d₀ i₀ * M i₀.castSucc (Fin.last m) * (1 / Real.sqrt (M (Fin.last m) (Fin.last m)))
          = (d₀ i₀ * M i₀.castSucc (Fin.last m)) / Real.sqrt (M (Fin.last m) (Fin.last m)) := by
            ring
        _ < 0 := div_neg_of_neg_of_pos hneg hsr_pos
  have hcol_last : ∀ r : Fin m, r ≠ i₀ → M' r.castSucc (Fin.last m) = -(1 : ℝ) / ((k : ℝ) - 1) :=
    fun r hr0 ↦ by
      let q : Fin m := if r = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hq0 : q ≠ i₀ := by
        dsimp [q, i₀]; split_ifs <;> simp [Fin.ext_iff]
      have hqr : q ≠ r := by
        dsimp [q]; split_ifs with h
        · intro h2; have hv := congrArg Fin.val (h2.trans h); dsimp at hv; omega
        · exact Ne.symm h
      let e : Fin m ↪ Fin (m + 1) := q.castSucc.succAboveEmb
      obtain ⟨δ, hδ, hδ_eq⟩ := (isDiagonallyCongruent_def _ _).mp
        ((hM'_cong.submatrix e).trans (hall e)).symm
      let a₀ : Fin m := ⟨0, by omega⟩
      let al : Fin m := ⟨m - 1, by omega⟩
      have ha₀ : e a₀ = i₀.castSucc := by
        have hlt : (0 : ℕ) < q.1 := Nat.pos_of_ne_zero (fun h ↦ hq0 (Fin.ext h))
        simp [e, a₀, i₀, Fin.succAbove, Fin.lt_def, hlt]
      have hal : e al = Fin.last m := castSucc_succAbove_sub_one (by omega) q
      have ha0l : a₀ ≠ al := by simp [a₀, al, Fin.ext_iff]; omega
      obtain ⟨ar, har⟩ := Fin.exists_succAbove_eq
        (fun h : r.castSucc = q.castSucc ↦ hqr (Fin.castSucc_injective m h.symm))
      have har_e : e ar = r.castSucc := har
      have har_ne_al : ar ≠ al := fun h ↦
        Fin.castSucc_ne_last r (har_e.symm.trans (h ▸ hal))
      let s : ℝ := if 0 < δ a₀ then 1 else -1
      have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      let δ' : Fin m → ℝ := fun a ↦ s * δ a
      have hδ'_a0_pos : 0 < δ' a₀ := by
        dsimp [δ', s]; split_ifs with hp
        · linarith
        · have hneg : δ a₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) (hδ a₀)
          linarith
      have hδ'_eq :
          genMat m k = Matrix.diagonal δ' * (M'.submatrix e e) * Matrix.diagonal δ' := by
        ext a b
        have hab := congrFun (congrFun hδ_eq a) b
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, δ'] at hab ⊢
        calc genMat m k a b = δ a * (M'.submatrix e e) a b * δ b := hab
          _ = s ^ 2 * (δ a * (M'.submatrix e e) a b * δ b) := by rw [hs_sq, one_mul]
          _ = (s * δ a) * (M'.submatrix e e) a b * (s * δ b) := by ring
      have hdiag_sub : ∀ a : Fin m, (M'.submatrix e e) a a = 1 := fun a ↦ by
        simp only [Matrix.submatrix_apply]
        refine Fin.lastCases ?_ (fun j ↦ ?_) (e a)
        · exact hM'_last
        · rw [hM'_top, genMat_apply_diag hk2]
      have hδ'_sq : ∀ a : Fin m, δ' a ^ 2 = 1 := fun a ↦ by
        have haa := congrFun (congrFun hδ'_eq a) a
        simp only [genMat_apply_diag hk2, Matrix.mul_diagonal, Matrix.diagonal_mul,
          hdiag_sub a] at haa
        linarith
      have hδ'_a0 : δ' a₀ = 1 := by
        rcases sq_eq_one_iff.mp (hδ'_sq a₀) with h1 | h1
        · exact h1
        · linarith
      have hδ'_all : ∀ a : Fin m, δ' a = 1 := fun a ↦ by
        rcases eq_or_ne a a₀ with rfl | ha_ne
        · exact hδ'_a0
        · have ha0a := congrFun (congrFun hδ'_eq a₀) a
          simp only [genMat_apply_ne ha_ne.symm, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hδ'_a0, one_mul] at ha0a
          have hsub_neg : (M'.submatrix e e) a₀ a < 0 := by
            simp only [Matrix.submatrix_apply, ha₀]
            generalize hea : e a = ea at ha₀ ⊢
            by_cases hea_last : ea = Fin.last m
            · rw [hea_last]
              exact hM'_0last_neg
            · obtain ⟨j, hje⟩ := Fin.exists_castSucc_eq.mpr hea_last
              have hj0 : i₀ ≠ j := fun h ↦ ha_ne (e.injective
                (hea.trans (hje.symm.trans ((congrArg Fin.castSucc h.symm).trans ha₀.symm))))
              rw [← hje, hM'_top, genMat_apply_ne hj0]
              exact div_neg_of_neg_of_pos (by norm_num) hk1_pos
          rcases sq_eq_one_iff.mp (hδ'_sq a) with h1 | h1
          · exact h1
          · rw [h1, mul_neg_one] at ha0a
            have hlhs : -(1 : ℝ) / ((k : ℝ) - 1) < 0 :=
              div_neg_of_neg_of_pos (by norm_num) hk1_pos
            linarith
      have harl := congrFun (congrFun hδ'_eq ar) al
      simp only [genMat_apply_ne har_ne_al, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hδ'_all ar, hδ'_all al, one_mul, mul_one, Matrix.submatrix_apply, har_e, hal] at harl
      exact harl.symm
  have hM'_0last : M' i₀.castSucc (Fin.last m) = -(1 : ℝ) / ((k : ℝ) - 1) := by
    let q : Fin m := ⟨2, by omega⟩
    let e : Fin m ↪ Fin (m + 1) := q.castSucc.succAboveEmb
    obtain ⟨δ, _, hδ_eq⟩ := (isDiagonallyCongruent_def _ _).mp
      ((hM'_cong.submatrix e).trans (hall e)).symm
    let a₀ : Fin m := ⟨0, by omega⟩
    let al : Fin m := ⟨m - 1, by omega⟩
    have ha₀ : e a₀ = i₀.castSucc := by simp [e, a₀, q, i₀, Fin.succAbove, Fin.lt_def]
    have hal : e al = Fin.last m := castSucc_succAbove_sub_one (by omega) q
    have ha0l : a₀ ≠ al := by simp [a₀, al, Fin.ext_iff]; omega
    have h00 := congrFun (congrFun hδ_eq a₀) a₀
    have hll := congrFun (congrFun hδ_eq al) al
    have h0l := congrFun (congrFun hδ_eq a₀) al
    simp only [genMat_apply_diag hk2, genMat_apply_ne ha0l, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.submatrix_apply, ha₀, hal, hM'_top, hM'_last] at h00 hll h0l
    have hd0_sq : δ a₀ ^ 2 = 1 := by linarith
    have hdl_sq : δ al ^ 2 = 1 := by linarith
    have hprod_sq : (δ a₀ * δ al) ^ 2 = 1 := by
      calc (δ a₀ * δ al) ^ 2 = δ a₀ ^ 2 * δ al ^ 2 := by ring
        _ = 1 := by rw [hd0_sq, hdl_sq, mul_one]
    rcases sq_eq_one_iff.mp hprod_sq with hp1 | hp1
    · have h0l' : -(1 : ℝ) / ((k : ℝ) - 1) = (δ a₀ * δ al) * M' i₀.castSucc (Fin.last m) := by
        linarith
      rw [hp1, one_mul] at h0l'
      exact h0l'.symm
    · exfalso
      have h0l' : -(1 : ℝ) / ((k : ℝ) - 1) = (δ a₀ * δ al) * M' i₀.castSucc (Fin.last m) := by
        linarith
      rw [hp1, neg_one_mul] at h0l'
      have hlhs : -(1 : ℝ) / ((k : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hk1_pos
      linarith
  have hM'_eq : M' = genMat (m + 1) k := by
    ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · rw [hM'_last, genMat_apply_diag hk2]
    · rw [hM'_symm.apply j.castSucc (Fin.last m), genMat_apply_ne (Fin.castSucc_ne_last j).symm]
      rcases eq_or_ne j i₀ with rfl | hj0
      · exact hM'_0last
      · exact hcol_last j hj0
    · rw [genMat_apply_ne (Fin.castSucc_ne_last i)]
      rcases eq_or_ne i i₀ with rfl | hi0
      · exact hM'_0last
      · exact hcol_last i hi0
    · rw [hM'_top i j]
      rcases eq_or_ne i j with rfl | hij
      · simp [genMat_apply_diag hk2]
      · simp [genMat_apply_ne hij, genMat_apply_ne (Fin.castSucc_injective m |>.ne hij)]
  rw [hM'_eq] at hM'_cong
  exact hM'_cong.symm

/-! ### 3. General NLS Structure Theorems (`thm:struc`, Section 7.4 & Section 2.2) -/

/-- **General NLS Structure Theorem**: for every $n \ge 5$ and $3 \le k \le n - 2$, every
$(n, k)$-NLS matrix is diagonally congruent to $G(n, k)$. -/
theorem thm_nls_general {n k : ℕ} (hn : 5 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 2)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS k M) :
    IsDiagonallyCongruent M (genMat n k) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases eq_or_ne k 3 with rfl | hk_ne3
    · exact thm_k3 hn hM
    · rcases eq_or_ne k (n - 2) with rfl | hk_ne_top
      · exact thm_kn_2 (by omega : 4 ≤ n) hM
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : 6 ≤ m := by omega
        have hk4 : 4 ≤ k := by omega
        have hkm : k + 1 ≤ m := by omega
        have hM_copy := hM; rw [isNLS_def, isLocallySingular_def] at hM_copy
        have hdiag : ∀ i : Fin (m + 1), 0 < M i i :=
          diag_pos_of_isNLS (by omega : 2 ≤ k) (by omega : k ≤ m + 1) hM
        have hschur_nls : ∀ i : Fin (m + 1), IsNLS (k - 1) (schurComp M i) :=
          (isNLS_iff_forall_schurComp_of_diag_pos (by omega : 2 ≤ k)
            hM_copy.1.1.isHermitian hdiag).mp hM
        have hschur_cong : ∀ i : Fin (m + 1),
            IsDiagonallyCongruent (schurComp M i) (genMat m (k - 1)) :=
          fun i ↦ ih m (by omega) (by omega) (by omega) (by omega) (hschur_nls i)
        have hall_sub : ∀ e : Fin m ↪ Fin (m + 1),
            IsDiagonallyCongruent (M.submatrix e e) (genMat m k) := fun e ↦
          ih m (by omega) (by omega) hk3 (by omega)
            (submatrix_isNLS_of_schurComp_congr_genMat hk3 hkm hM hschur_cong e)
        exact step_of_all_submatrix_n_sub_one hm hk3 hkm hM hall_sub

/-- **Theorem `thm:struc`**: if $n - 1 > k > 2$ or $(n, k) = (4, 2)$, every nonsingular $(n,
k)$-locally singular matrix $M \in \mathcal{S}^{n,k}$ is diagonally congruent to $G(n, k)$. -/
theorem thm_struc {n k : ℕ} (h : (2 < k ∧ k < n - 1) ∨ (n = 4 ∧ k = 2))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsLocallySingular k M) (hdet : IsUnit M.det) :
    IsDiagonallyCongruent M (genMat n k) := by
  rcases h with ⟨hk2, hkn⟩ | ⟨rfl, rfl⟩
  · exact thm_nls_general (by omega : 5 ≤ n) (by omega : 3 ≤ k) (by omega : k ≤ n - 2)
      ((isNLS_def k M).mpr ⟨hM, hdet⟩)
  · exact isNLS_four_two_congr ((isNLS_def 2 M).mpr ⟨hM, hdet⟩)

/-! ### 4. Strict Containment of Eigenvalue Vectors in $H(e_k^n)$ -/

/-- If $n - 1 > k \ge 2$, the set of eigenvalue vectors of matrices in $\mathcal{S}^{n,k}$ is
strictly contained in $H(e_k^n)$. -/
theorem cor_eigenvalueVec_strict_subset {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n - 1) :
    {v : Fin n → ℝ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
      isKLocallyPosSemidef k M ∧ IsEigenvalueVec M v} ⊂ hyperbolicConeEsymm n k := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun v ⟨_, hM, hv⟩ ↦ hM.eigenvalueVec_mem_hyperbolicConeEsymm (by omega) hv,
    fun heq ↦ ?_⟩
  obtain ⟨u, hu_fr, _, hu_neg, hu_nz⟩ :=
    mem_hyperbolicConeEsymm_neg_witness (by omega : 1 ≤ k) (by omega : k < n)
  have hu_cone : u ∈ hyperbolicConeEsymm n k :=
    (isClosed_hyperbolicConeEsymm n k).frontier_subset hu_fr
  have hu_mem : u ∈ {v : Fin n → ℝ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
      isKLocallyPosSemidef k M ∧ IsEigenvalueVec M v} := heq ▸ hu_cone
  obtain ⟨M, hM, hv⟩ := hu_mem
  have hdet : IsUnit M.det := isUnit_det_of_isEigenvalueVec hv hu_nz
  have hloc : IsLocallySingular k M :=
    (isLocallySingular_iff_eigenvalueVec_mem_frontier (by omega : 1 ≤ k) (by omega : k ≤ n)
      hM hv).mpr hu_fr
  have hiner : hM.isHermitian.negInertia = n - k :=
    (negInertia_eq_card_neg_of_isEigenvalueVec hv).trans hu_neg
  rcases Nat.lt_or_eq_of_le hk2 with hk3 | rfl
  · have hcong := thm_struc (Or.inl ⟨hk3, hkn⟩) hloc hdet
    have hiner1 : hM.isHermitian.negInertia = 1 :=
      (hcong.negInertia_eq (isHermitian_genMat n k)).trans
        (negInertia_genMat (by omega : 2 ≤ n) hk2 (by omega : k < n))
    rw [hiner] at hiner1
    omega
  · rcases eq_or_ne n 4 with rfl | hn_ne4
    · have hcong := thm_struc (Or.inr ⟨rfl, rfl⟩) hloc hdet
      have hiner1 : hM.isHermitian.negInertia = 1 :=
        (hcong.negInertia_eq (isHermitian_genMat 4 2)).trans
          (negInertia_genMat (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide : 2 < 4))
      rw [hiner] at hiner1
      omega
    · have hn5 : 5 ≤ n := by omega
      let e : Fin 4 ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      let B : Matrix (Fin 4) (Fin 4) ℝ := M.submatrix e e
      have hB_loc : IsLocallySingular 2 B := isLocallySingular.submatrix hloc e
      have hB_iner : (hM.isHermitian.submatrix e).negInertia ≤ 1 := by
        by_cases hB_unit : IsUnit B.det
        · have hB_cong : IsDiagonallyCongruent B (genMat 4 2) :=
            isNLS_four_two_congr ((isNLS_def 2 B).mpr ⟨hB_loc, hB_unit⟩)
          exact ((hB_cong.negInertia_eq (isHermitian_genMat 4 2)).trans
            (negInertia_genMat (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide : 2 < 4))).le
        · let w : Fin 4 → ℝ := fun i ↦ (hM.isHermitian.submatrix e).eigenvalues i
          have hw : IsEigenvalueVec B w :=
            (isEigenvalueVec_def B w).mpr ⟨hM.isHermitian.submatrix e, Equiv.refl _, rfl⟩
          have hw_not_nz : ¬ ∀ i : Fin 4, w i ≠ 0 := fun hall ↦
            hB_unit (isUnit_det_of_isEigenvalueVec hw hall)
          push Not at hw_not_nz
          obtain ⟨j, hj0⟩ := hw_not_nz
          have hw_cone : w ∈ hyperbolicConeEsymm 4 2 :=
            ((isLocallySingular_def 2 B).mp hB_loc).1.eigenvalueVec_mem_hyperbolicConeEsymm
              (by decide) hw
          have hw_card :=
            card_neg_le_of_mem_hyperbolicConeEsymm_of_zero (by decide : 2 < 4) hw_cone hj0
          rw [negInertia_eq_card_neg_of_isEigenvalueVec hw]
          omega
      have hB_eig1 :
          0 ≤ (hM.isHermitian.submatrix e).eigenvaluesInc
            (Fin.cast (Fintype.card_fin 4).symm ⟨1, by decide⟩) :=
        eigenvaluesInc_nonneg_of_negInertia_le
          (hM.isHermitian.submatrix e) hB_iner _ le_rfl
      have hinter := (cauchy_interlacing hM.isHermitian e ⟨1, by decide⟩).2
      have hM_eig :
          0 ≤ hM.isHermitian.eigenvaluesInc ⟨n - 3, by rw [Fintype.card_fin]; omega⟩ := by
        have hidx :
            (⟨1 + (n - 4), by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) =
              ⟨n - 3, by rw [Fintype.card_fin]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact hB_eig1.trans hinter
      have hM_iner_le : hM.isHermitian.negInertia ≤ n - 3 :=
        negInertia_le_of_eigenvaluesInc_nonneg
          hM.isHermitian (by rw [Fintype.card_fin]; omega) hM_eig
      omega

end Papers.arxiv_2012_04031
