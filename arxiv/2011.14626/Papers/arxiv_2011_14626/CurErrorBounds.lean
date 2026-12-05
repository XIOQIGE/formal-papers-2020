module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Frank de Hoog, "Low rank
   approximation of positive semi-definite symmetric matrices using Gaussian elimination and
   volume sampling", arXiv:2011.14626, https://arxiv.org/abs/2011.14626. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14626.SpectrumConvolution
public import Papers.arxiv_2011_14626.SymmetricBounds
public import Papers.arxiv_2011_14626.VolumeSampling

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral Expected-Error Bounds and End-to-End PSD Matrix Specializations

End-to-end integration of the volume-sampling CUR expected nuclear-norm error formula with
elementary symmetric polynomial bounds, geometric spectra, tail-ratio decompositions, and dyadic
piecewise-constant convolutions on positive semidefinite matrices (`arXiv:2011.14626v1`,
`arXiv:2011.14626`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.14626».sortedEigenvalues_orthogonal_conj`: Orthogonal conjugation
  `U * diagonal lam * Uᵀ` of a nonincreasing diagonal spectrum `lam` recovers `sortedEigenvalues`.
* `Papers.«arxiv-2011.14626».expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div`: Expected
  volume-sampling CUR error expressed as `(k + 1) e_{k+1}(λ) / e_k(λ)` on the eigenvalues of `M`.
* `Papers.«arxiv-2011.14626».expectedCurError_le_mul_optimalApprox` and
  `Papers.«arxiv-2011.14626».expectedCurError_le_mul_nuclearNorm_of_rank_le`: Relative-error
  upper bound `(k + 1) ‖Mₖ - M‖_*` and Eckart–Young–Mirsky comparison against arbitrary matrices
  of rank at most `k`.
* `Papers.«arxiv-2011.14626».expectedCurError_of_sortedEigenvalues_eq_geomEigenvalues` and
  `Papers.«arxiv-2011.14626».counterexample_expectedCurError_geom_matrix_line251`: Exact expected
  CUR error for PSD matrices with geometric spectrum `(1, q, …, q^{n-1})` and genuine PSD matrix
  counterexample to the printed `q^n` upper exponent.
* `Papers.«arxiv-2011.14626».expectedCurError_eq_mul_tailRatioGamma`: Expected CUR error in terms
  of the head/normalized-tail convolution ratio `γ λ_{k+1}` when `k < M.rank`.
* `Papers.«arxiv-2011.14626».dyadicConvVector` and
  `Papers.«arxiv-2011.14626».expectedCurError_invSq_le_dyadicConv`: Closed-form dyadic convolution
  upper bound on `expectedCurError k M` for any PSD matrix with inverse-square spectrum `1 / i^2`.
* `Papers.«arxiv-2011.14626».nondiagInvSqMatrix_joint_witness`: Concrete non-diagonal `3 × 3`
  normal positive semidefinite matrix `Xᵀ * X` with inverse-square spectrum witnessing joint
  satisfiability of all main hypotheses and bounds.

## Source correspondence

* `main.tex` (`arXiv:2011.14626v1`), Sections 1–3 (Theorem 1 / Eq. (8),
  lines 185–187, 203–206, 221, 251, 276–291, 304–312).

## Formalization Notes

* Line 251 (`main.tex:251`): On a positive semidefinite matrix with geometric eigenvalues
  `(1, q, …, q^{n-1})`, `counterexample_expectedCurError_geom_matrix_line251` refutes the printed
  upper summation index `n` in `q^k + ⋯ + q^n`, while
  `expectedCurError_of_sortedEigenvalues_eq_geomEigenvalues` establishes the sharp upper index
  `n - 1` (`Finset.Ico k n`).
-/

public section

namespace Papers.arxiv_2011_14626

open Matrix BigOperators

/-! ### Orthogonal conjugation of prescribed nonincreasing spectra -/

private theorem antitone_eq_of_multiset_map_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b)
    (hm : Finset.univ.val.map a = Finset.univ.val.map b) : a = b := by
  ext i
  by_contra hne
  have hlt_or : b i < a i ∨ a i < b i := lt_or_gt_of_ne (Ne.symm hne)
  have hstep : ∀ {u v : Fin n → ℝ}, Antitone u → Antitone v →
      Finset.univ.val.map u = Finset.univ.val.map v → ∀ j : Fin n, ¬ v j < u j := by
    intro u v hu hv hmv j hlt
    have hsub1 : Finset.Iic j ⊆ Finset.univ.filter (fun r : Fin n ↦ u j ≤ u r) := by
      intro r hr
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hu hr
    have hsub2 : Finset.univ.filter (fun r : Fin n ↦ u j ≤ v r) ⊆ Finset.Iio j := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hr ⊢
      by_contra hge
      push Not at hge
      have hvr : v r ≤ v j := hv hge
      linarith
    have hcard_eq : (Finset.univ.filter (fun r : Fin n ↦ u j ≤ u r)).card =
        (Finset.univ.filter (fun r : Fin n ↦ u j ≤ v r)).card := by
      have hcnt := congr_arg (fun s : Multiset ℝ ↦ (s.filter (fun t : ℝ ↦ u j ≤ t)).card) hmv
      rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map] at hcnt
      simpa only [Function.comp_def, ← Finset.filter_val, Finset.card_def] using hcnt
    have hle1 := Finset.card_le_card hsub1
    have hle2 := Finset.card_le_card hsub2
    simp only [Fin.card_Iic, Fin.card_Iio] at hle1 hle2
    omega
  rcases hlt_or with hlt | hlt
  · exact hstep ha hb hm i hlt
  · exact hstep hb ha hm.symm i hlt

private def orthUnitsOfMulTransposeSelf {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := U
  inv := Uᵀ
  val_inv := hU
  inv_val := mul_eq_one_comm.mp hU

/-- Orthogonal conjugation `U * diagonal lam * Uᵀ` is symmetric (`IsHermitian`). -/
theorem isHermitian_orthogonal_conj_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (lam : Fin n → ℝ) : (U * diagonal lam * Uᵀ).IsHermitian := by
  change (U * diagonal lam * Uᵀ)ᵀ = U * diagonal lam * Uᵀ
  simp [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.diagonal_transpose]

/-- Orthogonal conjugation `U * diagonal lam * Uᵀ` of nonnegative `lam` is positive semidefinite. -/
theorem posSemidef_orthogonal_conj_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (U * diagonal lam * Uᵀ).PosSemidef := by
  let S : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i ↦ Real.sqrt (lam i))
  have hS2 : S * S = diagonal lam := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hlam i)
  have hST : Sᵀ = S := Matrix.diagonal_transpose _
  have hfac : U * diagonal lam * Uᵀ = (S * Uᵀ)ᵀ * (S * Uᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hST, ← Matrix.mul_assoc,
      Matrix.mul_assoc U S S, hS2]
  rw [hfac]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (S * Uᵀ)

/-- If `U * Uᵀ = 1` and `lam : Fin n → ℝ` is `Antitone`, then `sortedEigenvalues` of
`U * diagonal lam * Uᵀ` equals `lam`. -/
theorem sortedEigenvalues_orthogonal_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) {lam : Fin n → ℝ} (hant : Antitone lam) :
    sortedEigenvalues (isHermitian_orthogonal_conj_diagonal (U := U) lam) = lam := by
  let M := U * diagonal lam * Uᵀ
  have hM : M.IsHermitian := isHermitian_orthogonal_conj_diagonal lam
  apply antitone_eq_of_multiset_map_eq (sortedEigenvalues_antitone hM) hant
  let uU := orthUnitsOfMulTransposeSelf hU
  let uV := orthUnitsOfMulTransposeSelf (sortedEigenvectorOrthogonal_mul_transpose_self hM)
  have hcp1 : M.charpoly = (diagonal lam).charpoly := by
    have hinv : ((uU : Matrix (Fin n) (Fin n) ℝ))⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU
    change (U * diagonal lam * Uᵀ).charpoly = _
    rw [← hinv]
    exact Matrix.charpoly_units_conj uU (diagonal lam)
  have hcp2 : M.charpoly = (diagonal (sortedEigenvalues hM)).charpoly := by
    have hsp := congr_arg Matrix.charpoly (spectral_decomp_sorted hM)
    have hinv : ((uV : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (sortedEigenvectorOrthogonal hM)ᵀ :=
      Matrix.inv_eq_right_inv (sortedEigenvectorOrthogonal_mul_transpose_self hM)
    rw [← hinv] at hsp
    exact hsp.trans (Matrix.charpoly_units_conj uV (diagonal (sortedEigenvalues hM)))
  have heq_cp : (diagonal (sortedEigenvalues hM)).charpoly = (diagonal lam).charpoly :=
    hcp2.symm.trans hcp1
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at heq_cp
  have hroots : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have hms : (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))) =
        ((Finset.univ.val.map f).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      simp [Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hms, Polynomial.roots_multiset_prod_X_sub_C]
  have hr := congr_arg Polynomial.roots heq_cp
  rwa [hroots, hroots] at hr

/-! ### Spectral expected-error formulas and relative-error bounds -/

/-- For any positive semidefinite matrix `M` and `k ≤ M.rank`, the expected volume-sampling CUR
nuclear-norm error equals `(k + 1) e_{k+1}(λ) / e_k(λ)` on `sortedEigenvalues hM.1`. -/
theorem expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    expectedCurError k M =
      (k + 1 : ℝ) * esymmVec (k + 1) (sortedEigenvalues hM.1) /
        esymmVec k (sortedEigenvalues hM.1) := by
  rw [expectedCurError_eq_mul_principalMinorSum_div hM hk,
    principalMinorSum_eq_esymmVec_sortedEigenvalues hM.1 (k + 1),
    principalMinorSum_eq_esymmVec_sortedEigenvalues hM.1 k]

/-- Volume-sampling CUR relative-error bound: for any positive semidefinite `M` and `k ≤ M.rank`,
`expectedCurError k M` is at most `k + 1` times the optimal rank-`k` nuclear-norm error
`(optimalApprox hM.1 k - M).nuclearNorm`. -/
theorem expectedCurError_le_mul_optimalApprox {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    expectedCurError k M ≤ (k + 1 : ℝ) * (optimalApprox hM.1 k - M).nuclearNorm := by
  rw [expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div hM hk, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (esymmVec_sortedEigenvalues_div_le_optimal hM hk) (by positivity)

/-- Combined volume-sampling CUR and Eckart–Young–Mirsky bound: for any positive semidefinite `M`,
`k ≤ M.rank`, and any matrix `B` with `B.rank ≤ k`, `expectedCurError k M ≤ (k + 1) ‖B - M‖_*`. -/
theorem expectedCurError_le_mul_nuclearNorm_of_rank_le {n k : ℕ}
    {M B : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hk : k ≤ M.rank) (hB : B.rank ≤ k) :
    expectedCurError k M ≤ (k + 1 : ℝ) * (B - M).nuclearNorm :=
  (expectedCurError_le_mul_optimalApprox hM hk).trans
    (mul_le_mul_of_nonneg_left (nuclearNorm_optimalApprox_sub_le hM hB) (by positivity))

/-! ### Geometric-spectrum PSD matrices and line-251 matrix counterexample -/

/-- Exact expected volume-sampling CUR error for any positive semidefinite `n × n` matrix `M` whose
ordered eigenvalues equal `(1, q, …, q^{n-1})` with `q ∈ (0, 1)` and `k ≤ n`. -/
theorem expectedCurError_of_sortedEigenvalues_eq_geomEigenvalues {n k : ℕ} {q : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : sortedEigenvalues hM.1 = geomEigenvalues n q) (hk : k ≤ n) :
    expectedCurError k M = (k + 1 : ℝ) * ((q ^ k - q ^ n) / (1 - q ^ (k + 1))) ∧
    expectedCurError k M =
      (((k : ℝ) + 1) / ∑ i ∈ Finset.range (k + 1), q ^ i) *
        ∑ j ∈ Finset.Ico k n, q ^ j := by
  have hrank : M.rank = n := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1, hspec,
      Finset.filter_true_of_mem (fun i _ ↦ by simp [pow_ne_zero _ hq0.ne']),
      Finset.card_univ, Fintype.card_fin]
  have hkr : k ≤ M.rank := by rw [hrank]; exact hk
  have hexp : expectedCurError k M =
      ((k : ℝ) + 1) * (esymmVec (k + 1) (geomEigenvalues n q) /
        esymmVec k (geomEigenvalues n q)) := by
    rw [expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div hM hkr, hspec, mul_div_assoc]
  exact ⟨hexp.trans (congr_arg _ (esymmVec_geomEigenvalues_succ_div hq0 hq1 hk)),
    hexp.trans (mul_esymmVec_geomEigenvalues_succ_div_eq hq0 hq1 hk)⟩

/-- Genuine positive-definite `2 × 2` matrix counterexample (`M = diag(1, 1/2)`, `k = 1`,
`q = 1/2 ∈ (0, 1)`) showing `expectedCurError 1 M = 2 / 3`, whereas the printed geometric tail sum
with upper index `n = 2` (`Finset.Icc 1 2`) evaluates to `1`. -/
theorem counterexample_expectedCurError_geom_matrix_line251 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal (geomEigenvalues 2 (1 / 2))
    M.PosSemidef ∧ 1 ≤ M.rank ∧
    expectedCurError 1 M = 2 / 3 ∧
    (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
        ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j = 1 ∧
    expectedCurError 1 M ≠
      (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
        ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j := by
  intro M
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by simp
  have hM_eq : M = 1 * diagonal (geomEigenvalues 2 (1 / 2)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [M]
  have hM : M.PosSemidef := by
    rw [hM_eq]
    exact posSemidef_orthogonal_conj_diagonal 1 (fun i ↦ by simp)
  have hant : Antitone (geomEigenvalues 2 (1 / 2)) := by
    intro i j hij
    simp only [geomEigenvalues_apply]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hspec : sortedEigenvalues hM.1 = geomEigenvalues 2 (1 / 2) := by
    have hs := sortedEigenvalues_orthogonal_conj hU hant
    have hM' : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal (geomEigenvalues 2 (1 / 2)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).IsHermitian :=
      isHermitian_orthogonal_conj_diagonal (geomEigenvalues 2 (1 / 2))
    have hsub : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (h : A = B) (hA : A.IsHermitian)
        (hB : B.IsHermitian), sortedEigenvalues hA = sortedEigenvalues hB := by
      intro A B h hA hB; subst h; rfl
    exact (hsub _ _ hM_eq hM.1 hM').trans hs
  have hrank : M.rank = 2 := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1, hspec,
      Finset.filter_true_of_mem (fun i _ ↦ by simp),
      Finset.card_univ, Fintype.card_fin]
  have herr := (expectedCurError_of_sortedEigenvalues_eq_geomEigenvalues hM
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hspec (by omega : 1 ≤ 2)).1
  have hval : expectedCurError 1 M = 2 / 3 := by
    rw [herr]; norm_num
  have hbad : (((1 : ℝ) + 1) / ∑ i ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ i) *
      ∑ j ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ^ j = 1 := by
    norm_num [Finset.sum_range_succ, Finset.Icc_eq_cons_Ico]
  refine ⟨hM, by omega, hval, hbad, ?_⟩
  rw [hval, hbad]
  norm_num

/-! ### Tail-ratio representation of expected CUR error on PSD matrices -/

/-- When `k < M.rank`, the `(k + 1)`-th ordered eigenvalue `λ_{k+1}` of a positive semidefinite
matrix `M` is strictly positive and `expectedCurError k M = (k + 1) γ λ_{k+1}`, where `γ` is
`tailRatioGamma k (padZero (sortedEigenvalues hM.1))`. -/
theorem expectedCurError_eq_mul_tailRatioGamma {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hk : k < M.rank) :
    have hkn : k < n := hk.trans_le (by
      rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1]
      exact (Finset.card_le_univ _).trans (by simp))
    expectedCurError k M =
      (k + 1 : ℝ) *
        (tailRatioGamma k (padZero (sortedEigenvalues hM.1)) *
          sortedEigenvalues hM.1 ⟨k, hkn⟩) := by
  intro hkn
  have hk_le : k ≤ M.rank := hk.le
  have hlam_pos : 0 < sortedEigenvalues hM.1 ⟨k, hkn⟩ :=
    (sortedEigenvalues_pos_iff_lt_rank hM ⟨k, hkn⟩).mpr hk
  have hek_pos : 0 < esymmVec k (sortedEigenvalues hM.1) :=
    esymmVec_sortedEigenvalues_pos_of_le_rank hM hk_le
  let lamSeq := padZero (sortedEigenvalues hM.1)
  have hlam_k : lamSeq k ≠ 0 := by
    rw [padZero_apply_lt _ hkn]
    exact hlam_pos.ne'
  have hek_seq : esymmSeq k lamSeq ≠ 0 := by
    rw [esymmSeq_padZero]
    exact hek_pos.ne'
  rw [expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div hM hk_le, mul_div_assoc,
    ← esymmSeq_padZero (k + 1), ← esymmSeq_padZero k,
    esymmSeq_succ_div_eq_tailRatioGamma_mul hlam_k hek_seq,
    padZero_apply_lt _ hkn]

/-! ### Dyadic convolution upper bound for PSD matrices with inverse-square spectrum -/

/-- Closed-form truncated dyadic convolution vector `u^{l_max} * ⋯ * u^0` in `Fin (k + 2) → ℝ`
with components `u^l_i = (1 / 4)^{l i} * (2^l).choose i`. -/
noncomputable def dyadicConvVector (k lmax : ℕ) : Fin (k + 2) → ℝ :=
  iterTruncConv
    (fun l (i : Fin (k + 2)) ↦ (1 / 4 : ℝ) ^ (l * (i : ℕ)) * (Nat.choose (2 ^ l) (i : ℕ) : ℝ))
    lmax

theorem dyadicConvVector_def (k lmax : ℕ) :
    dyadicConvVector k lmax =
      iterTruncConv
        (fun l (i : Fin (k + 2)) ↦ (1 / 4 : ℝ) ^ (l * (i : ℕ)) * (Nat.choose (2 ^ l) (i : ℕ) : ℝ))
        lmax := by
  rfl

/-- `dyadicConvVector k lmax` agrees entrywise with `esymmVec` of `dyadicPiecewiseUpper` at
dimension `n = 2 ^ (lmax + 1) - 1`. -/
theorem dyadicConvVector_apply_eq_esymmVec (k lmax : ℕ) (i : Fin (k + 2)) :
    dyadicConvVector k lmax i = esymmVec i (dyadicPiecewiseUpper (2 ^ (lmax + 1) - 1)) := by
  have hblock : (fun l (j : Fin (k + 2)) ↦
      (1 / 4 : ℝ) ^ (l * (j : ℕ)) * (Nat.choose (2 ^ l) (j : ℕ) : ℝ)) =
      fun l ↦ esymmTrunc k (dyadicBlockSpec (1 / 4) l) := by
    ext l j
    exact (esymmTrunc_dyadicBlockSpec k (1 / 4) l j).symm
  rw [dyadicConvVector_def, hblock, ← esymmTrunc_dyadicConcatSpec k (1 / 4) lmax,
    esymmTrunc_apply, dyadicConcatSpec_one_fourth lmax, ← dyadicPiecewiseUpper_def,
    esymmSeq_padZero]

/-- End-to-end dyadic convolution upper bound on `expectedCurError k M` for any positive
semidefinite matrix `M` of size `2 ^ (lmax + 1) - 1` whose ordered eigenvalues are
`invSqEigenvalues (2 ^ (lmax + 1) - 1)` (`λ_r = 1 / r^2`). -/
theorem expectedCurError_invSq_le_dyadicConv {k lmax : ℕ}
    (hk : k ≤ 2 ^ (lmax + 1) - 1)
    {M : Matrix (Fin (2 ^ (lmax + 1) - 1)) (Fin (2 ^ (lmax + 1) - 1)) ℝ}
    (hM : M.PosSemidef)
    (hspec : sortedEigenvalues hM.1 = invSqEigenvalues (2 ^ (lmax + 1) - 1)) :
    0 < dyadicConvVector k lmax ⟨k, by omega⟩ ∧
    expectedCurError k M ≤
      (k + 1 : ℝ) *
        (dyadicConvVector k lmax ⟨k + 1, by omega⟩ /
          dyadicConvVector k lmax ⟨k, by omega⟩) := by
  have hpos_mu : ∀ i : Fin (2 ^ (lmax + 1) - 1),
      0 < dyadicPiecewiseUpper (2 ^ (lmax + 1) - 1) i := fun i ↦
    (invSqEigenvalues_pos i).trans_le (invSqEigenvalues_le_dyadicPiecewiseUpper i)
  have hden_pos : 0 < dyadicConvVector k lmax ⟨k, by omega⟩ := by
    rw [dyadicConvVector_apply_eq_esymmVec]
    exact esymmVec_pos_of_pos hk hpos_mu
  have hrank : M.rank = 2 ^ (lmax + 1) - 1 := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1, hspec,
      Finset.filter_true_of_mem (fun i _ ↦ (invSqEigenvalues_pos i).ne'),
      Finset.card_univ, Fintype.card_fin]
  have hkr : k ≤ M.rank := hrank.symm ▸ hk
  refine ⟨hden_pos, ?_⟩
  rw [expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div hM hkr, hspec, mul_div_assoc,
    dyadicConvVector_apply_eq_esymmVec k lmax ⟨k + 1, by omega⟩,
    dyadicConvVector_apply_eq_esymmVec k lmax ⟨k, by omega⟩]
  exact mul_le_mul_of_nonneg_left (esymmVec_invSqEigenvalues_div_le hk) (by positivity)

/-! ### Non-vacuity witness on a non-diagonal normal positive semidefinite matrix -/

/-- Explicit `3 × 3` orthogonal rotation matrix `U` with `(3/5, 4/5)` block mixing coordinates `0`
and `1`. -/
noncomputable def witnessRotation3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 0, 1 => -4 / 5
    | 1, 0 => 4 / 5
    | 1, 1 => 3 / 5
    | 2, 2 => 1
    | _, _ => 0

theorem witnessRotation3_def :
    witnessRotation3 = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 3 / 5
      | 0, 1 => -4 / 5
      | 1, 0 => 4 / 5
      | 1, 1 => 3 / 5
      | 2, 2 => 1
      | _, _ => 0 := by
  rfl

/-- Explicit non-diagonal `3 × 3` rectangular factor `X` whose normal matrix `M = Xᵀ * X` has
ordered eigenvalues `(1, 1/4, 1/9) = invSqEigenvalues 3`. -/
noncomputable def witnessFactor3 : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![(1 : ℝ), 1 / 2, 1 / 3] * witnessRotation3ᵀ

theorem witnessFactor3_def :
    witnessFactor3 = diagonal ![(1 : ℝ), 1 / 2, 1 / 3] * witnessRotation3ᵀ := by
  rfl

/-- Joint intended-domain non-vacuity check: `M = witnessFactor3ᵀ * witnessFactor3` is a
non-diagonal `3 × 3` least-squares normal positive semidefinite matrix of rank `3` with spectrum
`invSqEigenvalues 3 = (1, 1/4, 1/9)`, satisfying the exact expected CUR formula, the `(k + 1)`
optimal-error bound, the tail-ratio decomposition, and the dyadic convolution upper bound at
`k = 1`, `lmax = 1`. -/
theorem nondiagInvSqMatrix_joint_witness :
    let M := witnessFactor3ᵀ * witnessFactor3
    M 0 1 ≠ 0 ∧
    ∃ hM : M.PosSemidef,
      M.rank = 3 ∧
      sortedEigenvalues hM.1 = invSqEigenvalues 3 ∧
      0 < expectedCurError 1 M ∧
      expectedCurError 1 M ≤ 2 * (optimalApprox hM.1 1 - M).nuclearNorm ∧
      expectedCurError 1 M ≤
        2 * (dyadicConvVector 1 1 ⟨2, by omega⟩ / dyadicConvVector 1 1 ⟨1, by omega⟩) := by
  intro M
  have hU : witnessRotation3 * witnessRotation3ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRotation3, Matrix.mul_apply, Function.swap,
        Fin.sum_univ_three] <;> norm_num
  have hM_eq : M = witnessRotation3 * diagonal (invSqEigenvalues 3) * witnessRotation3ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, witnessFactor3, witnessRotation3, Matrix.mul_apply,
        Function.swap, Fin.sum_univ_three, diagonal_apply] <;> norm_num
  have hM_nondiag : M 0 1 ≠ 0 := by
    rw [hM_eq]
    simp [witnessRotation3, Matrix.mul_apply, Function.swap,
      Fin.sum_univ_three, diagonal_apply]
    norm_num
  have hM : M.PosSemidef := by
    simpa [M] using Matrix.posSemidef_conjTranspose_mul_self witnessFactor3
  have hant : Antitone (invSqEigenvalues 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hspec : sortedEigenvalues hM.1 = invSqEigenvalues 3 := by
    have hs := sortedEigenvalues_orthogonal_conj hU hant
    have hM' : (witnessRotation3 * diagonal (invSqEigenvalues 3) * witnessRotation3ᵀ).IsHermitian :=
      isHermitian_orthogonal_conj_diagonal (invSqEigenvalues 3)
    have hsub : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (h : A = B) (hA : A.IsHermitian)
        (hB : B.IsHermitian), sortedEigenvalues hA = sortedEigenvalues hB := by
      intro A B h hA hB; subst h; rfl
    exact (hsub _ _ hM_eq hM.1 hM').trans hs
  have hrank : M.rank = 3 := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1, hspec,
      Finset.filter_true_of_mem (fun i _ ↦ (invSqEigenvalues_pos i).ne'),
      Finset.card_univ, Fintype.card_fin]
  have hk_rank : 1 ≤ M.rank := by omega
  have hpos_err : 0 < expectedCurError 1 M := by
    rw [expectedCurError_eq_mul_esymmVec_sortedEigenvalues_div hM hk_rank, hspec]
    have hnum : 0 < esymmVec 2 (invSqEigenvalues 3) :=
      esymmVec_pos_of_pos (by omega) invSqEigenvalues_pos
    have hden : 0 < esymmVec 1 (invSqEigenvalues 3) :=
      esymmVec_pos_of_pos (by omega) invSqEigenvalues_pos
    positivity
  have hopt := expectedCurError_le_mul_optimalApprox (k := 1) hM hk_rank
  have hdyad := (expectedCurError_invSq_le_dyadicConv (k := 1) (lmax := 1) (by omega) hM hspec).2
  norm_num at hopt hdyad
  exact ⟨hM_nondiag, hM, hrank, hspec, hpos_err, hopt, hdyad⟩

end Papers.arxiv_2011_14626
