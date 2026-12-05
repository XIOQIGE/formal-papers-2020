module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_10637.EDMD
public import Papers.arxiv_2002_10637.FrobeniusLeastSquares
public import Papers.arxiv_2002_10637.KoopmanSubspace

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kernel Dynamic Mode Decomposition (Discrete-Time Formulation and Spectral Duality)

Formalization of discrete-time Kernel Dynamic Mode Decomposition (KDMD), complex economy SVD,
unitary Frobenius splitting, the Appendix A projection-invariance identity (with sharpness
counterexamples), kernel Gram formulations, Koopman mode regression, and EDMD–KDMD spectral duality
from Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`), under standard Lean axioms.

## Main declarations and source correspondence

- **Complex SVD** (Section 2.2.1): `exists_complex_svd`, `diagonal_pinv_eq`,
  `diagonal_mul_pinv_eq_one`, `diagonal_pinv_mul_eq_one`, `svd_pinv_eq`, `svd_mul_conjTranspose_eq`,
  `svd_rightFactor_eq`, `svd_rank_eq`, `svd_annihilates_orth`, `svd_mul_proj_left`,
  `svd_mul_proj_right_eq`, `edmdCost_proj_eq_of_proj_right`.
- **Unitary Frobenius splitting & general KDMD** (Section 2.2.1, Eqs. (2.18)–(2.21)):
  `kdmd_cost_unitary_split`, `kdmdKOpt`, `kdmdKOpt_eq_pinv`, `minNorm_kdmdCost_iff_eq_kdmdKOpt`,
  `existsUnique_minNorm_kdmdCost`.
- **Appendix A & kernel KDMD** (Section 2.2.1, Eqs. (2.22)–(2.23), and Appendix A):
  `range_eq_iff_proj_mul_eq_and_range_le`, `appendixA_identity`, `appendixA_identity_of_economySVD`,
  `appendixA_identity_range_eq_sharp`, `appendixA_missing_conjTranspose_counterexample`,
  `kernelGramMatrix`, `kernelCrossGramMatrix`, `kdmdK`,
  `snapshotFeatureMatrix_mul_conjTranspose_eq_kernelGramMatrix`,
  `snapshotFeatureMatrix_next_mul_conjTranspose_eq_kernelCrossGramMatrix`, `kdmdK_eq_reduced`,
  `kdmdKOpt_eq_kdmdK`.
- **Eigenfunctions, modes, & spectral duality** (Section 2.2.1, Eqs. (2.24)–(2.25)):
  `kdmdEigenfun`, `kdmdModeMatrix`, `kdmdEigenfun_eq_edmdEigenfun`, `kdmd_gram_factor_eq`,
  `snapshotFeatureMatrix_kdmdEigenfun_eq`, `kdmdModeMatrix_eq_edmdModeMatrix`,
  `minNorm_kdmdModeMatrix_iff_eq`, `existsUnique_minNorm_kdmdModeMatrix`,
  `edmdK_mulVec_rightFactor_eq`, `edmdK_eigenvector_of_kdmdK_eigenvector`,
  `kdmdK_eigenvector_of_edmdK_eigenvector_ne_zero`.
- **Intended-domain witness**: `discrete_kdmd_duality_witness`.

## Formalization notes

- In Appendix A (proof of Eq. (2.22)), the intermediate step prints $\mathbf{A}' \mathbf{Z}_r$
  without the conjugate-transpose on $\mathbf{A}'^{\mathrm{H}} \mathbf{Z}_r =
  \mathbf{V}\mathbf{S}\mathbf{P}^{\mathrm{H}}$, and restates only
  $\mathrm{col}(\mathbf{Z}_r) \subseteq \mathrm{col}(\mathbf{A}')$ (whereas Section 2.2.1 states
  both inclusions before Eq. (2.22)). Both points are documented by
  `appendixA_missing_conjTranspose_counterexample` and `appendixA_identity_range_eq_sharp`, and
  formalized cleanly in `appendixA_identity` and `appendixA_identity_of_economySVD`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Complex Full & Economy SVD Existence and Algebra -/

section ComplexSVD

private lemma pinv_eq_conjTranspose_of_conjTranspose_mul_self {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℂ} (hU : Uᴴ * U = 1) : U.pinv = Uᴴ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [Matrix.mul_assoc, hU, Matrix.mul_one],
    by rw [hU, Matrix.one_mul], Matrix.isHermitian_mul_conjTranspose_self U,
    by rw [hU]; exact Matrix.isHermitian_one⟩

private lemma diagonal_ofReal_mul_inv {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Matrix.diagonal (fun i ↦ ((σ i : ℂ)⁻¹)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne')]
  · simp [hij]

private lemma diagonal_inv_mul_ofReal {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ ((σ i : ℂ)⁻¹)) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne')]
  · simp [hij]

private lemma diagonal_ofReal_conjTranspose {r : ℕ} (σ : Fin r → ℝ) :
    (Matrix.diagonal (fun i ↦ (σ i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (σ i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma svd_conjTranspose_eq {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hA : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    Aᴴ = Z_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Q_rᴴ := by
  rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagonal_ofReal_conjTranspose, Matrix.mul_assoc]

/-- **Complex full and economy SVD existence**: every complex matrix `A : Matrix (Fin M) (Fin L) ℂ`
of rank `r = A.rank` admits orthonormal blocks `Q_r : Matrix (Fin M) (Fin r) ℂ`,
`Q_perp : Matrix (Fin M) (Fin (M - r)) ℂ`, `Z_r : Matrix (Fin L) (Fin r) ℂ`, and strictly positive
antitone singular values `σ : Fin r → ℝ` such that `Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1` and
`A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ`. -/
theorem exists_complex_svd {M L : ℕ} (A : Matrix (Fin M) (Fin L) ℂ) :
    ∃ (Q_r : Matrix (Fin M) (Fin A.rank) ℂ) (Q_perp : Matrix (Fin M) (Fin (M - A.rank)) ℂ)
      (Z_r : Matrix (Fin L) (Fin A.rank) ℂ) (σ : Fin A.rank → ℝ),
      (∀ i, 0 < σ i) ∧ Antitone σ ∧
      Q_rᴴ * Q_r = 1 ∧ Q_perpᴴ * Q_perp = 1 ∧ Q_rᴴ * Q_perp = 0 ∧
      Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1 ∧ Z_rᴴ * Z_r = 1 ∧
      A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ := by
  let T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) := A.toEuclideanLin
  obtain ⟨U_iso, V_iso, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp
    (EuclideanSpace.basisFun (Fin L) ℂ) (EuclideanSpace.basisFun (Fin M) ℂ)
  obtain ⟨Q_u, hQ_u⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U_iso
  obtain ⟨Z_u, hZ_u⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective V_iso.symm
  let Q : Matrix (Fin M) (Fin M) ℂ := Q_u; let Z : Matrix (Fin L) (Fin L) ℂ := Z_u
  let D : Matrix (Fin M) (Fin L) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (T.singularValues i : ℂ) else 0
  have hQ_mul : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q_u.2
  have hQ_hmul : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q_u.2
  have hZ_hmul : Zᴴ * Z = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Z_u.2
  have hV_eq : V_iso = Matrix.UnitaryGroup.toLinearIsometryEquiv Z_u⁻¹ := by
    ext x; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, hZ_u,
      LinearIsometryEquiv.symm_symm]
  have hA_full : A = Q * D * Zᴴ := by
    refine Matrix.toEuclideanLin.injective ?_; ext x i
    have hx := congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun hT x)) i
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ← hQ_u, hV_eq, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at hx
    change _ = (WithLp.toLp 2
      (↑Q_u *ᵥ (D.toEuclideanLin (WithLp.toLp 2 (Zᴴ *ᵥ x.ofLp))).ofLp)).ofLp i at hx
    simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
  have hr_eq : A.rank = Module.finrank ℂ (LinearMap.range T) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin A
  have hrM : A.rank ≤ M := by simpa only [Fintype.card_fin] using Matrix.rank_le_height A
  have hrL : A.rank ≤ L := by simpa only [Fintype.card_fin] using Matrix.rank_le_width A
  let idxP : Fin (M - A.rank) → Fin M := fun k ↦ ⟨A.rank + k.1, by omega⟩
  let Q_r : Matrix (Fin M) (Fin A.rank) ℂ := Matrix.of fun i k ↦ Q i (Fin.castLE hrM k)
  let Q_perp : Matrix (Fin M) (Fin (M - A.rank)) ℂ := Matrix.of fun i k ↦ Q i (idxP k)
  let Z_r : Matrix (Fin L) (Fin A.rank) ℂ := Matrix.of fun i k ↦ Z i (Fin.castLE hrL k)
  let σ : Fin A.rank → ℝ := fun k ↦ T.singularValues k.1
  have hσ_pos : ∀ k : Fin A.rank, 0 < σ k := fun k ↦
    lt_of_le_of_ne (T.singularValues_nonneg k.1) <| Ne.symm <| by
      rw [ne_eq, T.singularValues_eq_zero_iff_le_finrank_range, ← hr_eq]; exact not_le.mpr k.2
  have hQr_orth : Q_rᴴ * Q_r = 1 := by
    ext a b; simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.castLE_inj, Q_r, Matrix.of_apply] using
      congrFun (congrFun hQ_hmul (Fin.castLE hrM a)) (Fin.castLE hrM b)
  have hQp_orth : Q_perpᴴ * Q_perp = 1 := by
    ext a b; simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, idxP,
      Fin.ext_iff, add_right_inj, Q_perp, Matrix.of_apply] using
      congrFun (congrFun hQ_hmul (idxP a)) (idxP b)
  have hQr_Qp : Q_rᴴ * Q_perp = 0 := by
    ext a b; have hne : Fin.castLE hrM a ≠ idxP b := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_castLE, idxP] at hv; omega
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne, ite_false,
      Matrix.zero_apply, Q_r, Q_perp, Matrix.of_apply] using
      congrFun (congrFun hQ_hmul (Fin.castLE hrM a)) (idxP b)
  have hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1 := by
    ext i j; have hsplit : ∑ k : Fin M, Q i k * star (Q j k) =
        (∑ k : Fin A.rank, Q i (Fin.castLE hrM k) * star (Q j (Fin.castLE hrM k))) +
        ∑ k : Fin (M - A.rank), Q i (idxP k) * star (Q j (idxP k)) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hrM)), Fin.sum_univ_add]; rfl
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q_r, Q_perp,
      Matrix.of_apply, ← hsplit] using congrFun (congrFun hQ_mul i) j
  have hZr_orth : Z_rᴴ * Z_r = 1 := by
    ext a b; simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.castLE_inj, Z_r, Matrix.of_apply] using
      congrFun (congrFun hZ_hmul (Fin.castLE hrL a)) (Fin.castLE hrL b)
  have hA_econ : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ := by
    ext i j; conv_lhs => rw [hA_full]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero]
    have hinner : ∀ q : Fin L, (∑ p : Fin M, Q i p * D p q) * star (Z j q) = if h : q.1 < A.rank
        then Q i ⟨q.1, lt_of_lt_of_le h hrM⟩ * (T.singularValues q.1 : ℂ) * star (Z j q) else 0 :=
      fun q ↦ by
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨q.1, lt_of_lt_of_le h hrM⟩ (fun p _ hp ↦ by
            simp [D, show (p : ℕ) ≠ q.1 from fun hv ↦ hp (Fin.ext hv)]) (by simp)]; simp [D]
        · rw [Finset.sum_eq_zero fun p _ ↦ by
            simp [D, show T.singularValues q.1 = 0 by
              rw [T.singularValues_eq_zero_iff_le_finrank_range, ← hr_eq]; exact not_lt.mp h],
            zero_mul]
    simp_rw [hinner]
    let eL : Fin (A.rank + (L - A.rank)) ≃ Fin L := finCongr (Nat.add_sub_of_le hrL)
    rw [← Equiv.sum_comp eL, Fin.sum_univ_add]
    have htail : ∑ k : Fin (L - A.rank), (if h : (eL (Fin.natAdd A.rank k)).1 < A.rank then
        Q i ⟨(eL (Fin.natAdd A.rank k)).1, lt_of_lt_of_le h hrM⟩ *
          (T.singularValues (eL (Fin.natAdd A.rank k)).1 : ℂ) *
          star (Z j (eL (Fin.natAdd A.rank k))) else 0) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      simp [show ¬ (eL (Fin.natAdd A.rank k)).1 < A.rank by simp [eL]]
    rw [htail, add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hZeq : eL (Fin.castAdd (L - A.rank) k) = Fin.castLE hrL k := Fin.ext (by simp [eL])
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hZeq]
    split_ifs with h' <;> [rfl; exact False.elim (h' k.2)]
  exact ⟨Q_r, Q_perp, Z_r, σ, hσ_pos, fun _ _ hij ↦ T.singularValues_antitone hij, hQr_orth,
    hQp_orth, hQr_Qp, hQ_comp, hZr_orth, hA_econ⟩

/-- Moore–Penrose pseudoinverse of a positive real diagonal complex matrix. -/
theorem diagonal_pinv_eq {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv = Matrix.diagonal (fun i ↦ ((σ i : ℂ)⁻¹)) :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [diagonal_ofReal_mul_inv hσ, Matrix.one_mul],
    by rw [diagonal_inv_mul_ofReal hσ, Matrix.one_mul],
    by rw [diagonal_ofReal_mul_inv hσ]; exact Matrix.isHermitian_one,
    by rw [diagonal_inv_mul_ofReal hσ]; exact Matrix.isHermitian_one⟩

/-- `S_r * S_r.pinv = 1` for a positive real diagonal matrix `S_r`. -/
theorem diagonal_mul_pinv_eq_one {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv = 1 := by
  rw [diagonal_pinv_eq hσ, diagonal_ofReal_mul_inv hσ]

/-- `S_r.pinv * S_r = 1` for a positive real diagonal matrix `S_r`. -/
theorem diagonal_pinv_mul_eq_one {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv * Matrix.diagonal (fun i ↦ (σ i : ℂ)) = 1 := by
  rw [diagonal_pinv_eq hσ, diagonal_inv_mul_ofReal hσ]

/-- **Moore–Penrose pseudoinverse from economy SVD**: `A.pinv = Z_r * S_r.pinv * Q_rᴴ`. -/
theorem svd_pinv_eq {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hA : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    A.pinv = Z_r * (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv * Q_rᴴ := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  change A = Q_r * S_r * Z_rᴴ at hA; change A.pinv = Z_r * S_r.pinv * Q_rᴴ
  have hAG : A * (Z_r * S_r.pinv * Q_rᴴ) = Q_r * Q_rᴴ := by
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul, ← Matrix.mul_assoc S_r,
      diagonal_mul_pinv_eq_one hσ, Matrix.one_mul]
  have hGA : (Z_r * S_r.pinv * Q_rᴴ) * A = Z_r * Z_rᴴ := by
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q_rᴴ, hQ, Matrix.one_mul, ← Matrix.mul_assoc S_r.pinv,
      diagonal_pinv_mul_eq_one hσ, Matrix.one_mul]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, hA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_rᴴ, hQ, Matrix.one_mul]
  · rw [hGA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul]
  · rw [hAG]; exact Matrix.isHermitian_mul_conjTranspose_self Q_r
  · rw [hGA]; exact Matrix.isHermitian_mul_conjTranspose_self Z_r

/-- Gram identity from an economy SVD: `A * Aᴴ = Q_r * (S_r * S_r) * Q_rᴴ`. -/
theorem svd_mul_conjTranspose_eq {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hZ : Z_rᴴ * Z_r = 1) (hA : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    A * Aᴴ = Q_r *
      (Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Matrix.diagonal (fun i ↦ (σ i : ℂ))) * Q_rᴴ := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  change A = Q_r * S_r * Z_rᴴ at hA; change A * Aᴴ = Q_r * (S_r * S_r) * Q_rᴴ
  rw [svd_conjTranspose_eq hA, hA]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul]

/-- Recovery of the right singular factor from an economy SVD: `Z_r = Aᴴ * Q_r * S_r.pinv`. -/
theorem svd_rightFactor_eq {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hA : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    Z_r = Aᴴ * Q_r * (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv := by
  symm; rw [svd_conjTranspose_eq hA]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q_rᴴ, hQ, Matrix.one_mul, diagonal_mul_pinv_eq_one hσ, Matrix.mul_one]

/-- An economy SVD of width `r` with strictly positive singular values certifies `A.rank = r`. -/
theorem svd_rank_eq {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hA : A = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) : A.rank = r := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  change A = Q_r * S_r * Z_rᴴ at hA; refine le_antisymm ?_ ?_
  · rw [hA]; exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_width (Q_r * S_r))
  · have hone : (1 : Matrix (Fin r) (Fin r) ℂ) = S_r.pinv * Q_rᴴ * A * Z_r := by
      rw [hA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_rᴴ, hQ, Matrix.one_mul, hZ,
        Matrix.mul_one]; exact (diagonal_pinv_mul_eq_one hσ).symm
    calc r = (1 : Matrix (Fin r) (Fin r) ℂ).rank := by simp
      _ = (S_r.pinv * Q_rᴴ * A * Z_r).rank := by rw [hone]
      _ ≤ (S_r.pinv * Q_rᴴ * A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _

/-- Vectors orthogonal to `col(Z_r)` are annihilated by `A = Q_r * S_r * Z_rᴴ`. -/
theorem svd_annihilates_orth {M L r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {S_r : Matrix (Fin r) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {u : Fin L → ℂ}
    (hA : A = Q_r * S_r * Z_rᴴ) (hu : Z_rᴴ *ᵥ u = 0) : A *ᵥ u = 0 := by
  rw [hA, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

/-- Left projection invariance of `A = Q_r * S_r * Z_rᴴ`: `A * (Z_r * Z_rᴴ * K) = A * K`. -/
theorem svd_mul_proj_left {M L L' r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {S_r : Matrix (Fin r) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} (hZ : Z_rᴴ * Z_r = 1)
    (hA : A = Q_r * S_r * Z_rᴴ) (K : Matrix (Fin L) (Fin L') ℂ) : A * (Z_r * Z_rᴴ * K) = A * K := by
  rw [hA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul]

/-- Two-sided projection invariance (`K = Z_r * K_hat * Z_rᴴ` without loss): when
`Z_r * Z_rᴴ * A' = A'`, restricting `K` to `Z_r * (Z_rᴴ * K * Z_r) * Z_rᴴ` preserves `A * K * A'`.
-/
theorem svd_mul_proj_right_eq {M L L' r : ℕ} {A : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {S_r : Matrix (Fin r) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {A' : Matrix (Fin L) (Fin L') ℂ}
    (hZ : Z_rᴴ * Z_r = 1) (hA : A = Q_r * S_r * Z_rᴴ) (hA' : Z_r * Z_rᴴ * A' = A')
    (K : Matrix (Fin L) (Fin L) ℂ) : A * (Z_r * (Z_rᴴ * K * Z_r) * Z_rᴴ) * A' = A * K * A' := by
  rw [show A * (Z_r * (Z_rᴴ * K * Z_r) * Z_rᴴ) * A' =
    (A * (Z_r * Z_rᴴ * K)) * (Z_r * Z_rᴴ * A') by simp only [Matrix.mul_assoc],
    svd_mul_proj_left hZ hA K, hA']

/-- No-loss restriction of `edmdCost` to matrices of the form `Z_r * K_hat * Z_rᴴ` whenever the
columns of `A'` lie in `col(Z_r)`. -/
theorem edmdCost_proj_eq_of_proj_right {X : Type*} {M L L' r : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {S_r : Matrix (Fin r) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {A' : Matrix (Fin L) (Fin L') ℂ}
    (hZ : Z_rᴴ * Z_r = 1) (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ)
    (hA' : Z_r * Z_rᴴ * A' = A') (K : Matrix (Fin L) (Fin L) ℂ) :
    edmdCost ψ x_prev x_next A' (Z_r * (Z_rᴴ * K * Z_r) * Z_rᴴ) =
      edmdCost ψ x_prev x_next A' K := by
  simp only [edmdCost_apply, Matrix.sub_mul, svd_mul_proj_right_eq hZ hΨ hA' K]

end ComplexSVD

/-! ### 2. Unitary Frobenius Splitting & General Minimizer `kdmdKOpt` -/

section GeneralKDMD

/-- **Unitary Frobenius splitting of the KDMD cost**: given an economy SVD
`Ψ_prev = Q_r * S_r * Z_rᴴ` and complementary orthonormal block `Q_perp`,
`edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ)` splits orthogonally into the reduced residual
plus a constant orthogonal-complement residual independent of `K_hat`. -/
theorem kdmd_cost_unitary_split {X : Type*} {M L L' r p : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Q_perp : Matrix (Fin M) (Fin p) ℂ}
    {S_r : Matrix (Fin r) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    (hQ_orth : Q_rᴴ * Q_r = 1) (hQ_cross : Q_rᴴ * Q_perp = 0)
    (hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K_hat : Matrix (Fin r) (Fin r) ℂ) :
    edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ) =
      ‖(Q_rᴴ * snapshotFeatureMatrix ψ x_next - S_r * K_hat * Z_rᴴ) * A'‖ ^ 2 +
        ‖Q_perpᴴ * snapshotFeatureMatrix ψ x_next * A'‖ ^ 2 := by
  have hQpQr : Q_perpᴴ * Q_r = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hQ_cross
  have hmul : snapshotFeatureMatrix ψ x_prev * (Z_r * K_hat * Z_rᴴ) = Q_r * S_r * K_hat * Z_rᴴ := by
    rw [hΨ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul]
  rw [edmdCost_apply, hmul, frobenius_norm_sq_eq_conjTranspose_fromCols_mul hQ_comp]
  congr 2
  · rw [← Matrix.mul_assoc, Matrix.mul_sub]; congr 1
    rw [← Matrix.mul_assoc Q_rᴴ, ← Matrix.mul_assoc Q_rᴴ, ← Matrix.mul_assoc Q_rᴴ,
      hQ_orth, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc Q_perpᴴ, ← Matrix.mul_assoc Q_perpᴴ,
      ← Matrix.mul_assoc Q_perpᴴ, hQpQr, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
      sub_zero]

/-- General minimum-norm discrete-time KDMD matrix
`S_r⁺ * Q_rᴴ * Ψ_next * (A' * A'ᴴ) * Z_r * (Z_rᴴ * (A' * A'ᴴ) * Z_r)⁺`. -/
def kdmdKOpt {M L L' r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (Ψ_next : Matrix (Fin M) (Fin L) ℂ) (Z_r : Matrix (Fin L) (Fin r) ℂ)
    (A' : Matrix (Fin L) (Fin L') ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  S_r.pinv * Q_rᴴ * Ψ_next * (A' * A'ᴴ) * Z_r * (Z_rᴴ * (A' * A'ᴴ) * Z_r).pinv
lemma kdmdKOpt_def {M L L' r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (Ψ_next : Matrix (Fin M) (Fin L) ℂ) (Z_r : Matrix (Fin L) (Fin r) ℂ)
    (A' : Matrix (Fin L) (Fin L') ℂ) : kdmdKOpt S_r Q_r Ψ_next Z_r A' =
      S_r.pinv * Q_rᴴ * Ψ_next * (A' * A'ᴴ) * Z_r * (Z_rᴴ * (A' * A'ᴴ) * Z_r).pinv := by rfl
@[simp, grind =] lemma kdmdKOpt_apply {M L L' r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (Ψ_next : Matrix (Fin M) (Fin L) ℂ)
    (Z_r : Matrix (Fin L) (Fin r) ℂ) (A' : Matrix (Fin L) (Fin L') ℂ) (i j : Fin r) :
    kdmdKOpt S_r Q_r Ψ_next Z_r A' i j =
      (S_r.pinv * Q_rᴴ * Ψ_next * (A' * A'ᴴ) * Z_r * (Z_rᴴ * (A' * A'ᴴ) * Z_r).pinv) i j := by rfl

/-- Bilinear pseudoinverse identity for `kdmdKOpt`:
`kdmdKOpt S_r Q_r Ψ_next Z_r A' = S_r.pinv * (Q_rᴴ * Ψ_next * A') * (Z_rᴴ * A').pinv`. -/
theorem kdmdKOpt_eq_pinv {M L L' r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (Ψ_next : Matrix (Fin M) (Fin L) ℂ)
    (Z_r : Matrix (Fin L) (Fin r) ℂ) (A' : Matrix (Fin L) (Fin L') ℂ) :
    kdmdKOpt S_r Q_r Ψ_next Z_r A' = S_r.pinv * (Q_rᴴ * Ψ_next * A') * (Z_rᴴ * A').pinv := by
  have hR : (A'ᴴ * Z_r) * (Z_rᴴ * (A' * A'ᴴ) * Z_r).pinv = (Z_rᴴ * A').pinv := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using conjTranspose_mul_pinv_self_mul_conjTranspose_eq (Z_rᴴ * A')
  calc kdmdKOpt S_r Q_r Ψ_next Z_r A'
      = S_r.pinv * (Q_rᴴ * Ψ_next * A') * ((A'ᴴ * Z_r) * (Z_rᴴ * (A' * A'ᴴ) * Z_r).pinv) := by
          rw [kdmdKOpt_def]; simp only [Matrix.mul_assoc]
    _ = S_r.pinv * (Q_rᴴ * Ψ_next * A') * (Z_rᴴ * A').pinv := by rw [hR]

private lemma kdmdCost_le_iff_reduced_frobenius {X : Type*} {M L L' r p : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Q_perp : Matrix (Fin M) (Fin p) ℂ}
    {S_r : Matrix (Fin r) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    (hQ_orth : Q_rᴴ * Q_r = 1) (hQ_cross : Q_rᴴ * Q_perp = 0)
    (hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) :
    edmdCost ψ x_prev x_next A' (Z_r * K₁ * Z_rᴴ) ≤
        edmdCost ψ x_prev x_next A' (Z_r * K₂ * Z_rᴴ) ↔
      ‖Q_rᴴ * snapshotFeatureMatrix ψ x_next * A' - S_r * K₁ * (Z_rᴴ * A')‖ ≤
        ‖Q_rᴴ * snapshotFeatureMatrix ψ x_next * A' - S_r * K₂ * (Z_rᴴ * A')‖ := by
  rw [kdmd_cost_unitary_split hQ_orth hQ_cross hQ_comp hZ hΨ,
    kdmd_cost_unitary_split hQ_orth hQ_cross hQ_comp hZ hΨ, add_le_add_iff_right]
  simp only [Matrix.sub_mul, Matrix.mul_assoc]; exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- **Characterization of `kdmdKOpt` (Section 2.2.1, Eq. (2.21))**:
a reduced operator `K₀` is a minimal-Frobenius-norm minimizer of
`K_hat ↦ edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ)` if and only if
`K₀ = kdmdKOpt S_r Q_r (snapshotFeatureMatrix ψ x_next) Z_r A'`. -/
theorem minNorm_kdmdCost_iff_eq_kdmdKOpt {X : Type*} {M L L' r p : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Q_perp : Matrix (Fin M) (Fin p) ℂ}
    {S_r : Matrix (Fin r) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    (hQ_orth : Q_rᴴ * Q_r = 1) (hQ_cross : Q_rᴴ * Q_perp = 0)
    (hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K₀ : Matrix (Fin r) (Fin r) ℂ) :
    ((∀ K_hat, edmdCost ψ x_prev x_next A' (Z_r * K₀ * Z_rᴴ) ≤
        edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ)) ∧
      ∀ K_hat, (∀ K', edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ) ≤
        edmdCost ψ x_prev x_next A' (Z_r * K' * Z_rᴴ)) → ‖K₀‖ ≤ ‖K_hat‖) ↔
      K₀ = kdmdKOpt S_r Q_r (snapshotFeatureMatrix ψ x_next) Z_r A' := by
  simp_rw [kdmdCost_le_iff_reduced_frobenius hQ_orth hQ_cross hQ_comp hZ hΨ A']
  rw [minNorm_frobenius_bilinear_sub_iff_eq, kdmdKOpt_eq_pinv]

/-- Existence and uniqueness of the minimal-Frobenius-norm minimizer of
`K_hat ↦ edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ)`, attained uniquely by `kdmdKOpt`. -/
theorem existsUnique_minNorm_kdmdCost {X : Type*} {M L L' r p : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Q_perp : Matrix (Fin M) (Fin p) ℂ}
    {S_r : Matrix (Fin r) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    (hQ_orth : Q_rᴴ * Q_r = 1) (hQ_cross : Q_rᴴ * Q_perp = 0)
    (hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ) (A' : Matrix (Fin L) (Fin L') ℂ) :
    ∃! K₀ : Matrix (Fin r) (Fin r) ℂ,
      (∀ K_hat, edmdCost ψ x_prev x_next A' (Z_r * K₀ * Z_rᴴ) ≤
        edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ)) ∧
      ∀ K_hat, (∀ K', edmdCost ψ x_prev x_next A' (Z_r * K_hat * Z_rᴴ) ≤
        edmdCost ψ x_prev x_next A' (Z_r * K' * Z_rᴴ)) → ‖K₀‖ ≤ ‖K_hat‖ := by
  refine ⟨kdmdKOpt S_r Q_r (snapshotFeatureMatrix ψ x_next) Z_r A',
    (minNorm_kdmdCost_iff_eq_kdmdKOpt hQ_orth hQ_cross hQ_comp hZ hΨ A' _).mpr rfl,
    fun _ hK ↦ (minNorm_kdmdCost_iff_eq_kdmdKOpt hQ_orth hQ_cross hQ_comp hZ hΨ A' _).mp hK⟩

end GeneralKDMD

/-! ### 3. Appendix A Identity, Sharpness Counterexamples, & Familiar KDMD -/

section AppendixAAndKernelKDMD

/-- For `Z_rᴴ * Z_r = 1`, `range A'.mulVecLin = range Z_r.mulVecLin` holds iff
`Z_r * Z_rᴴ * A' = A'` and `range Z_r.mulVecLin ≤ range A'.mulVecLin`. -/
theorem range_eq_iff_proj_mul_eq_and_range_le {L L' r : ℕ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {A' : Matrix (Fin L) (Fin L') ℂ} (hZ : Z_rᴴ * Z_r = 1) :
    LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin ↔
      Z_r * Z_rᴴ * A' = A' ∧ LinearMap.range Z_r.mulVecLin ≤ LinearMap.range A'.mulVecLin := by
  refine ⟨fun h ↦ ⟨?_, h.ge⟩, fun ⟨hproj, hge⟩ ↦ le_antisymm ?_ hge⟩
  · simpa only [pinv_eq_conjTranspose_of_conjTranspose_mul_self hZ] using
      mul_pinv_mul_eq_self_of_range_le h.le
  · rintro _ ⟨v, rfl⟩; refine ⟨(Z_rᴴ * A') *ᵥ v, ?_⟩
    change Z_r *ᵥ ((Z_rᴴ * A') *ᵥ v) = A' *ᵥ v; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hproj]

/-- **Appendix A projection-invariance identity**: if `Z_rᴴ * Z_r = 1` and
`LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin`, then
`A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Z_r`. -/
theorem appendixA_identity {L L' r : ℕ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    {A' : Matrix (Fin L) (Fin L') ℂ} (hZ : Z_rᴴ * Z_r = 1)
    (hrange : LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin) :
    A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Z_r := by
  have hproj : Z_r * Z_rᴴ * A' = A' := ((range_eq_iff_proj_mul_eq_and_range_le hZ).mp hrange).1
  have hright_inv : (Z_rᴴ * A') * (A'.pinv * Z_r) = 1 := by
    rw [Matrix.mul_assoc Z_rᴴ, ← Matrix.mul_assoc A',
      mul_pinv_mul_eq_self_of_range_le hrange.ge, hZ]
  have hinj : Function.Injective (Z_rᴴ * A').vecMul := fun u v huv ↦ by
    simpa only [Matrix.vecMul_vecMul, hright_inv, Matrix.vecMul_one] using
      congrArg (fun w ↦ w ᵥ* (A'.pinv * Z_r)) huv
  have hunit : IsUnit (Z_rᴴ * A' * A'ᴴ * Z_r) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective (Z_rᴴ * A')).mpr hinj
  have hmul_pinv : (Z_rᴴ * A' * A'ᴴ * Z_r) * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hunit,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  calc A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv
      = (Z_r * Z_rᴴ * A') * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv := by rw [hproj]
    _ = Z_r * ((Z_rᴴ * A' * A'ᴴ * Z_r) * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv) := by
          simp only [Matrix.mul_assoc]
    _ = Z_r := by rw [hmul_pinv, Matrix.mul_one]

/-- **Explicit economy-SVD proof of the Appendix A identity**: given `A' = U * S * Vᴴ` with
positive diagonal `S`, `Vᴴ * V = 1`, and `Z_r * P = U` for invertible `P`, we obtain
`A'ᴴ * Z_r = V * S * Pᴴ`, `(Z_rᴴ * A' * A'ᴴ * Z_r).pinv = (P⁻¹)ᴴ * (S.pinv * S.pinv) * P⁻¹`, and
`A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Z_r`. -/
theorem appendixA_identity_of_economySVD {L L' r : ℕ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    {A' : Matrix (Fin L) (Fin L') ℂ} {U : Matrix (Fin L) (Fin r) ℂ}
    {V : Matrix (Fin L') (Fin r) ℂ} {s : Fin r → ℝ} {P : Matrix (Fin r) (Fin r) ℂ}
    (hs : ∀ i, 0 < s i) (hZ : Z_rᴴ * Z_r = 1) (hV : Vᴴ * V = 1)
    (hA' : A' = U * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ) (hP : IsUnit P) (hU : Z_r * P = U) :
    let S : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
    A'ᴴ * Z_r = V * S * Pᴴ ∧ (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = (P⁻¹)ᴴ * (S.pinv * S.pinv) * P⁻¹ ∧
    A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Z_r := by
  intro S; change A' = U * S * Vᴴ at hA'
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hPH : Pᴴ * (P⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hPinvP, Matrix.conjTranspose_one]
  have hPinvH : (P⁻¹)ᴴ * Pᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hPPinv, Matrix.conjTranspose_one]
  have hSmul : S * S.pinv = 1 := diagonal_mul_pinv_eq_one hs
  have hSinv : S.pinv * S = 1 := diagonal_pinv_mul_eq_one hs
  have hStep1 : A'ᴴ * Z_r = V * S * Pᴴ := by
    rw [svd_conjTranspose_eq hA', ← hU, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hZ, Matrix.mul_one]
  have hGram : Z_rᴴ * A' * A'ᴴ * Z_r = P * (S * S) * Pᴴ := by
    have h1 : Z_rᴴ * A' * A'ᴴ * Z_r = (A'ᴴ * Z_r)ᴴ * (A'ᴴ * Z_r) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, hStep1]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [diagonal_ofReal_conjTranspose, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  let Ginv : Matrix (Fin r) (Fin r) ℂ := (P⁻¹)ᴴ * (S.pinv * S.pinv) * P⁻¹
  have hSS : S * S * S.pinv * S.pinv = 1 := by
    rw [Matrix.mul_assoc S S S.pinv, hSmul, Matrix.mul_one, hSmul]
  have hG_right : (P * (S * S) * Pᴴ) * Ginv = 1 := by
    dsimp only [Ginv]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᴴ, hPH, Matrix.one_mul, ← Matrix.mul_assoc S,
      ← Matrix.mul_assoc (S * S), ← Matrix.mul_assoc (S * S * S.pinv), hSS, Matrix.one_mul, hPPinv]
  have hG_left : Ginv * (P * (S * S) * Pᴴ) = 1 := by
    dsimp only [Ginv]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹, hPinvP, Matrix.one_mul, ← Matrix.mul_assoc S.pinv,
      ← Matrix.mul_assoc (S.pinv * S.pinv), Matrix.mul_assoc S.pinv S.pinv S, hSinv,
      Matrix.mul_one, ← Matrix.mul_assoc S.pinv, hSinv, Matrix.one_mul, hPinvH]
  have hStep2 : (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Ginv :=
    hGram ▸ Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [hG_right, Matrix.one_mul],
      by rw [hG_left, Matrix.one_mul], by rw [hG_right]; exact Matrix.isHermitian_one,
      by rw [hG_left]; exact Matrix.isHermitian_one⟩
  have hStep3 : A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Z_r := by
    rw [hStep2, Matrix.mul_assoc A' A'ᴴ Z_r, hStep1, hA']; dsimp only [Ginv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, ← Matrix.mul_assoc Pᴴ, hPH, Matrix.one_mul,
      ← Matrix.mul_assoc S, ← Matrix.mul_assoc (S * S), ← Matrix.mul_assoc (S * S * S.pinv), hSS,
      Matrix.one_mul, ← hU, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  exact ⟨hStep1, hStep2, hStep3⟩

/-- **Sharpness counterexample for the Appendix A range hypothesis**: assuming only
`range Z_r.mulVecLin ≤ range A'.mulVecLin` does not imply the Appendix A identity. -/
theorem appendixA_identity_range_eq_sharp :
    ∃ (Z_r : Matrix (Fin 2) (Fin 1) ℂ) (A' : Matrix (Fin 2) (Fin 2) ℂ),
      Z_rᴴ * Z_r = 1 ∧ IsUnit A' ∧ LinearMap.range Z_r.mulVecLin ≤ LinearMap.range A'.mulVecLin ∧
      A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv ≠ Z_r := by
  let Z_r : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let A' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  have hZ : Z_rᴴ * Z_r = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Z_r, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hA'_unit : IsUnit A' := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [show A'.det = 1 by simp [A', Matrix.det_fin_two]]; exact isUnit_one
  have hrange_le : LinearMap.range Z_r.mulVecLin ≤ LinearMap.range A'.mulVecLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨A'⁻¹ *ᵥ (Z_r *ᵥ v), ?_⟩
    change A' *ᵥ (A'⁻¹ *ᵥ (Z_r *ᵥ v)) = Z_r *ᵥ v
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A' ((Matrix.isUnit_iff_isUnit_det _).mp hA'_unit), Matrix.one_mulVec]
  have hGram : Z_rᴴ * A' * A'ᴴ * Z_r = Matrix.diagonal (fun _ : Fin 1 ↦ ((2 : ℝ) : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp [Z_r, A', Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
  have hpinv : (Z_rᴴ * A' * A'ᴴ * Z_r).pinv = Matrix.diagonal (fun _ : Fin 1 ↦ ((2 : ℝ) : ℂ)⁻¹) :=
    hGram ▸ diagonal_pinv_eq (σ := fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
  have hne : A' * A'ᴴ * Z_r * (Z_rᴴ * A' * A'ᴴ * Z_r).pinv ≠ Z_r := fun heq ↦ by
    have h10 := congrFun (congrFun heq 1) 0; rw [hpinv] at h10
    simp [Z_r, A', Matrix.mul_apply, Matrix.vecMul, dotProduct] at h10
  exact ⟨Z_r, A', hZ, hA'_unit, hrange_le, hne⟩

/-- **Counterexample to the omitted conjugate-transpose in Appendix A**: a non-Hermitian
`2 × 2` matrix `A'` with `A'ᴴ * Z_r = V * S * Uᴴ * Z_r` and `A' * Z_r ≠ V * S * Uᴴ * Z_r`. -/
theorem appendixA_missing_conjTranspose_counterexample :
    ∃ (Z_r A' U V P : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2 → ℝ),
      (∀ i, 0 < s i) ∧ Z_rᴴ * Z_r = 1 ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ IsUnit P ∧ Z_r * P = U ∧
      A' = U * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ ∧
      A'ᴴ * Z_r = V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Uᴴ * Z_r ∧
      A' * Z_r ≠ V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Uᴴ * Z_r := by
  let Z_r : Matrix (Fin 2) (Fin 2) ℂ := 1; let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]; let s : Fin 2 → ℝ := ![2, 1]
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
  let A' : Matrix (Fin 2) (Fin 2) ℂ := U * S * Vᴴ
  have hs : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hU_orth : Uᴴ * U = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [show U.det = -1 by simp [U, Matrix.det_fin_two]]; exact isUnit_one.neg
  have hAH : A'ᴴ * Z_r = V * S * Uᴴ * Z_r := by simp only [A', Z_r, V, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]; rw [diagonal_ofReal_conjTranspose]
  have hne : A' * Z_r ≠ V * S * Uᴴ * Z_r := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [A', Z_r, U, V, S, s, Matrix.mul_apply, Matrix.vecMul, dotProduct] at h01
  exact ⟨Z_r, A', U, V, U, s, hs, by simp [Z_r], hU_orth, by simp [V], hU_unit,
    Matrix.one_mul U, rfl, hAH, hne⟩

/-- Kernel Gram matrix `G_{ij} = k(x_i, x_j)` evaluated on snapshots `x_prev : Fin M → X`. -/
def kernelGramMatrix {X : Type*} {M : ℕ} (k : X → X → ℂ) (x_prev : Fin M → X) :
    Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ k (x_prev i) (x_prev j)
lemma kernelGramMatrix_def {X : Type*} {M : ℕ} (k : X → X → ℂ) (x_prev : Fin M → X) :
    kernelGramMatrix k x_prev = Matrix.of fun i j ↦ k (x_prev i) (x_prev j) := by rfl
@[simp, grind =] lemma kernelGramMatrix_apply {X : Type*} {M : ℕ} (k : X → X → ℂ)
    (x_prev : Fin M → X) (i j : Fin M) :
    kernelGramMatrix k x_prev i j = k (x_prev i) (x_prev j) := by rfl

/-- Kernel cross-Gram matrix `Â_{ij} = k(x'_i, x_j)` evaluated on `(x_prev, x_next)`. -/
def kernelCrossGramMatrix {X : Type*} {M : ℕ} (k : X → X → ℂ) (x_prev x_next : Fin M → X) :
    Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ k (x_next i) (x_prev j)
lemma kernelCrossGramMatrix_def {X : Type*} {M : ℕ} (k : X → X → ℂ) (x_prev x_next : Fin M → X) :
    kernelCrossGramMatrix k x_prev x_next = Matrix.of fun i j ↦ k (x_next i) (x_prev j) := by rfl
@[simp, grind =] lemma kernelCrossGramMatrix_apply {X : Type*} {M : ℕ} (k : X → X → ℂ)
    (x_prev x_next : Fin M → X) (i j : Fin M) :
    kernelCrossGramMatrix k x_prev x_next i j = k (x_next i) (x_prev j) := by rfl

/-- Familiar reduced KDMD matrix `K̂_KDMD = S_r⁺ * Q_rᴴ * Â * Q_r * S_r⁺`. -/
def kdmdK {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (A_hat : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  S_r.pinv * Q_rᴴ * A_hat * Q_r * S_r.pinv
lemma kdmdK_def {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (A_hat : Matrix (Fin M) (Fin M) ℂ) :
    kdmdK S_r Q_r A_hat = S_r.pinv * Q_rᴴ * A_hat * Q_r * S_r.pinv := by rfl
@[simp, grind =] lemma kdmdK_apply {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (A_hat : Matrix (Fin M) (Fin M) ℂ) (i j : Fin r) :
    kdmdK S_r Q_r A_hat i j = (S_r.pinv * Q_rᴴ * A_hat * Q_r * S_r.pinv) i j := by rfl

/-- Feature-space realization of the kernel Gram matrix: `Ψ_prev * Ψ_prevᴴ = kernelGramMatrix`. -/
theorem snapshotFeatureMatrix_mul_conjTranspose_eq_kernelGramMatrix {X : Type*} {M L : ℕ}
    {k : X → X → ℂ} {ψ : Fin L → X → ℂ}
    (hk : ∀ x y, k x y = ∑ l : Fin L, ψ l x * star (ψ l y)) (x_prev : Fin M → X) :
    snapshotFeatureMatrix ψ x_prev * (snapshotFeatureMatrix ψ x_prev)ᴴ =
      kernelGramMatrix k x_prev := by
  ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hk]

/-- Feature-space realization of the kernel cross-Gram matrix. -/
theorem snapshotFeatureMatrix_next_mul_conjTranspose_eq_kernelCrossGramMatrix {X : Type*}
    {M L : ℕ} {k : X → X → ℂ} {ψ : Fin L → X → ℂ}
    (hk : ∀ x y, k x y = ∑ l : Fin L, ψ l x * star (ψ l y)) (x_prev x_next : Fin M → X) :
    snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ =
      kernelCrossGramMatrix k x_prev x_next := by
  ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hk]

/-- Reduced-factor form of `kdmdK`. -/
theorem kdmdK_eq_reduced {M L r : ℕ} {Ψ_prev Ψ_next : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hΨ : Ψ_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    kdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r (Ψ_next * Ψ_prevᴴ) =
      (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv * Q_rᴴ * Ψ_next * Z_r := by
  rw [kdmdK_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ψ_prevᴴ, ← svd_rightFactor_eq hσ hQ hΨ]

/-- **Reduction of `kdmdKOpt` to the familiar `A'`-independent KDMD formula**: whenever
`range A'.mulVecLin = range Z_r.mulVecLin`, `kdmdKOpt` equals both `S_r.pinv * Q_rᴴ * Ψ_next * Z_r`
and `kdmdK S_r Q_r (Ψ_next * Ψ_prevᴴ)`. -/
theorem kdmdKOpt_eq_kdmdK {M L L' r : ℕ} {Ψ_prev Ψ_next : Matrix (Fin M) (Fin L) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ}
    {A' : Matrix (Fin L) (Fin L') ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : Ψ_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (hrange : LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin) :
    let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
    kdmdKOpt S_r Q_r Ψ_next Z_r A' = S_r.pinv * Q_rᴴ * Ψ_next * Z_r ∧
    kdmdKOpt S_r Q_r Ψ_next Z_r A' = kdmdK S_r Q_r (Ψ_next * Ψ_prevᴴ) := by
  intro S_r; have hred : kdmdKOpt S_r Q_r Ψ_next Z_r A' = S_r.pinv * Q_rᴴ * Ψ_next * Z_r := by
    rw [kdmdKOpt_def]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z_rᴴ A',
      ← Matrix.mul_assoc (Z_rᴴ * A') A'ᴴ, ← Matrix.mul_assoc A' A'ᴴ,
      ← Matrix.mul_assoc (A' * A'ᴴ) Z_r, appendixA_identity hZ hrange]
  exact ⟨hred, hred.trans (kdmdK_eq_reduced hσ hQ hΨ).symm⟩

end AppendixAAndKernelKDMD

/-! ### 4. KDMD Eigenfunctions, Modes, & EDMD–KDMD Spectral Duality -/

section EigenfunctionsModesAndDuality

/-- Kernel-based KDMD eigenfunction `φ(x) = ∑ i, k(x, x_i) * ((Q_r * S_r⁺) *ᵥ v̂)_i`. -/
def kdmdEigenfun {X : Type*} {M r : ℕ} (k : X → X → ℂ) (x_prev : Fin M → X)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ) (v_hat : Fin r → ℂ)
    (x : X) : ℂ := ∑ i : Fin M, k x (x_prev i) * ((Q_r * S_r.pinv) *ᵥ v_hat) i
lemma kdmdEigenfun_def {X : Type*} {M r : ℕ} (k : X → X → ℂ) (x_prev : Fin M → X)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ) (v_hat : Fin r → ℂ) :
    kdmdEigenfun k x_prev Q_r S_r v_hat =
      fun x ↦ ∑ i : Fin M, k x (x_prev i) * ((Q_r * S_r.pinv) *ᵥ v_hat) i := by rfl
@[simp, grind =] lemma kdmdEigenfun_apply {X : Type*} {M r : ℕ} (k : X → X → ℂ)
    (x_prev : Fin M → X) (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ)
    (v_hat : Fin r → ℂ) (x : X) :
    kdmdEigenfun k x_prev Q_r S_r v_hat x =
      ∑ i : Fin M, k x (x_prev i) * ((Q_r * S_r.pinv) *ᵥ v_hat) i := by rfl

/-- Kernel-based KDMD Koopman mode matrix `B = (G * Q_r * S_r⁺ * V̂)⁺ * G_snap`. -/
def kdmdModeMatrix {X : Type*} {M r Q : ℕ} (G : Matrix (Fin M) (Fin M) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ)
    (V_hat : Matrix (Fin r) (Fin r) ℂ) (g : X → Fin Q → ℂ) (x_prev : Fin M → X) :
    Matrix (Fin r) (Fin Q) ℂ :=
  (G * Q_r * S_r.pinv * V_hat).pinv * observableSnapshotMatrix g x_prev
lemma kdmdModeMatrix_def {X : Type*} {M r Q : ℕ} (G : Matrix (Fin M) (Fin M) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ)
    (V_hat : Matrix (Fin r) (Fin r) ℂ) (g : X → Fin Q → ℂ) (x_prev : Fin M → X) :
    kdmdModeMatrix G Q_r S_r V_hat g x_prev =
      (G * Q_r * S_r.pinv * V_hat).pinv * observableSnapshotMatrix g x_prev := by rfl
@[simp, grind =] lemma kdmdModeMatrix_apply {X : Type*} {M r Q : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (S_r : Matrix (Fin r) (Fin r) ℂ) (V_hat : Matrix (Fin r) (Fin r) ℂ)
    (g : X → Fin Q → ℂ) (x_prev : Fin M → X) (i : Fin r) (q : Fin Q) :
    kdmdModeMatrix G Q_r S_r V_hat g x_prev i q =
      ((G * Q_r * S_r.pinv * V_hat).pinv * observableSnapshotMatrix g x_prev) i q := by rfl

/-- **Exact equivalence of KDMD and EDMD eigenfunctions**: when
`k(x, y) = ∑ l, ψ_l(x) * conj(ψ_l(y))` and `Ψ_prev = Q_r * S_r * Z_rᴴ`,
`kdmdEigenfun k x_prev Q_r S_r v_hat = edmdEigenfun ψ (Z_r *ᵥ v_hat)`. -/
theorem kdmdEigenfun_eq_edmdEigenfun {X : Type*} {M L r : ℕ} {k : X → X → ℂ}
    {ψ : Fin L → X → ℂ} {x_prev : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hk : ∀ x y, k x y = ∑ l : Fin L, ψ l x * star (ψ l y))
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (v_hat : Fin r → ℂ) :
    kdmdEigenfun k x_prev Q_r (Matrix.diagonal (fun i ↦ (σ i : ℂ))) v_hat =
      edmdEigenfun ψ (Z_r *ᵥ v_hat) := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  ext x; simp only [kdmdEigenfun_apply, edmdEigenfun_apply, hk]
  simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  have hvec : ((snapshotFeatureMatrix ψ x_prev)ᴴ *ᵥ ((Q_r * S_r.pinv) *ᵥ v_hat)) l =
      (Z_r *ᵥ v_hat) l := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← svd_rightFactor_eq hσ hQ hΨ]
  simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    snapshotFeatureMatrix_apply] using hvec

/-- Gram-factor simplification: under `G = Q_r * (S_r * S_r) * Q_rᴴ`, `Q_rᴴ * Q_r = 1`, and
positive diagonal `S_r`, `G * Q_r * S_r.pinv * V_hat = Q_r * S_r * V_hat`. -/
theorem kdmd_gram_factor_eq {M r : ℕ} {G : Matrix (Fin M) (Fin M) ℂ}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hG : G = Q_r * (Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      Matrix.diagonal (fun i ↦ (σ i : ℂ))) * Q_rᴴ) (V_hat : Matrix (Fin r) (Fin r) ℂ) :
    G * Q_r * (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv * V_hat =
      Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * V_hat := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  change G = Q_r * (S_r * S_r) * Q_rᴴ at hG; change G * Q_r * S_r.pinv * V_hat = Q_r * S_r * V_hat
  rw [hG]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_rᴴ, hQ, Matrix.one_mul,
    ← Matrix.mul_assoc S_r, ← Matrix.mul_assoc (S_r * S_r), Matrix.mul_assoc S_r S_r S_r.pinv,
    diagonal_mul_pinv_eq_one hσ, Matrix.mul_one]

/-- Snapshot evaluation matrix of `r` KDMD eigenfunctions equals `G * Q_r * S_r.pinv * V_hat`. -/
theorem snapshotFeatureMatrix_kdmdEigenfun_eq {X : Type*} {M r : ℕ} (k : X → X → ℂ)
    (x_prev : Fin M → X) (Q_r : Matrix (Fin M) (Fin r) ℂ) (S_r : Matrix (Fin r) (Fin r) ℂ)
    (V_hat : Matrix (Fin r) (Fin r) ℂ) :
    snapshotFeatureMatrix (fun i ↦ kdmdEigenfun k x_prev Q_r S_r (fun j ↦ V_hat j i)) x_prev =
      kernelGramMatrix k x_prev * Q_r * S_r.pinv * V_hat := by
  ext m i; simp only [snapshotFeatureMatrix_apply, kdmdEigenfun_apply, Matrix.mul_apply,
    kernelGramMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Identification of `kdmdModeMatrix` with `edmdModeMatrix` on `Z_r * V_hat`. -/
theorem kdmdModeMatrix_eq_edmdModeMatrix {X : Type*} {M L r Q : ℕ} {k : X → X → ℂ}
    {ψ : Fin L → X → ℂ} {x_prev : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hk : ∀ x y, k x y = ∑ l : Fin L, ψ l x * star (ψ l y))
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (V_hat : Matrix (Fin r) (Fin r) ℂ) (g : X → Fin Q → ℂ) :
    kdmdModeMatrix (kernelGramMatrix k x_prev) Q_r (Matrix.diagonal (fun i ↦ (σ i : ℂ)))
        V_hat g x_prev = edmdModeMatrix ψ x_prev (Z_r * V_hat) g := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  have hG : kernelGramMatrix k x_prev = Q_r * (S_r * S_r) * Q_rᴴ :=
    (snapshotFeatureMatrix_mul_conjTranspose_eq_kernelGramMatrix hk x_prev).symm.trans
      (svd_mul_conjTranspose_eq hZ hΨ)
  have hfac : kernelGramMatrix k x_prev * Q_r * S_r.pinv * V_hat =
      snapshotFeatureMatrix ψ x_prev * (Z_r * V_hat) := by
    rw [kdmd_gram_factor_eq hσ hQ hG V_hat, hΨ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z_rᴴ, hZ, Matrix.one_mul]
  rw [kdmdModeMatrix_def, edmdModeMatrix_def, hfac]

/-- **Characterization of `kdmdModeMatrix` (Section 2.2.1, Eq. (2.25))**: a mode matrix `B₀` is a
minimal-Frobenius-norm minimizer of the KDMD observable regression objective
`B ↦ ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r⁺ * V_hat) * B‖^2` if and only if
`B₀ = kdmdModeMatrix G Q_r S_r V_hat g x_prev`. -/
theorem minNorm_kdmdModeMatrix_iff_eq {X : Type*} {M r Q : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (S_r : Matrix (Fin r) (Fin r) ℂ) (V_hat : Matrix (Fin r) (Fin r) ℂ)
    (g : X → Fin Q → ℂ) (x_prev : Fin M → X) (B₀ : Matrix (Fin r) (Fin Q) ℂ) :
    ((∀ B, ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B₀‖ ^ 2 ≤
        ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B‖ ^ 2) ∧
      ∀ B, (∀ B', ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B‖ ^ 2 ≤
        ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B'‖ ^ 2) →
          ‖B₀‖ ≤ ‖B‖) ↔
      B₀ = kdmdModeMatrix G Q_r S_r V_hat g x_prev := by
  simp_rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [Matrix.pinv_one, Matrix.mul_one, ← kdmdModeMatrix_def] using
    minNorm_frobenius_bilinear_sub_iff_eq (G * Q_r * S_r.pinv * V_hat)
      (observableSnapshotMatrix g x_prev) (1 : Matrix (Fin Q) (Fin Q) ℂ) B₀

/-- Existence and uniqueness of the minimal-Frobenius-norm KDMD Koopman mode matrix, attained
uniquely by `kdmdModeMatrix`. -/
theorem existsUnique_minNorm_kdmdModeMatrix {X : Type*} {M r Q : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (S_r : Matrix (Fin r) (Fin r) ℂ) (V_hat : Matrix (Fin r) (Fin r) ℂ)
    (g : X → Fin Q → ℂ) (x_prev : Fin M → X) :
    ∃! B₀ : Matrix (Fin r) (Fin Q) ℂ,
      (∀ B, ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B₀‖ ^ 2 ≤
        ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B‖ ^ 2) ∧
      ∀ B, (∀ B', ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B‖ ^ 2 ≤
        ‖observableSnapshotMatrix g x_prev - (G * Q_r * S_r.pinv * V_hat) * B'‖ ^ 2) →
          ‖B₀‖ ≤ ‖B‖ := by
  refine ⟨kdmdModeMatrix G Q_r S_r V_hat g x_prev,
    (minNorm_kdmdModeMatrix_iff_eq G Q_r S_r V_hat g x_prev _).mpr rfl,
    fun _ hB ↦ (minNorm_kdmdModeMatrix_iff_eq G Q_r S_r V_hat g x_prev _).mp hB⟩

/-- **EDMD–KDMD intertwining identity**: `edmdK` intertwines with `kdmdK` via `Z_r`. -/
theorem edmdK_mulVec_rightFactor_eq {X : Type*} {M L r : ℕ} {ψ : Fin L → X → ℂ}
    {x_prev x_next : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (v_hat : Fin r → ℂ) :
    edmdK ψ x_prev x_next *ᵥ (Z_r *ᵥ v_hat) =
      Z_r *ᵥ (kdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
        (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ v_hat) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, edmdK_eq_pinv, svd_pinv_eq hσ hQ hZ hΨ,
    kdmdK_eq_reduced hσ hQ hΨ]; simp only [Matrix.mul_assoc]

/-- **KDMD-to-EDMD spectral lift**: every eigenvector `v_hat` of `kdmdK` lifts to a nonzero
eigenvector `Z_r *ᵥ v_hat` of `edmdK` with the same eigenvalue `μ`. -/
theorem edmdK_eigenvector_of_kdmdK_eigenvector {X : Type*} {M L r : ℕ} {ψ : Fin L → X → ℂ}
    {x_prev x_next : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ} {v_hat : Fin r → ℂ} {μ : ℂ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (hv : kdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
      (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ v_hat = μ • v_hat)
    (hne : v_hat ≠ 0) :
    Z_r *ᵥ v_hat ≠ 0 ∧ edmdK ψ x_prev x_next *ᵥ (Z_r *ᵥ v_hat) = μ • (Z_r *ᵥ v_hat) := by
  refine ⟨fun h0 ↦ hne ?_, ?_⟩
  · rw [← Matrix.one_mulVec v_hat, ← hZ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · rw [edmdK_mulVec_rightFactor_eq hσ hQ hZ hΨ v_hat, hv, Matrix.mulVec_smul]

/-- **EDMD-to-KDMD spectral projection for nonzero eigenvalues**: every eigenvector `v` of `edmdK`
with `μ ≠ 0` satisfies `Z_r *ᵥ (Z_rᴴ *ᵥ v) = v` and projects to `Z_rᴴ *ᵥ v` for `kdmdK`. -/
theorem kdmdK_eigenvector_of_edmdK_eigenvector_ne_zero {X : Type*} {M L r : ℕ}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ} {v : Fin L → ℂ} {μ : ℂ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (hv : edmdK ψ x_prev x_next *ᵥ v = μ • v) (hμ : μ ≠ 0) (hne : v ≠ 0) :
    Z_rᴴ *ᵥ v ≠ 0 ∧ Z_r *ᵥ (Z_rᴴ *ᵥ v) = v ∧
    kdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
      (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ (Z_rᴴ *ᵥ v) =
      μ • (Z_rᴴ *ᵥ v) := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  have hedmd : edmdK ψ x_prev x_next = Z_r * S_r.pinv * Q_rᴴ * snapshotFeatureMatrix ψ x_next := by
    rw [edmdK_eq_pinv, svd_pinv_eq hσ hQ hZ hΨ]
  have hproj : Z_r *ᵥ (Z_rᴴ *ᵥ v) = v := by
    refine smul_right_injective (Fin L → ℂ) hμ ?_
    calc μ • (Z_r *ᵥ (Z_rᴴ *ᵥ v))
        = Z_r *ᵥ (Z_rᴴ *ᵥ (edmdK ψ x_prev x_next *ᵥ v)) := by simp only [Matrix.mulVec_smul, hv]
      _ = (Z_r * (Z_rᴴ * Z_r) * S_r.pinv * Q_rᴴ * snapshotFeatureMatrix ψ x_next) *ᵥ v := by
            rw [hedmd]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • v := by rw [hZ, Matrix.mul_one, ← hedmd, hv]
  have heig : kdmdK S_r Q_r (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ
      (Z_rᴴ *ᵥ v) = μ • (Z_rᴴ *ᵥ v) := by
    rw [kdmdK_eq_reduced hσ hQ hΨ, ← Matrix.mulVec_mulVec, hproj,
      ← Matrix.one_mulVec ((S_r.pinv * Q_rᴴ * snapshotFeatureMatrix ψ x_next) *ᵥ v), ← hZ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hedmd ⊢
    rw [← hedmd, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  exact ⟨fun h0 ↦ hne (by rw [← hproj, h0, Matrix.mulVec_zero]), hproj, heig⟩

end EigenfunctionsModesAndDuality

/-! ### 5. Joint Intended-Domain Witness -/

section Witness

/-- **Concrete intended-domain KDMD duality witness**: on `T(x₀, x₁) = (2 x₀, 3 x₁ + x₀²)`
over `EuclideanSpace ℝ (Fin 2)` with `M = 3` snapshots and `L = 3` features `![x₀, x₁, x₀²]`,
`Ψ_prev` has nontrivial rank-2 economy SVD (`M > r`, `L > r`), `kdmdKOpt = kdmdK`, both nonzero
eigenvalues (`3` and `82 / 25`) and eigenfunctions match EDMD via `Z_r`, and `kdmdModeMatrix`
reconstructs the state observable on all snapshots. -/
theorem discrete_kdmd_duality_witness :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1 + x 0 ^ 2]
    let ψ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      ![fun x ↦ (x 0 : ℂ), fun x ↦ (x 1 : ℂ), fun x ↦ ((x 0 ^ 2 : ℝ) : ℂ)]
    let k := fun x y ↦ ∑ l : Fin 3, ψ l x * star (ψ l y)
    let x_prev : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![4 / 3, 0], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![0, 4]]
    let x_next := fun m ↦ T (x_prev m)
    let σ : Fin 2 → ℝ := ![5, 20 / 9]
    let S_r : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
    let Q_r : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![0, 1], ![3 / 5, 0], ![4 / 5, 0]]
    let Q_perp : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![0], ![4 / 5], ![-3 / 5]]
    let Z_r : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![0, 3 / 5], ![1, 0], ![0, 4 / 5]]
    let A' : Matrix (Fin 3) (Fin 2) ℂ := Z_r * Matrix.of ![![2, (1 : ℂ)], ![0, 3]]
    let V_hat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![7, 0], ![-20, 1]]
    let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ := fun x j ↦ (x j : ℂ)
    (∀ i, 0 < σ i) ∧ Antitone σ ∧ Q_rᴴ * Q_r = 1 ∧ Q_perpᴴ * Q_perp = 1 ∧ Q_rᴴ * Q_perp = 0 ∧
    Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1 ∧ Z_rᴴ * Z_r = 1 ∧
    snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ ∧ (snapshotFeatureMatrix ψ x_prev).rank = 2 ∧
    LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin ∧
    kdmdKOpt S_r Q_r (snapshotFeatureMatrix ψ x_next) Z_r A' =
      kdmdK S_r Q_r (kernelCrossGramMatrix k x_prev x_next) ∧
    kdmdK S_r Q_r (kernelCrossGramMatrix k x_prev x_next) =
      Matrix.of ![![3, 0], ![4 / 5, 82 / 25]] ∧
    edmdK ψ x_prev x_next *ᵥ (Z_r *ᵥ ![7, -20]) = (3 : ℂ) • (Z_r *ᵥ ![7, -20]) ∧
    edmdK ψ x_prev x_next *ᵥ (Z_r *ᵥ ![0, 1]) = (82 / 25 : ℂ) • (Z_r *ᵥ ![0, 1]) ∧
    kdmdEigenfun k x_prev Q_r S_r ![7, -20] = edmdEigenfun ψ (Z_r *ᵥ ![7, -20]) ∧
    kdmdEigenfun k x_prev Q_r S_r ![0, 1] = edmdEigenfun ψ (Z_r *ᵥ ![0, 1]) ∧
    (kernelGramMatrix k x_prev * Q_r * S_r.pinv * V_hat) *
      kdmdModeMatrix (kernelGramMatrix k x_prev) Q_r S_r V_hat g x_prev =
      observableSnapshotMatrix g x_prev := by
  intro T ψ k x_prev x_next σ S_r Q_r Q_perp Z_r A' V_hat g
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_anti : Antitone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [σ]
  have hQ_orth : Q_rᴴ * Q_r = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q_r,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hQp_orth : Q_perpᴴ * Q_perp = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [Q_perp,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hQ_cross : Q_rᴴ * Q_perp = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q_r,
    Q_perp, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hQ_comp : Q_r * Q_rᴴ + Q_perp * Q_perpᴴ = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q_r, Q_perp, Matrix.vecMul, dotProduct, map_div₀, map_ofNat] <;> norm_num
  have hZ_orth : Z_rᴴ * Z_r = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Z_r,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hΨ : snapshotFeatureMatrix ψ x_prev = Q_r * S_r * Z_rᴴ := by ext i j; fin_cases i <;>
    fin_cases j <;> simp [ψ, x_prev, Q_r, S_r, σ, Z_r, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      map_div₀, map_ofNat] <;> norm_num
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![0, 3]]
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [show P.det = 6 by simp [P, Matrix.det_fin_two]; norm_num]; exact Ne.isUnit (by norm_num)
  have hrange : LinearMap.range A'.mulVecLin = LinearMap.range Z_r.mulVecLin := le_antisymm
    (by rintro _ ⟨v, rfl⟩; exact ⟨P *ᵥ v, by
      change Z_r *ᵥ (P *ᵥ v) = (Z_r * P) *ᵥ v; rw [Matrix.mulVec_mulVec]⟩)
    (by rintro _ ⟨v, rfl⟩; refine ⟨P⁻¹ *ᵥ v, ?_⟩; change (Z_r * P) *ᵥ (P⁻¹ *ᵥ v) = Z_r *ᵥ v
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit), Matrix.mul_one])
  have hcross := snapshotFeatureMatrix_next_mul_conjTranspose_eq_kernelCrossGramMatrix
    (k := k) (fun _ _ ↦ rfl) x_prev x_next
  have hkdmdK_val : kdmdK S_r Q_r (kernelCrossGramMatrix k x_prev x_next) =
      Matrix.of ![![3, 0], ![4 / 5, 82 / 25]] := by
    rw [← hcross, kdmdK_eq_reduced hσ_pos hQ_orth hΨ, diagonal_pinv_eq hσ_pos]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ψ, x_next, T, x_prev, Q_r, Z_r, σ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_ofNat]
  have heig0 : kdmdK S_r Q_r (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ
      ![7, -20] = (3 : ℂ) • ![7, -20] := by rw [hcross, hkdmdK_val]; ext i; fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig1 : kdmdK S_r Q_r (snapshotFeatureMatrix ψ x_next * (snapshotFeatureMatrix ψ x_prev)ᴴ) *ᵥ
      ![0, 1] = (82 / 25 : ℂ) • ![0, 1] := by rw [hcross, hkdmdK_val]; ext i; fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG := (snapshotFeatureMatrix_mul_conjTranspose_eq_kernelGramMatrix
    (k := k) (fun _ _ ↦ rfl) x_prev).symm.trans (svd_mul_conjTranspose_eq hZ_orth hΨ)
  have hrec : (kernelGramMatrix k x_prev * Q_r * S_r.pinv * V_hat) *
      kdmdModeMatrix (kernelGramMatrix k x_prev) Q_r S_r V_hat g x_prev =
      observableSnapshotMatrix g x_prev := by
    rw [kdmdModeMatrix_def, ← Matrix.mul_assoc]; refine mul_pinv_mul_eq_self_of_range_le ?_
    rw [kdmd_gram_factor_eq hσ_pos hQ_orth hG V_hat]
    have hM_unit : IsUnit (S_r * V_hat) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [show (S_r * V_hat).det = 700 / 9 by
        (simp [S_r, σ, V_hat, Matrix.det_mul, Matrix.det_fin_two]; norm_num)]
      exact Ne.isUnit (by norm_num)
    rintro _ ⟨v, rfl⟩; let c : Fin 2 → ℂ := ![5 * v 1, (4 / 3 : ℂ) * v 0]
    refine ⟨(S_r * V_hat)⁻¹ *ᵥ c, ?_⟩
    change (Q_r * S_r * V_hat) *ᵥ ((S_r * V_hat)⁻¹ *ᵥ c) = observableSnapshotMatrix g x_prev *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Q_r S_r V_hat, Matrix.mul_assoc Q_r,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit), Matrix.mul_one]
    ext m; fin_cases m <;>
      simp [Q_r, c, g, x_prev, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  exact ⟨hσ_pos, hσ_anti, hQ_orth, hQp_orth, hQ_cross, hQ_comp, hZ_orth, hΨ,
    svd_rank_eq hσ_pos hQ_orth hZ_orth hΨ, hrange,
    hcross ▸ (kdmdKOpt_eq_kdmdK hσ_pos hQ_orth hZ_orth hΨ hrange).2, hkdmdK_val,
    (edmdK_eigenvector_of_kdmdK_eigenvector hσ_pos hQ_orth hZ_orth hΨ heig0
      (fun h ↦ by simpa using congrFun h 0)).2,
    (edmdK_eigenvector_of_kdmdK_eigenvector hσ_pos hQ_orth hZ_orth hΨ heig1
      (fun h ↦ by simpa using congrFun h 1)).2,
    kdmdEigenfun_eq_edmdEigenfun (fun _ _ ↦ rfl) hσ_pos hQ_orth hΨ ![7, -20],
    kdmdEigenfun_eq_edmdEigenfun (fun _ _ ↦ rfl) hσ_pos hQ_orth hΨ ![0, 1], hrec⟩

end Witness

end Papers.arxiv_2002_10637
