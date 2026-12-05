module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.SystemModel
public import Papers.arxiv_2006_13416.Appendix
import PaperLib.LinearAlgebra.Matrix.KroneckerPinv

/-!
# Privacy Quantification, Ordering, and Post-Processing

Formalization of Section 4 of Katewa, Anguluri, and Pasqualetti (`arXiv:2006.13416v1`):

- **Batch privacy estimation & error covariance (Eqs. (27), (28), (30))**:
  time-aggregated subsystem observation matrix `subsysObsMatrix`, effective
  shared noise covariance `subsysSharedNoiseCov` (`subsysSharedNoiseCov_posDef` and Gaussian law
  `subsysSharedNoise_gaussian_law`), weighted Gram information matrix `subsysGramMatrix`,
  estimable-subspace projector `subsysEstProj`, estimation error covariance `subsysEstErrorCov`,
  maximum-likelihood state estimator `mlSubsysStateEst` (`mlSubsysStateEst_isMin`,
  `mlSubsysStateEst_minimizer_iff`), projected estimation error `projectedEstError_eq`, error
  covariance identity `projectedEstError_cov_eq`, and Kronecker factorizations
  `subsysGramMatrix_eq_kronecker`, `subsysEstErrorCov_eq_kronecker`, and
  `subsysEstProj_eq_kronecker`.
- **Privacy ordering (Definition 1, Eq. (31))**: preorder `MorePrivate` with
  reflexivity `MorePrivate.refl`, transitivity `MorePrivate.trans`, and estimation-subspace
  inclusion `MorePrivate.range_estProj_le` / `MorePrivate.estProj_mul_eq`.
- **2D privacy ordering example**: explicit two-state mechanisms `privExampleMech₁` and
  `privExampleMech₂` with exact error covariances and threshold characterization
  `privExample_morePrivate_iff` (`MorePrivate (privExampleMech₂ α hα) privExampleMech₁ 1 1 1 ↔`
  `1 ≤ α`).
- **Sufficient condition (Lemma 4.1) and post-processing**: left-factor extraction
  `exists_fullRowRank_factor_of_range_transpose_le`, noise-dominance sufficiency
  `morePrivate_of_factor_and_noise_le`, and post-processing monotonicity `morePrivate_postProcess`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix
open scoped Kronecker MatrixOrder

/-! ### 1. Private Kronecker, Symmetry, and Pseudoinverse Helpers -/

private theorem posSemidef_one_kronecker_priv {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ M).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change ((1 : Matrix ι ι ℝ) ⊗ₖ M)ᴴ = (1 : Matrix ι ι ℝ) ⊗ₖ M
    rw [conjTranspose_kronecker, conjTranspose_one, hM.isHermitian]
  · intro x
    have hquad :
        star x ⬝ᵥ (((1 : Matrix ι ι ℝ) ⊗ₖ M) *ᵥ x) =
          ∑ t : ι, star (fun i ↦ x (t, i)) ⬝ᵥ (M *ᵥ fun j ↦ x (t, j)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, star_trivial]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [one_apply_ne hst.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    rw [hquad]
    exact Finset.sum_nonneg fun t _ ↦ hM.dotProduct_mulVec_nonneg (fun i ↦ x (t, i))

private theorem posDef_one_kronecker_priv {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ M).PosDef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change ((1 : Matrix ι ι ℝ) ⊗ₖ M)ᴴ = (1 : Matrix ι ι ℝ) ⊗ₖ M
    rw [conjTranspose_kronecker, conjTranspose_one, hM.isHermitian]
  · intro x hx
    have hquad :
        star x ⬝ᵥ (((1 : Matrix ι ι ℝ) ⊗ₖ M) *ᵥ x) =
          ∑ t : ι, star (fun i ↦ x (t, i)) ⬝ᵥ (M *ᵥ fun j ↦ x (t, j)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, star_trivial]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [one_apply_ne hst.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    rw [hquad]
    obtain ⟨⟨t₀, i₀⟩, hti₀⟩ := Function.ne_iff.mp hx
    have ht₀ : (fun i ↦ x (t₀, i)) ≠ 0 := fun h ↦ hti₀ (congr_fun h i₀)
    exact Finset.sum_pos'
      (fun t _ ↦ hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (t, i)))
      ⟨t₀, Finset.mem_univ t₀, hM.dotProduct_mulVec_pos ht₀⟩

private theorem posSemidef_fromBlocks_diag_priv {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change (Matrix.fromBlocks A 0 0 D)ᴴ = Matrix.fromBlocks A 0 0 D
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      hA.isHermitian, hD.isHermitian]
  · intro x
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks, Finset.mul_sum]
    rw [hquad]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private theorem inv_one_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ M)⁻¹ = (1 : Matrix ι ι ℝ) ⊗ₖ M⁻¹ := by
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, M.mul_nonsing_inv hMdet, one_kronecker_one]

private theorem one_kronecker_sub {ι κ : Type*} [DecidableEq ι] (A B : Matrix κ κ ℝ) :
    (1 : Matrix ι ι ℝ) ⊗ₖ (A - B) =
      (1 : Matrix ι ι ℝ) ⊗ₖ A - (1 : Matrix ι ι ℝ) ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [mul_sub]

private theorem pinv_transpose_of_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.pinvᵀ = A.pinv := by
  refine IsMoorePenroseInverse.eq_pinv (A := A) (G := A.pinvᵀ) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmp := congrArg Matrix.transpose (mul_pinv_mul_self A)
    simpa only [transpose_mul, hA.eq, Matrix.mul_assoc] using hmp
  · have hmp := congrArg Matrix.transpose (pinv_mul_self_mul_pinv A)
    simpa only [transpose_mul, hA.eq, Matrix.mul_assoc] using hmp
  · have hmp := congrArg Matrix.transpose (isHermitian_pinv_mul A).eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hA.eq] at hmp
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hmp
  · have hmp := congrArg Matrix.transpose (isHermitian_mul_pinv A).eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hA.eq] at hmp
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hmp

private theorem pinv_mul_self_comm_of_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.pinv * A = A * A.pinv := by
  have h1 : (A * A.pinv)ᵀ = A * A.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv A).eq
  rw [← h1, transpose_mul, pinv_transpose_of_isSymm hA, hA.eq]

/-! ### 2. Batch Privacy Estimation & Error Covariance (Eqs. (27)–(30)) -/

/-- Time-aggregated subsystem shared observation matrix $H_i = I_T \otimes (S_i C_i)$. -/
@[expose] def subsysObsMatrix {n p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (T : ℕ) :
    Matrix (Fin T × m) (Fin T × n) ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C)

/-- Definitional equation for `subsysObsMatrix`. -/
theorem subsysObsMatrix_def {n p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (T : ℕ) :
    subsysObsMatrix mech C T = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C) :=
  rfl

/-- Entrywise evaluation of `subsysObsMatrix`. -/
@[simp]
theorem subsysObsMatrix_apply {n p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (T : ℕ)
    (t : Fin T) (i : m) (s : Fin T) (j : n) :
    subsysObsMatrix mech C T (t, i) (s, j) =
      ((1 : Matrix (Fin T) (Fin T) ℝ) t s) * (mech.S * C) i j :=
  rfl

/-- Effective time-aggregated shared noise covariance for a single subsystem:
$\Sigma_{r_i} = I_T \otimes (S_i \Sigma_{v_i} S_i^T + \Sigma_{\tilde{r}_i})$. -/
@[expose] def subsysSharedNoiseCov {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (covV : Matrix p p ℝ) (T : ℕ) :
    Matrix (Fin T × m) (Fin T × m) ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * covV * mech.Sᵀ + mech.covRTil)

/-- Definitional equation for `subsysSharedNoiseCov`. -/
theorem subsysSharedNoiseCov_def {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (covV : Matrix p p ℝ) (T : ℕ) :
    subsysSharedNoiseCov mech covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * covV * mech.Sᵀ + mech.covRTil) :=
  rfl

/-- Entrywise evaluation of `subsysSharedNoiseCov`. -/
@[simp]
theorem subsysSharedNoiseCov_apply {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (covV : Matrix p p ℝ) (T : ℕ)
    (t : Fin T) (i : m) (s : Fin T) (j : m) :
    subsysSharedNoiseCov mech covV T (t, i) (s, j) =
      ((1 : Matrix (Fin T) (Fin T) ℝ) t s) * (mech.S * covV * mech.Sᵀ + mech.covRTil) i j :=
  rfl

/-- Time-aggregated single-subsystem shared measurement equation (Eq. (27)):
$\tilde{y}_i = H_i x_i + ((I_T \otimes S_i) v_i + \tilde{r}_i)$. -/
theorem batch_subsys_shared_output_eq {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (T : ℕ)
    (x : Fin T → n → ℝ) (v : Fin T → p → ℝ) (rTil : Fin T → m → ℝ) :
    stackVec (fun t : Fin T ↦ sharedOutputAt mech (C *ᵥ x t + v t) (rTil t)) =
      subsysObsMatrix mech C T *ᵥ stackVec x +
        (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.S) *ᵥ stackVec v + stackVec rTil) := by
  ext ⟨t, i⟩
  have hkron1 :
      (subsysObsMatrix mech C T *ᵥ stackVec x) (t, i) = ((mech.S * C) *ᵥ x t) i := by
    simp only [subsysObsMatrix_def, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      stackVec_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [one_apply_ne hst.symm]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hkron2 :
      (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.S) *ᵥ stackVec v) (t, i) = (mech.S *ᵥ v t) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stackVec_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [one_apply_ne hst.symm]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  simp only [Pi.add_apply]
  rw [hkron1, hkron2]
  simp only [stackVec_apply, sharedOutputAt_eq_state, Pi.add_apply]

/-- Positive definiteness of the single-subsystem effective shared noise covariance
$\Sigma_{r_i} > 0$ when $\Sigma_{v_i} > 0$. -/
theorem subsysSharedNoiseCov_posDef {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    (subsysSharedNoiseCov mech covV T).PosDef := by
  rw [subsysSharedNoiseCov_def]
  refine posDef_one_kronecker_priv ?_
  have hQuad : (mech.S * covV * mech.Sᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hCovV.mul_mul_conjTranspose_same mech.hS
  exact hQuad.add_posSemidef mech.hCovRTil

/-- Joint covariance matrix of the independent subsystem noise vectors $(v_i, \tilde{r}_i)$. -/
def subsysJointNoiseCov {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (covV : Matrix p p ℝ) (T : ℕ) :
    Matrix ((Fin T × p) ⊕ (Fin T × m)) ((Fin T × p) ⊕ (Fin T × m)) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ covV) 0 0
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.covRTil)

/-- Linear combination matrix $[I_T \otimes S_i \;\; I]$ mapping $(v_i, \tilde{r}_i)$ to
$r_i = (I_T \otimes S_i) v_i + \tilde{r}_i$. -/
def subsysNoiseMap {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (mech : PrivacyMechanism p m) (T : ℕ) :
    Matrix (Fin T × m) ((Fin T × p) ⊕ (Fin T × m)) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl tp => ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.S) r tp
    | Sum.inr tm => (1 : Matrix (Fin T × m) (Fin T × m) ℝ) r tm

/-- Effective subsystem shared noise $r_i = (I_T \otimes S_i) v_i + \tilde{r}_i$ is distributed as
$\mathcal{N}(0, \Sigma_{r_i})$ (Eq. (27)). -/
theorem subsysSharedNoise_gaussian_law {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m]
    (mech : PrivacyMechanism p m) {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    (ProbabilityTheory.multivariateGaussian 0 (subsysJointNoiseCov mech covV T)).map
        (fun z ↦ (subsysNoiseMap mech T).toEuclideanLin z) =
      ProbabilityTheory.multivariateGaussian 0 (subsysSharedNoiseCov mech covV T) := by
  have hcov_psd : (subsysJointNoiseCov mech covV T).PosSemidef :=
    posSemidef_fromBlocks_diag_priv
      (posSemidef_one_kronecker_priv hCovV.posSemidef)
      (posSemidef_one_kronecker_priv mech.hCovRTil)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin T × p) ⊕ (Fin T × m))) hcov_psd
    (subsysNoiseMap mech T) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap]
  congr 1
  have hkron_cov :
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * covV * mech.Sᵀ) =
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.S) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ covV) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ mech.S)ᵀ := by
    conv_rhs =>
      rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_eq_transpose_of_trivial]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [subsysSharedNoiseCov_def, kronecker_add, hkron_cov]
  ext r₁ r₂
  simp only [subsysNoiseMap, subsysJointNoiseCov, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  rw [Finset.sum_eq_single r₂]
  · rw [Finset.sum_eq_single r₁]
    · simp
    · intro x _ hx; simp [one_apply_ne hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [one_apply_ne hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Weighted Gram information matrix $\tilde{H}_i = H_i^T \Sigma_{r_i}^{-1} H_i$. -/
@[expose] noncomputable def subsysGramMatrix {n p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) : Matrix (Fin T × n) (Fin T × n) ℝ :=
  (subsysObsMatrix mech C T)ᵀ * (subsysSharedNoiseCov mech covV T)⁻¹ * subsysObsMatrix mech C T

/-- Definitional equation for `subsysGramMatrix`. -/
theorem subsysGramMatrix_def {n p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) :
    subsysGramMatrix mech C covV T =
      (subsysObsMatrix mech C T)ᵀ * (subsysSharedNoiseCov mech covV T)⁻¹ *
        subsysObsMatrix mech C T :=
  rfl

/-- Symmetry of `subsysGramMatrix` when $\Sigma_{v_i} > 0$. -/
theorem subsysGramMatrix_isSymm {n p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    (subsysGramMatrix mech C covV T).IsSymm := by
  have hSigmaInv : ((subsysSharedNoiseCov mech covV T)⁻¹)ᵀ = (subsysSharedNoiseCov mech covV T)⁻¹ :=
    (subsysSharedNoiseCov_posDef mech hCovV T).inv.isHermitian.eq
  simp only [subsysGramMatrix_def, IsSymm, transpose_mul, transpose_transpose, hSigmaInv,
    Matrix.mul_assoc]

/-- Positive semidefiniteness of `subsysGramMatrix` when $\Sigma_{v_i} > 0$. -/
theorem subsysGramMatrix_posSemidef {n p m : Type*} [Finite n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    (subsysGramMatrix mech C covV T).PosSemidef := by
  have hSigmaInv : ((subsysSharedNoiseCov mech covV T)⁻¹).PosSemidef :=
    (subsysSharedNoiseCov_posDef mech hCovV T).inv.posSemidef
  rw [subsysGramMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hSigmaInv.conjTranspose_mul_mul_same (subsysObsMatrix mech C T)

/-- Orthogonal projector $\mathcal{P}_i = \tilde{H}_i^+ \tilde{H}_i$ onto the estimable state
subspace $\mathrm{Im}(\tilde{H}_i) = \mathrm{Im}(H_i^T)$. -/
@[expose] noncomputable def subsysEstProj {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) : Matrix (Fin T × n) (Fin T × n) ℝ :=
  (subsysGramMatrix mech C covV T).pinv * subsysGramMatrix mech C covV T

/-- Definitional equation for `subsysEstProj`. -/
theorem subsysEstProj_def {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) :
    subsysEstProj mech C covV T =
      (subsysGramMatrix mech C covV T).pinv * subsysGramMatrix mech C covV T :=
  rfl

/-- Symmetry of the estimation projector $\mathcal{P}_i^T = \mathcal{P}_i$. -/
theorem subsysEstProj_isSymm {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) :
    (subsysEstProj mech C covV T).IsSymm := by
  rw [subsysEstProj_def, IsSymm]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_pinv_mul (subsysGramMatrix mech C covV T)).eq

/-- Minimum-variance unbiased estimation error covariance $\Sigma_{e_i} = \tilde{H}_i^+$ on the
estimable subspace (Eq. (30)). -/
@[expose] noncomputable def subsysEstErrorCov {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) : Matrix (Fin T × n) (Fin T × n) ℝ :=
  (subsysGramMatrix mech C covV T).pinv

/-- Definitional equation for `subsysEstErrorCov`. -/
theorem subsysEstErrorCov_def {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m] (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) :
    subsysEstErrorCov mech C covV T = (subsysGramMatrix mech C covV T).pinv :=
  rfl

/-- Maximum-likelihood state estimate (Eq. (28)):
$\hat{x}_i = \tilde{H}_i^+ H_i^T \Sigma_{r_i}^{-1} \tilde{y}_i + (I - \mathcal{P}_i) d_i$. -/
@[expose] noncomputable def mlSubsysStateEst {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) (yTil : Fin T × m → ℝ) (d : Fin T × n → ℝ) : Fin T × n → ℝ :=
  ((subsysGramMatrix mech C covV T).pinv * (subsysObsMatrix mech C T)ᵀ *
    (subsysSharedNoiseCov mech covV T)⁻¹) *ᵥ yTil +
    (1 - subsysEstProj mech C covV T) *ᵥ d

/-- Definitional equation for `mlSubsysStateEst`. -/
theorem mlSubsysStateEst_def {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ)
    (T : ℕ) (yTil : Fin T × m → ℝ) (d : Fin T × n → ℝ) :
    mlSubsysStateEst mech C covV T yTil d =
      ((subsysGramMatrix mech C covV T).pinv * (subsysObsMatrix mech C T)ᵀ *
        (subsysSharedNoiseCov mech covV T)⁻¹) *ᵥ yTil +
        (1 - subsysEstProj mech C covV T) *ᵥ d :=
  rfl

/-- Global optimality of `mlSubsysStateEst` for the weighted least-squares / negative log-likelihood
objective (Eq. (28), via Lemma A.1). -/
theorem mlSubsysStateEst_isMin {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    (yTil : Fin T × m → ℝ) (d z : Fin T × n → ℝ) :
    wlsObj (subsysObsMatrix mech C T) (subsysSharedNoiseCov mech covV T) yTil
        (mlSubsysStateEst mech C covV T yTil d) ≤
      wlsObj (subsysObsMatrix mech C T) (subsysSharedNoiseCov mech covV T) yTil z := by
  have hSigma := subsysSharedNoiseCov_posDef mech hCovV T
  have hcost_d := wls_opt_cost (subsysObsMatrix mech C T) hSigma yTil d
  have hcost_0 := wls_opt_cost (subsysObsMatrix mech C T) hSigma yTil 0
  simp only [mulVec_zero, add_zero] at hcost_0
  have hmin := wls_isMin (subsysObsMatrix mech C T) hSigma yTil z
  rw [mlSubsysStateEst_def, subsysEstProj_def, subsysGramMatrix_def, hcost_d, ← hcost_0]
  exact hmin

/-- Complete affine characterization of all ML state estimates (Eq. (28)): `z` minimizes
the weighted least-squares objective if and only if `z = mlSubsysStateEst mech C covV T yTil d` for
some `d`. -/
theorem mlSubsysStateEst_minimizer_iff {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    (yTil : Fin T × m → ℝ) (z : Fin T × n → ℝ) :
    wlsObj (subsysObsMatrix mech C T) (subsysSharedNoiseCov mech covV T) yTil z ≤
        wlsObj (subsysObsMatrix mech C T) (subsysSharedNoiseCov mech covV T) yTil
          (mlSubsysStateEst mech C covV T yTil 0) ↔
      ∃ d : Fin T × n → ℝ, z = mlSubsysStateEst mech C covV T yTil d := by
  have hSigma := subsysSharedNoiseCov_posDef mech hCovV T
  simpa only [mlSubsysStateEst_def, subsysEstProj_def, subsysGramMatrix_def, mulVec_zero,
    add_zero] using wls_minimizer_iff (subsysObsMatrix mech C T) hSigma yTil z

/-- Projected estimation error identity: when $\tilde{y}_i = H_i x_i + r_i$,
$\mathcal{P}_i x_i - \mathcal{P}_i \hat{x}_i = -\tilde{H}_i^+ H_i^T \Sigma_{r_i}^{-1} r_i$. -/
theorem projectedEstError_eq {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ)
    {yTil : Fin T × m → ℝ} {x : Fin T × n → ℝ} {r : Fin T × m → ℝ}
    (hy : yTil = subsysObsMatrix mech C T *ᵥ x + r) (d : Fin T × n → ℝ) :
    subsysEstProj mech C covV T *ᵥ x -
        subsysEstProj mech C covV T *ᵥ mlSubsysStateEst mech C covV T yTil d =
      - ((subsysGramMatrix mech C covV T).pinv * (subsysObsMatrix mech C T)ᵀ *
        (subsysSharedNoiseCov mech covV T)⁻¹) *ᵥ r := by
  let H := subsysObsMatrix mech C T
  let Sigma := subsysSharedNoiseCov mech covV T
  let Htilde := subsysGramMatrix mech C covV T
  let P := subsysEstProj mech C covV T
  have hP_null : P * (1 - P) = 0 := by
    simp only [P, subsysEstProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      pinv_mul_self_mul_pinv, sub_self]
  have hP_gain : P * (Htilde.pinv * Hᵀ * Sigma⁻¹) = Htilde.pinv * Hᵀ * Sigma⁻¹ := by
    simp only [P, subsysEstProj_def, ← Matrix.mul_assoc]
    exact congrArg (fun M ↦ M * Hᵀ * Sigma⁻¹) (pinv_mul_self_mul_pinv Htilde)
  have hP_est : P *ᵥ mlSubsysStateEst mech C covV T yTil d =
      (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ yTil := by
    rw [mlSubsysStateEst_def, mulVec_add, mulVec_mulVec, mulVec_mulVec, hP_gain, hP_null,
      zero_mulVec, add_zero]
  rw [hP_est, hy, mulVec_add, mulVec_mulVec]
  have hgain_H : (Htilde.pinv * Hᵀ * Sigma⁻¹) * H = P := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ]
    rfl
  rw [hgain_H, neg_mulVec]
  abel

/-- Estimation error covariance identity (Eq. (30)): for
$G = \tilde{H}_i^+ H_i^T \Sigma_{r_i}^{-1}$, $G \Sigma_{r_i} G^T = \tilde{H}_i^+ = \Sigma_{e_i}$. -/
theorem projectedEstError_cov_eq {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    let G := (subsysGramMatrix mech C covV T).pinv * (subsysObsMatrix mech C T)ᵀ *
      (subsysSharedNoiseCov mech covV T)⁻¹
    G * subsysSharedNoiseCov mech covV T * Gᵀ = subsysEstErrorCov mech C covV T := by
  intro G
  let Sigma := subsysSharedNoiseCov mech covV T
  let H := subsysObsMatrix mech C T
  let Htilde := subsysGramMatrix mech C covV T
  have hSigma : Sigma.PosDef := subsysSharedNoiseCov_posDef mech hCovV T
  have hSigmaDet : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hSigmaInvSigma : Sigma⁻¹ * Sigma = 1 := Sigma.nonsing_inv_mul hSigmaDet
  have hSigmaInvSymm : (Sigma⁻¹)ᵀ = Sigma⁻¹ := hSigma.inv.isHermitian.eq
  have hHtildeSymm : Htilde.IsSymm := subsysGramMatrix_isSymm mech C hCovV T
  have hGt : Gᵀ = Sigma⁻¹ * H * Htilde.pinv := by
    rw [show G = Htilde.pinv * Hᵀ * Sigma⁻¹ from rfl, transpose_mul, transpose_mul,
      transpose_transpose, hSigmaInvSymm, pinv_transpose_of_isSymm hHtildeSymm, Matrix.mul_assoc]
  calc G * Sigma * Gᵀ
      = (Htilde.pinv * Hᵀ * Sigma⁻¹) * Sigma * (Sigma⁻¹ * H * Htilde.pinv) := by
          simp only [G, Sigma, H, Htilde, hGt]
    _ = Htilde.pinv * Hᵀ * (Sigma⁻¹ * Sigma) * Sigma⁻¹ * H * Htilde.pinv := by
          simp only [Matrix.mul_assoc]
    _ = Htilde.pinv * (Hᵀ * Sigma⁻¹ * H) * Htilde.pinv := by
          simp only [hSigmaInvSigma, Matrix.mul_one, Matrix.mul_assoc]
    _ = Htilde.pinv * Htilde * Htilde.pinv := rfl
    _ = subsysEstErrorCov mech C covV T := by
          rw [pinv_mul_self_mul_pinv, subsysEstErrorCov_def]

/-- Kronecker factorization of the subsystem weighted Gram matrix (`main.tex:1075`):
$\tilde{H}_i = I_T \otimes ((S_i C_i)^T (S_i \Sigma_{v_i} S_i^T +
\Sigma_{\tilde{r}_i})^{-1} S_i C_i)$. -/
theorem subsysGramMatrix_eq_kronecker {n p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    subsysGramMatrix mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        ((mech.S * C)ᵀ * (mech.S * covV * mech.Sᵀ + mech.covRTil)⁻¹ * (mech.S * C)) := by
  have hInner : (mech.S * covV * mech.Sᵀ + mech.covRTil).PosDef := by
    have hQuad : (mech.S * covV * mech.Sᵀ).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hCovV.mul_mul_conjTranspose_same mech.hS
    exact hQuad.add_posSemidef mech.hCovRTil
  rw [subsysGramMatrix_def, subsysObsMatrix_def, subsysSharedNoiseCov_def,
    inv_one_kronecker hInner]
  have hHt : ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C))ᵀ =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (mech.S * C)ᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_eq_transpose_of_trivial]
  rw [hHt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- Kronecker factorization of the subsystem estimation error covariance:
$\Sigma_{e_i} = I_T \otimes ((S_i C_i)^T (S_i \Sigma_{v_i} S_i^T +
\Sigma_{\tilde{r}_i})^{-1} S_i C_i)^+$. -/
theorem subsysEstErrorCov_eq_kronecker {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    subsysEstErrorCov mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        ((mech.S * C)ᵀ * (mech.S * covV * mech.Sᵀ + mech.covRTil)⁻¹ * (mech.S * C)).pinv := by
  rw [subsysEstErrorCov_def, subsysGramMatrix_eq_kronecker mech C hCovV T,
    Matrix.pinv_kronecker, Matrix.pinv_one]

/-- Kronecker factorization of the subsystem estimation projector:
$\mathcal{P}_i = I_T \otimes (Y_i^+ Y_i)$ where
$Y_i = (S_i C_i)^T (S_i \Sigma_{v_i} S_i^T + \Sigma_{\tilde{r}_i})^{-1} S_i C_i$. -/
theorem subsysEstProj_eq_kronecker {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    subsysEstProj mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        (((mech.S * C)ᵀ * (mech.S * covV * mech.Sᵀ + mech.covRTil)⁻¹ * (mech.S * C)).pinv *
          ((mech.S * C)ᵀ * (mech.S * covV * mech.Sᵀ + mech.covRTil)⁻¹ * (mech.S * C))) := by
  rw [subsysEstProj_def, ← subsysEstErrorCov_def, subsysEstErrorCov_eq_kronecker mech C hCovV T,
    subsysGramMatrix_eq_kronecker mech C hCovV T, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-! ### 3. Privacy Ordering (Definition 1, Eq. (31)) -/

/-- Privacy ordering $\mathcal{M}_i^{(2)} \ge \mathcal{M}_i^{(1)}$ (Definition 1, Eq. (31)):
mechanism $\mathcal{M}_i^{(2)}$ is at least as private as
$\mathcal{M}_i^{(1)}$ when (i) $\mathrm{Im}((S_i^{(2)})^T) \subseteq \mathrm{Im}((S_i^{(1)})^T)$
and (ii) $\Sigma_{e_i}^{(2)} \ge \mathcal{P}_i^{(2)} \Sigma_{e_i}^{(1)} \mathcal{P}_i^{(2)}$. -/
def MorePrivate {n p m₁ m₂ : Type*} [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (mech₂ : PrivacyMechanism p m₂) (mech₁ : PrivacyMechanism p m₁)
    (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ) : Prop :=
  LinearMap.range mech₂.Sᵀ.mulVecLin ≤ LinearMap.range mech₁.Sᵀ.mulVecLin ∧
    subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
        subsysEstProj mech₂ C covV T ≤
      subsysEstErrorCov mech₂ C covV T

/-- Definitional characterization of `MorePrivate`. -/
theorem morePrivate_def {n p m₁ m₂ : Type*} [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (mech₂ : PrivacyMechanism p m₂) (mech₁ : PrivacyMechanism p m₁)
    (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ) :
    MorePrivate mech₂ mech₁ C covV T ↔
      LinearMap.range mech₂.Sᵀ.mulVecLin ≤ LinearMap.range mech₁.Sᵀ.mulVecLin ∧
        subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
            subsysEstProj mech₂ C covV T ≤
          subsysEstErrorCov mech₂ C covV T :=
  Iff.rfl

/-- Simp lemma unfolding `MorePrivate`. -/
@[simp]
theorem morePrivate_iff {n p m₁ m₂ : Type*} [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (mech₂ : PrivacyMechanism p m₂) (mech₁ : PrivacyMechanism p m₁)
    (C : Matrix p n ℝ) (covV : Matrix p p ℝ) (T : ℕ) :
    MorePrivate mech₂ mech₁ C covV T ↔
      LinearMap.range mech₂.Sᵀ.mulVecLin ≤ LinearMap.range mech₁.Sᵀ.mulVecLin ∧
        subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
            subsysEstProj mech₂ C covV T ≤
          subsysEstErrorCov mech₂ C covV T :=
  Iff.rfl

/-- Reflexivity of privacy ordering: every mechanism is at least as private as itself. -/
theorem MorePrivate.refl {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ)
    {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ) :
    MorePrivate mech mech C covV T := by
  refine ⟨le_rfl, ?_⟩
  let Htilde := subsysGramMatrix mech C covV T
  have hHtildeSymm : Htilde.IsSymm := subsysGramMatrix_isSymm mech C hCovV T
  have hcomm : Htilde.pinv * Htilde = Htilde * Htilde.pinv :=
    pinv_mul_self_comm_of_isSymm hHtildeSymm
  have hproj_cov :
      subsysEstProj mech C covV T * subsysEstErrorCov mech C covV T *
          subsysEstProj mech C covV T =
        subsysEstErrorCov mech C covV T := by
    calc subsysEstProj mech C covV T * subsysEstErrorCov mech C covV T *
            subsysEstProj mech C covV T
        = (Htilde.pinv * Htilde * Htilde.pinv) * (Htilde.pinv * Htilde) := by
            simp only [subsysEstProj_def, subsysEstErrorCov_def, Htilde, Matrix.mul_assoc]
      _ = Htilde.pinv * (Htilde.pinv * Htilde) := by rw [pinv_mul_self_mul_pinv]
      _ = Htilde.pinv * (Htilde * Htilde.pinv) := by
            conv_lhs => enter [2]; rw [hcomm]
      _ = Htilde.pinv * Htilde * Htilde.pinv := by rw [← Matrix.mul_assoc]
      _ = subsysEstErrorCov mech C covV T := by
            rw [pinv_mul_self_mul_pinv, subsysEstErrorCov_def]
  rw [hproj_cov]

/-- Projector absorption $\mathcal{P}_i^{(2)} \mathcal{P}_i^{(1)} = \mathcal{P}_i^{(2)}$ and
$\mathcal{P}_i^{(1)} \mathcal{P}_i^{(2)} = \mathcal{P}_i^{(2)}$ under condition (i) of
`MorePrivate` (`main.tex:1001-1010`). -/
theorem MorePrivate.estProj_mul_eq {n p m₁ m₂ : Type*}
    [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {mech₂ : PrivacyMechanism p m₂} {mech₁ : PrivacyMechanism p m₁}
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    (h : MorePrivate mech₂ mech₁ C covV T) :
    subsysEstProj mech₂ C covV T * subsysEstProj mech₁ C covV T = subsysEstProj mech₂ C covV T ∧
      subsysEstProj mech₁ C covV T * subsysEstProj mech₂ C covV T =
        subsysEstProj mech₂ C covV T := by
  classical
  let H₁ := subsysObsMatrix mech₁ C T
  let H₂ := subsysObsMatrix mech₂ C T
  let P₁ := subsysEstProj mech₁ C covV T
  let P₂ := subsysEstProj mech₂ C covV T
  have hSigma₁ := subsysSharedNoiseCov_posDef mech₁ hCovV T
  have hSigma₂ := subsysSharedNoiseCov_posDef mech₂ hCovV T
  have hP₁_eq : P₁ = H₁.pinv * H₁ :=
    (pinv_mul_self_of_posDef_gram H₁ hSigma₁).1
  have hP₂_eq : P₂ = H₂.pinv * H₂ :=
    (pinv_mul_self_of_posDef_gram H₂ hSigma₂).1
  have hP₁_symm : P₁ᵀ = P₁ := (subsysEstProj_isSymm mech₁ C covV T).eq
  have hP₂_symm : P₂ᵀ = P₂ := (subsysEstProj_isSymm mech₂ C covV T).eq
  have hP₁_H₁t : P₁ * H₁ᵀ = H₁ᵀ := by
    have h1 : H₁ * P₁ = H₁ := by
      rw [hP₁_eq, ← Matrix.mul_assoc, mul_pinv_mul_self]
    have h2 := congrArg Matrix.transpose h1
    rwa [transpose_mul, hP₁_symm] at h2
  have hrange_H : LinearMap.range H₂ᵀ.mulVecLin ≤ LinearMap.range H₁ᵀ.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    have hw_each : ∀ t : Fin T, ∃ u_t : m₁ → ℝ,
        mech₁.Sᵀ *ᵥ u_t = mech₂.Sᵀ *ᵥ (fun i : m₂ ↦ w (t, i)) := by
      intro t
      exact h.1 ⟨fun i : m₂ ↦ w (t, i), rfl⟩
    choose u hu using hw_each
    refine ⟨fun ti : Fin T × m₁ ↦ u ti.1 ti.2, ?_⟩
    ext ⟨t, j⟩
    simp only [H₁, H₂, subsysObsMatrix_def, mulVecLin_apply, mulVec, dotProduct,
      Fintype.sum_prod_type, transpose_apply, kronecker_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single t]
    · simp only [one_apply_eq, one_mul]
      have hcol := congrFun (hu t)
      have hsum₁ :
          ∑ k : m₁, (∑ r : p, mech₁.S k r * C r j) * u t k =
            ∑ r : p, C r j * (mech₁.Sᵀ *ᵥ u t) r := by
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hsum₂ :
          ∑ k : m₂, (∑ r : p, mech₂.S k r * C r j) * w (t, k) =
            ∑ r : p, C r j * (mech₂.Sᵀ *ᵥ fun i ↦ w (t, i)) r := by
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum₁, hsum₂]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hcol r]
    · intro s _ hst
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [one_apply_ne hst]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
    · intro s _ hst
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [one_apply_ne hst]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hP₁P₂_vec : ∀ x : Fin T × n → ℝ, (P₁ * P₂) *ᵥ x = P₂ *ᵥ x := by
    intro x
    have hx_mem : P₂ *ᵥ x ∈ LinearMap.range H₂ᵀ.mulVecLin := by
      refine ⟨H₂.pinvᵀ *ᵥ x, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, ← transpose_mul, ← hP₂_eq, hP₂_symm]
    obtain ⟨u, hu⟩ := hrange_H hx_mem
    rw [mulVecLin_apply] at hu
    calc (P₁ * P₂) *ᵥ x = P₁ *ᵥ (P₂ *ᵥ x) := (mulVec_mulVec x P₁ P₂).symm
      _ = P₁ *ᵥ (H₁ᵀ *ᵥ u) := by rw [hu]
      _ = (P₁ * H₁ᵀ) *ᵥ u := mulVec_mulVec u P₁ H₁ᵀ
      _ = H₁ᵀ *ᵥ u := by rw [hP₁_H₁t]
      _ = P₂ *ᵥ x := hu
  have hP₁P₂ : P₁ * P₂ = P₂ := by
    ext r c
    have hcol := congrFun (hP₁P₂_vec (Pi.single c 1)) r
    simpa [mulVec_single, Matrix.mul_one] using hcol
  have hP₂P₁ : P₂ * P₁ = P₂ := by
    have h2 := congrArg Matrix.transpose hP₁P₂
    rwa [transpose_mul, hP₁_symm, hP₂_symm] at h2
  exact ⟨hP₂P₁, hP₁P₂⟩

/-- Estimation-subspace inclusion
$\mathrm{Im}(\mathcal{P}_i^{(2)}) \subseteq \mathrm{Im}(\mathcal{P}_i^{(1)})$
(`main.tex:1001-1002`). -/
theorem MorePrivate.range_estProj_le {n p m₁ m₂ : Type*}
    [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {mech₂ : PrivacyMechanism p m₂} {mech₁ : PrivacyMechanism p m₁}
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    (h : MorePrivate mech₂ mech₁ C covV T) :
    LinearMap.range (subsysEstProj mech₂ C covV T).mulVecLin ≤
      LinearMap.range (subsysEstProj mech₁ C covV T).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  refine ⟨subsysEstProj mech₂ C covV T *ᵥ x, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (h.estProj_mul_eq hCovV T).2]

/-- Transitivity of privacy ordering: if $\mathcal{M}_i^{(3)} \ge \mathcal{M}_i^{(2)}$ and
$\mathcal{M}_i^{(2)} \ge \mathcal{M}_i^{(1)}$, then
$\mathcal{M}_i^{(3)} \ge \mathcal{M}_i^{(1)}$. -/
theorem MorePrivate.trans {n p m₁ m₂ m₃ : Type*}
    [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    {mech₃ : PrivacyMechanism p m₃} {mech₂ : PrivacyMechanism p m₂}
    {mech₁ : PrivacyMechanism p m₁}
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    (h₃₂ : MorePrivate mech₃ mech₂ C covV T) (h₂₁ : MorePrivate mech₂ mech₁ C covV T) :
    MorePrivate mech₃ mech₁ C covV T := by
  refine ⟨le_trans h₃₂.1 h₂₁.1, ?_⟩
  obtain ⟨hP₃P₂, hP₂P₃⟩ := h₃₂.estProj_mul_eq hCovV T
  have hP₃_symm : (subsysEstProj mech₃ C covV T)ᵀ = subsysEstProj mech₃ C covV T :=
    (subsysEstProj_isSymm mech₃ C covV T).eq
  have hconj := PosSemidef.mul_conj_le h₂₁.2 (subsysEstProj mech₃ C covV T)
  have hleft :
      (subsysEstProj mech₃ C covV T)ᵀ *
          (subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
            subsysEstProj mech₂ C covV T) *
          subsysEstProj mech₃ C covV T =
        subsysEstProj mech₃ C covV T * subsysEstErrorCov mech₁ C covV T *
          subsysEstProj mech₃ C covV T := by
    calc (subsysEstProj mech₃ C covV T)ᵀ *
            (subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
              subsysEstProj mech₂ C covV T) *
            subsysEstProj mech₃ C covV T
        = (subsysEstProj mech₃ C covV T * subsysEstProj mech₂ C covV T) *
            subsysEstErrorCov mech₁ C covV T *
            (subsysEstProj mech₂ C covV T * subsysEstProj mech₃ C covV T) := by
              rw [hP₃_symm]
              simp only [Matrix.mul_assoc]
      _ = subsysEstProj mech₃ C covV T * subsysEstErrorCov mech₁ C covV T *
            subsysEstProj mech₃ C covV T := by rw [hP₃P₂, hP₂P₃]
  rw [hleft, hP₃_symm] at hconj
  exact le_trans hconj h₃₂.2

/-! ### 4. Two-Dimensional Privacy Ordering Example (`main.tex:1017-1053`) -/

/-- First 2D example privacy mechanism $\mathcal{M}_i^{(1)}$ sharing both components
($S_i^{(1)} = I_2$, $\Sigma_{\tilde{r}_i}^{(1)} = I_2$). -/
noncomputable def privExampleMech₁ : PrivacyMechanism (Fin 2) (Fin 2) where
  S := 1
  covRTil := 1
  hS := fun _ _ h ↦ by simpa [one_vecMul] using h
  hCovRTil := Matrix.PosSemidef.one

/-- Second 2D example privacy mechanism $\mathcal{M}_i^{(2)}$ sharing only the first component
($S_i^{(2)} = [1 \;\; 0]$, $\Sigma_{\tilde{r}_i}^{(2)} = [\alpha]$ with $\alpha \ge 0$). -/
noncomputable def privExampleMech₂ (α : ℝ) (hα : 0 ≤ α) : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(1 : ℝ), 0]
  covRTil := !![α]
  hS := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  hCovRTil := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      fin_cases i; fin_cases j
      simp
    · intro x
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, star_trivial]
      have hquad : x 0 * (α * x 0) = α * (x 0 * x 0) := by ring
      rw [hquad]
      exact mul_nonneg hα (mul_self_nonneg (x 0))

/-- Exact error covariance $\Sigma_{e_i}^{(1)} = 2 I_2$ for `privExampleMech₁` at $T = 1$,
$C_i = I_2$, $\Sigma_{v_i} = I_2$ (`main.tex:1037`). -/
theorem privExampleMech₁_estErrorCov :
    subsysEstErrorCov privExampleMech₁ 1 1 1 =
      (2 : ℝ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) := by
  have hY :
      ((privExampleMech₁.S * (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (privExampleMech₁.S * (1 : Matrix (Fin 2) (Fin 2) ℝ) * privExampleMech₁.Sᵀ +
          privExampleMech₁.covRTil)⁻¹ *
        (privExampleMech₁.S * (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hsum :
        privExampleMech₁.S * (1 : Matrix (Fin 2) (Fin 2) ℝ) * privExampleMech₁.Sᵀ +
          privExampleMech₁.covRTil = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [privExampleMech₁, Matrix.mul_one, transpose_one]
      rw [two_smul]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      norm_num
    rw [hsum, hinv]
    simp only [privExampleMech₁, Matrix.mul_one, transpose_one, Matrix.one_mul]
  have hYpinv : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine (IsMoorePenroseInverse.eq_pinv ?_).symm
    have hprod : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      norm_num
    have hprod' : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      norm_num
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hprod', Matrix.mul_one]
    · rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
    · rw [hprod]; exact isHermitian_one
    · rw [hprod']; exact isHermitian_one
  rw [subsysEstErrorCov_eq_kronecker privExampleMech₁ 1 Matrix.PosDef.one 1, hY, hYpinv]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp

private lemma privExampleMech₂_innerGram (α : ℝ) (hα : 0 ≤ α) :
    ((privExampleMech₂ α hα).S * (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        ((privExampleMech₂ α hα).S * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (privExampleMech₂ α hα).Sᵀ + (privExampleMech₂ α hα).covRTil)⁻¹ *
        ((privExampleMech₂ α hα).S * (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![(1 + α)⁻¹, 0; 0, 0] := by
  have h1a : 0 < 1 + α := by linarith
  have hsum :
      (privExampleMech₂ α hα).S * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (privExampleMech₂ α hα).Sᵀ + (privExampleMech₂ α hα).covRTil = !![1 + α] := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i; fin_cases j
    simp only [privExampleMech₂, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_two, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hinv : (!![1 + α] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(1 + α)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ h1a.ne']
  rw [hsum, hinv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [privExampleMech₂, Matrix.mul_apply]

/-- Exact error covariance $\Sigma_{e_i}^{(2)} = \mathrm{diag}(1 + \alpha, 0)$ for
`privExampleMech₂` at $T = 1$, $C_i = I_2$, $\Sigma_{v_i} = I_2$ (`main.tex:1037-1039`). -/
theorem privExampleMech₂_estErrorCov (α : ℝ) (hα : 0 ≤ α) :
    subsysEstErrorCov (privExampleMech₂ α hα) 1 1 1 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ !![1 + α, 0; 0, 0] := by
  have h1a : 0 < 1 + α := by linarith
  have hpinv : (!![(1 + α)⁻¹, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).pinv =
      !![1 + α, 0; 0, 0] := by
    refine (IsMoorePenroseInverse.eq_pinv ?_).symm
    have hprod : (!![(1 + α)⁻¹, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1 + α, 0; 0, 0] =
        !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ h1a.ne']
    have hprod' : (!![1 + α, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 + α)⁻¹, 0; 0, 0] =
        !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1a.ne']
    have hherm : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hprod]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hprod']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hprod]; exact hherm
    · rw [hprod']; exact hherm
  rw [subsysEstErrorCov_eq_kronecker (privExampleMech₂ α hα) 1 Matrix.PosDef.one 1,
    privExampleMech₂_innerGram α hα, hpinv]

/-- Exact estimation projector $\mathcal{P}_i^{(2)} = \mathrm{diag}(1, 0)$ for `privExampleMech₂`
at $T = 1$, $C_i = I_2$, $\Sigma_{v_i} = I_2$ (`main.tex:1040-1041`). -/
theorem privExampleMech₂_estProj (α : ℝ) (hα : 0 ≤ α) :
    subsysEstProj (privExampleMech₂ α hα) 1 1 1 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ !![1, 0; 0, 0] := by
  have h1a : 0 < 1 + α := by linarith
  have hprod : (!![1 + α, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 + α)⁻¹, 0; 0, 0] =
      !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1a.ne']
  rw [subsysEstProj_def, ← subsysEstErrorCov_def, privExampleMech₂_estErrorCov α hα,
    subsysGramMatrix_eq_kronecker (privExampleMech₂ α hα) 1 Matrix.PosDef.one 1,
    privExampleMech₂_innerGram α hα, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hprod]

/-- Sharp 2D example threshold (`main.tex:1044-1048`): for $\alpha \ge 0$,
$\mathcal{M}_i^{(2)} \ge \mathcal{M}_i^{(1)}$ if and only if $\alpha \ge 1$. -/
theorem privExample_morePrivate_iff (α : ℝ) (hα : 0 ≤ α) :
    MorePrivate (privExampleMech₂ α hα) privExampleMech₁ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ↔
      1 ≤ α := by
  have hP₂ := privExampleMech₂_estProj α hα
  have hE₁ := privExampleMech₁_estErrorCov
  have hE₂ := privExampleMech₂_estErrorCov α hα
  have hconj :
      subsysEstProj (privExampleMech₂ α hα) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          subsysEstErrorCov privExampleMech₁ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          subsysEstProj (privExampleMech₂ α hα) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hP₂, hE₁]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hdiff :
      subsysEstErrorCov (privExampleMech₂ α hα) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
          subsysEstProj (privExampleMech₂ α hα) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
            subsysEstErrorCov privExampleMech₁ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
            subsysEstProj (privExampleMech₂ α hα) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ (!![α - 1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hE₂, hconj, ← one_kronecker_sub]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  rw [morePrivate_iff]
  refine ⟨fun h ↦ ?_, fun h1le ↦ ⟨?_, ?_⟩⟩
  · have hpsd :
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
          (!![α - 1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
      rw [← hdiff]
      exact Matrix.le_iff.mp h.2
    let v : Fin 1 × Fin 2 → ℝ := fun ik ↦ if ik.2 = 0 then 1 else 0
    have hnonneg := hpsd.re_dotProduct_nonneg v
    simp [v, dotProduct, mulVec, Fintype.sum_prod_type] at hnonneg
    linarith
  · rintro _ ⟨v, rfl⟩
    refine ⟨(privExampleMech₂ α hα).Sᵀ *ᵥ v, ?_⟩
    simp [privExampleMech₁, transpose_one, mulVec_transpose]
  · rw [Matrix.le_iff, hdiff]
    refine posSemidef_one_kronecker_priv ?_
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro x
      have hquad :
          star x ⬝ᵥ ((!![α - 1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
            (α - 1) * (x 0 * x 0) := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]
        ring
      rw [hquad]
      exact mul_nonneg (sub_nonneg.mpr h1le) (mul_self_nonneg (x 0))

/-! ### 5. Sufficient Condition (Lemma 4.1) & Post-Processing Lemma -/

/-- Left-factor existence (`main.tex:1077`): if
$\mathrm{Im}((S_i^{(2)})^T) \subseteq \mathrm{Im}((S_i^{(1)})^T)$ and $S_i^{(2)}$ has full row
rank, then there exists a full-row-rank matrix $P : \mathrm{Matrix}\, m_2\, m_1\, \mathbb{R}$
such that $S_i^{(2)} = P S_i^{(1)}$. -/
theorem exists_fullRowRank_factor_of_range_transpose_le {p m₁ m₂ : Type*}
    [Fintype p] [Fintype m₁] [Fintype m₂]
    (mech₂ : PrivacyMechanism p m₂) (mech₁ : PrivacyMechanism p m₁)
    (hrange : LinearMap.range mech₂.Sᵀ.mulVecLin ≤ LinearMap.range mech₁.Sᵀ.mulVecLin) :
    ∃ P : Matrix m₂ m₁ ℝ, Function.Injective P.vecMul ∧ mech₂.S = P * mech₁.S := by
  have hrow : ∀ i : m₂, ∃ p_i : m₁ → ℝ, mech₁.Sᵀ *ᵥ p_i = fun j : p ↦ mech₂.S i j := by
    intro i
    have hmem : (fun j : p ↦ mech₂.S i j) ∈ LinearMap.range mech₂.Sᵀ.mulVecLin := by
      classical
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp
    exact hrange hmem
  choose P_fun hP_fun using hrow
  let P : Matrix m₂ m₁ ℝ := Matrix.of P_fun
  have hS : mech₂.S = P * mech₁.S := by
    ext i j
    have hij := congrFun (hP_fun i) j
    simp only [P, Matrix.mul_apply, of_apply]
    simpa [mulVec, dotProduct, mul_comm] using hij.symm
  have hP_inj : Function.Injective P.vecMul := by
    have hker : ∀ v : m₂ → ℝ, v ᵥ* P = 0 → v = 0 := by
      intro v hv
      apply mech₂.hS
      calc v ᵥ* mech₂.S = v ᵥ* (P * mech₁.S) := by rw [hS]
        _ = (v ᵥ* P) ᵥ* mech₁.S := (vecMul_vecMul v P mech₁.S).symm
        _ = 0 ᵥ* mech₁.S := by rw [hv]
        _ = 0 := zero_vecMul _
        _ = (0 ᵥ* mech₂.S) := (zero_vecMul _).symm
    intro v₁ v₂ h12
    dsimp only at h12
    have hsub : (v₁ - v₂) ᵥ* P = 0 := by
      rw [sub_vecMul, h12, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  exact ⟨P, hP_inj, hS⟩

/-- **Sufficient condition for privacy ordering (Lemma 4.1, `main.tex:1061-1090`)**:
if $P$ has full row rank with $S_i^{(2)} = P S_i^{(1)}$ and
$\Sigma_{\tilde{r}_i}^{(2)} \ge P \Sigma_{\tilde{r}_i}^{(1)} P^T$, then
$\mathcal{M}_i^{(2)}$ is more private than $\mathcal{M}_i^{(1)}$. -/
theorem morePrivate_of_factor_and_noise_le {n p m₁ m₂ : Type*}
    [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {mech₂ : PrivacyMechanism p m₂} {mech₁ : PrivacyMechanism p m₁}
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    {P : Matrix m₂ m₁ ℝ} (hP : Function.Injective P.vecMul) (hS : mech₂.S = P * mech₁.S)
    (hNoise : P * mech₁.covRTil * Pᵀ ≤ mech₂.covRTil) :
    MorePrivate mech₂ mech₁ C covV T := by
  have hrange : LinearMap.range mech₂.Sᵀ.mulVecLin ≤ LinearMap.range mech₁.Sᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨Pᵀ *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, hS, transpose_mul, mulVec_mulVec]
  refine ⟨hrange, ?_⟩
  let S₁ : Matrix m₁ m₁ ℝ := mech₁.S * covV * mech₁.Sᵀ + mech₁.covRTil
  let S₂ : Matrix m₂ m₂ ℝ := mech₂.S * covV * mech₂.Sᵀ + mech₂.covRTil
  let E : Matrix m₂ m₂ ℝ := mech₂.covRTil - P * mech₁.covRTil * Pᵀ
  have hS₁ : S₁.PosDef := by
    have hQuad : (mech₁.S * covV * mech₁.Sᵀ).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hCovV.mul_mul_conjTranspose_same mech₁.hS
    exact hQuad.add_posSemidef mech₁.hCovRTil
  have hE : E.PosSemidef := Matrix.le_iff.mp hNoise
  have hS₂_eq : S₂ = Pᵀᵀ * S₁ * Pᵀ + E := by
    simp only [S₁, S₂, E, hS, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel
  have hPt_col : Function.Injective Pᵀ.mulVec := by
    intro x y hxy
    apply hP
    simpa only [mulVec_transpose] using hxy
  have hSandwich : Pᵀ * S₂⁻¹ * P ≤ S₁⁻¹ := by
    have hs := posDef_inv_ge_of_fullColRank hS₁ hE hPt_col
    simpa only [hS₂_eq, transpose_transpose] using hs
  let Y₁ : Matrix n n ℝ := (mech₁.S * C)ᵀ * S₁⁻¹ * (mech₁.S * C)
  let Y₂ : Matrix n n ℝ := (mech₂.S * C)ᵀ * S₂⁻¹ * (mech₂.S * C)
  have hY₂_eq : Y₂ = (mech₁.S * C)ᵀ * (Pᵀ * S₂⁻¹ * P) * (mech₁.S * C) := by
    simp only [Y₂, hS, transpose_mul, Matrix.mul_assoc]
  have hY_le : Y₂ ≤ Y₁ := by
    rw [hY₂_eq]
    exact PosSemidef.mul_conj_le hSandwich (mech₁.S * C)
  have hHtilde_le : subsysGramMatrix mech₂ C covV T ≤ subsysGramMatrix mech₁ C covV T := by
    rw [Matrix.le_iff, subsysGramMatrix_eq_kronecker mech₁ C hCovV T,
      subsysGramMatrix_eq_kronecker mech₂ C hCovV T, ← one_kronecker_sub]
    exact posSemidef_one_kronecker_priv (Matrix.le_iff.mp hY_le)
  have hHartwig :
      subsysGramMatrix mech₂ C covV T * (subsysGramMatrix mech₁ C covV T).pinv *
          subsysGramMatrix mech₂ C covV T ≤
        subsysGramMatrix mech₂ C covV T :=
    hartwig_pinv_le (subsysGramMatrix_posSemidef mech₂ C hCovV T) hHtilde_le
  let Htilde₂ := subsysGramMatrix mech₂ C covV T
  have hHtilde₂Symm : Htilde₂.IsSymm := subsysGramMatrix_isSymm mech₂ C hCovV T
  have hPinv₂Symm : Htilde₂.pinvᵀ = Htilde₂.pinv := pinv_transpose_of_isSymm hHtilde₂Symm
  have hcomm₂ : Htilde₂.pinv * Htilde₂ = Htilde₂ * Htilde₂.pinv :=
    pinv_mul_self_comm_of_isSymm hHtilde₂Symm
  have hconj := PosSemidef.mul_conj_le hHartwig Htilde₂.pinv
  have hleft :
      Htilde₂.pinvᵀ *
          (Htilde₂ * (subsysGramMatrix mech₁ C covV T).pinv * Htilde₂) * Htilde₂.pinv =
        subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
          subsysEstProj mech₂ C covV T := by
    calc Htilde₂.pinvᵀ *
            (Htilde₂ * (subsysGramMatrix mech₁ C covV T).pinv * Htilde₂) * Htilde₂.pinv
        = (Htilde₂.pinv * Htilde₂) * (subsysGramMatrix mech₁ C covV T).pinv *
            (Htilde₂ * Htilde₂.pinv) := by
              rw [hPinv₂Symm]
              simp only [Matrix.mul_assoc]
      _ = subsysEstProj mech₂ C covV T * subsysEstErrorCov mech₁ C covV T *
            subsysEstProj mech₂ C covV T := by
              rw [← hcomm₂]
              rfl
  have hright : Htilde₂.pinvᵀ * Htilde₂ * Htilde₂.pinv = subsysEstErrorCov mech₂ C covV T := by
    rw [hPinv₂Symm, pinv_mul_self_mul_pinv]
    rfl
  rwa [hleft, hright] at hconj

/-- **Post-processing increases privacy (`main.tex:1099-1115`)**: if $\mathcal{M}_i^{(2)}$
further compresses and adds independent noise to $\mathcal{M}_i^{(1)}$ via
$S_i^{(2)} = S S_i^{(1)}$ (with $S$ full row rank) and
$\Sigma_{\tilde{r}_i}^{(2)} = S \Sigma_{\tilde{r}_i}^{(1)} S^T + \Sigma_{n_i}$ with
$\Sigma_{n_i} \ge 0$, then $\mathcal{M}_i^{(2)}$ is more private than $\mathcal{M}_i^{(1)}$. -/
theorem morePrivate_postProcess {n p m₁ m₂ : Type*}
    [Fintype n] [Fintype p] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {mech₂ : PrivacyMechanism p m₂} {mech₁ : PrivacyMechanism p m₁}
    {C : Matrix p n ℝ} {covV : Matrix p p ℝ} (hCovV : covV.PosDef) (T : ℕ)
    {S : Matrix m₂ m₁ ℝ} (hS_inj : Function.Injective S.vecMul) (hS : mech₂.S = S * mech₁.S)
    {covN : Matrix m₂ m₂ ℝ} (hCovN : covN.PosSemidef)
    (hCovR : mech₂.covRTil = S * mech₁.covRTil * Sᵀ + covN) :
    MorePrivate mech₂ mech₁ C covV T := by
  have hNoise : S * mech₁.covRTil * Sᵀ ≤ mech₂.covRTil := by
    rw [Matrix.le_iff, hCovR, add_sub_cancel_left]
    exact hCovN
  exact morePrivate_of_factor_and_noise_le hCovV T hS_inj hS hNoise

end Papers.arxiv_2006_13416

end
