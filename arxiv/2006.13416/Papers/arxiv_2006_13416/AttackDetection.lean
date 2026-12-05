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
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaQuantile
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import PaperLib.LinearAlgebra.Matrix.KroneckerPinv
import PaperLib.Statistics.Whitening.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

/-!
# Local Attack Detection and Statistical Hypothesis Testing

Formalization of Sections 3.2 and 3.3 of Katewa, Anguluri, and Pasqualetti
(`arXiv:2006.13416v1`):

- **ML interconnection estimation & null-space elimination (Eqs. (11), (14))**:
  shared observation matrix `sharedObsMatrix`, weighted Gram matrix
  `sharedGramMatrix`, affine family of maximum-likelihood interconnection estimates
  `mlInterconnectionEst` (`mlInterconnectionEst_isMin`, `mlInterconnectionEst_minimizer_iff`),
  left null-space elimination predicate `IsEliminationMatrix`, and constructive existence
  `exists_eliminationMatrix`.
- **Processed measurements & noise law (Eqs. (15), (16))**: processed
  residual `processedMeas`, exact attack-plus-noise decompositions
  `processedMeas_eq_attack_add_noise` and `processedMeas_eq_state_attack_add_noise`, covariance
  `processedNoiseCov` (`processedNoiseCov_posDef`), and Gaussian pushforward law
  `processedNoise_gaussian_law`.
- **Undetectable attack condition & 2-subsystem example (Lemma 3.1, Eq. (17))**:
  Kronecker projector factorization `sharedGram_proj_eq`, complete attack elimination criterion
  `undetectable_attack_of_range_le`, and concrete two-subsystem verification
  (`twoSubsys_case1_undetectable`, `twoSubsys_case2_detectable`).
- **GLRT, test statistic simplification, distribution & power monotonicity
  (Eq. (20), Lemmas 3.2, 3.3, 3.4, Remark 3)**:
  GLRT statistic `glrtStat`, WLS difference identity `glrtStat_eq_wls_diff`, Cholesky and
  orthonormal projector simplifications (`test_stat_simpl_factor`, `test_stat_simpl_orthonormal`,
  `exists_orthonormalBasis_proj`), central and noncentral $\chi^2$ laws under $H_0$ and $H_1$
  (`glrtStat_law_H0`, `glrtStat_law_H1`), and monotonicity of detection probability `detProb`
  in degrees of freedom $q$ and SNR $\lambda$ (`detProb_antitone_dof`, `detProb_strictAnti_dof`,
  `detProb_mono_snr`, `simple_lrt_detProb_mono_snr`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory TauCeti.Probability
open scoped Kronecker NNReal

/-! ### 1. ML Interconnection Estimation and Null-Space Elimination -/

section MeasurementProcessing

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]

/-- Shared observation matrix $H = I_T \otimes (S_{-1} C_{-1})$ relating time-aggregated
interconnection states $x$ to received measurements $y_R = H x + v_R$. -/
@[expose] def sharedObsMatrix
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ) :
    Matrix (Fin T × ((j : I) × m j)) (Fin T × ((j : I) × n j)) ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C)

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)] in
/-- Definitional equation for `sharedObsMatrix`. -/
theorem sharedObsMatrix_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ) :
    sharedObsMatrix mech C T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C) :=
  rfl

/-- Weighted Gram matrix $\tilde{H} = H^T \Sigma_{v_R}^{-1} H$ of the shared measurement model. -/
@[expose] noncomputable def sharedGramMatrix
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix (Fin T × ((j : I) × n j)) (Fin T × ((j : I) × n j)) ℝ :=
  let H := sharedObsMatrix mech C T
  Hᵀ * (sharedNoiseCov mech covV T)⁻¹ * H

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `sharedGramMatrix`. -/
theorem sharedGramMatrix_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    sharedGramMatrix mech C covV T =
      (sharedObsMatrix mech C T)ᵀ * (sharedNoiseCov mech covV T)⁻¹ * sharedObsMatrix mech C T :=
  rfl

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] in
private lemma sharedGramMatrix_posSemidef [∀ j, Finite (n j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (sharedGramMatrix mech C covV T).PosSemidef := by
  let instFintype : ∀ j, Fintype (n j) := fun j ↦ Fintype.ofFinite (n j)
  have hSigma : (sharedNoiseCov mech covV T).PosDef := sharedNoiseCov_posDef mech hCovV T
  rw [sharedGramMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hSigma.inv.posSemidef.conjTranspose_mul_mul_same (sharedObsMatrix mech C T)

/-- Maximum-likelihood estimate $\hat{x}(d) = \tilde{H}^+ H^T \Sigma_{v_R}^{-1} y_R +
(I - \tilde{H}^+ \tilde{H}) d$ of the unknown interconnection signal $x$ parameterized by
$d \in \mathbb{R}^{T n_{-1}}$ (Eq. (11)). -/
@[expose] noncomputable def mlInterconnectionEst
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d : Fin T × ((j : I) × n j) → ℝ) :
    Fin T × ((j : I) × n j) → ℝ :=
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  (Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR +
    (1 - Htilde.pinv * Htilde) *ᵥ d

/-- Definitional equation for `mlInterconnectionEst`. -/
theorem mlInterconnectionEst_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d : Fin T × ((j : I) × n j) → ℝ) :
    mlInterconnectionEst mech C covV T yR d =
      ((sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
          (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR +
        (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T) *ᵥ d :=
  rfl

/-- Every `mlInterconnectionEst mech C covV T yR d` is a global minimizer of the shared
measurement weighted least-squares objective (Eq. (11)). -/
theorem mlInterconnectionEst_isMin
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d x : Fin T × ((j : I) × n j) → ℝ) :
    wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR
        (mlInterconnectionEst mech C covV T yR d) ≤
      wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR x := by
  have hSigma := sharedNoiseCov_posDef mech hCovV T
  have h0 := wls_opt_cost (sharedObsMatrix mech C T) hSigma yR 0
  have hd := wls_opt_cost (sharedObsMatrix mech C T) hSigma yR d
  simp only [mulVec_zero, add_zero] at h0
  rw [mlInterconnectionEst_def, sharedGramMatrix_def, hd, ← h0]
  exact wls_isMin (sharedObsMatrix mech C T) hSigma yR x

/-- Full characterization of ML interconnection estimators as the affine null-space family
`mlInterconnectionEst mech C covV T yR d` (Eq. (11)). -/
theorem mlInterconnectionEst_minimizer_iff
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (x : Fin T × ((j : I) × n j) → ℝ) :
    wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR x ≤
        wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR
          (mlInterconnectionEst mech C covV T yR 0) ↔
      ∃ d, x = mlInterconnectionEst mech C covV T yR d := by
  have hSigma := sharedNoiseCov_posDef mech hCovV T
  have hzero : mlInterconnectionEst mech C covV T yR 0 =
      ((sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
        (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR := by
    simp [mlInterconnectionEst_def]
  rw [hzero]
  simpa only [mlInterconnectionEst_def, sharedGramMatrix_def] using
    wls_minimizer_iff (sharedObsMatrix mech C T) hSigma yR x

/-- Left null-space elimination matrix $M$ satisfying full column rank and
$M^T F_x (I - \tilde{H}^+ \tilde{H}) = 0$ (Eq. (14)). -/
@[expose] def IsEliminationMatrix {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Prop :=
  Function.Injective M.mulVec ∧
    Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
      (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0

/-- Definitional equation for `IsEliminationMatrix`. -/
theorem isEliminationMatrix_def {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    IsEliminationMatrix sys mech C covV T M ↔
      Function.Injective M.mulVec ∧
        Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0 :=
  Iff.rfl

/-- Logical equivalence characterization of `IsEliminationMatrix`. -/
@[simp]
theorem isEliminationMatrix_iff {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ} :
    IsEliminationMatrix sys mech C covV T M ↔
      Function.Injective M.mulVec ∧
        Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0 :=
  Iff.rfl

private lemma exists_orthonormal_leftNull {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) :
    ∃ (q : ℕ) (M : Matrix α (Fin q) ℝ),
      Mᵀ * M = 1 ∧ Function.Injective M.mulVec ∧ Mᵀ * A = 0 := by
  classical
  let instFintype := Fintype.ofFinite β
  let S : Matrix α α ℝ := A * Aᵀ
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [S, transpose_mul]
  let U : Matrix α α ℝ := (hS.eigenvectorUnitary : Matrix α α ℝ)
  let d : α → ℝ := hS.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).1
  have hspec : S = U * diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hS_col : ∀ i : α, S *ᵥ (U.col i) = d i • U.col i := by
    intro i
    have hUti : Uᵀ *ᵥ (U.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix α α ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji; simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc S *ᵥ (U.col i)
        = (U * diagonal d) *ᵥ (Uᵀ *ᵥ (U.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U.col i := by
            ext r; simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  have hA_col : ∀ i : α, d i = 0 → Aᵀ *ᵥ (U.col i) = 0 := by
    intro i hdi
    have hdot : (Aᵀ *ᵥ U.col i) ⬝ᵥ (Aᵀ *ᵥ U.col i) = 0 := by
      calc (Aᵀ *ᵥ U.col i) ⬝ᵥ (Aᵀ *ᵥ U.col i)
          = ((U.col i) ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ U.col i) := by rw [mulVec_transpose]
        _ = (U.col i) ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ U.col i)) :=
              (dotProduct_mulVec (U.col i) A (Aᵀ *ᵥ U.col i)).symm
        _ = (U.col i) ⬝ᵥ (S *ᵥ U.col i) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hS_col i, hdi, zero_smul, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  let Z := {i : α // d i = 0}
  let e : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let M : Matrix α (Fin (Fintype.card Z)) ℝ := U.submatrix id (fun r ↦ (e r).1)
  have hMtM : Mᵀ * M = 1 := by
    ext r s
    have h := congrArg (fun X : Matrix α α ℝ ↦ X (e r).1 (e s).1) hUtU
    by_cases hrs : r = s
    · subst hrs; simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hrs' : (e r).1 ≠ (e s).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hrs)
      simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, hrs, hrs'] using h
  have hMinj : Function.Injective M.mulVec := by
    intro x y hxy
    calc x = (Mᵀ * M) *ᵥ x := by rw [hMtM, one_mulVec]
      _ = Mᵀ *ᵥ (M *ᵥ x) := (mulVec_mulVec x Mᵀ M).symm
      _ = Mᵀ *ᵥ (M *ᵥ y) := by rw [hxy]
      _ = (Mᵀ * M) *ᵥ y := mulVec_mulVec y Mᵀ M
      _ = y := by rw [hMtM, one_mulVec]
  have hMA : Mᵀ * A = 0 := by
    ext r j
    have h0 := congrFun (hA_col (e r).1 (e r).2) j
    simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, col_apply, mulVec, dotProduct,
      mul_comm] using h0
  exact ⟨Fintype.card Z, M, hMtM, hMinj, hMA⟩

/-- Constructive existence of an orthonormal elimination matrix `M` satisfying
`IsEliminationMatrix sys mech C covV T M` (Eq. (14)). -/
theorem exists_eliminationMatrix
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    ∃ (q : ℕ) (M : Matrix (Fin T × p₁) (Fin q) ℝ),
      Mᵀ * M = 1 ∧ IsEliminationMatrix sys mech C covV T M := by
  obtain ⟨q, M, hMtM, hMinj, hMA⟩ := exists_orthonormal_leftNull
    (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
      (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T))
  exact ⟨q, M, hMtM, hMinj, hMA⟩

/-! ### 2. Processed Measurements and Effective Noise Law -/

/-- Processed local measurements $z = M^T (y_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} y_R)$
(Eq. (15)). -/
@[expose] noncomputable def processedMeas {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (yL : Fin T × p₁ → ℝ)
    (yR : Fin T × ((j : I) × m j) → ℝ) : k → ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  Mᵀ *ᵥ (yL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `processedMeas`. -/
theorem processedMeas_def {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (yL : Fin T × p₁ → ℝ)
    (yR : Fin T × ((j : I) × m j) → ℝ) :
    processedMeas sys mech C covV T M yL yR =
      Mᵀ *ᵥ (yL - (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
        (sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
        (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR) :=
  rfl

/-- Covariance matrix $\Sigma_{v_P} = M^T \Sigma_{v_L} M + M^T F_x \tilde{H}^+ F_x^T M$ of
the effective processed noise $v_P = M^T (v_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} v_R)$
(Eq. (16)). -/
@[expose] noncomputable def processedNoiseCov {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Matrix k k ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let Htilde := sharedGramMatrix mech C covV T
  Mᵀ * localNoiseCov sys T * M + Mᵀ * Fx * Htilde.pinv * Fxᵀ * M

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `processedNoiseCov`. -/
theorem processedNoiseCov_def {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    processedNoiseCov sys mech C covV T M =
      Mᵀ * localNoiseCov sys T * M +
        Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (sharedGramMatrix mech C covV T).pinv *
          (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M :=
  rfl

/-- Exact elimination of the unknown interconnection signal $x$ in the processed measurements:
$z = M^T F_{\tilde{a}} \tilde{a} + v_P$ (Eq. (15)). -/
theorem processedMeas_eq_attack_add_noise {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (x : Fin T × ((j : I) × n j) → ℝ)
    (aTil : Fin T × r₁ → ℝ)
    (vL : Fin T × p₁ → ℝ)
    (vR : Fin T × ((j : I) × m j) → ℝ) :
    let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
    let FaTil := impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁
    let H := sharedObsMatrix mech C T
    let Htilde := sharedGramMatrix mech C covV T
    processedMeas sys mech C covV T M (Fx *ᵥ x + FaTil *ᵥ aTil + vL) (H *ᵥ x + vR) =
      (Mᵀ * FaTil) *ᵥ aTil +
        Mᵀ *ᵥ (vL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ vR) := by
  intro Fx FaTil H Htilde
  let K := Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  have hKH : K * H = Fx * (Htilde.pinv * Htilde) := by
    simp only [K, H, Htilde, sharedGramMatrix_def, Matrix.mul_assoc]
  have hdiff : (Fx *ᵥ x + FaTil *ᵥ aTil + vL) - K *ᵥ (H *ᵥ x + vR) =
      (Fx * (1 - Htilde.pinv * Htilde)) *ᵥ x + FaTil *ᵥ aTil + (vL - K *ᵥ vR) := by
    rw [mulVec_add, mulVec_mulVec, hKH, Matrix.mul_sub, Matrix.mul_one, sub_mulVec]
    abel
  rw [processedMeas_def]
  change Mᵀ *ᵥ ((Fx *ᵥ x + FaTil *ᵥ aTil + vL) - K *ᵥ (H *ᵥ x + vR)) = _
  rw [hdiff, mulVec_add, mulVec_add, mulVec_mulVec, hM.2, zero_mulVec, zero_add, mulVec_mulVec]

/-- State-attack parameterization $z = M^T F_a a + v_P$ with $F_a = F(I)$ (`main.tex:689-691`). -/
theorem processedMeas_eq_state_attack_add_noise {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (x : Fin T × ((j : I) × n j) → ℝ)
    (a : Fin T × n₁ → ℝ)
    (vL : Fin T × p₁ → ℝ)
    (vR : Fin T × ((j : I) × m j) → ℝ) :
    let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
    let Fa := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let H := sharedObsMatrix mech C T
    let Htilde := sharedGramMatrix mech C covV T
    processedMeas sys mech C covV T M (Fx *ᵥ x + Fa *ᵥ a + vL) (H *ᵥ x + vR) =
      (Mᵀ * Fa) *ᵥ a +
        Mᵀ *ᵥ (vL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ vR) := by
  intro Fx Fa H Htilde
  let K := Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  have hKH : K * H = Fx * (Htilde.pinv * Htilde) := by
    simp only [K, H, Htilde, sharedGramMatrix_def, Matrix.mul_assoc]
  have hdiff : (Fx *ᵥ x + Fa *ᵥ a + vL) - K *ᵥ (H *ᵥ x + vR) =
      (Fx * (1 - Htilde.pinv * Htilde)) *ᵥ x + Fa *ᵥ a + (vL - K *ᵥ vR) := by
    rw [mulVec_add, mulVec_mulVec, hKH, Matrix.mul_sub, Matrix.mul_one, sub_mulVec]
    abel
  rw [processedMeas_def]
  change Mᵀ *ᵥ ((Fx *ᵥ x + Fa *ᵥ a + vL) - K *ᵥ (H *ᵥ x + vR)) = _
  rw [hdiff, mulVec_add, mulVec_add, mulVec_mulVec, hM.2, zero_mulVec, zero_add, mulVec_mulVec]

/-- Positive definiteness of the processed noise covariance $\Sigma_{v_P} > 0$ (Eq. (16)).
-/
theorem processedNoiseCov_posDef {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M) :
    (processedNoiseCov sys mech C covV T M).PosDef := by
  rw [processedNoiseCov_def]
  have h1 : (Mᵀ * localNoiseCov sys T * M).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (localNoiseCov_posDef sys T).conjTranspose_mul_mul_same hM.1
  have hHtilde_pinv : (sharedGramMatrix mech C covV T).pinv.PosSemidef :=
    (sharedGramMatrix_posSemidef mech C hCovV T).pinv
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  have h2 : (Mᵀ * Fx * (sharedGramMatrix mech C covV T).pinv * Fxᵀ * M).PosSemidef := by
    have hconj := hHtilde_pinv.conjTranspose_mul_mul_same (Fxᵀ * M)
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc] using hconj
  exact h1.add_posSemidef h2

/-- Joint covariance matrix of the independent local and shared effective noise vectors
$(v_L, v_R)$. -/
@[expose] noncomputable def processedJointNoiseCov
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j)))
      ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  Matrix.fromBlocks (localNoiseCov sys T) 0 0 (sharedNoiseCov mech covV T)

/-- Linear map $[M^T \;\; -M^T F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1}]$ sending $(v_L, v_R)$ to
the processed noise $v_P = M^T (v_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} v_R)$. -/
@[expose] noncomputable def processedNoiseMap {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    Matrix k ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  let K := Mᵀ * Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  Matrix.of fun r c ↦ match c with
    | Sum.inl i => Mᵀ r i
    | Sum.inr j => -K r j

private lemma posSemidef_fromBlocks_diag_local {α β : Type*} [Finite α] [Finite β]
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

omit [∀ j, DecidableEq (n j)] in
/-- Gaussian distribution $v_P \sim \mathcal{N}(0, \Sigma_{v_P})$ of the processed noise
(Eqs. (15), (16)). -/
theorem processedNoise_gaussian_law [DecidableEq p₁] {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    (multivariateGaussian 0 (processedJointNoiseCov sys mech covV T)).map
        (fun z ↦ (processedNoiseMap sys mech C covV T M).toEuclideanLin z) =
      multivariateGaussian 0 (processedNoiseCov sys mech C covV T M) := by
  have hSigmaR : (sharedNoiseCov mech covV T).PosDef := sharedNoiseCov_posDef mech hCovV T
  have hcov_psd : (processedJointNoiseCov sys mech covV T).PosSemidef :=
    posSemidef_fromBlocks_diag_local (localNoiseCov_posDef sys T).posSemidef hSigmaR.posSemidef
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j)))) hcov_psd
    (processedNoiseMap sys mech C covV T M) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap]
  congr 1
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let SigmaR := sharedNoiseCov mech covV T
  let Htilde := sharedGramMatrix mech C covV T
  let K := Mᵀ * Fx * Htilde.pinv * Hᵀ * SigmaR⁻¹
  have hSigmaRDet : IsUnit SigmaR.det := isUnit_iff_ne_zero.mpr hSigmaR.det_pos.ne'
  have hSigmaRInvMul : SigmaR⁻¹ * SigmaR = 1 := SigmaR.nonsing_inv_mul hSigmaRDet
  have hSigmaRInvSymm : (SigmaR⁻¹)ᵀ = SigmaR⁻¹ := hSigmaR.inv.isHermitian.eq
  have hHtildePinvSymm : Htilde.pinvᵀ = Htilde.pinv :=
    (sharedGramMatrix_posSemidef mech C hCovV T).pinv.isHermitian.eq
  have hKSigmaRKt : K * SigmaR * Kᵀ = Mᵀ * Fx * Htilde.pinv * Fxᵀ * M := by
    have hKt : Kᵀ = SigmaR⁻¹ * H * Htilde.pinv * Fxᵀ * M := by
      simp only [K, transpose_mul, transpose_transpose, hSigmaRInvSymm, hHtildePinvSymm,
        Matrix.mul_assoc]
    calc K * SigmaR * Kᵀ
        = Mᵀ * Fx * Htilde.pinv * Hᵀ * (SigmaR⁻¹ * SigmaR) * SigmaR⁻¹ * H *
            Htilde.pinv * Fxᵀ * M := by
              rw [hKt]
              simp only [K, Matrix.mul_assoc]
      _ = Mᵀ * Fx * (Htilde.pinv * (Hᵀ * SigmaR⁻¹ * H) * Htilde.pinv) * Fxᵀ * M := by
            simp only [hSigmaRInvMul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Mᵀ * Fx * Htilde.pinv * Fxᵀ * M := by
            change Mᵀ * Fx * (Htilde.pinv * Htilde * Htilde.pinv) * Fxᵀ * M = _
            rw [pinv_mul_self_mul_pinv]
  rw [processedNoiseCov_def]
  change processedNoiseMap sys mech C covV T M *
      Matrix.fromBlocks (localNoiseCov sys T) 0 0 SigmaR *
      (processedNoiseMap sys mech C covV T M)ᵀ =
    Mᵀ * localNoiseCov sys T * M + Mᵀ * Fx * Htilde.pinv * Fxᵀ * M
  rw [← hKSigmaRKt]
  have hmap_eq : processedNoiseMap sys mech C covV T M =
      Matrix.of fun r c ↦ match c with
        | Sum.inl i => Mᵀ r i
        | Sum.inr j => -K r j := rfl
  rw [hmap_eq]
  generalize K = K'
  ext r₁' r₂'
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  simp only [Finset.sum_neg_distrib, neg_mul, mul_neg, neg_neg]

/-! ### 3. Undetectable Attack Condition (Lemma 3.1, Eq. (17)) -/

omit [∀ j, DecidableEq (n j)] in
/-- Kronecker factorization $\tilde{H}^+ \tilde{H} = I_T \otimes (S_{-1} C_{-1})^+ (S_{-1} C_{-1})$
of the estimable interconnection subspace projector (`main.tex:635`). -/
theorem sharedGram_proj_eq
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        ((aggSelectionMatrix mech * aggOutputMatrix C).pinv *
          (aggSelectionMatrix mech * aggOutputMatrix C)) := by
  classical
  have hproj := (pinv_mul_self_of_posDef_gram (sharedObsMatrix mech C T)
    (sharedNoiseCov_posDef mech hCovV T)).1
  rw [sharedGramMatrix_def, hproj, sharedObsMatrix_def, Matrix.pinv_kronecker, Matrix.pinv_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Undetectable Attack Lemma (Lemma 3.1, Eq. (17), `main.tex:622-649`)**: if
$\mathrm{Im}(B_1^a) \subseteq \mathrm{Im}(B_1 [I - (S_{-1} C_{-1})^+ (S_{-1} C_{-1})])$, then
$M^T F_{\tilde{a}} = 0$, so every attack input is completely eliminated by the null-space
projection. -/
theorem undetectable_attack_of_range_le {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (hrange : LinearMap.range sys.Ba₁.mulVecLin ≤
      LinearMap.range (sys.B₁ *
        (1 - (aggSelectionMatrix mech * aggOutputMatrix C).pinv *
          (aggSelectionMatrix mech * aggOutputMatrix C))).mulVecLin) :
    Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁ = 0 := by
  classical
  let Z := (aggSelectionMatrix mech * aggOutputMatrix C).pinv *
    (aggSelectionMatrix mech * aggOutputMatrix C)
  have h1sub :
      (1 : Matrix (Fin T × ((j : I) × n j)) (Fin T × ((j : I) × n j)) ℝ) -
        (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (1 - Z) := by
    rw [sharedGram_proj_eq mech C hCovV T]
    ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases ht : t₁ = t₂
    · subst ht
      by_cases hi : i₁ = i₂
      · subst hi; simp [Z]
      · simp [Z, hi]
    · simp [ht]
  have hElim :
      Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (sys.B₁ * (1 - Z)))) = 0 := by
    have h := hM.2
    rw [impulseToeplitz_eq_mul_kronecker (Z := sys.B₁), h1sub, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
    exact h
  have hcol : ∀ r : r₁, ∃ v : ((j : I) × n j) → ℝ,
      (sys.B₁ * (1 - Z)) *ᵥ v = sys.Ba₁.col r := by
    intro r
    have hmem : sys.Ba₁.col r ∈ LinearMap.range sys.Ba₁.mulVecLin := by
      refine ⟨Pi.single r 1, ?_⟩
      ext i
      simp [mulVec, dotProduct, col_apply, Pi.single_apply]
    obtain ⟨v, hv⟩ := hrange hmem
    exact ⟨v, hv⟩
  choose Pcol hPcol using hcol
  let P : Matrix ((j : I) × n j) r₁ ℝ := Matrix.of fun i r ↦ Pcol r i
  have hBP : (sys.B₁ * (1 - Z)) * P = sys.Ba₁ := by
    ext i r
    have h := congrFun (hPcol r) i
    simpa [P, Matrix.mul_apply, mulVec, dotProduct, col_apply] using h
  rw [impulseToeplitz_eq_mul_kronecker (Z := sys.Ba₁)]
  calc Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.Ba₁))
      = Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
          (((1 : Matrix (Fin T) (Fin T) ℝ) * (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
            ((sys.B₁ * (1 - Z)) * P))) := by
              rw [hBP, Matrix.mul_one]
    _ = (Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (sys.B₁ * (1 - Z))))) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ P) := by
            rw [Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hElim, Matrix.zero_mul]

end MeasurementProcessing

/-! ### 4. Two-Subsystem Example (`main.tex:669-680`) -/

/-- Three-state subsystem $1$ coupled to a two-state subsystem $2$ (`main.tex:669-675`). -/
noncomputable def twoSubsysDyn :
    SubsystemDynamics (Fin 3) ((_ : Fin 1) × Fin 2) (Fin 3) (Fin 1) where
  A₁ := !![(1 : ℝ), 0, -1; 0, 1, -1; 1, 1, 1]
  B₁ := Matrix.of fun (i : Fin 3) (jk : (_ : Fin 1) × Fin 2) ↦
    (!![(1 : ℝ), 0; 0, 1; 0, 0]) i jk.2
  C₁ := 1
  Ba₁ := !![(1 : ℝ); 0; 0]
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

/-- Case (i) privacy mechanism $S_2 = [0 \;\; 1]$ sharing only the second state of Subsystem $2$
(`main.tex:676-677`). -/
noncomputable def twoSubsysMechCase1 : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(0 : ℝ), 1]
  covRTil := 1
  hS := by
    intro v w hvw
    have h1 := congr_fun hvw 1
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at h1
    ext i
    rw [Subsingleton.elim i 0]
    exact h1
  hCovRTil := Matrix.PosSemidef.one

/-- Case (i) elimination matrix $M = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{bmatrix}^T$
(`main.tex:677`). -/
def twoSubsysElimCase1 : Matrix (Fin 1 × Fin 3) (Fin 2) ℝ :=
  Matrix.of fun (ti : Fin 1 × Fin 3) (j : Fin 2) ↦
    (!![(0 : ℝ), 0; 1, 0; 0, 1]) ti.2 j

/-- Case (ii) privacy mechanism $S_2 = [1 \;\; 0]$ sharing the first state of Subsystem $2$
(`main.tex:678-679`). -/
noncomputable def twoSubsysMechCase2 : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(1 : ℝ), 0]
  covRTil := 1
  hS := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Fin.isValue, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  hCovRTil := Matrix.PosSemidef.one

/-- Case (ii) elimination matrix $M = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \end{bmatrix}^T$
(`main.tex:679`). -/
def twoSubsysElimCase2 : Matrix (Fin 1 × Fin 3) (Fin 2) ℝ :=
  Matrix.of fun (ti : Fin 1 × Fin 3) (j : Fin 2) ↦
    (!![(1 : ℝ), 0; 0, 0; 0, 1]) ti.2 j

private lemma twoSubsysElimCase1_apply (t : Fin 1) (i : Fin 3) (j : Fin 2) :
    twoSubsysElimCase1 (t, i) j = (!![(0 : ℝ), 0; 1, 0; 0, 1]) i j :=
  rfl

private lemma twoSubsysElimCase2_apply (t : Fin 1) (i : Fin 3) (j : Fin 2) :
    twoSubsysElimCase2 (t, i) j = (!![(1 : ℝ), 0; 0, 0; 0, 1]) i j :=
  rfl

private lemma twoSubsys_pinv_case1 :
    (aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase1) *
      aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))).pinv =
    Matrix.of fun (jk : (_ : Fin 1) × Fin 2) (jm : (_ : Fin 1) × Fin 1) ↦
      (!![(0 : ℝ); 1]) jk.2 jm.2 := by
  let A := aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase1) *
    aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let G : Matrix ((_ : Fin 1) × Fin 2) ((_ : Fin 1) × Fin 1) ℝ :=
    Matrix.of fun jk jm ↦ (!![(0 : ℝ); 1]) jk.2 jm.2
  refine (IsMoorePenroseInverse.eq_pinv (A := A) (G := G) ?_).symm
  have hAG : A * G = 1 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁; fin_cases r₂; dsimp only
    simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
      blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of fun (jk₁ jk₂ : (_ : Fin 1) × Fin 2) ↦
      (!![(0 : ℝ), 0; 0, 1]) jk₁.2 jk₂.2 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only
      suffices hcard :
          {x ∈ ({0} : Finset (Fin 1)).sigma (fun _ ↦ ({0} : Finset (Fin 1))) | x.fst = 0}.card =
            1 by
        simpa [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
          blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one] using hcard
      decide
  have hHermGA : (G * A).IsHermitian := by
    refine IsHermitian.ext fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ ↦ ?_
    rw [hGA]
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂ <;>
      (dsimp only; simp [Fin.zero_eta, Fin.mk_one])
  refine ⟨?_, ?_, hAG.symm ▸ isHermitian_one, hHermGA⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]

private lemma twoSubsys_pinv_case2 :
    (aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase2) *
      aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))).pinv =
    Matrix.of fun (jk : (_ : Fin 1) × Fin 2) (jm : (_ : Fin 1) × Fin 1) ↦
      (!![(1 : ℝ); 0]) jk.2 jm.2 := by
  let A := aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase2) *
    aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let G : Matrix ((_ : Fin 1) × Fin 2) ((_ : Fin 1) × Fin 1) ℝ :=
    Matrix.of fun jk jm ↦ (!![(1 : ℝ); 0]) jk.2 jm.2
  refine (IsMoorePenroseInverse.eq_pinv (A := A) (G := G) ?_).symm
  have hAG : A * G = 1 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁; fin_cases r₂; dsimp only
    simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
      blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of fun (jk₁ jk₂ : (_ : Fin 1) × Fin 2) ↦
      (!![(1 : ℝ), 0; 0, 0]) jk₁.2 jk₂.2 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂
    · dsimp only
      suffices hcard :
          {x ∈ ({0} : Finset (Fin 1)).sigma (fun _ ↦ ({0} : Finset (Fin 1))) | x.fst = 0}.card =
            1 by
        simpa [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
          blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta] using hcard
      decide
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta]
  have hHermGA : (G * A).IsHermitian := by
    refine IsHermitian.ext fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ ↦ ?_
    rw [hGA]
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂ <;>
      (dsimp only; simp [Fin.zero_eta, Fin.mk_one])
  refine ⟨?_, ?_, hAG.symm ▸ isHermitian_one, hHermGA⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]

/-- Verification of Case (i) of the two-subsystem example (`main.tex:676-677`):
`twoSubsysElimCase1` is a valid elimination matrix for $S_2 = [0 \;\; 1]$ and completely
annihilates the attack response $M^T F_{\tilde{a}} = 0$. -/
theorem twoSubsys_case1_undetectable :
    IsEliminationMatrix twoSubsysDyn
        (fun _ : Fin 1 ↦ twoSubsysMechCase1)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        twoSubsysElimCase1 ∧
      twoSubsysElimCase1ᵀ *
        impulseToeplitz 1 twoSubsysDyn.C₁ twoSubsysDyn.A₁ twoSubsysDyn.Ba₁ = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v w hvw
    ext j
    fin_cases j
    · have h1 := congr_fun hvw (0, 1)
      simpa [twoSubsysElimCase1, mulVec, dotProduct, Fin.sum_univ_two] using h1
    · have h2 := congr_fun hvw (0, 2)
      simpa [twoSubsysElimCase1, mulVec, dotProduct, Fin.sum_univ_two] using h2
  · rw [sharedGram_proj_eq _ _ (fun _ ↦ Matrix.PosDef.one) 1, twoSubsys_pinv_case1]
    ext j ⟨t, ⟨k, r⟩⟩
    fin_cases j <;> fin_cases t <;> fin_cases k <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase1_apply, twoSubsysDyn, aggSelectionMatrix_def,
        aggOutputMatrix_def, twoSubsysMechCase1, blockDiagonal'_apply, Matrix.one_apply,
        cast_eq, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one])
  · ext j ⟨t, r⟩
    fin_cases j <;> fin_cases t <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase1_apply, twoSubsysDyn, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one])

/-- Verification of Case (ii) of the two-subsystem example (`main.tex:678-679`):
`twoSubsysElimCase2` is a valid elimination matrix for $S_2 = [1 \;\; 0]$ and preserves the
attack signature ($M^T F_{\tilde{a}} \neq 0$). -/
theorem twoSubsys_case2_detectable :
    IsEliminationMatrix twoSubsysDyn
        (fun _ : Fin 1 ↦ twoSubsysMechCase2)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        twoSubsysElimCase2 ∧
      twoSubsysElimCase2ᵀ *
        impulseToeplitz 1 twoSubsysDyn.C₁ twoSubsysDyn.A₁ twoSubsysDyn.Ba₁ ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v w hvw
    ext j
    fin_cases j
    · have h0 := congr_fun hvw (0, 0)
      simpa [twoSubsysElimCase2, mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h2 := congr_fun hvw (0, 2)
      simpa [twoSubsysElimCase2, mulVec, dotProduct, Fin.sum_univ_two] using h2
  · rw [sharedGram_proj_eq _ _ (fun _ ↦ Matrix.PosDef.one) 1, twoSubsys_pinv_case2]
    ext j ⟨t, ⟨k, r⟩⟩
    fin_cases j <;> fin_cases t <;> fin_cases k <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase2_apply, twoSubsysDyn, aggSelectionMatrix_def,
        aggOutputMatrix_def, twoSubsysMechCase2, blockDiagonal'_apply, Matrix.one_apply,
        cast_eq, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one])
  · intro h0
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ ↦ X 0 (0, 0)) h0
    simp [twoSubsysElimCase2_apply, twoSubsysDyn, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] at h00

/-! ### 5. GLRT Statistic, Distribution, and Detection Power Monotonicity -/

section GlrtAndDistribution

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]

/-- Generalized likelihood ratio test (GLRT) statistic
$t(z) = z^T \Sigma_{v_P}^{-1} M^T F_a \tilde{M}^+ F_a^T M \Sigma_{v_P}^{-1} z$ (Eq. (20)). -/
@[expose] noncomputable def glrtStat {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) (z : k → ℝ) : ℝ :=
  let Fa := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let M₁ := Mᵀ * Fa
  let SigmaP := processedNoiseCov sys mech C covV T M
  let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
  z ⬝ᵥ ((SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `glrtStat`. -/
theorem glrtStat_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) (z : k → ℝ) :
    glrtStat sys mech C covV T M z =
      let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
      let SigmaP := processedNoiseCov sys mech C covV T M
      z ⬝ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) :=
  rfl

/-- Equivalence between the GLRT statistic $t(z)$ and the weighted least-squares log-likelihood
ratio difference between $H_0$ ($a = 0$) and $H_1$ (Eqs. (19), (20)). -/
theorem glrtStat_eq_wls_diff {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (z : k → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    let aHat := (Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z
    wlsObj M₁ SigmaP z 0 - wlsObj M₁ SigmaP z aHat = glrtStat sys mech C covV T M z := by
  intro M₁ SigmaP Mtilde aHat
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  have hopt := wls_opt_cost M₁ hSigmaP z 0
  simp only [mulVec_zero, add_zero] at hopt
  have h0 : wlsObj M₁ SigmaP z 0 = z ⬝ᵥ (SigmaP⁻¹ *ᵥ z) := by
    simp [wlsObj_apply]
  change wlsObj M₁ SigmaP z 0 - wlsObj M₁ SigmaP z ((Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) = _
  rw [h0, hopt, sub_mulVec, dotProduct_sub, glrtStat_def]
  ring

omit [∀ j, DecidableEq (n j)] in
/-- **Lemma 3.2 (Cholesky factorization step, `main.tex:727-737`)**: if
$\Sigma_{v_P}^{-1} = R^T R$, then
$\Sigma_{v_P}^{-1} M_1 \tilde{M}^+ M_1^T \Sigma_{v_P}^{-1} = R^T (R M_1)(R M_1)^+ R$. -/
theorem test_stat_simpl_factor {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    {R : Matrix k k ℝ}
    (hR : Rᵀ * R = (processedNoiseCov sys mech C covV T M)⁻¹) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * ((R * M₁) * (R * M₁).pinv) * R := by
  intro M₁ SigmaP Mtilde
  have hMtilde : Mtilde = (R * M₁)ᵀ * (R * M₁) := by
    calc Mtilde = M₁ᵀ * (Rᵀ * R) * M₁ := by simp only [Mtilde, SigmaP, hR]
      _ = (R * M₁)ᵀ * (R * M₁) := by simp only [transpose_mul, Matrix.mul_assoc]
  have hPinv : Mtilde.pinv = (R * M₁).pinv * (R * M₁).pinvᵀ := by
    rw [hMtilde, pinv_transpose_mul_self]
  have hProjSymm : ((R * M₁) * (R * M₁).pinv)ᵀ = (R * M₁) * (R * M₁).pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv (R * M₁)).eq
  calc SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹
      = (Rᵀ * R) * M₁ * ((R * M₁).pinv * (R * M₁).pinvᵀ) * M₁ᵀ * (Rᵀ * R) := by
          simp only [SigmaP, hR, hPinv]
    _ = Rᵀ * (((R * M₁) * (R * M₁).pinv) * ((R * M₁) * (R * M₁).pinv)ᵀ) * R := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * ((R * M₁) * (R * M₁).pinv * (R * M₁) * (R * M₁).pinv) * R := by
          rw [hProjSymm]
          simp only [Matrix.mul_assoc]
    _ = Rᵀ * ((R * M₁) * (R * M₁).pinv) * R := by
          rw [mul_pinv_mul_self]

omit [∀ j, DecidableEq (n j)] in
/-- **Lemma 3.2 (Eqs. (21), (22))**: if
$\Sigma_{v_P}^{-1} = R^T R$ and $U U^T = (R M_1)(R M_1)^+$, then
$\Sigma_{v_P}^{-1} M_1 \tilde{M}^+ M_1^T \Sigma_{v_P}^{-1} = R^T U U^T R$ and
$t(z) = \|U^T R z\|_2^2$. -/
theorem test_stat_simpl_orthonormal {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    {R : Matrix k k ℝ}
    (hR : Rᵀ * R = (processedNoiseCov sys mech C covV T M)⁻¹)
    {U : Matrix k q ℝ}
    (hU : U * Uᵀ =
      ((R * (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))) *
        (R * (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))).pinv)) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * U * Uᵀ * R ∧
      ∀ z : k → ℝ, glrtStat sys mech C covV T M z = ((Uᵀ * R) *ᵥ z) ⬝ᵥ ((Uᵀ * R) *ᵥ z) := by
  intro M₁ SigmaP Mtilde
  have hfac : SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * (U * Uᵀ) * R := by
    rw [test_stat_simpl_factor sys mech C covV T M hR, hU]
  refine ⟨by simpa only [Matrix.mul_assoc] using hfac, fun z ↦ ?_⟩
  rw [glrtStat_def]
  change z ⬝ᵥ ((SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) = _
  rw [hfac]
  calc z ⬝ᵥ ((Rᵀ * (U * Uᵀ) * R) *ᵥ z)
      = z ⬝ᵥ ((Uᵀ * R)ᵀ *ᵥ ((Uᵀ * R) *ᵥ z)) := by
          simp only [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
    _ = (z ᵥ* (Uᵀ * R)ᵀ) ⬝ᵥ ((Uᵀ * R) *ᵥ z) :=
          dotProduct_mulVec z (Uᵀ * R)ᵀ ((Uᵀ * R) *ᵥ z)
    _ = ((Uᵀ * R) *ᵥ z) ⬝ᵥ ((Uᵀ * R) *ᵥ z) := by rw [vecMul_transpose]

/-- Constructive existence of an orthonormal column basis $U \in \mathbb{R}^{k \times q}$ with
$q = \mathrm{rank}(B)$, $U^T U = I_q$, and $U U^T = B B^+$ for any rectangular real matrix $B$. -/
theorem exists_orthonormalBasis_proj {k r : Type*} [Fintype k] [Fintype r]
    (B : Matrix k r ℝ) :
    ∃ U : Matrix k (Fin B.rank) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = B * B.pinv := by
  classical
  let S : Matrix k k ℝ := B * Bᵀ
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [S, transpose_mul]
  have hS_psd : S.PosSemidef := by
    simpa only [S, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose B
  let U₀ : Matrix k k ℝ := (hS.eigenvectorUnitary : Matrix k k ℝ)
  let d : k → ℝ := hS.eigenvalues
  have hd_nonneg : ∀ i : k, 0 ≤ d i := hS_psd.eigenvalues_nonneg
  have hUtU : U₀ᵀ * U₀ = 1 := by
    simpa [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).1
  have hUUt : U₀ * U₀ᵀ = 1 := by
    simpa [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).2
  have hspec : S = U₀ * diagonal d * U₀ᵀ := by
    simpa [U₀, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hS_col : ∀ i : k, S *ᵥ (U₀.col i) = d i • U₀.col i := by
    intro i
    have hUti : U₀ᵀ *ᵥ (U₀.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix k k ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji; simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc S *ᵥ (U₀.col i)
        = (U₀ * diagonal d) *ᵥ (U₀ᵀ *ᵥ (U₀.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U₀ *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U₀ *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U₀.col i := by
            ext row; simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  have hB_zero : ∀ i : k, d i = 0 → Bᵀ *ᵥ (U₀.col i) = 0 := by
    intro i hdi
    have hdot : (Bᵀ *ᵥ U₀.col i) ⬝ᵥ (Bᵀ *ᵥ U₀.col i) = 0 := by
      calc (Bᵀ *ᵥ U₀.col i) ⬝ᵥ (Bᵀ *ᵥ U₀.col i)
          = ((U₀.col i) ᵥ* B) ⬝ᵥ (Bᵀ *ᵥ U₀.col i) := by rw [mulVec_transpose]
        _ = (U₀.col i) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ U₀.col i)) :=
              (dotProduct_mulVec (U₀.col i) B (Bᵀ *ᵥ U₀.col i)).symm
        _ = (U₀.col i) ⬝ᵥ (S *ᵥ U₀.col i) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hS_col i, hdi, zero_smul, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  let P := {i : k // 0 < d i}
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let V : Matrix k (Fin (Fintype.card P)) ℝ := U₀.submatrix id (fun s ↦ (e s).1)
  have hVtV : Vᵀ * V = 1 := by
    ext s t
    have h := congrArg (fun X : Matrix k k ℝ ↦ X (e s).1 (e t).1) hUtU
    by_cases hst : s = t
    · subst hst; simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hst' : (e s).1 ≠ (e t).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hst)
      simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply, hst, hst'] using h
  have hVVB : (V * Vᵀ) * B = B := by
    ext row colIdx
    have hrow : B row colIdx = ((U₀ * U₀ᵀ) * B) row colIdx := by rw [hUUt, Matrix.one_mul]
    have hsumV :
        ((V * Vᵀ) * B) row colIdx =
          ∑ p : P, U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx := by
      rw [← Equiv.sum_comp e (fun p : P ↦ U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx)]
      simp only [V, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, mulVec, dotProduct,
        col_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
    have hsumU :
        ((U₀ * U₀ᵀ) * B) row colIdx =
          ∑ i : k, U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by
      simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : k ↦ ¬ 0 < d i),
          U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, not_lt] at hi
      have hdi : d i = 0 := le_antisymm hi.2 (hd_nonneg i)
      rw [hB_zero i hdi, Pi.zero_apply, mul_zero]
    calc ((V * Vᵀ) * B) row colIdx
        = ∑ p : P, U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx := hsumV
      _ = ∑ i ∈ Finset.univ.filter (fun i : k ↦ 0 < d i),
            U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by
              rw [← Finset.sum_subtype (Finset.univ.filter (fun i : k ↦ 0 < d i))
                (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
                (fun i ↦ U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx)]
      _ = (∑ i ∈ Finset.univ.filter (fun i : k ↦ 0 < d i), U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx) +
            ∑ i ∈ Finset.univ.filter (fun i : k ↦ ¬ 0 < d i),
              U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by rw [hzero, add_zero]
      _ = ∑ i : k, U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx :=
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : k ↦ 0 < d i)
              (fun i ↦ U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx)
      _ = ((U₀ * U₀ᵀ) * B) row colIdx := hsumU.symm
      _ = B row colIdx := hrow.symm
  have hBBpinvV : (B * B.pinv) * V = V := by
    ext row s
    let i := (e s).1
    have hdi : 0 < d i := (e s).2
    have hUcol : U₀.col i = (d i)⁻¹ • (B *ᵥ (Bᵀ *ᵥ U₀.col i)) := by
      calc U₀.col i = (d i)⁻¹ • (d i • U₀.col i) := by
            rw [smul_smul, inv_mul_cancel₀ hdi.ne', one_smul]
        _ = (d i)⁻¹ • (S *ᵥ U₀.col i) := by rw [hS_col i]
        _ = (d i)⁻¹ • (B *ᵥ (Bᵀ *ᵥ U₀.col i)) := by rw [mulVec_mulVec]
    have hmul : (B * B.pinv) *ᵥ V.col s = V.col s := by
      have hVcol : V.col s = U₀.col i := rfl
      rw [hVcol, hUcol, mulVec_smul, mulVec_mulVec, mul_pinv_mul_self]
    have hrow := congrFun hmul row
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using hrow
  have hVVt : V * Vᵀ = B * B.pinv := by
    have h1 : (B * B.pinv) * (V * Vᵀ) = V * Vᵀ := by
      rw [← Matrix.mul_assoc, hBBpinvV]
    have h2 : ((B * B.pinv) * (V * Vᵀ))ᵀ = (V * Vᵀ)ᵀ := congrArg Matrix.transpose h1
    have hsym1 : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
    have hsym2 : (V * Vᵀ)ᵀ = V * Vᵀ := by
      simp [transpose_mul]
    rw [transpose_mul, hsym1, hsym2, ← Matrix.mul_assoc, hVVB] at h2
    exact h2.symm
  have hcard : Fintype.card P = B.rank := by
    have hInV : IsInnerInverse V Vᵀ := by
      rw [isInnerInverse_iff, Matrix.mul_assoc, hVtV, Matrix.mul_one]
    have hInVt : IsInnerInverse Vᵀ V := by
      rw [isInnerInverse_iff, hVtV, Matrix.one_mul]
    have hInB : IsInnerInverse B B.pinv := isInnerInverse_iff.mpr (mul_pinv_mul_self B)
    calc Fintype.card P
        = Fintype.card (Fin (Fintype.card P)) := (Fintype.card_fin (Fintype.card P)).symm
      _ = (1 : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ).rank :=
            (Matrix.rank_one (R := ℝ) (n := Fin (Fintype.card P))).symm
      _ = (Vᵀ * V).rank := by rw [hVtV]
      _ = Vᵀ.rank := hInVt.rank_mul_left
      _ = V.rank := Matrix.rank_transpose V
      _ = (V * Vᵀ).rank := hInV.rank_mul_left.symm
      _ = (B * B.pinv).rank := by rw [hVVt]
      _ = B.rank := hInB.rank_mul_left
  let U : Matrix k (Fin B.rank) ℝ := V.submatrix id (finCongr hcard.symm)
  refine ⟨U, ?_, ?_⟩
  · ext r₁ r₂
    have h := congrArg (fun X : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ ↦
      X (finCongr hcard.symm r₁) (finCongr hcard.symm r₂)) hVtV
    by_cases hr : r₁ = r₂
    · subst hr; simpa [U, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hr' : finCongr hcard.symm r₁ ≠ finCongr hcard.symm r₂ :=
        (finCongr hcard.symm).injective.ne hr
      simpa [U, Matrix.mul_apply, transpose_apply, submatrix_apply, hr, hr'] using h
  · rw [← hVVt]
    ext r₁ r₂
    simp only [U, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    exact Equiv.sum_comp (finCongr hcard.symm) (fun s ↦ V r₁ s * V r₂ s)

/-- Number of independent attack observations $q = \mathrm{rank}(M^T F_a)$ (Lemma 3.3).
-/
@[expose] noncomputable def detDof {nRest : Type*} [Fintype nRest] {k : Type*}
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : ℕ :=
  (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).rank

/-- Definitional equation for `detDof`. -/
theorem detDof_def {nRest : Type*} [Fintype nRest] {k : Type*}
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    detDof sys T M = (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).rank :=
  rfl

/-- Attack signal-to-noise ratio (SNR) weight matrix
$\Lambda = F_a^T M \Sigma_{v_P}^{-1} M^T F_a$ (Lemma 3.3). -/
@[expose] noncomputable def detSnrMatrix {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Matrix (Fin T × n₁) (Fin T × n₁) ℝ :=
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  M₁ᵀ * (processedNoiseCov sys mech C covV T M)⁻¹ * M₁

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `detSnrMatrix`. -/
theorem detSnrMatrix_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    detSnrMatrix sys mech C covV T M =
      (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))ᵀ *
        (processedNoiseCov sys mech C covV T M)⁻¹ *
        (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) :=
  rfl

/-- Attack signal-to-noise ratio $\lambda = a^T \Lambda a$ (Lemma 3.3). -/
@[expose] noncomputable def detSnr {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a : Fin T × n₁ → ℝ) : ℝ :=
  a ⬝ᵥ (detSnrMatrix sys mech C covV T M *ᵥ a)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `detSnr`. -/
theorem detSnr_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a : Fin T × n₁ → ℝ) :
    detSnr sys mech C covV T M a = a ⬝ᵥ (detSnrMatrix sys mech C covV T M *ᵥ a) :=
  rfl

/-- Nonnegativity $\lambda = a^T \Lambda a \ge 0$ of the attack SNR (Lemma 3.3). -/
theorem detSnr_nonneg {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a : Fin T × n₁ → ℝ) :
    0 ≤ detSnr sys mech C covV T M a := by
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  have hpsd : (detSnrMatrix sys mech C covV T M).PosSemidef := by
    rw [detSnrMatrix_def]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSigmaP.inv.posSemidef.conjTranspose_mul_mul_same
        (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))
  exact hpsd.re_dotProduct_nonneg a

private lemma posDefInvSqrt_whiten_props {k : Type*} [Fintype k] [DecidableEq k]
    {Sigma : Matrix k k ℝ} (hSigma : Sigma.PosDef) :
    let R := posDefInvSqrt Sigma
    Rᵀ * R = Sigma⁻¹ ∧ R * Sigma * Rᵀ = 1 ∧ IsUnit R := by
  intro R
  have hRsymm : Rᵀ = R := hSigma.isSymm_posDefInvSqrt.eq
  have hRR : R * R = Sigma⁻¹ := hSigma.posDefInvSqrt_mul_self
  have hSigmaDet : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hRSR : R * Sigma * R = 1 := by
    calc R * Sigma * R = R * (covSqrt Sigma * covSqrt Sigma) * R := by
          rw [hSigma.posSemidef.covSqrt_mul_self]
      _ = (R * covSqrt Sigma) * (covSqrt Sigma * R) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hSigma.posDefInvSqrt_mul_covSqrt, hSigma.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hRunit : IsUnit R := hSigma.posDef_posDefInvSqrt.isUnit
  refine ⟨by rw [hRsymm, hRR], by rw [hRsymm, hRSR], hRunit⟩

/-- **Lemma 3.3 (Eq. (24), general mean)**: when
$z \sim \mathcal{N}(M^T F_a a, \Sigma_{v_P})$, the GLRT statistic $t(z)$ follows a noncentral
chi-squared distribution $\chi_q^2(\lambda)$ with $q = \mathrm{rank}(M^T F_a)$ degrees of
freedom and noncentrality parameter $\lambda = a^T \Lambda a$. -/
theorem glrtStat_law_H1 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a : Fin T × n₁ → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    (multivariateGaussian (WithLp.toLp 2 (M₁ *ᵥ a)) (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
      noncentralChiSquaredMeasure (detDof sys T M)
        (Real.toNNReal (detSnr sys mech C covV T M a)) := by
  intro M₁
  let SigmaP := processedNoiseCov sys mech C covV T M
  have hSigmaP : SigmaP.PosDef := processedNoiseCov_posDef hCovV hM
  let R := posDefInvSqrt SigmaP
  obtain ⟨hRR, hRSR, hRunit⟩ := posDefInvSqrt_whiten_props hSigmaP
  obtain ⟨U, hUtU, hUUt⟩ := exists_orthonormalBasis_proj (R * M₁)
  have hrank : (R * M₁).rank = detDof sys T M := by
    have hle1 : (R * M₁).rank ≤ M₁.rank := Matrix.rank_mul_le_right R M₁
    have hle2 : M₁.rank ≤ (R * M₁).rank := by
      have hM₁eq : M₁ = (↑hRunit.unit⁻¹ : Matrix k k ℝ) * (R * M₁) := by
        rw [← Matrix.mul_assoc, hRunit.val_inv_mul, Matrix.one_mul]
      calc M₁.rank = ((↑hRunit.unit⁻¹ : Matrix k k ℝ) * (R * M₁)).rank := by rw [← hM₁eq]
        _ ≤ (R * M₁).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle1 hle2
  let L : Matrix (Fin (R * M₁).rank) k ℝ := Uᵀ * R
  have hL_cov : L * SigmaP * Lᵀ = 1 := by
    calc L * SigmaP * Lᵀ
        = Uᵀ * (R * SigmaP * Rᵀ) * U := by
            simp only [L, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hRSR, Matrix.mul_one]
      _ = 1 := hUtU
  have hglrt_norm : ∀ z : EuclideanSpace ℝ k,
      glrtStat sys mech C covV T M (WithLp.ofLp z) = ‖L.toEuclideanLin z‖ ^ 2 := by
    intro z
    have hsimpl := (test_stat_simpl_orthonormal sys mech C covV T M hRR hUUt).2 (WithLp.ofLp z)
    rw [hsimpl, ← real_inner_self_eq_norm_sq]
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, toLpLin_apply]
    rfl
  let m₀ : EuclideanSpace ℝ k := WithLp.toLp 2 (M₁ *ᵥ a)
  have hmap1 :
      (multivariateGaussian m₀ SigmaP).map (fun z ↦ L.toEuclideanLin z) =
        multivariateGaussian (L.toEuclideanLin m₀) 1 := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m₀ hSigmaP.posSemidef L 0
    simpa only [add_zero, hL_cov] using h
  have hmap2 :
      (multivariateGaussian m₀ SigmaP).map
          (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
        ((multivariateGaussian m₀ SigmaP).map (fun z ↦ L.toEuclideanLin z)).map
          (fun y : EuclideanSpace ℝ (Fin (R * M₁).rank) ↦ ‖y‖ ^ 2) := by
    rw [MeasureTheory.Measure.map_map (by fun_prop)
      (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable]
    congr 1
    ext z
    exact hglrt_norm z
  rw [hmap2, hmap1, TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral]
  have hcard_eq : (Fintype.card (Fin (R * M₁).rank) : ℝ) = (detDof sys T M : ℝ) := by
    simp [hrank]
  have hnn_eq : ‖L.toEuclideanLin m₀‖₊ ^ 2 = Real.toNNReal (detSnr sys mech C covV T M a) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq,
      Real.coe_toNNReal _ (detSnr_nonneg hCovV hM a)]
    have hUUt_proj :
        Rᵀ * U * Uᵀ * R = SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ :=
      (test_stat_simpl_orthonormal sys mech C covV T M hRR hUUt).1.symm
    have hnorm_val :
        inner ℝ (L.toEuclideanLin m₀) (L.toEuclideanLin m₀) =
          (M₁ *ᵥ a) ⬝ᵥ ((Rᵀ * U * Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by
      simp only [L, m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toEuclideanLin, toLpLin_apply]
      calc ((Uᵀ * R) *ᵥ (M₁ *ᵥ a)) ⬝ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))
          = ((M₁ *ᵥ a) ᵥ* (Uᵀ * R)ᵀ) ⬝ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by rw [vecMul_transpose]
        _ = (M₁ *ᵥ a) ⬝ᵥ ((Uᵀ * R)ᵀ *ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))) :=
              (dotProduct_mulVec (M₁ *ᵥ a) (Uᵀ * R)ᵀ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))).symm
        _ = (M₁ *ᵥ a) ⬝ᵥ ((Rᵀ * U * Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by
              simp only [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
    rw [hnorm_val, hUUt_proj]
    have habsorb :
        M₁ᵀ * SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ * M₁ =
          M₁ᵀ * SigmaP⁻¹ * M₁ := by
      have h := mul_pinv_mul_self (M₁ᵀ * SigmaP⁻¹ * M₁)
      simpa only [Matrix.mul_assoc] using h
    calc (M₁ *ᵥ a) ⬝ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a))
        = (a ᵥ* M₁ᵀ) ⬝ᵥ
            ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a)) := by
              rw [vecMul_transpose]
      _ = a ⬝ᵥ
            (M₁ᵀ *ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a))) :=
              (dotProduct_mulVec a M₁ᵀ _).symm
      _ = a ⬝ᵥ
            ((M₁ᵀ * SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = a ⬝ᵥ ((M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a) := by rw [habsorb]
      _ = detSnr sys mech C covV T M a := rfl
  rw [hcard_eq, hnn_eq]

/-- **Lemma 3.3 (Eq. (23), null hypothesis $H_0: a = 0$)**: when
$z \sim \mathcal{N}(0, \Sigma_{v_P})$, the GLRT statistic $t(z)$ follows a central chi-squared
distribution $\chi_q^2$ with $q = \mathrm{rank}(M^T F_a)$ degrees of freedom. -/
theorem glrtStat_law_H0 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M) :
    (multivariateGaussian 0 (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
      chiSquaredMeasure (detDof sys T M) := by
  have h1 := glrtStat_law_H1 hCovV hM (0 : Fin T × n₁ → ℝ)
  dsimp only at h1
  have hm0 : WithLp.toLp 2 ((Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) *ᵥ
      (0 : Fin T × n₁ → ℝ)) = 0 := by
    ext i
    simp
  have hsnr0 : detSnr sys mech C covV T M 0 = 0 := by
    simp [detSnr_def]
  rw [hm0, hsnr0, Real.toNNReal_zero, noncentralChiSquaredMeasure_zero_noncentrality] at h1
  exact h1

end GlrtAndDistribution

/-- Neyman–Pearson false-alarm threshold $\tau(q, P_F) = \mathcal{Q}_q^{-1}(P_F)$ (Eq. (26)). -/
@[expose] noncomputable def detThreshold (q pf : ℝ) : ℝ :=
  (chiSquaredMeasure q).quantile (1 - pf)

/-- Definitional equation for `detThreshold`. -/
theorem detThreshold_def (q pf : ℝ) :
    detThreshold q pf = (chiSquaredMeasure q).quantile (1 - pf) :=
  rfl

/-- Detection probability $P_D(q, \lambda, P_F) = \mathcal{Q}_q(\tau(q, P_F); \lambda)$ (Eq. (26)).
-/
@[expose] noncomputable def detProb (q lam pf : ℝ) : ℝ :=
  1 - cdf (noncentralChiSquaredMeasure q (Real.toNNReal lam)) (detThreshold q pf)

/-- Definitional equation for `detProb`. -/
theorem detProb_def (q lam pf : ℝ) :
    detProb q lam pf =
      1 - cdf (noncentralChiSquaredMeasure q (Real.toNNReal lam)) (detThreshold q pf) :=
  rfl

/-- **Lemma 3.4 (antitonicity in degrees of freedom $q$, `main.tex:820-842`)**:
for any fixed false-alarm probability $P_F \in (0, 1)$ and SNR $\lambda \ge 0$,
$P_D(q, \lambda, P_F)$ is decreasing in $q$. -/
theorem detProb_antitone_dof {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (lam : ℝ) {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    detProb q₂ lam pf ≤ detProb q₁ lam pf :=
  tail_noncentralChiSquared_quantile_antitone hq₁ hq (Real.toNNReal lam) hpf0 hpf1

/-- **Lemma 3.4 (strict antitonicity in $q$ for $\lambda > 0$)**:
for $0 < q_1 < q_2$, $\lambda > 0$, and $P_F \in (0, 1)$,
$P_D(q_2, \lambda, P_F) < P_D(q_1, \lambda, P_F)$. -/
theorem detProb_strictAnti_dof {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    {lam : ℝ} (hlam : 0 < lam) {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    detProb q₂ lam pf < detProb q₁ lam pf :=
  tail_noncentralChiSquared_quantile_strictAnti hq₁ hq (Real.toNNReal_pos.mpr hlam) hpf0 hpf1

/-- **Lemma 3.4 (monotonicity in SNR $\lambda$, `main.tex:820-832`)**:
for any fixed $q \ge 0$ and false-alarm probability $P_F$, $P_D(q, \lambda, P_F)$ is increasing in
$\lambda$. -/
theorem detProb_mono_snr {q : ℝ} (hq : 0 ≤ q) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (pf : ℝ) :
    detProb q lam₁ pf ≤ detProb q lam₂ pf :=
  tail_noncentralChiSquared_quantile_mono_param pf hq (Real.toNNReal_le_toNNReal hlam)

/-- **Remark 3 (`main.tex:874-882`)**: for a simple-vs-simple likelihood ratio
test ($q = 1$ effective observation along the known attack direction), the detection probability
$P_D(1, \lambda, P_F)$ increases monotonically with the SNR $\lambda$. -/
theorem simple_lrt_detProb_mono_snr {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (pf : ℝ) :
    detProb 1 lam₁ pf ≤ detProb 1 lam₂ pf :=
  detProb_mono_snr zero_le_one hlam pf

end Papers.arxiv_2006_13416

end
