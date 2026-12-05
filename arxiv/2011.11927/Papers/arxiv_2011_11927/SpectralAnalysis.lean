module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe,
   "Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive
   Over-Relaxation", arXiv:2011.11927 (v1), https://arxiv.org/abs/2011.11927. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11927.CooperativeLMS
public import Papers.arxiv_2011_11927.LinearAlgebraHelpers

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral Analysis and Linear Convergence of Cooperative LMS

This module formalizes the spectral analysis, positive definiteness criteria, operator-norm
contraction bounds, eigenvalue localization, fixed-point uniqueness, linear geometric convergence,
and step-size selection rules for cooperative Least Mean Square (LMS) in Lean with standard
axioms.

## Main declarations

* **Gram matrix and positive definiteness criteria**: `agentGramMatrix`, `agentGramMatrix_def`,
  `isHermitian_agentGramMatrix`, `posSemidef_agentGramMatrix`, `maxLapEigenvalue_pos_of_connected`,
  `posDef_consensusMatrix_of_lt_inv`, `posDef_consensusMatrix_of_connected_lt_inv`,
  `posDef_coopLmsBlockDiag_of_mul_lt_one`, `posDef_coopLmsBlockDiag_of_lt_inv`.
* **Symmetric similarity and weighted positivity of `coopLmsMatrix`**: `coopLmsSymmMatrix`,
  `coopLmsSymmMatrix_def`, `posDef_coopLmsSymmMatrix`, `coopLmsMatrix_eq_conj`,
  `charpoly_coopLmsMatrix_eq`, `coopLmsMatrix_eigenvalue_pos`, `invSqrtMatrix_sq_mul_coopLmsMatrix`,
  `coopLmsMatrix_weighted_posDef`, `coopLmsMatrix_weighted_dotProduct_pos`.
* **Block-diagonal gradient operator norm and underdetermined maximum eigenvalue**:
  `l2_opNorm_coopLmsBlockDiag_eq_maxEigenvalue`, `l2_opNorm_coopLmsBlockDiag_le_one`,
  `maxEigenvalue_coopLmsBlockDiag_eq_one_of_lt`.
* **Single-step error contraction bounds**: `coopLms_error_norm_le_of_stepSizes`,
  `coopLmsGlobalIter_step_error_norm_le`, `posDef_coopLmsBlockDiag_of_quadPosDef`,
  `mul_maxLapEigenvalue_lt_one_of_quadPosDef`, `coopLms_error_norm_le_of_quadPosDef`.
* **Spectrum localization, strict contraction, and linear convergence**:
  `coopLmsMatrix_eigenvalue_mem_Ioc`, `coopLmsMatrix_eigenvalue_mem_Ioo_iff`,
  `l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot`, `existsUnique_isCoopLmsFixedPoint`,
  `coopLmsGlobalIter_error_norm_le_pow`, `coopLmsGlobalIter_tendsto_fixedPoint`.
* **Step-size selection rules**: `optimalEta`, `optimalEta_def`, `optimalMu`, `optimalMu_def`,
  `optimalEta_pos_and_lt`, `optimalMu_pos_and_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2011_11927

open Finset Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simpa [dotProduct, sq] using
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-! ### Gram matrices and positive definiteness of consensus and gradient blocks -/

/-- Agent Gram matrix `Hᵀ * H` associated with a local observation matrix `H`. -/
def agentGramMatrix {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Hᵀ * H

/-- Definitional unfolding of `agentGramMatrix`. -/
lemma agentGramMatrix_def {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) :
    agentGramMatrix H = Hᵀ * H := rfl

/-- The agent Gram matrix `agentGramMatrix H` is Hermitian. -/
theorem isHermitian_agentGramMatrix {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) :
    (agentGramMatrix H).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_self H
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The agent Gram matrix `agentGramMatrix H` is positive semidefinite. -/
theorem posSemidef_agentGramMatrix {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) :
    (agentGramMatrix H).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self H
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- On a connected graph with at least two vertices, `G.maxLapEigenvalue` is strictly positive. -/
theorem maxLapEigenvalue_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    0 < G.maxLapEigenvalue :=
  lt_of_lt_of_le ((SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG)
    G.algebraicConnectivity_le_maxLapEigenvalue

/-- If `0 < G.maxLapEigenvalue` and `η < 1 / G.maxLapEigenvalue`, then `consensusMatrix G N η` is
positive definite. -/
theorem posDef_consensusMatrix_of_lt_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) {η : ℝ}
    (hL : 0 < G.maxLapEigenvalue) (hη : η < 1 / G.maxLapEigenvalue) :
    (consensusMatrix G N η).PosDef := by
  refine posDef_consensusMatrix_of_mul_lt_one G N ?_
  calc η * G.maxLapEigenvalue
      < (1 / G.maxLapEigenvalue) * G.maxLapEigenvalue := mul_lt_mul_of_pos_right hη hL
    _ = 1 := one_div_mul_cancel hL.ne'

/-- On a connected graph with at least two vertices, if `η < 1 / G.maxLapEigenvalue`, then
`consensusMatrix G N η` is positive definite. -/
theorem posDef_consensusMatrix_of_connected_lt_inv {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (N : ℕ)
    {η : ℝ} (hη : η < 1 / G.maxLapEigenvalue) :
    (consensusMatrix G N η).PosDef :=
  posDef_consensusMatrix_of_lt_inv G N (maxLapEigenvalue_pos_of_connected hG) hη

/-- If `μ * maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1` for every agent `k`, then
`coopLmsBlockDiag H μ` is positive definite. -/
theorem posDef_coopLmsBlockDiag_of_mul_lt_one {V : Type*} [DecidableEq V] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ}
    (hμ : ∀ k : V, μ * maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1) :
    (coopLmsBlockDiag H μ).PosDef := by
  rw [coopLmsBlockDiag_def, posDef_agentBlockDiag_iff]
  intro k
  exact posDef_one_sub_smul_of_mul_lt_one (isHermitian_agentGramMatrix (H k))
    (posSemidef_agentGramMatrix (H k)) (hμ k)

/-- If `0 < μ` and `maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ` for every agent
`k`, then `coopLmsBlockDiag H μ` is positive definite. -/
theorem posDef_coopLmsBlockDiag_of_lt_inv {V : Type*} [DecidableEq V] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ k : V, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / μ) :
    (coopLmsBlockDiag H μ).PosDef := by
  refine posDef_coopLmsBlockDiag_of_mul_lt_one H fun k ↦ ?_
  calc μ * maxEigenvalue (isHermitian_agentGramMatrix (H k))
      < μ * (1 / μ) := mul_lt_mul_of_pos_left (hμ k) hμ0
    _ = 1 := mul_one_div_cancel hμ0.ne'

/-! ### Symmetric similarity and weighted positivity of `coopLmsMatrix` -/

/-- Symmetric matrix `M^{1/2} * D * M^{1/2}` similar to `coopLmsMatrix G H η μ` when
`M = consensusMatrix G N η` is positive definite. -/
noncomputable def coopLmsSymmMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ * sqrtMatrix hM.posSemidef

/-- Definitional unfolding of `coopLmsSymmMatrix`. -/
lemma coopLmsSymmMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    coopLmsSymmMatrix G H η μ hM =
      sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ * sqrtMatrix hM.posSemidef := rfl

/-- The symmetric conjugate `coopLmsSymmMatrix G H η μ hM` is positive definite when
`coopLmsBlockDiag H μ` is positive definite. -/
theorem posDef_coopLmsSymmMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef) :
    (coopLmsSymmMatrix G H η μ hM).PosDef :=
  posDef_symmConj_posDef hM hD

/-- Similarity decomposition `coopLmsMatrix G H η μ = M^{1/2} * coopLmsSymmMatrix * M^{-1/2}`. -/
theorem coopLmsMatrix_eq_conj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef) :
    coopLmsMatrix G H η μ =
      sqrtMatrix hM.posSemidef * coopLmsSymmMatrix G H η μ hM * invSqrtMatrix hM :=
  posDef_mul_posDef_eq_conj (D := coopLmsBlockDiag H μ) hM

/-- Characteristic polynomial equality `(coopLmsMatrix G H η μ).charpoly =
(coopLmsSymmMatrix G H η μ hM).charpoly`. -/
theorem charpoly_coopLmsMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef) :
    (coopLmsMatrix G H η μ).charpoly = (coopLmsSymmMatrix G H η μ hM).charpoly :=
  charpoly_posDef_mul_posDef (D := coopLmsBlockDiag H μ) hM

/-- Every real eigenvalue of `coopLmsMatrix G H η μ` is strictly positive when both
`consensusMatrix G N η` and `coopLmsBlockDiag H μ` are positive definite. -/
theorem coopLmsMatrix_eigenvalue_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef)
    {v : V × Fin N → ℝ} {lam : ℝ} (hv : v ≠ 0)
    (heig : coopLmsMatrix G H η μ *ᵥ v = lam • v) :
    0 < lam := by
  let w : V × Fin N → ℝ := invSqrtMatrix hM *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
    calc v = (sqrtMatrix hM.posSemidef * invSqrtMatrix hM) *ᵥ v := by
          rw [sqrtMatrix_mul_invSqrtMatrix, Matrix.one_mulVec]
      _ = sqrtMatrix hM.posSemidef *ᵥ w := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hw_eig : coopLmsSymmMatrix G H η μ hM *ᵥ w = lam • w := by
    calc coopLmsSymmMatrix G H η μ hM *ᵥ w
        = (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) *ᵥ
            (coopLmsSymmMatrix G H η μ hM *ᵥ (invSqrtMatrix hM *ᵥ v)) := by
          rw [invSqrtMatrix_mul_sqrtMatrix, Matrix.one_mulVec]
      _ = invSqrtMatrix hM *ᵥ
            ((sqrtMatrix hM.posSemidef * coopLmsSymmMatrix G H η μ hM * invSqrtMatrix hM) *ᵥ
              v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = invSqrtMatrix hM *ᵥ (coopLmsMatrix G H η μ *ᵥ v) := by
          rw [← coopLmsMatrix_eq_conj hM]
      _ = lam • w := by rw [heig, Matrix.mulVec_smul]
  have hpos : 0 < w ⬝ᵥ (coopLmsSymmMatrix G H η μ hM *ᵥ w) := by
    simpa using (posDef_coopLmsSymmMatrix hM hD).dotProduct_mulVec_pos hw_ne
  rw [hw_eig, dotProduct_smul, smul_eq_mul] at hpos
  exact pos_of_mul_pos_left hpos (dotProduct_self_pos_of_ne_zero hw_ne).le

/-- Algebraic identity `(M^{-1/2} * M^{-1/2}) * Q = D` relating `coopLmsMatrix` to
`coopLmsBlockDiag` via the `M⁻¹`-metric. -/
theorem invSqrtMatrix_sq_mul_coopLmsMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef) :
    (invSqrtMatrix hM * invSqrtMatrix hM) * coopLmsMatrix G H η μ = coopLmsBlockDiag H μ := by
  have h1 :
      invSqrtMatrix hM * (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) *
        sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ =
      (invSqrtMatrix hM * invSqrtMatrix hM) * coopLmsMatrix G H η μ := by
    calc invSqrtMatrix hM * (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) *
            sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ
        = (invSqrtMatrix hM * invSqrtMatrix hM) *
            ((sqrtMatrix hM.posSemidef * sqrtMatrix hM.posSemidef) * coopLmsBlockDiag H μ) := by
          simp only [Matrix.mul_assoc]
      _ = (invSqrtMatrix hM * invSqrtMatrix hM) * coopLmsMatrix G H η μ := by
          rw [sqrtMatrix_mul_sqrtMatrix, ← coopLmsMatrix_def]
  rw [← h1]
  calc invSqrtMatrix hM * (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) *
          sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ
      = (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) * coopLmsBlockDiag H μ := by
        conv_lhs => rw [invSqrtMatrix_mul_sqrtMatrix, Matrix.mul_one]
    _ = coopLmsBlockDiag H μ := by rw [invSqrtMatrix_mul_sqrtMatrix, Matrix.one_mul]

/-- Positive definiteness of `coopLmsMatrix G H η μ` with respect to the `M⁻¹`-inner product:
`(M^{-1/2} * M^{-1/2}) * coopLmsMatrix G H η μ` is positive definite. -/
theorem coopLmsMatrix_weighted_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef) :
    ((invSqrtMatrix hM * invSqrtMatrix hM) * coopLmsMatrix G H η μ).PosDef := by
  rwa [invSqrtMatrix_sq_mul_coopLmsMatrix hM]

/-- Quadratic-form positivity of `coopLmsMatrix G H η μ` in the `M⁻¹`-weighted inner product:
for every nonzero `v`, `0 < v ⬝ᵥ (invSqrtMatrix hM *ᵥ (invSqrtMatrix hM *ᵥ (Q *ᵥ v)))`. -/
theorem coopLmsMatrix_weighted_dotProduct_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef)
    {v : V × Fin N → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (invSqrtMatrix hM *ᵥ (invSqrtMatrix hM *ᵥ (coopLmsMatrix G H η μ *ᵥ v))) := by
  have hrew :
      invSqrtMatrix hM *ᵥ (invSqrtMatrix hM *ᵥ (coopLmsMatrix G H η μ *ᵥ v)) =
        coopLmsBlockDiag H μ *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, invSqrtMatrix_sq_mul_coopLmsMatrix hM]
  rw [hrew]
  simpa using hD.dotProduct_mulVec_pos hv

/-! ### Operator norm and spectrum of `coopLmsBlockDiag` -/

private lemma repr_eigenvectorBasis_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) (i : n) :
    hA.eigenvectorBasis.repr (WithLp.toLp 2 (A *ᵥ x)) i =
      hA.eigenvalues i * hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i := by
  rw [hA.eigenvectorBasis.repr_apply_apply, hA.eigenvectorBasis.repr_apply_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, ← hA.isSymm.dotProduct_mulVec_comm,
    hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]

private lemma spectral_quadForm_expansion {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let B := hA.eigenvectorBasis
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 x
    (x ⬝ᵥ x = ∑ i : n, (B.repr y i) ^ 2) ∧
      (x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (B.repr y i) ^ 2) ∧
      (‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ∑ i : n, (hA.eigenvalues i * B.repr y i) ^ 2) := by
  intro B y
  have hnorm_x : x ⬝ᵥ x = ∑ i : n, (B.repr y i) ^ 2 := by
    calc x ⬝ᵥ x = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, y, Real.norm_eq_abs]
      _ = ‖B.repr y‖ ^ 2 := (LinearIsometryEquiv.norm_map B.repr y).symm ▸ rfl
      _ = ∑ i : n, (B.repr y i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (B.repr y i) ^ 2 := by
    calc x ⬝ᵥ (A *ᵥ x) = ⟪y, WithLp.toLp 2 (A *ᵥ x)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪B.repr y, B.repr (WithLp.toLp 2 (A *ᵥ x))⟫_ℝ := (B.repr.inner_map_map _ _).symm
      _ = ∑ i : n, hA.eigenvalues i * (B.repr y i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [B]; rw [repr_eigenvectorBasis_mulVec]; ring
  have hAx : ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ∑ i : n, (hA.eigenvalues i * B.repr y i) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map B.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [B]; rw [repr_eigenvectorBasis_mulVec]
  exact ⟨hnorm_x, hquad, hAx⟩

private lemma dotProduct_coopLmsBlockDiag_mulVec {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) (χ : V × Fin N → ℝ) :
    χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) =
      χ ⬝ᵥ χ - μ * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 := by
  have hdecom : coopLmsBlockDiag H μ =
      (1 : Matrix (V × Fin N) (V × Fin N) ℝ) -
        μ • agentBlockDiag (fun k ↦ (H k)ᵀ * H k) := by
    rw [coopLmsBlockDiag_def]
    have hfun : (fun k ↦ localGradMatrix (H k) μ) =
        (1 : V → Matrix (Fin N) (Fin N) ℝ) - μ • (fun k ↦ (H k)ᵀ * H k) := rfl
    rw [hfun, agentBlockDiag_sub, agentBlockDiag_one', agentBlockDiag_smul]
  rw [hdecom, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, Fintype.sum_prod_type, agentBlockDiag_mulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 :
      (∑ r : Fin N, χ (k, r) * (((H k)ᵀ * H k) *ᵥ (fun s ↦ χ (k, s))) r) =
        (fun r ↦ χ (k, r)) ⬝ᵥ (((H k)ᵀ * H k) *ᵥ (fun s ↦ χ (k, s))) := rfl
  rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

private lemma eigenvalues_coopLmsBlockDiag_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (p : V × Fin N) :
    (isHermitian_coopLmsBlockDiag H μ).eigenvalues p ≤ 1 := by
  let hD := isHermitian_coopLmsBlockDiag H μ
  let χ : V × Fin N → ℝ := ⇑(hD.eigenvectorBasis p)
  have hχ1 : χ ⬝ᵥ χ = 1 := by
    have hnorm : ‖hD.eigenvectorBasis p‖ ^ 2 = 1 := by
      rw [hD.eigenvectorBasis.orthonormal.1 p, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, χ, Real.norm_eq_abs, sq_abs] using hnorm
  have heig : hD.eigenvalues p = χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) := by
    rw [hD.mulVec_eigenvectorBasis p, dotProduct_smul, smul_eq_mul, hχ1, mul_one]
  rw [heig, dotProduct_coopLmsBlockDiag_mulVec, hχ1]
  have hnonneg : 0 ≤ μ * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 :=
    mul_nonneg hμ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- For a nonempty network and positive coordinate dimension, when `coopLmsBlockDiag H μ` is
positive definite, its L2 operator norm equals its maximum eigenvalue. -/
theorem l2_opNorm_coopLmsBlockDiag_eq_maxEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {m N : ℕ} [NeZero N]
    {H : V → Matrix (Fin m) (Fin N) ℝ} {μ : ℝ}
    (hD : (coopLmsBlockDiag H μ).PosDef) :
    ‖coopLmsBlockDiag H μ‖ = maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) :=
  l2_opNorm_posSemidef_eq_maxEigenvalue hD.posSemidef

/-- When `0 ≤ μ` and `coopLmsBlockDiag H μ` is positive definite, its L2 operator norm is at most
`1`. -/
theorem l2_opNorm_coopLmsBlockDiag_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hD : (coopLmsBlockDiag H μ).PosDef) :
    ‖coopLmsBlockDiag H μ‖ ≤ 1 := by
  refine l2_opNorm_isHermitian_le (isHermitian_coopLmsBlockDiag H μ) zero_le_one fun p ↦ ?_
  rw [abs_of_pos (hD.eigenvalues_pos p)]
  exact eigenvalues_coopLmsBlockDiag_le_one H hμ p

private lemma exists_ne_zero_mulVec_eq_zero_of_lt {m N : ℕ} (hmN : m < N)
    (A : Matrix (Fin m) (Fin N) ℝ) :
    ∃ x : Fin N → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 := by
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' A
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hker0 : Module.finrank ℝ (LinearMap.ker T) = 0 := by rw [hbot, finrank_bot]
    have hrng_le : Module.finrank ℝ (LinearMap.range T) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hker0, add_zero, Module.finrank_fin_fun] at hrk
    omega
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨x, hx0, by simpa [T, Matrix.toLin'_apply] using LinearMap.mem_ker.mp hxker⟩

/-- When the network is nonempty, `m < N` (underdetermined local observations), and `0 ≤ μ`,
the maximum eigenvalue of `coopLmsBlockDiag H μ` equals `1`. -/
theorem maxEigenvalue_coopLmsBlockDiag_eq_one_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {m N : ℕ} (hmN : m < N)
    (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    let _ : NeZero N := ⟨by omega⟩
    maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) = 1 := by
  let _ : NeZero N := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨χ, hχ_ne, hχ_eig⟩ :=
      exists_eigenvector_maxEigenvalue (isHermitian_coopLmsBlockDiag H μ)
    have hdot : χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) =
        maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * (χ ⬝ᵥ χ) := by
      rw [hχ_eig, dotProduct_smul, smul_eq_mul]
    have hle : χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) ≤ χ ⬝ᵥ χ := by
      rw [dotProduct_coopLmsBlockDiag_mulVec]
      have hnonneg : 0 ≤ μ * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 :=
        mul_nonneg hμ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    exact le_of_mul_le_mul_right (by simpa [hdot] using hle) (dotProduct_self_pos_of_ne_zero hχ_ne)
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨x₀, hx₀_ne, hx₀_ker⟩ := exists_ne_zero_mulVec_eq_zero_of_lt hmN (H v₀)
    let χ₀ : V × Fin N → ℝ := fun p ↦ if p.1 = v₀ then x₀ p.2 else 0
    have hχ₀_ne : χ₀ ≠ 0 := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx₀_ne
      exact fun h0 ↦ hr₀ (by simpa [χ₀] using congr_fun h0 (v₀, r₀))
    have hχ₀_eig : coopLmsBlockDiag H μ *ᵥ χ₀ = (1 : ℝ) • χ₀ := by
      ext ⟨v, r⟩
      rw [coopLmsBlockDiag_def, agentBlockDiag_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      by_cases hv : v = v₀
      · subst hv
        have hsub : (fun j : Fin N ↦ χ₀ (v, j)) = x₀ := by ext j; simp [χ₀]
        rw [hsub, localGradMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, hx₀_ker, Matrix.mulVec_zero, smul_zero, sub_zero]
        simp [χ₀]
      · have hsub : (fun j : Fin N ↦ χ₀ (v, j)) = 0 := by ext j; simp [χ₀, hv]
        rw [hsub, Matrix.mulVec_zero]; simp [χ₀, hv]
    exact le_maxEigenvalue_of_eigenvector (isHermitian_coopLmsBlockDiag H μ) hχ₀_ne hχ₀_eig

/-! ### Single-step error contraction bounds -/

/-- Single-step L2 error contraction bound for `coopLmsMatrix G H η μ` under step-size
conditions `0 ≤ η`, `η * G.maxLapEigenvalue < 1`, and `(coopLmsBlockDiag H μ).PosDef`. -/
theorem coopLms_error_norm_le_of_stepSizes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hD : (coopLmsBlockDiag H μ).PosDef) (e : V × Fin N → ℝ) :
    ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ e)‖ ≤
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * ‖WithLp.toLp 2 e‖ := by
  calc ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ e)‖
      ≤ ‖coopLmsMatrix G H η μ‖ * ‖WithLp.toLp 2 e‖ :=
        Matrix.l2_opNorm_mulVec (coopLmsMatrix G H η μ) (WithLp.toLp 2 e)
    _ ≤ (‖consensusMatrix G N η‖ * ‖coopLmsBlockDiag H μ‖) * ‖WithLp.toLp 2 e‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * ‖WithLp.toLp 2 e‖ := by
        rw [l2_opNorm_consensusMatrix_eq_one G N hη0 hη1.le, one_mul,
          l2_opNorm_coopLmsBlockDiag_eq_maxEigenvalue hD]

/-- Single-step L2 error contraction for `coopLmsGlobalIter` relative to a fixed point `χStar`. -/
theorem coopLmsGlobalIter_step_error_norm_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) {η μ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hD : (coopLmsBlockDiag H μ).PosDef) {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar) (t : ℕ) :
    ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ (t + 1) - χStar)‖ ≤
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) *
        ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ t - χStar)‖ := by
  rw [coopLmsGlobalIter_sub_fixedPoint G hStar t]
  exact coopLms_error_norm_le_of_stepSizes G H hη0 hη1 hD _

private lemma single_agent_quadForm_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ) (k₀ : V) (x : Fin N → ℝ) :
    let χ : V × Fin N → ℝ := fun p ↦ if p.1 = k₀ then x p.2 else 0
    χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) =
      (1 - η * (G.degree k₀ : ℝ)) * (x ⬝ᵥ (localGradMatrix (H k₀) μ *ᵥ x)) := by
  intro χ
  let y : Fin N → ℝ := localGradMatrix (H k₀) μ *ᵥ x
  have hDχ : coopLmsBlockDiag H μ *ᵥ χ = fun p : V × Fin N ↦ if p.1 = k₀ then y p.2 else 0 := by
    ext ⟨k, r⟩
    rw [coopLmsBlockDiag_def, agentBlockDiag_mulVec_apply]
    by_cases hk : k = k₀
    · subst hk
      have hsub : (fun j : Fin N ↦ χ (k, j)) = x := by ext j; simp [χ]
      simp [hsub, y]
    · have hsub : (fun j : Fin N ↦ χ (k, j)) = 0 := by ext j; simp [χ, hk]
      simp [hsub, hk]
  rw [coopLmsMatrix_def, ← Matrix.mulVec_mulVec, hDχ]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single k₀ (fun k hk ↦ by simp [χ, hk])]
  simp only [↓reduceIte, consensusMatrix_mulVec_apply]
  have hcoord : ∀ r : Fin N,
      y r + η * ∑ u ∈ G.neighborFinset k₀, ((if u = k₀ then y r else 0) - y r) =
        (1 - η * (G.degree k₀ : ℝ)) * y r := fun r ↦ by
    have hite : ∑ u ∈ G.neighborFinset k₀, ((if u = k₀ then y r else 0) - y r) =
        ∑ _u ∈ G.neighborFinset k₀, -y r :=
      Finset.sum_congr rfl fun u hu ↦ by
        split_ifs with h
        · exact absurd h (G.ne_of_adj ((G.mem_neighborFinset k₀ u).mp hu)).symm
        · ring
    rw [hite, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
  simp_rw [hcoord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp [χ]; simp only [↓reduceIte]; ring

/-- When `m < N` and `coopLmsMatrix G H η μ` has a strictly positive quadratic form on nonzero
vectors, `coopLmsBlockDiag H μ` is positive definite. -/
theorem posDef_coopLmsBlockDiag_of_quadPosDef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ} (hmN : m < N)
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hquad : ∀ χ : V × Fin N → ℝ, χ ≠ 0 → 0 < χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ)) :
    (coopLmsBlockDiag H μ).PosDef := by
  let _ : NeZero N := ⟨by omega⟩
  rw [coopLmsBlockDiag_def, posDef_agentBlockDiag_iff]
  intro k₀
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_localGradMatrix (H k₀) μ) fun x hx ↦ ?_
  rw [star_trivial]
  obtain ⟨x₀, hx₀_ne, hx₀_ker⟩ := exists_ne_zero_mulVec_eq_zero_of_lt hmN (H k₀)
  let χ₀ : V × Fin N → ℝ := fun p ↦ if p.1 = k₀ then x₀ p.2 else 0
  have hχ₀_ne : χ₀ ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx₀_ne
    exact fun h0 ↦ hr₀ (by simpa [χ₀] using congr_fun h0 (k₀, r₀))
  have hq₀ := hquad χ₀ hχ₀_ne
  rw [single_agent_quadForm_eq G H η μ k₀ x₀] at hq₀
  have hloc₀ : localGradMatrix (H k₀) μ *ᵥ x₀ = x₀ := by
    rw [localGradMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hx₀_ker, Matrix.mulVec_zero, smul_zero, sub_zero]
  rw [hloc₀] at hq₀
  have hdeg_pos : 0 < 1 - η * (G.degree k₀ : ℝ) :=
    pos_of_mul_pos_left hq₀ (dotProduct_self_pos_of_ne_zero hx₀_ne).le
  let χ : V × Fin N → ℝ := fun p ↦ if p.1 = k₀ then x p.2 else 0
  have hχ_ne : χ ≠ 0 := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
    exact fun h0 ↦ hr (by simpa [χ] using congr_fun h0 (k₀, r))
  have hq := hquad χ hχ_ne
  rw [single_agent_quadForm_eq G H η μ k₀ x] at hq
  exact pos_of_mul_pos_right hq hdeg_pos.le

/-- When `Nonempty V`, `m < N`, and `coopLmsMatrix G H η μ` has a strictly positive quadratic form
on nonzero vectors, `η * G.maxLapEigenvalue < 1`. -/
theorem mul_maxLapEigenvalue_lt_one_of_quadPosDef {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ} (hmN : m < N)
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hquad : ∀ χ : V × Fin N → ℝ, χ ≠ 0 → 0 < χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ)) :
    η * G.maxLapEigenvalue < 1 := by
  let _ : NeZero N := ⟨by omega⟩
  have hD : (coopLmsBlockDiag H μ).PosDef := posDef_coopLmsBlockDiag_of_quadPosDef G hmN H hquad
  obtain ⟨u, hu_ne, hu_eig⟩ := exists_eigenvector_maxEigenvalue (G.isHermitian_lapMatrix ℝ)
  have hmax : G.maxLapEigenvalue = maxEigenvalue (G.isHermitian_lapMatrix ℝ) := by
    simp only [SimpleGraph.maxLapEigenvalue_def, Fintype.card_pos, ↓reduceDIte]; rfl
  rw [← hmax] at hu_eig
  let z : Fin N → ℝ := fun _ ↦ 1
  let χ : V × Fin N → ℝ := fun p ↦ u p.1 * z p.2
  have hχ_ne : χ ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu_ne
    exact fun h0 ↦ hk₀ (by simpa [χ, z] using congr_fun h0 (k₀, 0))
  have hM_eig : consensusMatrix G N η *ᵥ χ = (1 - η * G.maxLapEigenvalue) • χ := by
    ext ⟨k, r⟩
    rw [consensusMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hL : (G.lapMatrix ℝ *ᵥ u) k = G.maxLapEigenvalue * u k := congr_fun hu_eig k
    have hnb : ∑ j ∈ G.neighborFinset k, (χ (j, r) - χ (k, r)) =
        -(G.lapMatrix ℝ *ᵥ u) k * z r := by
      rw [G.lapMatrix_mulVec_apply', ← Finset.sum_neg_distrib]
      simp only [χ]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnb, hL]; simp only [χ]; ring
  have hq := hquad χ hχ_ne
  have hcomm : χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ) =
      (1 - η * G.maxLapEigenvalue) * (χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ)) := by
    calc χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ)
        = χ ⬝ᵥ (consensusMatrix G N η *ᵥ (coopLmsBlockDiag H μ *ᵥ χ)) := by
          rw [coopLmsMatrix_def, Matrix.mulVec_mulVec]
      _ = (consensusMatrix G N η *ᵥ χ) ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) := by
          rw [(isHermitian_consensusMatrix G N η).isSymm.dotProduct_mulVec_comm, dotProduct_comm]
      _ = (1 - η * G.maxLapEigenvalue) * (χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ)) := by
          rw [hM_eig, smul_dotProduct, smul_eq_mul]
  rw [hcomm] at hq
  have hDpos : 0 < χ ⬝ᵥ (coopLmsBlockDiag H μ *ᵥ χ) := by
    simpa using hD.dotProduct_mulVec_pos hχ_ne
  linarith [pos_of_mul_pos_left hq hDpos.le]

/-- Under `Nonempty V`, `m < N`, `0 ≤ η`, and quadratic-form positive definiteness of
`coopLmsMatrix G H η μ`, the single-step L2 error contraction bound holds. -/
theorem coopLms_error_norm_le_of_quadPosDef {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ} (hmN : m < N)
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ} (hη0 : 0 ≤ η)
    (hquad : ∀ χ : V × Fin N → ℝ, χ ≠ 0 → 0 < χ ⬝ᵥ (coopLmsMatrix G H η μ *ᵥ χ))
    (e : V × Fin N → ℝ) :
    let _ : NeZero N := ⟨by omega⟩
    ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ e)‖ ≤
      maxEigenvalue (isHermitian_coopLmsBlockDiag H μ) * ‖WithLp.toLp 2 e‖ := by
  let _ : NeZero N := ⟨by omega⟩
  exact coopLms_error_norm_le_of_stepSizes G H hη0
    (mul_maxLapEigenvalue_lt_one_of_quadPosDef G hmN H hquad)
    (posDef_coopLmsBlockDiag_of_quadPosDef G hmN H hquad) e

/-! ### Eigenvalue range, strict L2 contraction, and geometric convergence -/

private lemma consensusMatrix_mulVec_eq_sub_smul_lap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (η : ℝ) (χ : V × Fin N → ℝ) :
    consensusMatrix G N η *ᵥ χ =
      χ - η • (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ) := by
  ext ⟨k, r⟩
  rw [consensusMatrix_mulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hL : (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ) (k, r) =
      ∑ j ∈ G.neighborFinset k, (χ (k, r) - χ (j, r)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h1 : ∀ u : V,
        (∑ s : Fin N, G.lapMatrix ℝ k u * (if r = s then (1 : ℝ) else 0) * χ (u, s)) =
          G.lapMatrix ℝ k u * χ (u, r) := fun u ↦ by
      rw [Fintype.sum_eq_single r (fun s hsr ↦ by simp [hsr.symm])]
      simp
    have h2 : (∑ u : V, G.lapMatrix ℝ k u * χ (u, r)) =
        (G.lapMatrix ℝ *ᵥ fun u ↦ χ (u, r)) k := rfl
    rw [Finset.sum_congr rfl (fun u _ ↦ h1 u), h2, G.lapMatrix_mulVec_apply']
  rw [hL]
  have hneg : ∑ u ∈ G.neighborFinset k, (χ (u, r) - χ (k, r)) =
      -∑ j ∈ G.neighborFinset k, (χ (k, r) - χ (j, r)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg]; ring

private lemma eigenvalues_consensusMatrix_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) {η : ℝ} (hη : 0 ≤ η) (p : V × Fin N) :
    (isHermitian_consensusMatrix G N η).eigenvalues p ≤ 1 := by
  let hM := isHermitian_consensusMatrix G N η
  let χ : V × Fin N → ℝ := ⇑(hM.eigenvectorBasis p)
  have hχ1 : χ ⬝ᵥ χ = 1 := by
    have hnorm : ‖hM.eigenvectorBasis p‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 p, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, χ, Real.norm_eq_abs, sq_abs] using hnorm
  have heig : hM.eigenvalues p = χ ⬝ᵥ (consensusMatrix G N η *ᵥ χ) := by
    rw [hM.mulVec_eigenvectorBasis p, dotProduct_smul, smul_eq_mul, hχ1, mul_one]
  rw [heig, consensusMatrix_mulVec_eq_sub_smul_lap, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hχ1, laplacian_kronecker_quadratic_eq_sum_neighbor]
  have hnonneg : 0 ≤ η * ((1 / 2 : ℝ) *
      ∑ i : V, ∑ j ∈ G.neighborFinset i, ∑ r : Fin N, (χ (i, r) - χ (j, r)) ^ 2) :=
    mul_nonneg hη (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

private lemma mulVec_eq_self_of_posDef_of_eigenvalues_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (hle : ∀ i, hA.isHermitian.eigenvalues i ≤ 1)
    {x : n → ℝ} (hnorm : ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖WithLp.toLp 2 x‖) :
    A *ᵥ x = x := by
  let B := hA.isHermitian.eigenvectorBasis
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 x
  obtain ⟨hnorm_x, _, hAx⟩ := spectral_quadForm_expansion hA.isHermitian x
  have hnorm_y : ‖y‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, y, Real.norm_eq_abs]
  have hsq_eq :
      ∑ i : n, (hA.isHermitian.eigenvalues i * B.repr y i) ^ 2 = ∑ i : n, (B.repr y i) ^ 2 := by
    rw [← hAx, ← hnorm_x, ← hnorm_y, hnorm]
  have hdiff_zero :
      ∑ i : n, (1 - hA.isHermitian.eigenvalues i ^ 2) * (B.repr y i) ^ 2 = 0 := by
    have hid :
        (∑ i : n, (1 - hA.isHermitian.eigenvalues i ^ 2) * (B.repr y i) ^ 2) =
          (∑ i : n, (B.repr y i) ^ 2) -
            ∑ i : n, (hA.isHermitian.eigenvalues i * B.repr y i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hid, hsq_eq, sub_self]
  have hterm_nn : ∀ i : n, 0 ≤ (1 - hA.isHermitian.eigenvalues i ^ 2) * (B.repr y i) ^ 2 := by
    intro i; have hpos := hA.eigenvalues_pos i; have h1 := hle i
    exact mul_nonneg (by nlinarith) (sq_nonneg (B.repr y i))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun i _ ↦ hterm_nn i).mp hdiff_zero
  have hrepr_eq : B.repr (WithLp.toLp 2 (A *ᵥ x)) = B.repr y := by
    ext i; rw [repr_eigenvectorBasis_mulVec]
    have hi := hterm_zero i (Finset.mem_univ i)
    have hpos := hA.eigenvalues_pos i
    rw [mul_eq_zero] at hi
    rcases hi with h1 | h2
    · have hfac : (1 - hA.isHermitian.eigenvalues i) * (1 + hA.isHermitian.eigenvalues i) = 0 := by
        linarith
      have h1' : hA.isHermitian.eigenvalues i = 1 := by
        linarith [(mul_eq_zero.mp hfac).resolve_right (by linarith)]
      rw [h1', one_mul]
    · rw [sq_eq_zero_iff.mp h2, mul_zero]
  exact congrArg WithLp.ofLp (B.repr.injective hrepr_eq)

private lemma ker_coopLmsBlockDiag_eq_one_imp {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ)
    {v : V × Fin N → ℝ} (hv : coopLmsBlockDiag H μ *ᵥ v = v) :
    ∀ k : V, H k *ᵥ (fun r ↦ v (k, r)) = 0 := by
  have hsub : v - coopLmsBlockDiag H μ *ᵥ v = 0 := sub_eq_zero.mpr hv.symm
  have hdot : v ⬝ᵥ (v - coopLmsBlockDiag H μ *ᵥ v) = 0 := by rw [hsub, dotProduct_zero]
  rw [dotProduct_sub, dotProduct_coopLmsBlockDiag_mulVec] at hdot
  have hmul : μ * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ v (k, r))) i ^ 2 = 0 := by linarith
  have hsum : ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ v (k, r))) i ^ 2 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hμ.ne'
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg ((H k *ᵥ (fun r ↦ v (k, r))) i)).mp hsum
  intro k
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun i _ ↦ sq_nonneg _).mp (hk k (Finset.mem_univ k))
  ext i; exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))

private lemma consensusMatrix_mulVec_eq_self_imp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {N : ℕ} {η : ℝ} (hη : 0 < η)
    {v : V × Fin N → ℝ} (hv : consensusMatrix G N η *ᵥ v = v) :
    ∃ x₀ : Fin N → ℝ, ∀ (k : V) (r : Fin N), v (k, r) = x₀ r := by
  have hsub : v - consensusMatrix G N η *ᵥ v = 0 := sub_eq_zero.mpr hv.symm
  have hdot : v ⬝ᵥ (v - consensusMatrix G N η *ᵥ v) = 0 := by rw [hsub, dotProduct_zero]
  rw [consensusMatrix_mulVec_eq_sub_smul_lap, sub_sub_cancel,
    dotProduct_smul, smul_eq_mul] at hdot
  have hML : v ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v) = 0 :=
    (mul_eq_zero.mp hdot).resolve_left hη.ne'
  rw [laplacian_kronecker_quadratic_eq_sum_neighbor] at hML
  have hsum :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, ∑ r : Fin N, (v (i, r) - v (j, r)) ^ 2 = 0 := by
    linarith
  have hadj : ∀ (i j : V) (r : Fin N), G.Adj i j → v (i, r) = v (j, r) := by
    intro i j r hij
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (s := G.neighborFinset i)
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      hi j ((G.mem_neighborFinset i j).mpr hij)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun _ _ ↦ sq_nonneg _).mp hj r (Finset.mem_univ r)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  have hconst : ∀ (k₁ k₂ : V) (r : Fin N), v (k₁, r) = v (k₂, r) := by
    intro k₁ k₂ r
    obtain ⟨w⟩ := hG.preconnected k₁ k₂
    induction w with
    | nil => rfl
    | cons hab _ ih => exact (hadj _ _ r hab).trans ih
  obtain ⟨k₀⟩ := hG.nonempty
  exact ⟨fun r ↦ v (k₀, r), fun k r ↦ hconst k k₀ r⟩

private lemma eq_zero_of_norm_coopLmsMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 < μ) (hD : (coopLmsBlockDiag H μ).PosDef)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0)
    {v : V × Fin N → ℝ}
    (hnorm : ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖) :
    v = 0 := by
  have : Nonempty V := hG.nonempty
  have hM : (consensusMatrix G N η).PosDef := posDef_consensusMatrix_of_mul_lt_one G N hη1
  have hM_norm : ‖consensusMatrix G N η‖ = 1 :=
    l2_opNorm_consensusMatrix_eq_one G N hη0.le hη1.le
  have hD_norm : ‖coopLmsBlockDiag H μ‖ ≤ 1 :=
    l2_opNorm_coopLmsBlockDiag_le_one H hμ0.le hD
  let w : V × Fin N → ℝ := coopLmsBlockDiag H μ *ᵥ v
  have h1_le : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 w‖ := by
    calc ‖WithLp.toLp 2 v‖
        = ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖ := hnorm.symm
      _ = ‖WithLp.toLp 2 (consensusMatrix G N η *ᵥ w)‖ := by
          rw [coopLmsMatrix_def, Matrix.mulVec_mulVec]
      _ ≤ ‖consensusMatrix G N η‖ * ‖WithLp.toLp 2 w‖ :=
          Matrix.l2_opNorm_mulVec (consensusMatrix G N η) (WithLp.toLp 2 w)
      _ = ‖WithLp.toLp 2 w‖ := by rw [hM_norm, one_mul]
  have h2_le : ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 v‖ := by
    calc ‖WithLp.toLp 2 w‖
        ≤ ‖coopLmsBlockDiag H μ‖ * ‖WithLp.toLp 2 v‖ :=
          Matrix.l2_opNorm_mulVec (coopLmsBlockDiag H μ) (WithLp.toLp 2 v)
      _ ≤ 1 * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _)
      _ = ‖WithLp.toLp 2 v‖ := one_mul _
  have hDv : coopLmsBlockDiag H μ *ᵥ v = v :=
    mulVec_eq_self_of_posDef_of_eigenvalues_le_one hD
      (eigenvalues_coopLmsBlockDiag_le_one H hμ0.le) (le_antisymm h2_le h1_le)
  have hnorm_Mv : ‖WithLp.toLp 2 (consensusMatrix G N η *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
    calc ‖WithLp.toLp 2 (consensusMatrix G N η *ᵥ v)‖
        = ‖WithLp.toLp 2 (consensusMatrix G N η *ᵥ (coopLmsBlockDiag H μ *ᵥ v))‖ := by rw [hDv]
      _ = ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖ := by
          rw [coopLmsMatrix_def, Matrix.mulVec_mulVec]
      _ = ‖WithLp.toLp 2 v‖ := hnorm
  have hMv : consensusMatrix G N η *ᵥ v = v :=
    mulVec_eq_self_of_posDef_of_eigenvalues_le_one hM
      (eigenvalues_consensusMatrix_le_one G N hη0.le) hnorm_Mv
  have hker := ker_coopLmsBlockDiag_eq_one_imp H hμ0 hDv
  obtain ⟨x₀, hx₀⟩ := consensusMatrix_mulVec_eq_self_imp hG hη0 hMv
  have hx₀_zero : x₀ = 0 := hH x₀ fun k ↦ by
    have hsub : (fun r ↦ v (k, r)) = x₀ := funext (hx₀ k)
    rw [← hsub]; exact hker k
  ext ⟨k, r⟩
  exact (hx₀ k r).trans (congr_fun hx₀_zero r)

/-- Under step-size stability `0 ≤ η`, `η * G.maxLapEigenvalue < 1`, `0 ≤ μ`, and
`(coopLmsBlockDiag H μ).PosDef`, every real eigenvalue of `coopLmsMatrix G H η μ` lies in
`(0, 1]`. -/
theorem coopLmsMatrix_eigenvalue_mem_Ioc {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {m N : ℕ} [NeZero N]
    {H : V → Matrix (Fin m) (Fin N) ℝ} {η μ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 ≤ μ) (hD : (coopLmsBlockDiag H μ).PosDef)
    {v : V × Fin N → ℝ} {lam : ℝ} (hv : v ≠ 0)
    (heig : coopLmsMatrix G H η μ *ᵥ v = lam • v) :
    lam ∈ Set.Ioc 0 1 := by
  have hM : (consensusMatrix G N η).PosDef := posDef_consensusMatrix_of_mul_lt_one G N hη1
  refine ⟨coopLmsMatrix_eigenvalue_pos hM hD hv heig, ?_⟩
  let x : EuclideanSpace ℝ (V × Fin N) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
  have hQ_le : ‖coopLmsMatrix G H η μ‖ ≤ 1 := by
    calc ‖coopLmsMatrix G H η μ‖
        ≤ ‖consensusMatrix G N η‖ * ‖coopLmsBlockDiag H μ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖coopLmsBlockDiag H μ‖ := by
          rw [l2_opNorm_consensusMatrix_eq_one G N hη0 hη1.le, one_mul]
      _ ≤ 1 := l2_opNorm_coopLmsBlockDiag_le_one H hμ0 hD
  have hmul : ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖ ≤ ‖x‖ := by
    calc ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖
        ≤ ‖coopLmsMatrix G H η μ‖ * ‖x‖ := Matrix.l2_opNorm_mulVec (coopLmsMatrix G H η μ) x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hQ_le (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hlhs : ‖WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v)‖ = |lam| * ‖x‖ := by
    have hvec : WithLp.toLp 2 (coopLmsMatrix G H η μ *ᵥ v) = lam • x := by
      ext p; simp [x, heig]
    rw [hvec, norm_smul, Real.norm_eq_abs]
  rw [hlhs] at hmul
  exact (abs_le.mp (le_of_mul_le_mul_right (by simpa using hmul) hx_pos)).2

/-- On a connected graph with strictly positive step sizes `0 < η` (`η * G.maxLapEigenvalue < 1`)
and `0 < μ` (`(coopLmsBlockDiag H μ).PosDef`), all real eigenvalues of `coopLmsMatrix G H η μ`
lie strictly inside `(0, 1)` if and only if the stacked observation map has trivial kernel. -/
theorem coopLmsMatrix_eigenvalue_mem_Ioo_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 < μ) (hD : (coopLmsBlockDiag H μ).PosDef) :
    (∀ (v : V × Fin N → ℝ) (lam : ℝ), v ≠ 0 →
      coopLmsMatrix G H η μ *ᵥ v = lam • v → lam ∈ Set.Ioo 0 1) ↔
    (∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0) := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun hlam x hx ↦ ?_, fun hH v lam hv heig ↦ ?_⟩
  · by_contra hx0
    let v : V × Fin N → ℝ := fun p ↦ x p.2
    have hv : v ≠ 0 := by
      obtain ⟨k₀⟩ := hG.nonempty
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx0
      exact fun h0 ↦ hr₀ (by simpa [v] using congr_fun h0 (k₀, r₀))
    have hDv : coopLmsBlockDiag H μ *ᵥ v = v := by
      ext ⟨k, r⟩
      rw [coopLmsBlockDiag_def, agentBlockDiag_mulVec_apply]
      have hsub : (fun j : Fin N ↦ v (k, j)) = x := rfl
      rw [hsub, localGradMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hx k, Matrix.mulVec_zero, smul_zero, sub_zero]
    have hMv : consensusMatrix G N η *ᵥ v = v := by
      ext ⟨k, r⟩; rw [consensusMatrix_mulVec_apply]; simp [v]
    have hQv : coopLmsMatrix G H η μ *ᵥ v = (1 : ℝ) • v := by
      rw [coopLmsMatrix_def, ← Matrix.mulVec_mulVec, hDv, hMv, one_smul]
    exact absurd (hlam v 1 hv hQv).2 (lt_irrefl 1)
  · have hioc := coopLmsMatrix_eigenvalue_mem_Ioc hη0.le hη1 hμ0.le hD hv heig
    refine ⟨hioc.1, lt_of_le_of_ne hioc.2 fun h1 ↦ hv ?_⟩
    rw [h1, one_smul] at heig
    exact eq_zero_of_norm_coopLmsMatrix_mulVec_eq hG H hη0 hη1 hμ0 hD hH (by rw [heig])

private lemma norm_mulVec_eq_of_conjTranspose_mul_self_eig {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} {v : n → ℝ} (hv : (Qᴴ * Q) *ᵥ v = v) :
    ‖WithLp.toLp 2 (Q *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hdot : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ ((Qᴴ * Q) *ᵥ v) := by
    calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
        = (v ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ ((Qᴴ * Q) *ᵥ v) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
  rw [hv] at hdot
  simpa [dotProduct, sq] using hdot

/-- Under the hypotheses of `coopLmsMatrix_eigenvalue_mem_Ioo_iff` together with trivial stacked
observation kernel, the L2 operator norm of `coopLmsMatrix G H η μ` is strictly less than `1`. -/
theorem l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 < μ) (hD : (coopLmsBlockDiag H μ).PosDef)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0) :
    ‖coopLmsMatrix G H η μ‖ < 1 := by
  have : Nonempty V := hG.nonempty
  have hQ_le : ‖coopLmsMatrix G H η μ‖ ≤ 1 := by
    calc ‖coopLmsMatrix G H η μ‖
        ≤ ‖consensusMatrix G N η‖ * ‖coopLmsBlockDiag H μ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖coopLmsBlockDiag H μ‖ := by
          rw [l2_opNorm_consensusMatrix_eq_one G N hη0.le hη1.le, one_mul]
      _ ≤ 1 := l2_opNorm_coopLmsBlockDiag_le_one H hμ0.le hD
  refine lt_of_le_of_ne hQ_le fun hQ1 ↦ ?_
  set Q := coopLmsMatrix G H η μ
  have hGram : ‖Qᴴ * Q‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, hQ1, one_mul]
  have hGram_psd : (Qᴴ * Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  have hmax_eq : maxEigenvalue hGram_psd.isHermitian = 1 := by
    rw [← l2_opNorm_posSemidef_eq_maxEigenvalue hGram_psd, hGram]
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_maxEigenvalue hGram_psd.isHermitian
  rw [hmax_eq, one_smul] at hv_eig
  exact hv_ne (eq_zero_of_norm_coopLmsMatrix_mulVec_eq hG H hη0 hη1 hμ0 hD hH
    (norm_mulVec_eq_of_conjTranspose_mul_self_eig hv_eig))

/-- Under the hypotheses of `l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot`, the cooperative LMS
affine iteration has a unique fixed point. -/
theorem existsUnique_isCoopLmsFixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 < μ) (hD : (coopLmsBlockDiag H μ).PosDef)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0) :
    ∃! χStar : V × Fin N → ℝ, IsCoopLmsFixedPoint G H y η μ χStar := by
  have hQ_lt : ‖coopLmsMatrix G H η μ‖ < 1 :=
    l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot hG H hη0 hη1 hμ0 hD hH
  let T : (V × Fin N → ℝ) →ₗ[ℝ] (V × Fin N → ℝ) :=
    Matrix.toLin' (1 - coopLmsMatrix G H η μ)
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hTv : (1 - coopLmsMatrix G H η μ) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    have hQv : coopLmsMatrix G H η μ *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hTv
      exact hTv.symm
    let x : EuclideanSpace ℝ (V × Fin N) := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hv0 (congrArg WithLp.ofLp h)
    have hle : ‖x‖ ≤ ‖coopLmsMatrix G H η μ‖ * ‖x‖ := by
      have hmul := Matrix.l2_opNorm_mulVec (coopLmsMatrix G H η μ) x
      have hx_eq :
          (EuclideanSpace.equiv (V × Fin N) ℝ).symm (coopLmsMatrix G H η μ *ᵥ ⇑x) = x := by
        ext p; exact congr_fun hQv p
      rwa [hx_eq] at hmul
    linarith [mul_lt_mul_of_pos_right hQ_lt hx_pos]
  have hT_bij : Function.Bijective T := ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  obtain ⟨χStar, hχStar, huniq⟩ :=
    hT_bij.existsUnique (consensusMatrix G N η *ᵥ coopLmsOffset H y μ)
  have hiff : ∀ χ : V × Fin N → ℝ,
      IsCoopLmsFixedPoint G H y η μ χ ↔
        T χ = consensusMatrix G N η *ᵥ coopLmsOffset H y μ := fun χ ↦ by
    rw [isCoopLmsFixedPoint_iff]
    simp only [T, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [sub_eq_iff_eq_add, add_comm]
  exact ⟨χStar, (hiff χStar).mpr hχStar, fun χ hχ ↦ huniq χ ((hiff χ).mp hχ)⟩

/-- Geometric power bound on the L2 error norm of `coopLmsGlobalIter` relative to a fixed point. -/
theorem coopLmsGlobalIter_error_norm_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) {η μ : ℝ}
    {χStar : V × Fin N → ℝ} (hStar : IsCoopLmsFixedPoint G H y η μ χStar) (t : ℕ) :
    ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ t - χStar)‖ ≤
      ‖coopLmsMatrix G H η μ‖ ^ t * ‖WithLp.toLp 2 (-χStar)‖ := by
  rw [coopLmsGlobalIter_sub_fixedPoint_eq_pow G hStar t]
  have hpow : ‖coopLmsMatrix G H η μ ^ t‖ ≤ ‖coopLmsMatrix G H η μ‖ ^ t := by
    induction t with
    | zero =>
      rw [pow_zero, pow_zero]
      by_cases hne : Nonempty (V × Fin N)
      · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
      · have : IsEmpty (V × Fin N) := not_nonempty_iff.mp hne
        have h1 : (1 : Matrix (V × Fin N) (V × Fin N) ℝ) = 0 := Subsingleton.elim _ _
        simp [h1]
    | succ t ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  calc ‖WithLp.toLp 2 ((coopLmsMatrix G H η μ ^ t) *ᵥ (-χStar))‖
      ≤ ‖coopLmsMatrix G H η μ ^ t‖ * ‖WithLp.toLp 2 (-χStar)‖ :=
        Matrix.l2_opNorm_mulVec (coopLmsMatrix G H η μ ^ t) (WithLp.toLp 2 (-χStar))
    _ ≤ ‖coopLmsMatrix G H η μ‖ ^ t * ‖WithLp.toLp 2 (-χStar)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- Linear geometric convergence of `coopLmsGlobalIter` to the unique fixed point `χStar`. -/
theorem coopLmsGlobalIter_tendsto_fixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η * G.maxLapEigenvalue < 1)
    (hμ0 : 0 < μ) (hD : (coopLmsBlockDiag H μ).PosDef)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0)
    {χStar : V × Fin N → ℝ} (hStar : IsCoopLmsFixedPoint G H y η μ χStar) :
    Filter.Tendsto (fun t ↦ coopLmsGlobalIter G H y η μ t) Filter.atTop (nhds χStar) := by
  have hQ_lt : ‖coopLmsMatrix G H η μ‖ < 1 :=
    l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot hG H hη0 hη1 hμ0 hD hH
  have hpow_zero : Filter.Tendsto (fun t : ℕ ↦ ‖coopLmsMatrix G H η μ‖ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hQ_lt
  have hnorm_zero :
      Filter.Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (coopLmsGlobalIter G H y η μ t - χStar)‖)
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hpow_zero.mul_const ‖WithLp.toLp 2 (-χStar)‖)
      (fun _ ↦ norm_nonneg _) (fun t ↦ coopLmsGlobalIter_error_norm_le_pow G H y hStar t)
  rw [tendsto_pi_nhds]
  intro p
  have hcoord_zero :
      Filter.Tendsto (fun t : ℕ ↦ coopLmsGlobalIter G H y η μ t p - χStar p)
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
        (fun _ ↦ norm_nonneg _)
        (fun t ↦ PiLp.norm_apply_le (WithLp.toLp 2 (coopLmsGlobalIter G H y η μ t - χStar)) p)
  simpa using hcoord_zero.add_const (χStar p)

/-! ### Step-size selection rules -/

/-- Near-optimal consensus step size `η = (1 - eps) / λ_max(L)`. -/
noncomputable def optimalEta {V : Type*} [Fintype V] (G : SimpleGraph V) (eps : ℝ) : ℝ :=
  (1 - eps) / G.maxLapEigenvalue

/-- Definitional unfolding of `optimalEta`. -/
lemma optimalEta_def {V : Type*} [Fintype V] (G : SimpleGraph V) (eps : ℝ) :
    optimalEta G eps = (1 - eps) / G.maxLapEigenvalue := rfl

/-- Near-optimal local gradient step size `μ = (1 - eps) / max_k λ_max(H_kᵀ H_k)`. -/
noncomputable def optimalMu {V : Type*} [Fintype V] [Nonempty V] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) (eps : ℝ) : ℝ :=
  (1 - eps) /
    Finset.univ.sup' Finset.univ_nonempty
      fun k : V ↦ maxEigenvalue (isHermitian_agentGramMatrix (H k))

/-- Definitional unfolding of `optimalMu`. -/
lemma optimalMu_def {V : Type*} [Fintype V] [Nonempty V] {m N : ℕ} [NeZero N]
    (H : V → Matrix (Fin m) (Fin N) ℝ) (eps : ℝ) :
    optimalMu H eps =
      (1 - eps) /
        Finset.univ.sup' Finset.univ_nonempty
          fun k : V ↦ maxEigenvalue (isHermitian_agentGramMatrix (H k)) := rfl

/-- For a connected graph with at least two vertices and `0 < eps < 1`, `optimalEta G eps` lies in
`(0, 1 / G.maxLapEigenvalue)`. -/
theorem optimalEta_pos_and_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    0 < optimalEta G eps ∧ optimalEta G eps < 1 / G.maxLapEigenvalue := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hL : 0 < G.maxLapEigenvalue := maxLapEigenvalue_pos_of_connected hG
  refine ⟨div_pos (sub_pos.mpr heps1) hL, ?_⟩
  rw [optimalEta]
  exact div_lt_div_of_pos_right (sub_lt_self 1 heps0) hL

private lemma dotProduct_mulVec_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ maxEigenvalue hA * (x ⬝ᵥ x) := by
  obtain ⟨hnorm_x, hquad, _⟩ := spectral_quadForm_expansion hA x
  rw [hquad, hnorm_x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue hA i) (sq_nonneg _)

/-- When at least one agent has a nonzero observation matrix `H k ≠ 0` and `0 < eps < 1`,
`optimalMu H eps` is strictly positive and satisfies
`maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / optimalMu H eps` for every agent `k`. -/
theorem optimalMu_pos_and_lt {V : Type*} [Fintype V] [Nonempty V] {m N : ℕ} [NeZero N]
    {H : V → Matrix (Fin m) (Fin N) ℝ} (hH : ∃ k : V, H k ≠ 0)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    0 < optimalMu H eps ∧
      ∀ k : V, maxEigenvalue (isHermitian_agentGramMatrix (H k)) < 1 / optimalMu H eps := by
  let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun k : V ↦ maxEigenvalue (isHermitian_agentGramMatrix (H k))
  obtain ⟨k₀, hk₀⟩ := hH
  have hne_entry : ∃ (i₀ : Fin m) (j₀ : Fin N), H k₀ i₀ j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hk₀ (Matrix.ext h0)
  obtain ⟨i₀, j₀, hij₀⟩ := hne_entry
  let ej : Fin N → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hej_dot : ej ⬝ᵥ ej = 1 := by simp [dotProduct, ej]
  have hgram_pos : 0 < ej ⬝ᵥ (agentGramMatrix (H k₀) *ᵥ ej) := by
    have hmul : (H k₀ *ᵥ ej) i₀ = H k₀ i₀ j₀ := by simp [Matrix.mulVec, dotProduct, ej]
    have hquad : ej ⬝ᵥ (agentGramMatrix (H k₀) *ᵥ ej) = ∑ i : Fin m, (H k₀ *ᵥ ej) i ^ 2 := by
      rw [agentGramMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hquad]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, by rw [hmul]; exact sq_pos_of_ne_zero hij₀⟩
  have hk₀_pos : 0 < maxEigenvalue (isHermitian_agentGramMatrix (H k₀)) := by
    have hle := dotProduct_mulVec_le_maxEigenvalue (isHermitian_agentGramMatrix (H k₀)) ej
    rw [hej_dot, mul_one] at hle
    exact lt_of_lt_of_le hgram_pos hle
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le hk₀_pos (Finset.le_sup'
    (fun k : V ↦ maxEigenvalue (isHermitian_agentGramMatrix (H k))) (Finset.mem_univ k₀))
  have h1eps_pos : 0 < 1 - eps := sub_pos.mpr heps1
  refine ⟨div_pos h1eps_pos hMmax_pos, fun k ↦ ?_⟩
  have hk_le : maxEigenvalue (isHermitian_agentGramMatrix (H k)) ≤ Mmax := Finset.le_sup'
    (fun k : V ↦ maxEigenvalue (isHermitian_agentGramMatrix (H k))) (Finset.mem_univ k)
  have hlt_inv : Mmax < 1 / optimalMu H eps := by
    rw [optimalMu, one_div_div, lt_div_iff₀ h1eps_pos]
    exact mul_lt_of_lt_one_right hMmax_pos (sub_lt_self 1 heps0)
  exact lt_of_le_of_lt hk_le hlt_inv

end Papers.arxiv_2011_11927
