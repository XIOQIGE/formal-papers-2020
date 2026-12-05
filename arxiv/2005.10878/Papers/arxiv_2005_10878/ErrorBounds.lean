module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.Defs

import PaperLib.Analysis.Matrix.VonNeumannTrace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Support Projections, SVD Block Partitioning, and RIP Error Master Bounds

This module formalizes the subspace support projections from Appendix A-B and the complete
singular-value block decomposition, Von Neumann projection inequality, and restricted-isometry
error-bound engine from Appendix B of Hamideh Sadat Fazael Ardakani, Sajad Daei, and Farzan
Haddadi, *Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in Presence of
Subspace Prior Information* (`arXiv:2005.10878v2`), under standard Lean axioms.

## Main declarations

- **Support subspace and orthogonal projections (Appendix A-B, Eqs. (38)–(44))**:
  `Papers.arxiv_2005_10878.supportProj`, `Papers.arxiv_2005_10878.supportOrthProj`,
  `Papers.arxiv_2005_10878.supportSubspace` (Eq. (38)),
  `Papers.arxiv_2005_10878.supportProj_add_supportOrthProj`,
  `Papers.arxiv_2005_10878.supportProj_idem`, `Papers.arxiv_2005_10878.supportOrthProj_idem`,
  `Papers.arxiv_2005_10878.trace_transpose_supportProj_mul_supportOrthProj`,
  `Papers.arxiv_2005_10878.matrixFrobNorm_supportProj_add_supportOrthProj_sq`,
  `Papers.arxiv_2005_10878.rank_supportProj_le`,
  `Papers.arxiv_2005_10878.nuclearNorm_supportProj_le`,
  `Papers.arxiv_2005_10878.supportProj_colSubspace_rowSubspace`,
  `Papers.arxiv_2005_10878.coordSupportProj`, `Papers.arxiv_2005_10878.coordSupportOrthProj`
  (Eq. (43)), `Papers.arxiv_2005_10878.supportProj_conj_orthogonal`,
  `Papers.arxiv_2005_10878.supportOrthProj_conj_orthogonal` (Eq. (44)).
- **SVD block partitioning and shifting inequality (Appendix B, Eqs. (45)–(50))**:
  `Papers.arxiv_2005_10878.svdBlockDiag`, `Papers.arxiv_2005_10878.svdBlock`,
  `Papers.arxiv_2005_10878.svdBlock_eq_sum_vecMulVec`,
  `Papers.arxiv_2005_10878.svdBlock_transpose_mul_eq_zero_of_ne`,
  `Papers.arxiv_2005_10878.svdBlock_mul_transpose_eq_zero_of_ne` (Eq. (47)),
  `Papers.arxiv_2005_10878.sum_svdBlock_range`,
  `Papers.arxiv_2005_10878.supportProj_add_svdBlock_zero_add_tail` (Eq. (46)),
  `Papers.arxiv_2005_10878.rank_svdBlock_le`,
  `Papers.arxiv_2005_10878.nuclearNorm_sum_svdBlock`,
  `Papers.arxiv_2005_10878.sum_nuclearNorm_svdBlock_range`,
  `Papers.arxiv_2005_10878.matrixFrobNorm_svdBlock_le_prev_nuclearNorm_div_sqrt`,
  `Papers.arxiv_2005_10878.sum_tail_matrixFrobNorm_svdBlock_le` (Eq. (50)).
- **Von Neumann projection bound (Appendix B)**:
  `Papers.arxiv_2005_10878.matrixFrobNorm_le_svdBlock_zero_of_trace_eq`.
- **Master RIP recovery theorems (Appendix B, Eqs. (48)–(56))**:
  `Papers.arxiv_2005_10878.lt_multiWeightRIPBound_iff` (Eq. (54)),
  `Papers.arxiv_2005_10878.eftekhariRIPBound_eq_multiWeightRIPBound`,
  `Papers.arxiv_2005_10878.one_sub_delta_mul_head_frob_le` (Eqs. (48)–(50)),
  `Papers.arxiv_2005_10878.frobenius_error_le_of_direct_frob_nsp`,
  `Papers.arxiv_2005_10878.frobenius_error_le_of_weighted_nsp`,
  `Papers.arxiv_2005_10878.frobenius_error_le_of_weighted_nsp_thirtyTwo`,
  `Papers.arxiv_2005_10878.eq_of_weighted_nsp_zero` (Eqs. (52)–(56)).

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Appendix A-B (`Support Definitions`, L763–813): Eqs. (38)–(39) (L767–774), Eq. (43)
    (L799–808), and Eq. (44) (L810–813).
  - Appendix B (`Proof of Theorem 2`, L815–891): SVD block decomposition Eqs. (45)–(46)
    (L818–827), block orthogonality Eq. (47) (L829–832), measurement residual bounds
    Eqs. (48)–(49) (L834–840), rank-RIP tail shifting Eq. (50) (L842–851), Von Neumann projection
    and Cauchy–Schwarz bounds Eqs. (51)–(52) (L853–868), positivity threshold Eqs. (53)–(54)
    (L870–877), and master Frobenius recovery bound Eqs. (55)–(56) (L881–891).

## Formalization notes

- In Eq. (38) (`multiweight_main.tex`, L768–769), the third summand writes
  `P_{\mathcal{U}_r^\perp} Z P_{\mathcal{V}_r^\perp}` instead of
  `P_{\mathcal{U}_r^\perp} Z P_{\mathcal{V}_r}`; the projector formulas in Eq. (39) (L773) give
  the intended three-block decomposition `P_{\mathcal{U}} Z P_{\mathcal{V}} +
  P_{\mathcal{U}} Z P_{\mathcal{V}^\perp} + P_{\mathcal{U}^\perp} Z P_{\mathcal{V}}`.
- In Eq. (47) (`multiweight_main.tex`, L831), the second product omits a transpose
  (`H_j H_i = 0` instead of `H_i H_j^\top = 0`), and `H_0 = \mathcal{P}_T(H)` is
  Frobenius-orthogonal (`\mathrm{Tr}(H_0^\top H_j) = 0`, L861) rather than row/column-orthogonal
  to `H_j` (`j \ge 1`), while distinct SVD blocks `H_i, H_j` (`i \ne j`, `i, j \ge 1`) satisfy
  full bi-orthogonality `H_i^\top H_j = 0` and `H_i H_j^\top = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Support Tangent Space and Orthogonal Projections -/

section SupportProjections

private lemma matrixFrobNorm_sq_eq_trace_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm A ^ 2 = (Aᵀ * A).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul A

private lemma matrixFrobNorm_add_sq_of_trace_eq_zero {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (horth : (Aᵀ * B).trace = 0) :
    matrixFrobNorm (A + B) ^ 2 = matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 := by
  have hBA : (Bᵀ * A).trace = 0 := by
    rw [← Matrix.trace_transpose (Bᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose]
    exact horth
  rw [matrixFrobNorm_sq_eq_trace_transpose_mul, matrixFrobNorm_sq_eq_trace_transpose_mul,
    matrixFrobNorm_sq_eq_trace_transpose_mul, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    horth, hBA]
  ring

/-- Symmetry of the orthogonal complement projector `P_{\mathcal{U}^\perp}`. -/
@[simp]
theorem subspaceOrthProjMatrix_transpose {n : ℕ}
    (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceOrthProjMatrix 𝒰)ᵀ = subspaceOrthProjMatrix 𝒰 := by
  rw [← subspaceProjMatrix_orthogonal, subspaceProjMatrix_transpose]

/-- Idempotence of the orthogonal complement projector `P_{\mathcal{U}^\perp}`. -/
@[simp]
theorem subspaceOrthProjMatrix_mul_self {n : ℕ}
    (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceOrthProjMatrix 𝒰 * subspaceOrthProjMatrix 𝒰 = subspaceOrthProjMatrix 𝒰 := by
  rw [← subspaceProjMatrix_orthogonal, subspaceProjMatrix_mul_self]

/-- Mutual annihilation `P_{\mathcal{U}} P_{\mathcal{U}^\perp} = 0`. -/
@[simp]
theorem subspaceProjMatrix_mul_subspaceOrthProjMatrix {n : ℕ}
    (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjMatrix 𝒰 * subspaceOrthProjMatrix 𝒰 = 0 := by
  rw [subspaceOrthProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, subspaceProjMatrix_mul_self,
    sub_self]

/-- Mutual annihilation `P_{\mathcal{U}^\perp} P_{\mathcal{U}} = 0`. -/
@[simp]
theorem subspaceOrthProjMatrix_mul_subspaceProjMatrix {n : ℕ}
    (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceOrthProjMatrix 𝒰 * subspaceProjMatrix 𝒰 = 0 := by
  rw [subspaceOrthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, subspaceProjMatrix_mul_self,
    sub_self]

/-- The matrix rank of `subspaceProjMatrix 𝒰` equals `\dim_{\mathbb{R}} \mathcal{U}`. -/
@[simp]
theorem rank_subspaceProjMatrix {n : ℕ} (𝒰 : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (subspaceProjMatrix 𝒰).rank = Module.finrank ℝ 𝒰 := by
  rw [(subspaceProjMatrix 𝒰).rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_subspaceProjMatrix]
  have hrange : LinearMap.range (𝒰.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 𝒰 :=
    le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.starProjection_apply_mem 𝒰 x)
      fun x hx ↦ ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [hrange]

/-- Orthogonal projection `\mathcal{P}_T(Z) = P_{\mathcal{U}} Z + Z P_{\mathcal{V}} -
P_{\mathcal{U}} Z P_{\mathcal{V}}` onto the support tangent space associated with column and row
subspaces `\mathcal{U}, \mathcal{V} \le \mathbb{R}^n` (Eq. (39), `multiweight_main.tex`,
L773). -/
def supportProj {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  subspaceProjMatrix U * Z + Z * subspaceProjMatrix V -
    subspaceProjMatrix U * Z * subspaceProjMatrix V

/-- Definitional expansion of `supportProj`. -/
theorem supportProj_def {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V Z =
      subspaceProjMatrix U * Z + Z * subspaceProjMatrix V -
        subspaceProjMatrix U * Z * subspaceProjMatrix V := by rfl

/-- Orthogonal complement projection `\mathcal{P}_{T^\perp}(Z) =
P_{\mathcal{U}^\perp} Z P_{\mathcal{V}^\perp}` (Eq. (39), `multiweight_main.tex`, L773). -/
def supportOrthProj {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  subspaceOrthProjMatrix U * Z * subspaceOrthProjMatrix V

/-- Definitional expansion of `supportOrthProj`. -/
theorem supportOrthProj_def {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V Z = subspaceOrthProjMatrix U * Z * subspaceOrthProjMatrix V := by rfl

@[simp]
theorem supportProj_zero {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    supportProj U V 0 = 0 := by
  simp [supportProj_def]

@[simp]
theorem supportOrthProj_zero {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    supportOrthProj U V 0 = 0 := by
  simp [supportOrthProj_def]

/-- Additivity of `supportProj U V`. -/
theorem supportProj_add {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (Z₁ + Z₂) = supportProj U V Z₁ + supportProj U V Z₂ := by
  simp only [supportProj_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Additivity of `supportOrthProj U V`. -/
theorem supportOrthProj_add {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (Z₁ + Z₂) = supportOrthProj U V Z₁ + supportOrthProj U V Z₂ := by
  simp only [supportOrthProj_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `supportProj U V`. -/
theorem supportProj_smul {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (c • Z) = c • supportProj U V Z := by
  simp only [supportProj_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- Scalar homogeneity of `supportOrthProj U V`. -/
theorem supportOrthProj_smul {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (c • Z) = c • supportOrthProj U V Z := by
  simp only [supportOrthProj_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Subtraction linearity of `supportProj U V`. -/
theorem supportProj_sub {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (Z₁ - Z₂) = supportProj U V Z₁ - supportProj U V Z₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Z₂, supportProj_add, supportProj_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Subtraction linearity of `supportOrthProj U V`. -/
theorem supportOrthProj_sub {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (Z₁ - Z₂) = supportOrthProj U V Z₁ - supportOrthProj U V Z₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Z₂, supportOrthProj_add, supportOrthProj_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Complementary decomposition `\mathcal{P}_T(Z) + \mathcal{P}_{T^\perp}(Z) = Z`. -/
@[simp]
theorem supportProj_add_supportOrthProj {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V Z + supportOrthProj U V Z = Z := by
  rw [supportProj_def, supportOrthProj_def, subspaceOrthProjMatrix_def,
    subspaceOrthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one]
  abel

/-- Difference identity `Z - \mathcal{P}_T(Z) = \mathcal{P}_{T^\perp}(Z)`. -/
theorem sub_supportProj_eq_supportOrthProj {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Z - supportProj U V Z = supportOrthProj U V Z := by
  exact (eq_sub_of_add_eq' (supportProj_add_supportOrthProj U V Z)).symm

/-- Two-term orthogonal decomposition `\mathcal{P}_T(Z) =
P_{\mathcal{U}} Z + P_{\mathcal{U}^\perp} Z P_{\mathcal{V}}`. -/
theorem supportProj_eq_add_orth_mul {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V Z =
      subspaceProjMatrix U * Z + subspaceOrthProjMatrix U * Z * subspaceProjMatrix V := by
  rw [supportProj_def, subspaceOrthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  abel

/-- Three-block decomposition `\mathcal{P}_T(Z) = P_{\mathcal{U}} Z P_{\mathcal{V}} +
P_{\mathcal{U}} Z P_{\mathcal{V}^\perp} + P_{\mathcal{U}^\perp} Z P_{\mathcal{V}}` (repairing the
third summand of Eq. (38), `multiweight_main.tex`, L768–769). -/
theorem supportProj_eq_three_blocks {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V Z =
      subspaceProjMatrix U * Z * subspaceProjMatrix V +
        subspaceProjMatrix U * Z * subspaceOrthProjMatrix V +
        subspaceOrthProjMatrix U * Z * subspaceProjMatrix V := by
  rw [supportProj_eq_add_orth_mul, subspaceOrthProjMatrix_def (𝒰 := V), Matrix.mul_sub,
    Matrix.mul_one]
  abel

/-- Support subspace `T = \{Z \in \mathbb{R}^{n \times n} \mid \mathcal{P}_{T^\perp}(Z) = 0\}`
associated with column and row subspaces `\mathcal{U}, \mathcal{V} \le \mathbb{R}^n`
(Eqs. (38)–(39), `multiweight_main.tex`, L767–774). -/
def supportSubspace {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {Z | supportOrthProj U V Z = 0}
  zero_mem' := supportOrthProj_zero U V
  add_mem' {Z₁ Z₂} h₁ h₂ := by
    change supportOrthProj U V (Z₁ + Z₂) = 0
    rw [supportOrthProj_add, h₁, h₂, add_zero]
  smul_mem' c {Z} hZ := by
    change supportOrthProj U V (c • Z) = 0
    rw [supportOrthProj_smul, hZ, smul_zero]

@[simp]
theorem mem_supportSubspace_iff {n : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ supportSubspace U V ↔ supportOrthProj U V Z = 0 := by rfl

/-- Characterization of `supportSubspace U V` as the fixed-point subspace of `supportProj U V`. -/
theorem mem_supportSubspace_iff_supportProj_eq_self {n : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ supportSubspace U V ↔ supportProj U V Z = Z := by
  rw [mem_supportSubspace_iff, ← sub_supportProj_eq_supportOrthProj, sub_eq_zero, eq_comm]

/-- Three-block characterization of membership in `supportSubspace U V` (repairing Eq. (38),
`multiweight_main.tex`, L768–769). -/
theorem mem_supportSubspace_iff_three_blocks {n : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ supportSubspace U V ↔
      Z = subspaceProjMatrix U * Z * subspaceProjMatrix V +
        subspaceProjMatrix U * Z * subspaceOrthProjMatrix V +
        subspaceOrthProjMatrix U * Z * subspaceProjMatrix V := by
  rw [mem_supportSubspace_iff_supportProj_eq_self, supportProj_eq_three_blocks, eq_comm]

/-- Idempotence of `\mathcal{P}_{T^\perp}`. -/
@[simp]
theorem supportOrthProj_idem {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (supportOrthProj U V Z) = supportOrthProj U V Z := by
  rw [supportOrthProj_def, supportOrthProj_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (subspaceOrthProjMatrix U) (subspaceOrthProjMatrix U) Z,
    subspaceOrthProjMatrix_mul_self, Matrix.mul_assoc, Matrix.mul_assoc,
    subspaceOrthProjMatrix_mul_self, ← Matrix.mul_assoc]

/-- Mutual annihilation `\mathcal{P}_{T^\perp}(\mathcal{P}_T(Z)) = 0`. -/
@[simp]
theorem supportOrthProj_supportProj_eq_zero {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (supportProj U V Z) = 0 := by
  have h := supportOrthProj_add U V (supportProj U V Z) (supportOrthProj U V Z)
  rw [supportProj_add_supportOrthProj, supportOrthProj_idem] at h
  simpa using h.symm

/-- Mutual annihilation `\mathcal{P}_T(\mathcal{P}_{T^\perp}(Z)) = 0`. -/
@[simp]
theorem supportProj_supportOrthProj_eq_zero {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (supportOrthProj U V Z) = 0 := by
  have h := supportProj_add_supportOrthProj U V (supportOrthProj U V Z)
  rw [supportOrthProj_idem] at h
  simpa using h

/-- Idempotence of `\mathcal{P}_T`. -/
@[simp]
theorem supportProj_idem {n : ℕ} (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (supportProj U V Z) = supportProj U V Z := by
  have h := supportProj_add_supportOrthProj U V (supportProj U V Z)
  rw [supportOrthProj_supportProj_eq_zero, add_zero] at h
  exact h

/-- Frobenius self-adjointness of `supportOrthProj U V`. -/
theorem trace_transpose_supportOrthProj_mul {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    ((supportOrthProj U V Z₁)ᵀ * Z₂).trace = (Z₁ᵀ * supportOrthProj U V Z₂).trace := by
  rw [supportOrthProj_def, supportOrthProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    subspaceOrthProjMatrix_transpose, subspaceOrthProjMatrix_transpose, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Frobenius self-adjointness of `supportProj U V`. -/
theorem trace_transpose_supportProj_mul {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    ((supportProj U V Z₁)ᵀ * Z₂).trace = (Z₁ᵀ * supportProj U V Z₂).trace := by
  have h₁ : supportProj U V Z₁ = Z₁ - supportOrthProj U V Z₁ :=
    eq_sub_of_add_eq (supportProj_add_supportOrthProj U V Z₁)
  have h₂ : supportProj U V Z₂ = Z₂ - supportOrthProj U V Z₂ :=
    eq_sub_of_add_eq (supportProj_add_supportOrthProj U V Z₂)
  rw [h₁, h₂, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, trace_transpose_supportOrthProj_mul]

/-- Frobenius inner-product orthogonality between `supportProj U V Z₁` and
`supportOrthProj U V Z₂`. -/
theorem trace_transpose_supportProj_mul_supportOrthProj {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    ((supportProj U V Z₁)ᵀ * supportOrthProj U V Z₂).trace = 0 := by
  rw [trace_transpose_supportProj_mul, supportProj_supportOrthProj_eq_zero, Matrix.mul_zero,
    Matrix.trace_zero]

/-- Frobenius Pythagorean identity for `supportProj U V Z₁ + supportOrthProj U V Z₂`. -/
theorem matrixFrobNorm_supportProj_add_supportOrthProj_sq {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm (supportProj U V Z₁ + supportOrthProj U V Z₂) ^ 2 =
      matrixFrobNorm (supportProj U V Z₁) ^ 2 + matrixFrobNorm (supportOrthProj U V Z₂) ^ 2 := by
  exact matrixFrobNorm_add_sq_of_trace_eq_zero
    (trace_transpose_supportProj_mul_supportOrthProj U V Z₁ Z₂)

/-- Frobenius norm splitting `\|Z\|_F^2 = \|\mathcal{P}_T(Z)\|_F^2 +
\|\mathcal{P}_{T^\perp}(Z)\|_F^2`. -/
theorem matrixFrobNorm_sq_eq_supportProj_add_supportOrthProj {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (Z : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm Z ^ 2 =
      matrixFrobNorm (supportProj U V Z) ^ 2 + matrixFrobNorm (supportOrthProj U V Z) ^ 2 := by
  conv_lhs => rw [← supportProj_add_supportOrthProj U V Z]
  exact matrixFrobNorm_supportProj_add_supportOrthProj_sq U V Z Z

/-- Rank bound `\mathrm{rank}(\mathcal{P}_T(Z)) \le 2 r` whenever `\dim \mathcal{U} \le r` and
`\dim \mathcal{V} \le r` (Appendix B, `multiweight_main.tex`, L843, L861). -/
theorem rank_supportProj_le {n r : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    (supportProj U V Z).rank ≤ 2 * r := by
  rw [supportProj_eq_add_orth_mul]
  have h₁ : (subspaceProjMatrix U * Z).rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((rank_subspaceProjMatrix U).trans_le hU)
  have h₂ : (subspaceOrthProjMatrix U * Z * subspaceProjMatrix V).rank ≤ r :=
    (Matrix.rank_mul_le_right _ _).trans ((rank_subspaceProjMatrix V).trans_le hV)
  exact (Matrix.rank_add_le _ _).trans (by omega)

/-- Nuclear-to-Frobenius bound `\|\mathcal{P}_T(Z)\|_* \le \sqrt{2 r} \|\mathcal{P}_T(Z)\|_F`
whenever `\dim \mathcal{U} \le r` and `\dim \mathcal{V} \le r` (Appendix B,
`multiweight_main.tex`, L861). -/
theorem nuclearNorm_supportProj_le {n r : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (supportProj U V Z) ≤ Real.sqrt (2 * r) * matrixFrobNorm (supportProj U V Z) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
  refine (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius _).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  exact_mod_cast rank_supportProj_le hU hV Z

/-- For the column and row subspaces of `X_r`, `supportProj` agrees with
`Matrix.lowRankTangentProj X_r` (Appendix A-B, `multiweight_main.tex`, L766–773). -/
theorem supportProj_colSubspace_rowSubspace {n : ℕ} (X_r Z : Matrix (Fin n) (Fin n) ℝ) :
    supportProj (colSubspace X_r) (rowSubspace X_r) Z = X_r.lowRankTangentProj Z := by
  rw [supportProj_def, subspaceProjMatrix_colSubspace, subspaceProjMatrix_rowSubspace,
    Matrix.lowRankTangentProj_def]

/-- For the column and row subspaces of `X_r`, `supportOrthProj` equals
`Z - X_r.lowRankTangentProj Z`. -/
theorem supportOrthProj_colSubspace_rowSubspace {n : ℕ} (X_r Z : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj (colSubspace X_r) (rowSubspace X_r) Z = Z - X_r.lowRankTangentProj Z := by
  rw [← sub_supportProj_eq_supportOrthProj, supportProj_colSubspace_rowSubspace]

/-- For the column and row subspaces of `X_r`, `supportSubspace` agrees with
`Matrix.lowRankTangentSubspace X_r`. -/
theorem supportSubspace_colSubspace_rowSubspace {n : ℕ} (X_r : Matrix (Fin n) (Fin n) ℝ) :
    supportSubspace (colSubspace X_r) (rowSubspace X_r) = X_r.lowRankTangentSubspace := by
  ext Z
  rw [mem_supportSubspace_iff_supportProj_eq_self, supportProj_colSubspace_rowSubspace,
    Matrix.mem_lowRankTangentSubspace_iff]

/-- Coordinate support projection `\mathcal{P}_{\overline{T}}(\overline{Z})` zeroing the
bottom-right `(n - r) \times (n - r)` block (Eq. (43), `multiweight_main.tex`, L800–803). -/
def coordSupportProj {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 < r ∨ j.1 < r then Z i j else 0

/-- Definitional expansion of `coordSupportProj`. -/
theorem coordSupportProj_def {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    coordSupportProj r Z = Matrix.of fun i j ↦ if i.1 < r ∨ j.1 < r then Z i j else 0 := by rfl

@[simp]
theorem coordSupportProj_apply {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    coordSupportProj r Z i j = if i.1 < r ∨ j.1 < r then Z i j else 0 := by rfl

/-- Coordinate complement projection `\mathcal{P}_{\overline{T}^\perp}(\overline{Z})` retaining
only the bottom-right `(n - r) \times (n - r)` block (Eq. (43), `multiweight_main.tex`,
L804–807). -/
def coordSupportOrthProj {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if r ≤ i.1 ∧ r ≤ j.1 then Z i j else 0

/-- Definitional expansion of `coordSupportOrthProj`. -/
theorem coordSupportOrthProj_def {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    coordSupportOrthProj r Z = Matrix.of fun i j ↦ if r ≤ i.1 ∧ r ≤ j.1 then Z i j else 0 := by
  rfl

@[simp]
theorem coordSupportOrthProj_apply {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    coordSupportOrthProj r Z i j = if r ≤ i.1 ∧ r ≤ j.1 then Z i j else 0 := by rfl

private lemma coordSupportProj_eq_diag {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    let P := Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0)
    coordSupportProj r Z = P * Z + Z * P - P * Z * P := by
  intro P
  ext i j
  simp only [coordSupportProj_apply, P, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp [hi, hj]

/-- Orthogonal basis equivariance `\mathcal{P}_T(B_L \overline{Z} B_R^\top) =
B_L \mathcal{P}_{\overline{T}}(\overline{Z}) B_R^\top` (Eq. (44), `multiweight_main.tex`,
L811). -/
theorem supportProj_conj_orthogonal {n r : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hPU : subspaceProjMatrix U =
      B_L * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Lᵀ)
    (hPV : subspaceProjMatrix V =
      B_R * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Rᵀ)
    (Z_bar : Matrix (Fin n) (Fin n) ℝ) :
    supportProj U V (B_L * Z_bar * B_Rᵀ) = B_L * coordSupportProj r Z_bar * B_Rᵀ := by
  set P := Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0)
  rw [supportProj_def, hPU, hPV, coordSupportProj_eq_diag]
  have h1 : B_L * P * B_Lᵀ * (B_L * Z_bar * B_Rᵀ) = B_L * (P * Z_bar) * B_Rᵀ := by
    calc B_L * P * B_Lᵀ * (B_L * Z_bar * B_Rᵀ)
        = B_L * P * (B_Lᵀ * B_L) * Z_bar * B_Rᵀ := by simp only [Matrix.mul_assoc]
      _ = B_L * (P * Z_bar) * B_Rᵀ := by rw [hBL, Matrix.mul_one, Matrix.mul_assoc B_L P Z_bar]
  have h2 : B_L * Z_bar * B_Rᵀ * (B_R * P * B_Rᵀ) = B_L * (Z_bar * P) * B_Rᵀ := by
    calc B_L * Z_bar * B_Rᵀ * (B_R * P * B_Rᵀ)
        = B_L * Z_bar * (B_Rᵀ * B_R) * P * B_Rᵀ := by simp only [Matrix.mul_assoc]
      _ = B_L * (Z_bar * P) * B_Rᵀ := by rw [hBR, Matrix.mul_one, Matrix.mul_assoc B_L Z_bar P]
  have h3 : B_L * P * B_Lᵀ * (B_L * Z_bar * B_Rᵀ) * (B_R * P * B_Rᵀ) =
      B_L * (P * Z_bar * P) * B_Rᵀ := by
    rw [h1]
    calc B_L * (P * Z_bar) * B_Rᵀ * (B_R * P * B_Rᵀ)
        = B_L * (P * Z_bar) * (B_Rᵀ * B_R) * P * B_Rᵀ := by simp only [Matrix.mul_assoc]
      _ = B_L * (P * Z_bar * P) * B_Rᵀ := by
          rw [hBR, Matrix.mul_one, Matrix.mul_assoc B_L (P * Z_bar) P]
  rw [h3, h1, h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, P]

/-- Orthogonal basis equivariance `\mathcal{P}_{T^\perp}(B_L \overline{Z} B_R^\top) =
B_L \mathcal{P}_{\overline{T}^\perp}(\overline{Z}) B_R^\top` (Eq. (44), `multiweight_main.tex`,
L812). -/
theorem supportOrthProj_conj_orthogonal {n r : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B_L B_R : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B_Lᵀ * B_L = 1) (hBR : B_Rᵀ * B_R = 1)
    (hPU : subspaceProjMatrix U =
      B_L * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Lᵀ)
    (hPV : subspaceProjMatrix V =
      B_R * Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0) * B_Rᵀ)
    (Z_bar : Matrix (Fin n) (Fin n) ℝ) :
    supportOrthProj U V (B_L * Z_bar * B_Rᵀ) = B_L * coordSupportOrthProj r Z_bar * B_Rᵀ := by
  have hsum : coordSupportProj r Z_bar + coordSupportOrthProj r Z_bar = Z_bar := by
    ext i j
    simp only [Matrix.add_apply, coordSupportProj_apply, coordSupportOrthProj_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_le.mpr hi]
    · simp [hj, not_le.mpr hj]
    · simp [hi, hj, not_lt.mp hi, not_lt.mp hj]
  rw [← sub_supportProj_eq_supportOrthProj, supportProj_conj_orthogonal hBL hBR hPU hPV]
  have hZ : Z_bar - coordSupportProj r Z_bar = coordSupportOrthProj r Z_bar :=
    (eq_sub_of_add_eq' hsum).symm
  rw [← hZ, Matrix.mul_sub, Matrix.sub_mul]

end SupportProjections

/-! ### 2. SVD Block Partitioning and Tail Shifting Inequality -/

section SVDBlockPartition

/-- Singular-value diagonal slice for the `k`-th block (`k * \hat{r} \le j < (k + 1) * \hat{r}`)
of `Matrix.canonicalThinSVD W` (Eq. (45), `multiweight_main.tex`, L819). -/
def svdBlockDiag {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (j : Fin (min n n)) : ℝ :=
  if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then (Matrix.canonicalThinSVD W).s j else 0

/-- Definitional expansion of `svdBlockDiag`. -/
theorem svdBlockDiag_def {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    svdBlockDiag r_hat W k = fun j ↦
      if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then (Matrix.canonicalThinSVD W).s j else 0 := by
  rfl

@[simp]
theorem svdBlockDiag_apply {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (j : Fin (min n n)) :
    svdBlockDiag r_hat W k j =
      if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then (Matrix.canonicalThinSVD W).s j else 0 := by
  rfl

/-- The `k`-th SVD block `H_{k+1} = U_{k+1} \Sigma_{k+1} V_{k+1}^\top` of `W` of block size
`r_hat` (Eq. (45), `multiweight_main.tex`, L819–822). -/
def svdBlock {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.canonicalThinSVD W).U * Matrix.diagonal (svdBlockDiag r_hat W k) *
    (Matrix.canonicalThinSVD W).Vᵀ

/-- Definitional expansion of `svdBlock`. -/
theorem svdBlock_def {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    svdBlock r_hat W k =
      (Matrix.canonicalThinSVD W).U * Matrix.diagonal (svdBlockDiag r_hat W k) *
        (Matrix.canonicalThinSVD W).Vᵀ := by rfl

/-- Outer-product expansion of `svdBlock r_hat W k` over singular indices in
`[k * r_hat, (k + 1) * r_hat)` (Eq. (45), `multiweight_main.tex`, L820–822). -/
theorem svdBlock_eq_sum_vecMulVec {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    svdBlock r_hat W k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n n) ↦ k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat),
        (Matrix.canonicalThinSVD W).s j •
          Matrix.vecMulVec (fun a ↦ (Matrix.canonicalThinSVD W).U a j)
            (fun b ↦ (Matrix.canonicalThinSVD W).V b j) := by
  let D : Matrix.CompactSVD n n (min n n) :=
    ⟨(Matrix.canonicalThinSVD W).U, svdBlockDiag r_hat W k, (Matrix.canonicalThinSVD W).V⟩
  have heval : svdBlock r_hat W k = D.eval := by rfl
  rw [heval, D.eval_eq_sum_vecMulVec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat <;> simp [D, hj]

/-- Nonnegativity of `svdBlockDiag`. -/
theorem svdBlockDiag_nonneg {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (j : Fin (min n n)) : 0 ≤ svdBlockDiag r_hat W k j := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  rw [svdBlockDiag_apply]
  split_ifs
  · exact hD.1.2.2.1 j
  · exact le_rfl

private lemma svdBlock_interval_disjoint {r_hat k₁ k₂ m : ℕ} (hne : k₁ ≠ k₂)
    (h₁ : k₁ * r_hat ≤ m ∧ m < (k₁ + 1) * r_hat)
    (h₂ : k₂ * r_hat ≤ m ∧ m < (k₂ + 1) * r_hat) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ + 1) * r_hat ≤ k₂ * r_hat := Nat.mul_le_mul_right r_hat (Nat.succ_le_of_lt hlt)
    omega
  · have hle : (k₂ + 1) * r_hat ≤ k₁ * r_hat := Nat.mul_le_mul_right r_hat (Nat.succ_le_of_lt hgt)
    omega

private lemma svdBlockDiag_mul_eq_zero_of_ne {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (fun j ↦ svdBlockDiag r_hat W k₁ j * svdBlockDiag r_hat W k₂ j) = 0 := by
  funext j
  simp only [svdBlockDiag_apply, Pi.zero_apply]
  split_ifs with h₁ h₂
  · exact False.elim (svdBlock_interval_disjoint hne h₁ h₂)
  · ring
  · ring
  · ring

/-- Column-space orthogonality `H_i^\top H_j = 0` for distinct SVD blocks (Eq. (47),
`multiweight_main.tex`, L831). -/
theorem svdBlock_transpose_mul_eq_zero_of_ne {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (svdBlock r_hat W k₁)ᵀ * svdBlock r_hat W k₂ = 0 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hU : (Matrix.canonicalThinSVD W).Uᵀ * (Matrix.canonicalThinSVD W).U = 1 :=
    Matrix.isOrthonormalCols_iff.mp hD.1.1
  rw [svdBlock_def, svdBlock_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    (Matrix.canonicalThinSVD W).V *
        (Matrix.diagonal (svdBlockDiag r_hat W k₁) * (Matrix.canonicalThinSVD W).Uᵀ) *
        ((Matrix.canonicalThinSVD W).U * Matrix.diagonal (svdBlockDiag r_hat W k₂) *
          (Matrix.canonicalThinSVD W).Vᵀ)
        = (Matrix.canonicalThinSVD W).V * Matrix.diagonal (svdBlockDiag r_hat W k₁) *
            ((Matrix.canonicalThinSVD W).Uᵀ * (Matrix.canonicalThinSVD W).U) *
            Matrix.diagonal (svdBlockDiag r_hat W k₂) * (Matrix.canonicalThinSVD W).Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.canonicalThinSVD W).V *
          (Matrix.diagonal (svdBlockDiag r_hat W k₁) *
            Matrix.diagonal (svdBlockDiag r_hat W k₂)) *
          (Matrix.canonicalThinSVD W).Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal, svdBlockDiag_mul_eq_zero_of_ne r_hat W hne]
          simp

/-- Row-space orthogonality `H_i H_j^\top = 0` for distinct SVD blocks (repairing the missing
transpose in Eq. (47), `multiweight_main.tex`, L831). -/
theorem svdBlock_mul_transpose_eq_zero_of_ne {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    svdBlock r_hat W k₁ * (svdBlock r_hat W k₂)ᵀ = 0 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hV : (Matrix.canonicalThinSVD W).Vᵀ * (Matrix.canonicalThinSVD W).V = 1 :=
    Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  rw [svdBlock_def, svdBlock_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    (Matrix.canonicalThinSVD W).U * Matrix.diagonal (svdBlockDiag r_hat W k₁) *
        (Matrix.canonicalThinSVD W).Vᵀ *
        ((Matrix.canonicalThinSVD W).V *
          (Matrix.diagonal (svdBlockDiag r_hat W k₂) * (Matrix.canonicalThinSVD W).Uᵀ))
        = (Matrix.canonicalThinSVD W).U * Matrix.diagonal (svdBlockDiag r_hat W k₁) *
            ((Matrix.canonicalThinSVD W).Vᵀ * (Matrix.canonicalThinSVD W).V) *
            Matrix.diagonal (svdBlockDiag r_hat W k₂) * (Matrix.canonicalThinSVD W).Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.canonicalThinSVD W).U *
          (Matrix.diagonal (svdBlockDiag r_hat W k₁) *
            Matrix.diagonal (svdBlockDiag r_hat W k₂)) *
          (Matrix.canonicalThinSVD W).Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal, svdBlockDiag_mul_eq_zero_of_ne r_hat W hne]
          simp

/-- For `r_hat > 0` and `k \ge n`, the `k`-th SVD block vanishes identically. -/
theorem svdBlock_eq_zero_of_le {n r_hat k : ℕ} (hr_hat : 0 < r_hat) (hk : n ≤ k)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    svdBlock r_hat W k = 0 := by
  have hdiag : svdBlockDiag r_hat W k = 0 := by
    funext j
    have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (min_le_left n n)
    have hkr : k * 1 ≤ k * r_hat := Nat.mul_le_mul_left k hr_hat
    have hnot : ¬ (k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat) := by omega
    simp [svdBlockDiag_apply, hnot]
  simp [svdBlock_def, hdiag]

private lemma sum_svdBlockDiag_range {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin (min n n)) :
    ∑ k ∈ Finset.range n, svdBlockDiag r_hat W k j = (Matrix.canonicalThinSVD W).s j := by
  let k₀ : ℕ := j.1 / r_hat
  have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (min_le_left n n)
  have hk₀_mem : k₀ ∈ Finset.range n :=
    Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self j.1 r_hat) hj_lt)
  have hk₀_in : k₀ * r_hat ≤ j.1 ∧ j.1 < (k₀ + 1) * r_hat := by
    have hmod := Nat.div_add_mod j.1 r_hat
    have hlt := Nat.mod_lt j.1 hr_hat
    have hmul : (k₀ + 1) * r_hat = r_hat * k₀ + r_hat := by ring
    have hmul₀ : k₀ * r_hat = r_hat * k₀ := Nat.mul_comm k₀ r_hat
    dsimp only [k₀] at hmul hmul₀ ⊢
    omega
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀_in]
  · intro k _ hne
    have hnot : ¬ (k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat) := fun hk_in ↦
      svdBlock_interval_disjoint hne hk_in hk₀_in
    simp [svdBlockDiag_apply, hnot]
  · intro hnot
    exact False.elim (hnot hk₀_mem)

/-- Partition of unity `\sum_{k=0}^{n-1} H_{k+1} = W` for `r_hat > 0` (Eq. (46),
`multiweight_main.tex`, L826). -/
theorem sum_svdBlock_range {n r_hat : ℕ} (hr_hat : 0 < r_hat) (W : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k ∈ Finset.range n, svdBlock r_hat W k = W := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  simp_rw [svdBlock_def, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hdiag : (∑ k ∈ Finset.range n, Matrix.diagonal (svdBlockDiag r_hat W k)) =
      Matrix.diagonal (Matrix.canonicalThinSVD W).s := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, ← sum_svdBlockDiag_range hr_hat W i]
      exact Finset.sum_congr rfl fun k _ ↦ Matrix.diagonal_apply_eq _ _
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]
  exact hD.1.2.2.2.symm

/-- Head-plus-tail splitting `H_1 + \sum_{k=1}^{n-1} H_{k+1} = W` valid for all `n` (including
`n = 0`). -/
theorem svdBlock_zero_add_sum_tail {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    svdBlock r_hat W 0 + ∑ k ∈ Finset.Ico 1 n, svdBlock r_hat W k = W := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact i.elim0
  · rw [← Finset.sum_eq_sum_Ico_succ_bot hn, ← Finset.range_eq_Ico]
    exact sum_svdBlock_range hr_hat W

/-- Full Appendix B error decomposition `(H_0 + H_1) + \sum_{i \ge 2} H_i = H` (Eq. (46),
`multiweight_main.tex`, L826). -/
theorem supportProj_add_svdBlock_zero_add_tail {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (H : Matrix (Fin n) (Fin n) ℝ) :
    (supportProj U V H + svdBlock r_hat (supportOrthProj U V H) 0) +
      ∑ k ∈ Finset.Ico 1 n, svdBlock r_hat (supportOrthProj U V H) k = H := by
  rw [add_assoc, svdBlock_zero_add_sum_tail hr_hat, supportProj_add_supportOrthProj]

/-- Left annihilation of `W` propagates to every SVD block `svdBlock r_hat W k`. -/
theorem mul_svdBlock_eq_zero_of_mul_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hAW : A * W = 0) (r_hat k : ℕ) :
    A * svdBlock r_hat W k = 0 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hV : (Matrix.canonicalThinSVD W).Vᵀ * (Matrix.canonicalThinSVD W).V = 1 :=
    Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  let ind : Fin (min n n) → ℝ :=
    fun j ↦ if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then 1 else 0
  have hfac : Matrix.diagonal (svdBlockDiag r_hat W k) =
      Matrix.diagonal (Matrix.canonicalThinSVD W).s * Matrix.diagonal ind := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; simp only [svdBlockDiag_apply, ind]; split_ifs <;> ring
  have hADUs : A * (Matrix.canonicalThinSVD W).U *
      Matrix.diagonal (Matrix.canonicalThinSVD W).s = 0 := by
    calc A * (Matrix.canonicalThinSVD W).U * Matrix.diagonal (Matrix.canonicalThinSVD W).s
        = A * (Matrix.canonicalThinSVD W).U * Matrix.diagonal (Matrix.canonicalThinSVD W).s *
            ((Matrix.canonicalThinSVD W).Vᵀ * (Matrix.canonicalThinSVD W).V) := by
          rw [hV, Matrix.mul_one]
      _ = (A * ((Matrix.canonicalThinSVD W).U * Matrix.diagonal (Matrix.canonicalThinSVD W).s *
            (Matrix.canonicalThinSVD W).Vᵀ)) * (Matrix.canonicalThinSVD W).V := by
          simp only [Matrix.mul_assoc]
      _ = (A * W) * (Matrix.canonicalThinSVD W).V := by
          rw [← CompactSVD.eval_def, ← hD.1.2.2.2]
      _ = 0 := by rw [hAW, Matrix.zero_mul]
  calc A * svdBlock r_hat W k
      = (A * (Matrix.canonicalThinSVD W).U * Matrix.diagonal (Matrix.canonicalThinSVD W).s) *
          Matrix.diagonal ind * (Matrix.canonicalThinSVD W).Vᵀ := by
        rw [svdBlock_def, hfac]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hADUs, Matrix.zero_mul, Matrix.zero_mul]

/-- Right annihilation of `W` propagates to every SVD block `svdBlock r_hat W k`. -/
theorem svdBlock_mul_eq_zero_of_mul_eq_zero {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hWB : W * B = 0) (r_hat k : ℕ) :
    svdBlock r_hat W k * B = 0 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hU : (Matrix.canonicalThinSVD W).Uᵀ * (Matrix.canonicalThinSVD W).U = 1 :=
    Matrix.isOrthonormalCols_iff.mp hD.1.1
  let ind : Fin (min n n) → ℝ :=
    fun j ↦ if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then 1 else 0
  have hfac : Matrix.diagonal (svdBlockDiag r_hat W k) =
      Matrix.diagonal ind * Matrix.diagonal (Matrix.canonicalThinSVD W).s := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; simp only [svdBlockDiag_apply, ind]; split_ifs <;> ring
  have hsVB : Matrix.diagonal (Matrix.canonicalThinSVD W).s *
      (Matrix.canonicalThinSVD W).Vᵀ * B = 0 := by
    calc Matrix.diagonal (Matrix.canonicalThinSVD W).s * (Matrix.canonicalThinSVD W).Vᵀ * B
        = ((Matrix.canonicalThinSVD W).Uᵀ * (Matrix.canonicalThinSVD W).U) *
            Matrix.diagonal (Matrix.canonicalThinSVD W).s *
            (Matrix.canonicalThinSVD W).Vᵀ * B := by
          rw [hU, Matrix.one_mul]
      _ = (Matrix.canonicalThinSVD W).Uᵀ *
            (((Matrix.canonicalThinSVD W).U * Matrix.diagonal (Matrix.canonicalThinSVD W).s *
              (Matrix.canonicalThinSVD W).Vᵀ) * B) := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.canonicalThinSVD W).Uᵀ * (W * B) := by
          rw [← CompactSVD.eval_def, ← hD.1.2.2.2]
      _ = 0 := by rw [hWB, Matrix.mul_zero]
  calc svdBlock r_hat W k * B
      = (Matrix.canonicalThinSVD W).U * Matrix.diagonal ind *
          (Matrix.diagonal (Matrix.canonicalThinSVD W).s *
            (Matrix.canonicalThinSVD W).Vᵀ * B) := by
        rw [svdBlock_def, hfac]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsVB, Matrix.mul_zero]

/-- Every SVD block of `supportOrthProj U V H` lies in `(supportSubspace U V)^\perp`, i.e., is
fixed by `supportOrthProj U V`. -/
@[simp]
theorem supportOrthProj_svdBlock_supportOrthProj {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r_hat : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    supportOrthProj U V (svdBlock r_hat (supportOrthProj U V H) k) =
      svdBlock r_hat (supportOrthProj U V H) k := by
  have hL : subspaceProjMatrix U * supportOrthProj U V H = 0 := by
    rw [supportOrthProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      subspaceProjMatrix_mul_subspaceOrthProjMatrix, Matrix.zero_mul, Matrix.zero_mul]
  have hR : supportOrthProj U V H * subspaceProjMatrix V = 0 := by
    rw [supportOrthProj_def, Matrix.mul_assoc,
      subspaceOrthProjMatrix_mul_subspaceProjMatrix, Matrix.mul_zero]
  have hBL := mul_svdBlock_eq_zero_of_mul_eq_zero hL r_hat k
  have hBR := svdBlock_mul_eq_zero_of_mul_eq_zero hR r_hat k
  rw [supportOrthProj_def, subspaceOrthProjMatrix_def, subspaceOrthProjMatrix_def,
    Matrix.sub_mul, Matrix.one_mul, hBL, sub_zero, Matrix.mul_sub, Matrix.mul_one, hBR, sub_zero]

/-- Every SVD block of `supportOrthProj U V H` is annihilated by `supportProj U V`. -/
@[simp]
theorem supportProj_svdBlock_supportOrthProj_eq_zero {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r_hat : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    supportProj U V (svdBlock r_hat (supportOrthProj U V H) k) = 0 := by
  conv_lhs => rw [← supportOrthProj_svdBlock_supportOrthProj U V r_hat H k]
  exact supportProj_supportOrthProj_eq_zero U V _

/-- Frobenius Pythagorean identity `\|H_0 + H_{k+1}\|_F^2 = \|H_0\|_F^2 + \|H_{k+1}\|_F^2` for
`H_0 = \mathcal{P}_T(Z)` and any SVD block `H_{k+1}` of `\mathcal{P}_{T^\perp}(H)`
(Appendix B, `multiweight_main.tex`, L861). -/
theorem matrixFrobNorm_supportProj_add_svdBlock_sq {n : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r_hat : ℕ)
    (Z H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matrixFrobNorm (supportProj U V Z + svdBlock r_hat (supportOrthProj U V H) k) ^ 2 =
      matrixFrobNorm (supportProj U V Z) ^ 2 +
        matrixFrobNorm (svdBlock r_hat (supportOrthProj U V H) k) ^ 2 := by
  conv_lhs => rw [← supportOrthProj_svdBlock_supportOrthProj U V r_hat H k]
  rw [matrixFrobNorm_supportProj_add_supportOrthProj_sq,
    supportOrthProj_svdBlock_supportOrthProj]

private lemma card_svdBlock_indices_le {n : ℕ} (r_hat k : ℕ) :
    (Finset.univ.filter fun j : Fin (min n n) ↦ k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat).card ≤
      r_hat := by
  let S := Finset.univ.filter fun j : Fin (min n n) ↦ k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 - k * r_hat = b.1 - k * r_hat → a = b := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    exact Fin.ext (by omega)
  have hmaps : ∀ a ∈ S, a.1 - k * r_hat ∈ Finset.range r_hat := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    have hmul : (k + 1) * r_hat = k * r_hat + r_hat := by ring
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.card_le_card_of_injOn (fun j : Fin (min n n) ↦ j.1 - k * r_hat) hmaps hinj).trans
    (Finset.card_range r_hat).le

/-- Rank bound `\mathrm{rank}(H_{k+1}) \le \hat{r}` for every SVD block (Appendix B,
`multiweight_main.tex`, L844). -/
theorem rank_svdBlock_le {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (svdBlock r_hat W k).rank ≤ r_hat := by
  rw [svdBlock_def]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (card_svdBlock_indices_le r_hat k)
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨Finset.mem_univ j, ?_⟩
  by_contra hnot
  exact hj.2 (by simp [hnot])

/-- Combined rank bound `\mathrm{rank}(\mathcal{P}_T(Z) + H_{k+1}) \le 2 r + \hat{r}`
(Appendix B, `multiweight_main.tex`, L843). -/
theorem rank_supportProj_add_svdBlock_le {n r r_hat : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (Z W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (supportProj U V Z + svdBlock r_hat W k).rank ≤ 2 * r + r_hat := by
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_supportProj_le hU hV Z) (rank_svdBlock_le r_hat W k))

/-- Exact nuclear norm `\|H_{k+1}\|_*` of the `k`-th SVD block as the sum of its singular values.
-/
theorem nuclearNorm_svdBlock {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    nuclearNorm (svdBlock r_hat W k) = ∑ j : Fin (min n n), svdBlockDiag r_hat W k j := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  rw [svdBlock_def]
  exact Matrix.nuclearNorm_of_svd (Matrix.isOrthonormalCols_iff.mp hD.1.1)
    (Matrix.isOrthonormalCols_iff.mp hD.1.2.1) (svdBlockDiag_nonneg r_hat W k)

/-- Exact squared Frobenius norm `\|H_{k+1}\|_F^2` of the `k`-th SVD block as the sum of squared
singular values in block `k`. -/
theorem matrixFrobNorm_svdBlock_sq {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matrixFrobNorm (svdBlock r_hat W k) ^ 2 =
      ∑ j : Fin (min n n), svdBlockDiag r_hat W k j ^ 2 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  let Dk : Matrix.CompactSVD n n (min n n) :=
    ⟨(Matrix.canonicalThinSVD W).U, svdBlockDiag r_hat W k, (Matrix.canonicalThinSVD W).V⟩
  have hDk : Dk.IsCompactSVD (svdBlock r_hat W k) :=
    ⟨hD.1.1, hD.1.2.1, svdBlockDiag_nonneg r_hat W k, rfl⟩
  rw [Matrix.matrixFrobNorm_sq]
  simpa only [Real.norm_eq_abs, sq_abs] using hDk.sum_sq_eq_sum_sq_entries.symm

/-- Nuclear-norm additivity `\|\sum_{k \in s} H_{k+1}\|_* = \sum_{k \in s} \|H_{k+1}\|_*` across
distinct SVD blocks (Eq. (50), `multiweight_main.tex`, L849). -/
theorem nuclearNorm_sum_svdBlock {n : ℕ} (r_hat : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset ℕ) :
    nuclearNorm (∑ k ∈ s, svdBlock r_hat W k) =
      ∑ k ∈ s, nuclearNorm (svdBlock r_hat W k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    refine Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero ?_ ?_
    · rw [Matrix.transpose_sum, Matrix.mul_sum]
      exact Finset.sum_eq_zero fun b hb ↦
        svdBlock_mul_transpose_eq_zero_of_ne r_hat W (fun hab ↦ hat (hab ▸ hb))
    · rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun b hb ↦
        svdBlock_transpose_mul_eq_zero_of_ne r_hat W (fun hab ↦ hat (hab ▸ hb))

/-- Sum of nuclear norms of all SVD blocks equals `nuclearNorm W` (Eq. (50),
`multiweight_main.tex`, L849–850). -/
theorem sum_nuclearNorm_svdBlock_range {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k ∈ Finset.range n, nuclearNorm (svdBlock r_hat W k) = nuclearNorm W := by
  rw [← nuclearNorm_sum_svdBlock, sum_svdBlock_range hr_hat]

/-- **SVD block shifting inequality**: for every `k \ge 1` and `r_hat > 0`,
`\|H_{k+1}\|_F \le \|H_k\|_* / \sqrt{\hat{r}}` (Eq. (50), `multiweight_main.tex`, L848–849). -/
theorem matrixFrobNorm_svdBlock_le_prev_nuclearNorm_div_sqrt {n r_hat k : ℕ}
    (hr_hat : 0 < r_hat) (hk : 1 ≤ k) (W : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm (svdBlock r_hat W k) ≤
      nuclearNorm (svdBlock r_hat W (k - 1)) / Real.sqrt r_hat := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hr_pos : (0 : ℝ) < (r_hat : ℝ) := Nat.cast_pos.mpr hr_hat
  by_cases hkn : n ≤ k * r_hat
  · have hzero : matrixFrobNorm (svdBlock r_hat W k) ^ 2 = 0 := by
      rw [matrixFrobNorm_svdBlock_sq]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (min_le_left n n)
      have hnot : ¬ (k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat) := by omega
      simp [svdBlockDiag_apply, hnot]
    have hf0 : matrixFrobNorm (svdBlock r_hat W k) = 0 := sq_eq_zero_iff.mp hzero
    rw [hf0]
    exact div_nonneg (Matrix.nuclearNorm_nonneg _) (Real.sqrt_nonneg _)
  · push Not at hkn
    have hk_eq : (k - 1 + 1) * r_hat = k * r_hat := by rw [Nat.sub_add_cancel hk]
    let idx : ∀ m : ℕ, m < r_hat → Fin (min n n) := fun m hm ↦
      ⟨(k - 1) * r_hat + m, by
        rw [min_self]
        have h1 : (k - 1) * r_hat + m < (k - 1) * r_hat + r_hat := Nat.add_lt_add_left hm _
        have h2 : (k - 1) * r_hat + r_hat = k * r_hat := by
          calc (k - 1) * r_hat + r_hat = (k - 1 + 1) * r_hat := by ring
            _ = k * r_hat := hk_eq
        omega⟩
    have hprev_ge : (∑ m ∈ Finset.range r_hat,
        if hm : m < r_hat then (Matrix.canonicalThinSVD W).s (idx m hm) else 0) ≤
        nuclearNorm (svdBlock r_hat W (k - 1)) := by
      rw [nuclearNorm_svdBlock]
      let img := Finset.univ.filter fun l : Fin (min n n) ↦
        (k - 1) * r_hat ≤ l.1 ∧ l.1 < (k - 1 + 1) * r_hat
      have hsub : ∑ l ∈ img, svdBlockDiag r_hat W (k - 1) l ≤
          ∑ l : Fin (min n n), svdBlockDiag r_hat W (k - 1) l :=
        Finset.sum_le_univ_sum_of_nonneg (svdBlockDiag_nonneg r_hat W (k - 1))
      refine le_trans ?_ hsub
      refine le_of_eq (Finset.sum_nbij' (fun m ↦ if hm : m < r_hat then idx m hm else ⟨0, by
          rw [min_self]; omega⟩) (fun l ↦ l.1 - (k - 1) * r_hat) ?_ ?_ ?_ ?_ ?_)
      · intro m hm
        have hmr : m < r_hat := Finset.mem_range.mp hm
        simp only [hmr, ↓reduceDIte, img, Finset.mem_filter, Finset.mem_univ, true_and, idx]
        have hmul : (k - 1 + 1) * r_hat = (k - 1) * r_hat + r_hat := by ring
        omega
      · intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        have hmul : (k - 1 + 1) * r_hat = (k - 1) * r_hat + r_hat := by ring
        exact Finset.mem_range.mpr (by omega)
      · intro m hm
        have hmr : m < r_hat := Finset.mem_range.mp hm
        simp [hmr, idx]
      · intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        have hlt : l.1 - (k - 1) * r_hat < r_hat := by
          have hmul : (k - 1 + 1) * r_hat = (k - 1) * r_hat + r_hat := by ring
          omega
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp [idx]; omega)
      · intro m hm
        have hmr : m < r_hat := Finset.mem_range.mp hm
        have hin : (k - 1) * r_hat ≤ (idx m hmr).1 ∧ (idx m hmr).1 < (k - 1 + 1) * r_hat := by
          have hmul : (k - 1 + 1) * r_hat = (k - 1) * r_hat + r_hat := by ring
          dsimp [idx]
          omega
        simp [hmr, svdBlockDiag_apply, hin]
    have hentry_le : ∀ j : Fin (min n n),
        svdBlockDiag r_hat W k j ≤
          if k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat then
            nuclearNorm (svdBlock r_hat W (k - 1)) / (r_hat : ℝ)
          else 0 := by
      intro j
      rw [svdBlockDiag_apply]
      split_ifs with hj
      · rw [le_div_iff₀ hr_pos, mul_comm]
        have hsum_const : (r_hat : ℝ) * (Matrix.canonicalThinSVD W).s j =
            ∑ m ∈ Finset.range r_hat, (Matrix.canonicalThinSVD W).s j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum_const]
        refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hprev_ge
        have hmr : m < r_hat := Finset.mem_range.mp hm
        simp only [hmr, ↓reduceDIte]
        refine hD.2 (Fin.mk_le_mk.mpr ?_)
        have hmul : (k - 1) * r_hat + r_hat = k * r_hat := by
          calc (k - 1) * r_hat + r_hat = (k - 1 + 1) * r_hat := by ring
            _ = k * r_hat := hk_eq
        change (k - 1) * r_hat + m ≤ j.1
        omega
      · exact le_rfl
    have hsq_le : matrixFrobNorm (svdBlock r_hat W k) ^ 2 ≤
        (nuclearNorm (svdBlock r_hat W (k - 1)) / Real.sqrt r_hat) ^ 2 := by
      rw [matrixFrobNorm_svdBlock_sq]
      let S := Finset.univ.filter fun j : Fin (min n n) ↦ k * r_hat ≤ j.1 ∧ j.1 < (k + 1) * r_hat
      let B := nuclearNorm (svdBlock r_hat W (k - 1)) / (r_hat : ℝ)
      have h1 : ∑ j : Fin (min n n), svdBlockDiag r_hat W k j ^ 2 ≤
          ∑ j : Fin (min n n), (if j ∈ S then B ^ 2 else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle := pow_le_pow_left₀ (svdBlockDiag_nonneg r_hat W k j) (hentry_le j) 2
        simpa only [S, B, Finset.mem_filter, Finset.mem_univ, true_and]
          using hle.trans_eq (by split_ifs <;> ring)
      have h2 : ∑ j : Fin (min n n), (if j ∈ S then B ^ 2 else 0) = (S.card : ℝ) * B ^ 2 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ (r_hat : ℝ) := by exact_mod_cast card_svdBlock_indices_le r_hat k
      calc ∑ j : Fin (min n n), svdBlockDiag r_hat W k j ^ 2
          ≤ (S.card : ℝ) * B ^ 2 := h1.trans_eq h2
        _ ≤ (r_hat : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B)
        _ = (nuclearNorm (svdBlock r_hat W (k - 1)) / Real.sqrt r_hat) ^ 2 := by
            dsimp [B]
            rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg r_hat)]
            field_simp [hr_pos.ne']
    exact (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _)
      (div_nonneg (Matrix.nuclearNorm_nonneg _) (Real.sqrt_nonneg _))).mp hsq_le

/-- **Tail Frobenius sum bound**: `\sum_{k=1}^{n-1} \|H_{k+1}\|_F \le \|W\|_* / \sqrt{\hat{r}}`
for `r_hat > 0` (Eqs. (50), (55), `multiweight_main.tex`, L848–850, L882). -/
theorem sum_tail_matrixFrobNorm_svdBlock_le {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k ∈ Finset.Ico 1 n, matrixFrobNorm (svdBlock r_hat W k) ≤
      nuclearNorm W / Real.sqrt r_hat := by
  calc ∑ k ∈ Finset.Ico 1 n, matrixFrobNorm (svdBlock r_hat W k)
      ≤ ∑ k ∈ Finset.Ico 1 n, nuclearNorm (svdBlock r_hat W (k - 1)) / Real.sqrt r_hat :=
        Finset.sum_le_sum fun k hk ↦
          matrixFrobNorm_svdBlock_le_prev_nuclearNorm_div_sqrt hr_hat (Finset.mem_Ico.mp hk).1 W
    _ = (∑ k ∈ Finset.Ico 1 n, nuclearNorm (svdBlock r_hat W (k - 1))) / Real.sqrt r_hat := by
        rw [Finset.sum_div]
    _ = (∑ m ∈ Finset.range (n - 1), nuclearNorm (svdBlock r_hat W m)) / Real.sqrt r_hat := by
        congr 1
        refine Finset.sum_nbij (· - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
        · have hk' := Finset.mem_Ico.mp hk
          exact Finset.mem_range.mpr (by omega)
        · have ha' := Finset.mem_Ico.mp ha
          have hb' := Finset.mem_Ico.mp hb
          dsimp at h
          omega
        · have hm' := Finset.mem_range.mp hm
          exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    _ ≤ (∑ m ∈ Finset.range n, nuclearNorm (svdBlock r_hat W m)) / Real.sqrt r_hat := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le n 1)) fun _ _ _ ↦ Matrix.nuclearNorm_nonneg _
    _ = nuclearNorm W / Real.sqrt r_hat := by rw [sum_nuclearNorm_svdBlock_range hr_hat]

/-- Frobenius norm of the tail sum `\|\sum_{k=1}^{n-1} H_{k+1}\|_F \le \|W\|_* / \sqrt{\hat{r}}`
(Eq. (55), `multiweight_main.tex`, L882). -/
theorem matrixFrobNorm_sum_tail_svdBlock_le {n r_hat : ℕ} (hr_hat : 0 < r_hat)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm (∑ k ∈ Finset.Ico 1 n, svdBlock r_hat W k) ≤
      nuclearNorm W / Real.sqrt r_hat := by
  have htri : ∀ s : Finset ℕ,
      matrixFrobNorm (∑ k ∈ s, svdBlock r_hat W k) ≤
        ∑ k ∈ s, matrixFrobNorm (svdBlock r_hat W k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact (Matrix.matrixFrobNorm_add_le _ _).trans (add_le_add le_rfl ih)
  exact (htri (Finset.Ico 1 n)).trans (sum_tail_matrixFrobNorm_svdBlock_le hr_hat W)

end SVDBlockPartition

/-! ### 3. Von Neumann Projection Bound -/

section VonNeumannProjectionBound

/-- If `W - Z` is Frobenius-orthogonal to `Z`, then `\mathrm{Tr}(W^\top Z) = \|Z\|_F^2`. -/
theorem trace_transpose_mul_eq_matrixFrobNorm_sq_of_sub_orth {n : ℕ}
    {W Z : Matrix (Fin n) (Fin n) ℝ} (horth : ((W - Z)ᵀ * Z).trace = 0) :
    (Wᵀ * Z).trace = matrixFrobNorm Z ^ 2 := by
  rw [matrixFrobNorm_sq_eq_trace_transpose_mul]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at horth
  exact horth

/-- **Von Neumann Frobenius projection bound**: if `\mathrm{Tr}(W^\top Z) = \|Z\|_F^2` and
`\mathrm{rank}(Z) \le \hat{r}`, then `\|Z\|_F \le \|H_1\|_F` where `H_1 = svdBlock r_hat W 0`
contains the `\hat{r}` leading singular modes of `W` (Appendix B, `multiweight_main.tex`,
L861). -/
theorem matrixFrobNorm_le_svdBlock_zero_of_trace_eq {n r_hat : ℕ}
    {W Z : Matrix (Fin n) (Fin n) ℝ}
    (htr : (Wᵀ * Z).trace = matrixFrobNorm Z ^ 2) (hrank : Z.rank ≤ r_hat) :
    matrixFrobNorm Z ≤ matrixFrobNorm (svdBlock r_hat W 0) := by
  have hDW := Matrix.isOrderedThinSVD_canonicalThinSVD W
  have hDZ := Matrix.isOrderedThinSVD_canonicalThinSVD Z
  have hvn := Matrix.trace_transpose_mul_le_sum_mul_singularValues_fin W Z
  rw [htr] at hvn
  have hsum_eq : (∑ i : Fin (min n n),
        (Matrix.toEuclideanLin W).singularValues i *
          (Matrix.toEuclideanLin Z).singularValues i) =
      ∑ i : Fin (min n n), svdBlockDiag r_hat W 0 i * (Matrix.canonicalThinSVD Z).s i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hDW.singularValues_eq i, ← hDZ.singularValues_eq i]
    by_cases hi : i.1 < r_hat
    · simp [svdBlockDiag_apply, hi]
    · have hnot_pos : ¬ (0 < (Matrix.canonicalThinSVD Z).s i) := by
        rw [hDZ.singularValues_pos_iff_lt_rank i]
        omega
      have hs0 : (Matrix.canonicalThinSVD Z).s i = 0 :=
        le_antisymm (not_lt.mp hnot_pos) (hDZ.1.2.2.1 i)
      rw [hs0, mul_zero, mul_zero]
  rw [hsum_eq] at hvn
  have hZ_sq : ∑ i : Fin (min n n), (Matrix.canonicalThinSVD Z).s i ^ 2 =
      matrixFrobNorm Z ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using hDZ.1.sum_sq_eq_sum_sq_entries
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (svdBlockDiag r_hat W 0) (Matrix.canonicalThinSVD Z).s
  rw [← matrixFrobNorm_svdBlock_sq, hZ_sq] at hcs
  have hpow : (matrixFrobNorm Z ^ 2) ^ 2 ≤
      matrixFrobNorm (svdBlock r_hat W 0) ^ 2 * matrixFrobNorm Z ^ 2 :=
    (pow_le_pow_left₀ (sq_nonneg _) hvn 2).trans hcs
  by_cases hZ0 : matrixFrobNorm Z = 0
  · rw [hZ0]
    exact Matrix.matrixFrobNorm_nonneg _
  · have hZ2_pos : 0 < matrixFrobNorm Z ^ 2 := sq_pos_of_ne_zero hZ0
    have hsq_le : matrixFrobNorm Z ^ 2 ≤ matrixFrobNorm (svdBlock r_hat W 0) ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp hsq_le

end VonNeumannProjectionBound

/-! ### 4. Master RIP Error Bound Theorems (Appendix B) -/

section MasterErrorBounds

/-- Positivity equivalence `\delta < (1 - \rho) / (1 + \rho) \iff (1 + \delta) \rho < 1 - \delta`
for `\rho > -1` (Appendix B, Eq. (54), `multiweight_main.tex`, L874–877). -/
theorem lt_multiWeightRIPBound_iff {δ ρ : ℝ} (hρ : -1 < ρ) :
    δ < multiWeightRIPBound ρ ↔ (1 + δ) * ρ < 1 - δ := by
  rw [multiWeightRIPBound_def, lt_div_iff₀ (by linarith : 0 < 1 + ρ)]
  constructor <;> intro h <;> linarith

/-- Bridge rewriting `eftekhariRIPBound a1 a2` as `multiWeightRIPBound` at effective ratio
`(\max(a_1, a_2) / \sqrt{30}) / 0.9` (Eq. (10), `multiweight_main.tex`, L297–299). -/
theorem eftekhariRIPBound_eq_multiWeightRIPBound (a1 a2 : ℝ) :
    eftekhariRIPBound a1 a2 =
      multiWeightRIPBound ((max a1 a2 / Real.sqrt 30) / (9 / 10)) := by
  rw [eftekhariRIPBound_def, multiWeightRIPBound_def]
  field_simp

/-- Specialization `recoveryC0General (30 * r) δ ρ = recoveryC0 r δ ρ` (Appendix B,
`multiweight_main.tex`, L891). -/
theorem recoveryC0General_thirty_mul (r : ℕ) (δ ρ : ℝ) :
    recoveryC0General (30 * r) δ ρ = recoveryC0 r δ ρ := by
  rw [recoveryC0General_def, recoveryC0_def]
  push_cast
  rfl

/-- Feasibility of `X` and `X_hat` implies `\|\mathcal{A}(\widehat{X} - X)\| \le 2 e`
(Eq. (48), `multiweight_main.tex`, L835). -/
theorem norm_measurement_sub_le_two_mul {n : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat) :
    ‖𝒜 (X_hat - X)‖ ≤ 2 * e := by
  rw [isFeasibleMeasurement_iff] at hX hX_hat
  have hsub : 𝒜 (X_hat - X) = (y - 𝒜 X) - (y - 𝒜 X_hat) := by rw [map_sub]; abel
  rw [hsub]
  linarith [norm_sub_le (y - 𝒜 X) (y - 𝒜 X_hat)]

/-- Head-block RIP inequality `(1 - \delta) \|H_0 + H_1\|_F \le
((1 + \delta) / \sqrt{\hat{r}}) \|\mathcal{P}_{T^\perp}(H)\|_* + 2 e` (Eqs. (49)–(50),
`multiweight_main.tex`, L838–851). -/
theorem one_sub_delta_mul_head_frob_le {n r r_hat r_tilde : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (hr_hat : 0 < r_hat) (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat) :
    let H := X_hat - X
    let W := supportOrthProj U V H
    (1 - δ) * matrixFrobNorm (supportProj U V H + svdBlock r_hat W 0) ≤
      ((1 + δ) / Real.sqrt r_hat) * nuclearNorm W + 2 * e := by
  intro H W
  have hhead_rank : (supportProj U V H + svdBlock r_hat W 0).rank ≤ r_tilde :=
    (rank_supportProj_add_svdBlock_le hU hV H W 0).trans hr_tilde
  have hlow := hRIP.lower_bound hhead_rank
  have hdecomp : supportProj U V H + svdBlock r_hat W 0 =
      H - ∑ k ∈ Finset.Ico 1 n, svdBlock r_hat W k :=
    eq_sub_of_add_eq (supportProj_add_svdBlock_zero_add_tail hr_hat U V H)
  have hmeas : ‖𝒜 (supportProj U V H + svdBlock r_hat W 0)‖ ≤
      (∑ k ∈ Finset.Ico 1 n, ‖𝒜 (svdBlock r_hat W k)‖) + 2 * e := by
    rw [hdecomp, map_sub, map_sum]
    linarith [norm_sub_le (𝒜 H) (∑ k ∈ Finset.Ico 1 n, 𝒜 (svdBlock r_hat W k)),
      norm_sum_le (Finset.Ico 1 n) (fun k ↦ 𝒜 (svdBlock r_hat W k)),
      norm_measurement_sub_le_two_mul hX hX_hat]
  have htail_rip : (∑ k ∈ Finset.Ico 1 n, ‖𝒜 (svdBlock r_hat W k)‖) ≤
      (1 + δ) * ∑ k ∈ Finset.Ico 1 n, matrixFrobNorm (svdBlock r_hat W k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      hRIP.upper_bound ((rank_svdBlock_le r_hat W k).trans (by omega))
  have htail := mul_le_mul_of_nonneg_left (sum_tail_matrixFrobNorm_svdBlock_le hr_hat W)
    (by linarith [hRIP.delta_pos] : 0 ≤ 1 + δ)
  have hrew : (1 + δ) * (nuclearNorm W / Real.sqrt r_hat) =
      ((1 + δ) / Real.sqrt r_hat) * nuclearNorm W := by ring
  linarith

/-- **Appendix B Master Engine (direct Frobenius cone form)**: if
`\|\mathcal{P}_{T^\perp}(H)\|_* \le c_{\mathrm{frob}} \|H_0 + H_1\|_F + 2\,\mathrm{res}` with
`0 \le c_{\mathrm{frob}}` and `(1 + \delta) (c_{\mathrm{frob}} / \sqrt{\hat{r}}) < 1 - \delta`,
then `\|\widehat{X} - X\|_F \le C_0(\hat{r}, \delta, \rho)\,\mathrm{res} + C_1(\delta, \rho)\,e`
(Eqs. (52)–(56), `multiweight_main.tex`, L864–890). -/
theorem frobenius_error_le_of_direct_frob_nsp {n r r_hat r_tilde : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ c_frob res_norm : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (hr_hat : 0 < r_hat) (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hc_frob : 0 ≤ c_frob)
    (hNSP : nuclearNorm (supportOrthProj U V (X_hat - X)) ≤
      c_frob * matrixFrobNorm (supportProj U V (X_hat - X) +
        svdBlock r_hat (supportOrthProj U V (X_hat - X)) 0) + 2 * res_norm)
    (hcond : (1 + δ) * (c_frob / Real.sqrt r_hat) < 1 - δ) :
    let ρ := c_frob / Real.sqrt r_hat
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General r_hat δ ρ * res_norm + recoveryC1 δ ρ * e := by
  intro ρ
  set H := X_hat - X
  set W := supportOrthProj U V H
  set S := matrixFrobNorm (supportProj U V H + svdBlock r_hat W 0)
  set sr := Real.sqrt (r_hat : ℝ)
  set D := 1 - ((1 + δ) / (1 - δ)) * ρ
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_hat)
  have hρ_nn : 0 ≤ ρ := div_nonneg hc_frob hsr_pos.le
  have hδ_pos : 0 < δ := hRIP.delta_pos
  have h1d_pos : 0 < 1 - δ := by nlinarith
  have hden_pos : 0 < D := by
    change 0 < 1 - ((1 + δ) / (1 - δ)) * ρ
    rw [sub_pos, div_mul_eq_mul_div, div_lt_one h1d_pos]
    exact hcond
  have hc_eq : c_frob = ρ * sr := by dsimp [ρ, sr]; field_simp [hsr_pos.ne']
  have hstep3 := one_sub_delta_mul_head_frob_le hU hV hr_hat hr_tilde hRIP hX hX_hat
  change (1 - δ) * S ≤ ((1 + δ) / sr) * nuclearNorm W + 2 * e at hstep3
  have hmul_nsp := mul_le_mul_of_nonneg_left hNSP (div_nonneg (by linarith) hsr_pos.le :
    0 ≤ (1 + δ) / sr)
  change ((1 + δ) / sr) * nuclearNorm W ≤
    ((1 + δ) / sr) * (c_frob * S + 2 * res_norm) at hmul_nsp
  have hmul_simp : ((1 + δ) / sr) * (c_frob * S + 2 * res_norm) =
      (1 + δ) * ρ * S + ((1 + δ) * 2 / sr) * res_norm := by
    rw [hc_eq]; field_simp [hsr_pos.ne']
  rw [hmul_simp] at hmul_nsp
  have hS_lin : ((1 - δ) - (1 + δ) * ρ) * S ≤ ((1 + δ) * 2 / sr) * res_norm + 2 * e := by linarith
  have hS_bound : S ≤ (((1 + δ) / (1 - δ)) * (2 / sr) * res_norm + (2 / (1 - δ)) * e) / D := by
    rw [le_div_iff₀ hden_pos]
    have hdiv := div_le_div_of_nonneg_right hS_lin h1d_pos.le
    refine (le_of_eq ?_).trans (hdiv.trans (le_of_eq ?_))
    · dsimp [D]; field_simp [h1d_pos.ne']
    · field_simp [h1d_pos.ne']
  have htail_le : matrixFrobNorm (∑ k ∈ Finset.Ico 1 n, svdBlock r_hat W k) ≤
      ρ * S + (2 / sr) * res_norm := by
    refine (matrixFrobNorm_sum_tail_svdBlock_le hr_hat W).trans ?_
    have hdiv_nsp := div_le_div_of_nonneg_right hNSP hsr_pos.le
    change nuclearNorm W / sr ≤ (c_frob * S + 2 * res_norm) / sr at hdiv_nsp
    refine hdiv_nsp.trans (le_of_eq ?_)
    rw [hc_eq]; field_simp [hsr_pos.ne']
  have hH_le : matrixFrobNorm H ≤ (1 + ρ) * S + (2 / sr) * res_norm := by
    conv_lhs => rw [← supportProj_add_svdBlock_zero_add_tail hr_hat U V H]
    linarith [Matrix.matrixFrobNorm_add_le
      (supportProj U V H + svdBlock r_hat W 0) (∑ k ∈ Finset.Ico 1 n, svdBlock r_hat W k)]
  have h1ρ_nn : 0 ≤ 1 + ρ := by linarith
  calc matrixFrobNorm H
      ≤ (1 + ρ) * S + (2 / sr) * res_norm := hH_le
    _ ≤ (1 + ρ) * ((((1 + δ) / (1 - δ)) * (2 / sr) * res_norm + (2 / (1 - δ)) * e) / D) +
          (2 / sr) * res_norm := by
        linarith [mul_le_mul_of_nonneg_left hS_bound h1ρ_nn]
    _ = recoveryC0General r_hat δ ρ * res_norm + recoveryC1 δ ρ * e := by
        rw [recoveryC0General_def, recoveryC1_def]
        change (1 + ρ) * ((((1 + δ) / (1 - δ)) * (2 / sr) * res_norm + (2 / (1 - δ)) * e) / D) +
            (2 / sr) * res_norm =
          (4 / ((1 - δ) * sr)) / D * res_norm + (2 / (1 - δ) * (1 + ρ)) / D * e
        apply mul_right_cancel₀ hden_pos.ne'
        have hlhs : ((1 + ρ) *
              ((((1 + δ) / (1 - δ)) * (2 / sr) * res_norm + (2 / (1 - δ)) * e) / D) +
              (2 / sr) * res_norm) * D =
            (1 + ρ) * (((1 + δ) / (1 - δ)) * (2 / sr) * res_norm + (2 / (1 - δ)) * e) +
              (2 / sr) * res_norm * D := by
          rw [add_mul ((1 + ρ) * _) ((2 / sr) * res_norm) D, mul_assoc (1 + ρ),
            div_mul_cancel₀ _ hden_pos.ne']
        have hrhs :
            ((4 / ((1 - δ) * sr)) / D * res_norm + (2 / (1 - δ) * (1 + ρ)) / D * e) * D =
              (4 / ((1 - δ) * sr)) * res_norm + (2 / (1 - δ) * (1 + ρ)) * e := by
          rw [add_mul (_ * res_norm) (_ * e) D, mul_right_comm _ res_norm D,
            div_mul_cancel₀ _ hden_pos.ne', mul_right_comm _ e D, div_mul_cancel₀ _ hden_pos.ne']
        rw [hlhs, hrhs]
        dsimp only [D]
        field_simp [h1d_pos.ne', hsr_pos.ne']
        ring

/-- **Appendix B Master Recovery Theorem (weighted Null Space Property form)**: combines the
weighted null-space inequality `\|\mathcal{P}_{T^\perp}(H)\|_* \le \alpha_3 \|\mathcal{P}_T(H)\|_*
+ \alpha_4 \|Z_{\mathrm{aux}}\|_* + 2\,\mathrm{res}`, the Von Neumann projection bound on
`Z_{\mathrm{aux}}`, and rank-`\tilde{r}` RIP under `\delta < \mathrm{multiWeightRIPBound}(\rho)`
(Eqs. (51)–(56), `multiweight_main.tex`, L853–891). -/
theorem frobenius_error_le_of_weighted_nsp {n r r_aux r_hat r_tilde : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ a3 a4 res_norm : ℝ}
    {X X_hat Z_aux : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (hr_hat : 0 < r_hat) (hr_aux : 2 * r_aux ≤ r_hat) (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (htr_aux : ((supportOrthProj U V (X_hat - X))ᵀ * Z_aux).trace = matrixFrobNorm Z_aux ^ 2)
    (hrank_aux : Z_aux.rank ≤ 2 * r_aux)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hNSP : nuclearNorm (supportOrthProj U V (X_hat - X)) ≤
      a3 * nuclearNorm (supportProj U V (X_hat - X)) + a4 * nuclearNorm Z_aux + 2 * res_norm)
    (hδ : δ < multiWeightRIPBound (ripRatioGeneral r r_aux r_hat a3 a4)) :
    let ρ := ripRatioGeneral r r_aux r_hat a3 a4
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General r_hat δ ρ * res_norm + recoveryC1 δ ρ * e := by
  intro ρ
  set H := X_hat - X
  set H₀ := supportProj U V H
  set W := supportOrthProj U V H
  set H₁ := svdBlock r_hat W 0
  set c_frob := Real.sqrt ((2 * r : ℝ) * a3 ^ 2 + (2 * r_aux : ℝ) * a4 ^ 2)
  have hρ_eq : ρ = c_frob / Real.sqrt r_hat := by
    dsimp only [ρ, c_frob]
    rw [ripRatioGeneral_def, Real.sqrt_div (by positivity)]
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; rw [ripRatioGeneral_def]; exact Real.sqrt_nonneg _
  have hcond : (1 + δ) * (c_frob / Real.sqrt r_hat) < 1 - δ := by
    rw [← hρ_eq]
    exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ
  have hH0_nuc : nuclearNorm H₀ ≤ Real.sqrt (2 * r) * matrixFrobNorm H₀ :=
    nuclearNorm_supportProj_le hU hV H
  have hZ_frob : matrixFrobNorm Z_aux ≤ matrixFrobNorm H₁ :=
    matrixFrobNorm_le_svdBlock_zero_of_trace_eq htr_aux (hrank_aux.trans hr_aux)
  have hZ_nuc : nuclearNorm Z_aux ≤ Real.sqrt (2 * r_aux) * matrixFrobNorm H₁ := by
    open scoped Matrix.Norms.Frobenius in
    have h1 := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius Z_aux
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm] at h1
    have h2 : Real.sqrt (Z_aux.rank : ℝ) ≤ Real.sqrt (2 * r_aux : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hrank_aux)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Matrix.matrixFrobNorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hZ_frob (Real.sqrt_nonneg _)))
  have hcs : a3 * (Real.sqrt (2 * r) * matrixFrobNorm H₀) +
      a4 * (Real.sqrt (2 * r_aux) * matrixFrobNorm H₁) ≤
      c_frob * matrixFrobNorm (H₀ + H₁) := by
    have hpyth := matrixFrobNorm_supportProj_add_svdBlock_sq U V r_hat H H 0
    change matrixFrobNorm (H₀ + H₁) ^ 2 = matrixFrobNorm H₀ ^ 2 + matrixFrobNorm H₁ ^ 2 at hpyth
    have hnonneg_lhs : 0 ≤ a3 * (Real.sqrt (2 * r) * matrixFrobNorm H₀) +
        a4 * (Real.sqrt (2 * r_aux) * matrixFrobNorm H₁) :=
      add_nonneg
        (mul_nonneg ha3 (mul_nonneg (Real.sqrt_nonneg _) (Matrix.matrixFrobNorm_nonneg _)))
        (mul_nonneg ha4 (mul_nonneg (Real.sqrt_nonneg _) (Matrix.matrixFrobNorm_nonneg _)))
    refine (sq_le_sq₀ hnonneg_lhs (mul_nonneg (Real.sqrt_nonneg _)
      (Matrix.matrixFrobNorm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), hpyth]
    have hlag : ((2 * r : ℝ) * a3 ^ 2 + (2 * r_aux : ℝ) * a4 ^ 2) *
          (matrixFrobNorm H₀ ^ 2 + matrixFrobNorm H₁ ^ 2) -
        (a3 * (Real.sqrt (2 * r) * matrixFrobNorm H₀) +
          a4 * (Real.sqrt (2 * r_aux) * matrixFrobNorm H₁)) ^ 2 =
        (a3 * Real.sqrt (2 * r) * matrixFrobNorm H₁ -
          a4 * Real.sqrt (2 * r_aux) * matrixFrobNorm H₀) ^ 2 := by
      have hs1 : Real.sqrt (2 * (r : ℝ)) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
      have hs2 : Real.sqrt (2 * (r_aux : ℝ)) ^ 2 = 2 * (r_aux : ℝ) := Real.sq_sqrt (by positivity)
      calc
        ((2 * r : ℝ) * a3 ^ 2 + (2 * r_aux : ℝ) * a4 ^ 2) *
              (matrixFrobNorm H₀ ^ 2 + matrixFrobNorm H₁ ^ 2) -
            (a3 * (Real.sqrt (2 * r) * matrixFrobNorm H₀) +
              a4 * (Real.sqrt (2 * r_aux) * matrixFrobNorm H₁)) ^ 2
            = (Real.sqrt (2 * (r : ℝ)) ^ 2 * a3 ^ 2 +
                Real.sqrt (2 * (r_aux : ℝ)) ^ 2 * a4 ^ 2) *
              (matrixFrobNorm H₀ ^ 2 + matrixFrobNorm H₁ ^ 2) -
              (a3 * (Real.sqrt (2 * (r : ℝ)) * matrixFrobNorm H₀) +
                a4 * (Real.sqrt (2 * (r_aux : ℝ)) * matrixFrobNorm H₁)) ^ 2 := by
              rw [hs1, hs2]
        _ = (a3 * Real.sqrt (2 * r) * matrixFrobNorm H₁ -
              a4 * Real.sqrt (2 * r_aux) * matrixFrobNorm H₀) ^ 2 := by ring
    nlinarith [sq_nonneg (a3 * Real.sqrt (2 * r) * matrixFrobNorm H₁ -
      a4 * Real.sqrt (2 * r_aux) * matrixFrobNorm H₀)]
  have hdirect : nuclearNorm W ≤ c_frob * matrixFrobNorm (H₀ + H₁) + 2 * res_norm := by
    have h1 := mul_le_mul_of_nonneg_left hH0_nuc ha3
    have h2 := mul_le_mul_of_nonneg_left hZ_nuc ha4
    linarith
  rw [hρ_eq]
  exact frobenius_error_le_of_direct_frob_nsp hU hV hr_hat hr_tilde hRIP hX hX_hat
    (Real.sqrt_nonneg _) hdirect hcond

/-- **Specialization to `\hat{r} = 30 r` and `\tilde{r} = 32 r`** (`r_{\mathrm{aux}} = r`,
`r > 0`), yielding the exact constants `recoveryC0 r δ (ripRatio a3 a4)` and
`recoveryC1 δ (ripRatio a3 a4)` of Eqs. (13)–(19) (`multiweight_main.tex`, L338–358, L891). -/
theorem frobenius_error_le_of_weighted_nsp_thirtyTwo {n r : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ a3 a4 res_norm : ℝ}
    {X X_hat Z_aux : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hr : 0 < r) (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (htr_aux : ((supportOrthProj U V (X_hat - X))ᵀ * Z_aux).trace = matrixFrobNorm Z_aux ^ 2)
    (hrank_aux : Z_aux.rank ≤ 2 * r)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hNSP : nuclearNorm (supportOrthProj U V (X_hat - X)) ≤
      a3 * nuclearNorm (supportProj U V (X_hat - X)) + a4 * nuclearNorm Z_aux + 2 * res_norm)
    (hδ : δ < multiWeightRIPBound (ripRatio a3 a4)) :
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (ripRatio a3 a4) * res_norm + recoveryC1 δ (ripRatio a3 a4) * e := by
  have hratio : ripRatioGeneral r r (30 * r) a3 a4 = ripRatio a3 a4 :=
    ripRatioGeneral_self hr a3 a4
  have hgen := frobenius_error_le_of_weighted_nsp (r_aux := r) (r_hat := 30 * r)
    (r_tilde := 32 * r) hU hV (by omega) (by omega) (by omega) hRIP hX hX_hat htr_aux hrank_aux
    ha3 ha4 hNSP (by rwa [hratio])
  simpa only [hratio, recoveryC0General_thirty_mul] using hgen

/-- **Noiseless exact low-rank recovery corollary**: when `res_norm = 0` and `e = 0` (`\mathcal{A} X
= y = \mathcal{A} \widehat{X}`), the weighted Null Space Property under
`\delta < \mathrm{multiWeightRIPBound}(\rho)` forces `\widehat{X} = X`. -/
theorem eq_of_weighted_nsp_zero {n r r_aux r_hat r_tilde : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {δ a3 a4 : ℝ}
    {X X_hat Z_aux : Matrix (Fin n) (Fin n) ℝ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU : Module.finrank ℝ U ≤ r) (hV : Module.finrank ℝ V ≤ r)
    (hr_hat : 0 < r_hat) (hr_aux : 2 * r_aux ≤ r_hat) (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y 0 X) (hX_hat : IsFeasibleMeasurement 𝒜 y 0 X_hat)
    (htr_aux : ((supportOrthProj U V (X_hat - X))ᵀ * Z_aux).trace = matrixFrobNorm Z_aux ^ 2)
    (hrank_aux : Z_aux.rank ≤ 2 * r_aux)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hNSP : nuclearNorm (supportOrthProj U V (X_hat - X)) ≤
      a3 * nuclearNorm (supportProj U V (X_hat - X)) + a4 * nuclearNorm Z_aux)
    (hδ : δ < multiWeightRIPBound (ripRatioGeneral r r_aux r_hat a3 a4)) :
    X_hat = X := by
  have hNSP0 : nuclearNorm (supportOrthProj U V (X_hat - X)) ≤
      a3 * nuclearNorm (supportProj U V (X_hat - X)) + a4 * nuclearNorm Z_aux + 2 * 0 := by
    linarith
  have hbound := frobenius_error_le_of_weighted_nsp hU hV hr_hat hr_aux hr_tilde hRIP hX hX_hat
    htr_aux hrank_aux ha3 ha4 hNSP0 hδ
  dsimp only at hbound
  rw [mul_zero, mul_zero, add_zero] at hbound
  have hf0 : matrixFrobNorm (X_hat - X) = 0 :=
    le_antisymm hbound (Matrix.matrixFrobNorm_nonneg _)
  exact sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hf0)

end MasterErrorBounds

end Papers.arxiv_2005_10878

end
