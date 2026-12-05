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

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Linear Algebra and Spectral Helpers for Cooperative LMS

This module provides reusable real symmetric (Hermitian) matrix, operator-norm, spectral
square-root, block-diagonal, and Kronecker consensus matrix helpers under standard Lean axioms,
supporting the convergence and spectral analysis of cooperative LMS and Chebyshev PSOR:

1. **Hermitian eigenvalue extrema**: `maxEigenvalue`, `minEigenvalue`, eigenvalue bounds,
   eigenvector realization, positive definiteness via `minEigenvalue`, and positive definiteness
   of `1 - c • A` when `c * maxEigenvalue hA < 1`.
2. **L2 operator norm**: spectral upper bounds for Hermitian matrices, equality with
   `maxEigenvalue` for positive semidefinite matrices, and unit operator norm `‖1 - c • A‖ = 1`
   when `A` has a nontrivial kernel.
3. **Spectral square root and inverse square root**: `sqrtMatrix` and `invSqrtMatrix` for real
   positive semidefinite and positive definite matrices, Hermiticity, positive definiteness,
   cancellation identities, and characteristic polynomial invariance `(M * D).charpoly =
   (M^{1/2} * D * M^{1/2}).charpoly`.
4. **Agent block-diagonal and Kronecker consensus matrices**: `agentBlockDiag` on `V × Fin N`
   and `consensusMatrix G N η = (1 - η • G.lapMatrix ℝ) ⊗ₖ 1`, including coordinatewise action,
   Hermiticity, positive definiteness, algebraic homomorphisms, and L2 operator norm bounds.

## Main declarations

- **Hermitian eigenvalue extrema**: `maxEigenvalue`, `minEigenvalue`,
  `eigenvalues_le_maxEigenvalue`, `minEigenvalue_le_eigenvalues`,
  `exists_eigenvector_maxEigenvalue`, `exists_eigenvector_minEigenvalue`,
  `le_maxEigenvalue_of_eigenvector`, `minEigenvalue_le_of_eigenvector`,
  `posDef_iff_minEigenvalue_pos`, `posDef_one_sub_smul_of_mul_lt_one`.
- **L2 operator norm**: `l2_opNorm_isHermitian_le`,
  `l2_opNorm_posSemidef_eq_maxEigenvalue`, `l2_opNorm_one_sub_smul_eq_one`.
- **Spectral square root & inverse square root**: `sqrtMatrix`, `isHermitian_sqrtMatrix`,
  `sqrtMatrix_mul_sqrtMatrix`, `posDef_sqrtMatrix`, `isUnit_sqrtMatrix`, `invSqrtMatrix`,
  `isHermitian_invSqrtMatrix`, `posDef_invSqrtMatrix`, `sqrtMatrix_mul_invSqrtMatrix`,
  `invSqrtMatrix_mul_sqrtMatrix`, `invSqrtMatrix_mul_self_mul_invSqrtMatrix`,
  `posDef_mul_posDef_eq_conj`, `posDef_symmConj_posDef`, `charpoly_posDef_mul_posDef`.
- **Agent block-diagonal & consensus matrices**: `agentBlockDiag`, `agentBlockDiag_apply`,
  `agentBlockDiag_mulVec_apply`, `isHermitian_agentBlockDiag`, `posDef_agentBlockDiag_iff`,
  `posSemidef_agentBlockDiag_iff`, `agentBlockDiag_one`, `agentBlockDiag_sub`,
  `agentBlockDiag_smul`, `agentBlockDiag_mul`, `l2_opNorm_agentBlockDiag_le`,
  `consensusMatrix`, `isHermitian_consensusMatrix`, `consensusMatrix_mulVec_apply`,
  `posDef_consensusMatrix_of_mul_lt_one`, `l2_opNorm_consensusMatrix_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2011_11927

open scoped Matrix ComplexOrder

/-! ### 1. Hermitian Eigenvalue Extrema -/

section HermitianEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eigenvalue_mem_range_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {v : n → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ∈ Set.range hA.eigenvalues := by
  rw [← hA.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
  intro hunit
  apply hv
  apply Matrix.mulVec_injective_of_isUnit hunit
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, heig, sub_self, Matrix.mulVec_zero]

/-- The largest eigenvalue $\lambda_{\max}(A)$ of a real Hermitian matrix $A$ on a nonempty finite
index type. -/
noncomputable def maxEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- The smallest eigenvalue $\lambda_{\min}(A)$ of a real Hermitian matrix $A$ on a nonempty finite
index type. -/
noncomputable def minEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Every eigenvalue of a real Hermitian matrix is at most `maxEigenvalue hA`. -/
theorem eigenvalues_le_maxEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ maxEigenvalue hA :=
  hA.eigenvalues₀_antitone (Nat.zero_le _)

/-- Every eigenvalue of a real Hermitian matrix is at least `minEigenvalue hA`. -/
theorem minEigenvalue_le_eigenvalues [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    minEigenvalue hA ≤ hA.eigenvalues i := by
  refine hA.eigenvalues₀_antitone ?_
  change ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i).val ≤ Fintype.card n - 1
  omega

/-- There exists a nonzero eigenvector of `A` with eigenvalue `maxEigenvalue hA`. -/
theorem exists_eigenvector_maxEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = maxEigenvalue hA • v := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i : n := e ⟨0, Fintype.card_pos⟩
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩
  · exact fun h ↦ hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
  · have hi : hA.eigenvalues i = maxEigenvalue hA := by
      simp [maxEigenvalue, Matrix.IsHermitian.eigenvalues, i, e]
    simpa [hi] using hA.mulVec_eigenvectorBasis i

/-- There exists a nonzero eigenvector of `A` with eigenvalue `minEigenvalue hA`. -/
theorem exists_eigenvector_minEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = minEigenvalue hA • v := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i : n := e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩
  · exact fun h ↦ hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
  · have hi : hA.eigenvalues i = minEigenvalue hA := by
      simp [minEigenvalue, Matrix.IsHermitian.eigenvalues, i, e]
    simpa [hi] using hA.mulVec_eigenvectorBasis i

/-- Any real eigenvalue of a Hermitian matrix `A` with a nonzero eigenvector is at most
`maxEigenvalue hA`. -/
theorem le_maxEigenvalue_of_eigenvector [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {v : n → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ≤ maxEigenvalue hA := by
  obtain ⟨i, rfl⟩ := eigenvalue_mem_range_eigenvalues hA hv heig
  exact eigenvalues_le_maxEigenvalue hA i

/-- Any real eigenvalue of a Hermitian matrix `A` with a nonzero eigenvector is at least
`minEigenvalue hA`. -/
theorem minEigenvalue_le_of_eigenvector [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {v : n → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    minEigenvalue hA ≤ μ := by
  obtain ⟨i, rfl⟩ := eigenvalue_mem_range_eigenvalues hA hv heig
  exact minEigenvalue_le_eigenvalues hA i

/-- A real Hermitian matrix is positive definite if and only if its smallest eigenvalue is
strictly positive. -/
theorem posDef_iff_minEigenvalue_pos [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < minEigenvalue hA := by
  rw [hA.posDef_iff_eigenvalues_pos]
  refine ⟨fun h ↦ ?_, fun h i ↦ lt_of_lt_of_le h (minEigenvalue_le_eigenvalues hA i)⟩
  obtain ⟨v, hv, heig⟩ := exists_eigenvector_minEigenvalue hA
  obtain ⟨i, hi⟩ := eigenvalue_mem_range_eigenvalues hA hv heig
  exact hi ▸ h i

private lemma one_sub_smul_eq_conjStarAlgAut {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (1 : Matrix n n ℝ) - c • A =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ 1 - c * hA.eigenvalues i)) := by
  have hdiag : (1 : Matrix n n ℝ) - c • Matrix.diagonal hA.eigenvalues =
      Matrix.diagonal (fun i ↦ 1 - c * hA.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← hdiag, map_sub, map_smul, map_one]
  congr 2
  simpa using hA.spectral_theorem

/-- If `A` is positive semidefinite and `c * maxEigenvalue hA < 1`, then `1 - c • A` is
positive definite. -/
theorem posDef_one_sub_smul_of_mul_lt_one [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hnn : A.PosSemidef) {c : ℝ} (hc : c * maxEigenvalue hA < 1) :
    (1 - c • A).PosDef := by
  rw [one_sub_smul_eq_conjStarAlgAut hA c, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posDef_diagonal_iff]
  intro i
  rcases le_total 0 c with hc0 | hc0
  · have hmul : c * hA.eigenvalues i ≤ c * maxEigenvalue hA :=
      mul_le_mul_of_nonneg_left (eigenvalues_le_maxEigenvalue hA i) hc0
    linarith
  · have hmul : c * hA.eigenvalues i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc0 (hnn.eigenvalues_nonneg i)
    linarith

end HermitianEigenvalues

/-! ### 2. L2 Operator Norm -/

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_eigenvectorUnitary [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ‖(hA.eigenvectorUnitary : Matrix n n ℝ)‖ = 1 := by
  have hsq : ‖(hA.eigenvectorUnitary : Matrix n n ℝ)‖ *
      ‖(hA.eigenvectorUnitary : Matrix n n ℝ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hmul : (hA.eigenvectorUnitary : Matrix n n ℝ)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hmul, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg (hA.eigenvectorUnitary : Matrix n n ℝ)]

private lemma l2_opNorm_conjStarAlgAut [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (X : Matrix n n ℝ) :
    ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X‖ = ‖X‖ := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU : ‖U‖ = 1 := l2_opNorm_eigenvectorUnitary hA
  have hUstar : ‖star U‖ = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose, hU]
  refine le_antisymm ?_ ?_
  · rw [Unitary.conjStarAlgAut_apply]
    calc ‖U * X * star U‖ ≤ ‖U * X‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖X‖) * ‖star U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖X‖ := by rw [hU, hUstar, one_mul, mul_one]
  · have hX :
        X = star U * Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X * U := by
      rw [Unitary.conjStarAlgAut_apply]
      calc X = (star U * U) * X * (star U * U) := by
            simp [U]
        _ = star U * (U * X * star U) * U := by
            simp only [Matrix.mul_assoc]
    conv_lhs => rw [hX]
    calc ‖star U * Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X * U‖
          ≤ ‖star U * Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X‖ * ‖U‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star U‖ * ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary X‖ := by
            rw [hU, hUstar, one_mul, mul_one]

/-- The L2 operator norm of a real Hermitian matrix whose eigenvalues have absolute value at most
`C` (`0 ≤ C`) is at most `C`. -/
theorem l2_opNorm_isHermitian_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i, |hA.eigenvalues i| ≤ C) : ‖A‖ ≤ C := by
  by_cases hne : Nonempty n
  · have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal hA.eigenvalues) := by
      simpa using hA.spectral_theorem
    conv_lhs => rw [hspec]
    rw [l2_opNorm_conjStarAlgAut, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr hbound
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hA0 : A = 0 := Subsingleton.elim _ _
    simpa [hA0] using hC

/-- The L2 operator norm of a real positive semidefinite matrix equals its maximum eigenvalue. -/
theorem l2_opNorm_posSemidef_eq_maxEigenvalue [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    ‖A‖ = maxEigenvalue hA.isHermitian := by
  have hnorm : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ := by
    have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal hA.isHermitian.eigenvalues) := by
      simpa using hA.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    rw [l2_opNorm_conjStarAlgAut, Matrix.l2_opNorm_diagonal]
  rw [hnorm]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      exact (hA.eigenvalues_nonneg i₀).trans (eigenvalues_le_maxEigenvalue hA.isHermitian i₀)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
      exact eigenvalues_le_maxEigenvalue hA.isHermitian i
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let i₀ : n := e ⟨0, Fintype.card_pos⟩
    have hi₀ : hA.isHermitian.eigenvalues i₀ = maxEigenvalue hA.isHermitian := by
      simp [maxEigenvalue, Matrix.IsHermitian.eigenvalues, i₀, e]
    rw [← hi₀]
    exact (le_abs_self _).trans (norm_le_pi_norm hA.isHermitian.eigenvalues i₀)

/-- If `A` is positive semidefinite with a nonzero null vector `v₀` (`A *ᵥ v₀ = 0`), and
`0 ≤ c` with `c * maxEigenvalue hA ≤ 1`, then `‖(1 : Matrix n n ℝ) - c • A‖ = 1`. -/
theorem l2_opNorm_one_sub_smul_eq_one [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hnn : A.PosSemidef) {v₀ : n → ℝ} (hv₀ : v₀ ≠ 0) (hAv₀ : A *ᵥ v₀ = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c * maxEigenvalue hA ≤ 1) :
    ‖(1 : Matrix n n ℝ) - c • A‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [one_sub_smul_eq_conjStarAlgAut hA c, l2_opNorm_conjStarAlgAut,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have h0 : 0 ≤ hA.eigenvalues i := hnn.eigenvalues_nonneg i
    have hle : c * hA.eigenvalues i ≤ 1 :=
      (mul_le_mul_of_nonneg_left (eigenvalues_le_maxEigenvalue hA i) hc0).trans hc1
    have hge : 0 ≤ c * hA.eigenvalues i := mul_nonneg hc0 h0
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · let x₀ : EuclideanSpace ℝ n := WithLp.toLp 2 v₀
    have hx₀ : x₀ ≠ 0 := fun h ↦ hv₀ (congrArg WithLp.ofLp h)
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hmulvec : ((1 : Matrix n n ℝ) - c • A) *ᵥ x₀ = x₀ := by
      change ((1 : Matrix n n ℝ) - c • A) *ᵥ v₀ = v₀
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAv₀, smul_zero, sub_zero]
    have hle : ‖x₀‖ ≤ ‖(1 : Matrix n n ℝ) - c • A‖ * ‖x₀‖ := by
      simpa [hmulvec] using Matrix.l2_opNorm_mulVec ((1 : Matrix n n ℝ) - c • A) x₀
    exact le_of_mul_le_mul_right (by simpa using hle) hnorm_pos

end L2OperatorNorm

/-! ### 3. Spectral Square Root and Inverse Square Root -/

section SpectralSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral square root $A^{1/2}$ of a real positive semidefinite matrix $A$. -/
noncomputable def sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosSemidef) : Matrix n n ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)))

/-- The spectral square root `sqrtMatrix hA` is Hermitian. -/
theorem isHermitian_sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (sqrtMatrix hA).IsHermitian := by
  rw [sqrtMatrix, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (Matrix.isHermitian_diagonal _)

/-- Squaring `sqrtMatrix hA` recovers `A`. -/
theorem sqrtMatrix_mul_sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    sqrtMatrix hA * sqrtMatrix hA = A := by
  rw [sqrtMatrix, ← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal
      (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i) *
        Real.sqrt (hA.isHermitian.eigenvalues i)) =
      Matrix.diagonal hA.isHermitian.eigenvalues := by
    congr 1; ext i
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hdiag]
  simpa using hA.isHermitian.spectral_theorem.symm

/-- The spectral square root of a positive definite matrix is positive definite. -/
theorem posDef_sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    (sqrtMatrix hA.posSemidef).PosDef := by
  rw [sqrtMatrix, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posDef_diagonal_iff]
  intro i
  exact Real.sqrt_pos.mpr (hA.eigenvalues_pos i)

/-- The spectral square root of a positive definite matrix is a unit. -/
theorem isUnit_sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsUnit (sqrtMatrix hA.posSemidef) :=
  (posDef_sqrtMatrix hA).isUnit

/-- Spectral inverse square root $A^{-1/2} = (A^{1/2})^{-1}$ of a real positive definite matrix.
-/
noncomputable def invSqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) : Matrix n n ℝ :=
  (sqrtMatrix hA.posSemidef)⁻¹

/-- The spectral inverse square root `invSqrtMatrix hA` is Hermitian. -/
theorem isHermitian_invSqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    (invSqrtMatrix hA).IsHermitian :=
  (isHermitian_sqrtMatrix hA.posSemidef).inv

/-- The spectral inverse square root of a positive definite matrix is positive definite. -/
theorem posDef_invSqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    (invSqrtMatrix hA).PosDef :=
  (posDef_sqrtMatrix hA).inv

/-- Right cancellation `A^{1/2} * A^{-1/2} = 1`. -/
theorem sqrtMatrix_mul_invSqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    sqrtMatrix hA.posSemidef * invSqrtMatrix hA = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrtMatrix hA))

/-- Left cancellation `A^{-1/2} * A^{1/2} = 1`. -/
theorem invSqrtMatrix_mul_sqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    invSqrtMatrix hA * sqrtMatrix hA.posSemidef = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrtMatrix hA))

/-- Congruence identity `A^{-1/2} * A * A^{-1/2} = 1`. -/
theorem invSqrtMatrix_mul_self_mul_invSqrtMatrix {A : Matrix n n ℝ} (hA : A.PosDef) :
    invSqrtMatrix hA * A * invSqrtMatrix hA = 1 := by
  calc invSqrtMatrix hA * A * invSqrtMatrix hA
        = invSqrtMatrix hA * (sqrtMatrix hA.posSemidef * sqrtMatrix hA.posSemidef) *
            invSqrtMatrix hA := by rw [sqrtMatrix_mul_sqrtMatrix]
    _ = (invSqrtMatrix hA * sqrtMatrix hA.posSemidef) *
            (sqrtMatrix hA.posSemidef * invSqrtMatrix hA) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [invSqrtMatrix_mul_sqrtMatrix, sqrtMatrix_mul_invSqrtMatrix, Matrix.mul_one]

/-- Similarity identity `M * D = M^{1/2} * (M^{1/2} * D * M^{1/2}) * M^{-1/2}` for a positive
definite matrix `M` and arbitrary matrix `D`. -/
theorem posDef_mul_posDef_eq_conj {M D : Matrix n n ℝ} (hM : M.PosDef) :
    M * D = sqrtMatrix hM.posSemidef * (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef) *
      invSqrtMatrix hM := by
  calc M * D
        = (sqrtMatrix hM.posSemidef * sqrtMatrix hM.posSemidef) * D * 1 := by
          rw [sqrtMatrix_mul_sqrtMatrix, Matrix.mul_one]
    _ = (sqrtMatrix hM.posSemidef * sqrtMatrix hM.posSemidef) * D *
          (sqrtMatrix hM.posSemidef * invSqrtMatrix hM) := by
          rw [sqrtMatrix_mul_invSqrtMatrix]
    _ = sqrtMatrix hM.posSemidef * (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef) *
          invSqrtMatrix hM := by
          simp only [Matrix.mul_assoc]

/-- Symmetric congruence `M^{1/2} * D * M^{1/2}` of two positive definite matrices `M` and `D` is
positive definite. -/
theorem posDef_symmConj_posDef {M D : Matrix n n ℝ} (hM : M.PosDef) (hD : D.PosDef) :
    (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef).PosDef := by
  have hstar : star (sqrtMatrix hM.posSemidef) = sqrtMatrix hM.posSemidef := by
    rw [Matrix.star_eq_conjTranspose, (isHermitian_sqrtMatrix hM.posSemidef).eq]
  have hpos := (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_sqrtMatrix hM)).mpr hD
  rwa [hstar] at hpos

/-- Characteristic polynomial invariance `(M * D).charpoly = (M^{1/2} * D * M^{1/2}).charpoly`
for a positive definite matrix `M` and arbitrary matrix `D`. -/
theorem charpoly_posDef_mul_posDef {M D : Matrix n n ℝ} (hM : M.PosDef) :
    (M * D).charpoly = (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef).charpoly := by
  have hconj := posDef_mul_posDef_eq_conj (D := D) hM
  have hdet : (sqrtMatrix hM.posSemidef).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrtMatrix hM)).ne_zero
  refine Matrix.charpoly_eq_of_mul_eq_mul hdet ?_
  calc (M * D) * sqrtMatrix hM.posSemidef
        = sqrtMatrix hM.posSemidef * (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef) *
            (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) := by
          rw [hconj, Matrix.mul_assoc]
    _ = sqrtMatrix hM.posSemidef * (sqrtMatrix hM.posSemidef * D * sqrtMatrix hM.posSemidef) := by
          rw [invSqrtMatrix_mul_sqrtMatrix, Matrix.mul_one]

end SpectralSqrt

/-! ### 4. Agent Block-Diagonal and Kronecker Consensus Matrices -/

section AgentBlockAndConsensus

open scoped Kronecker Matrix.Norms.L2Operator

/-- Block-diagonal matrix on `V × Fin N` whose `v`-th diagonal block is `A v`. -/
def agentBlockDiag {V : Type*} [DecidableEq V] {N : ℕ}
    (A : V → Matrix (Fin N) (Fin N) ℝ) : Matrix (V × Fin N) (V × Fin N) ℝ :=
  (Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap

/-- Entrywise evaluation of `agentBlockDiag`. -/
@[simp, grind =]
theorem agentBlockDiag_apply {V : Type*} [DecidableEq V] {N : ℕ}
    (A : V → Matrix (Fin N) (Fin N) ℝ) (x y : V × Fin N) :
    agentBlockDiag A x y = if x.1 = y.1 then A x.1 x.2 y.2 else 0 := rfl

/-- Action of `agentBlockDiag A` on a vector `x : V × Fin N → ℝ` at agent `v` and coordinate `i`.
-/
theorem agentBlockDiag_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (A : V → Matrix (Fin N) (Fin N) ℝ) (x : V × Fin N → ℝ) (v : V) (i : Fin N) :
    (agentBlockDiag A *ᵥ x) (v, i) = (A v *ᵥ fun j ↦ x (v, j)) i := by
  simp only [Matrix.mulVec, dotProduct, agentBlockDiag_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single v]
  · simp
  · intro u huv
    simp [huv.symm]

/-- `agentBlockDiag A` is Hermitian if every block `A v` is Hermitian. -/
theorem isHermitian_agentBlockDiag {V : Type*} [DecidableEq V] {N : ℕ}
    {A : V → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ v, (A v).IsHermitian) :
    (agentBlockDiag A).IsHermitian := by
  rw [agentBlockDiag]
  simpa using (Matrix.isHermitian_blockDiagonal_iff.mpr hA).submatrix Prod.swap

private lemma finsupp_sum_agentBlockDiag {V : Type*} [DecidableEq V] {N : ℕ}
    (A : V → Matrix (Fin N) (Fin N) ℝ) (x : (V × Fin N) →₀ ℝ) :
    (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * agentBlockDiag A p q * xq) =
      x.curry.sum fun v y ↦ y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * A v i j * yj := by
  classical
  rw [← Finsupp.uncurry_curry x]
  simp only [Finsupp.sum_uncurry_index, Finsupp.curry_uncurry]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [Finsupp.sum_eq_single v]
  · simp
  · intro u _ huv
    simp only [Finsupp.sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [huv.symm]
  · simp

/-- `agentBlockDiag A` is positive semidefinite if and only if every block `A v` is positive
semidefinite. -/
@[simp]
theorem posSemidef_agentBlockDiag_iff {V : Type*} [DecidableEq V] {N : ℕ}
    {A : V → Matrix (Fin N) (Fin N) ℝ} :
    (agentBlockDiag A).PosSemidef ↔ ∀ v, (A v).PosSemidef := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨isHermitian_agentBlockDiag fun v ↦ (h v).1, fun x ↦ ?_⟩⟩
  · have hsub : (agentBlockDiag A).submatrix (Prod.mk v) (Prod.mk v) = A v := by ext i j; simp
    simpa [hsub] using h.submatrix (Prod.mk v)
  · rw [finsupp_sum_agentBlockDiag]
    exact Finsupp.sum_nonneg fun v _ ↦ (h v).2 _

/-- `agentBlockDiag A` is positive definite if and only if every block `A v` is positive definite.
-/
@[simp]
theorem posDef_agentBlockDiag_iff {V : Type*} [DecidableEq V] {N : ℕ}
    {A : V → Matrix (Fin N) (Fin N) ℝ} :
    (agentBlockDiag A).PosDef ↔ ∀ v, (A v).PosDef := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨isHermitian_agentBlockDiag fun v ↦ (h v).1, fun x hx ↦ ?_⟩⟩
  · have hsub : (agentBlockDiag A).submatrix (Prod.mk v) (Prod.mk v) = A v := by ext i j; simp
    simpa [hsub] using h.submatrix (Prod.mk_right_injective v)
  · have hc : x.curry ≠ 0 := fun h0 ↦ hx <| by
      ext ⟨v, i⟩
      exact congrArg (fun y : V →₀ Fin N →₀ ℝ ↦ y v i) h0
    rw [finsupp_sum_agentBlockDiag]
    exact Finsupp.sum_pos (fun v hv ↦ (h v).2 (Finsupp.mem_support_iff.mp hv)) hc

/-- `agentBlockDiag` of the constant identity family equals the identity matrix on `V × Fin N`. -/
@[simp]
theorem agentBlockDiag_one {V : Type*} [DecidableEq V] {N : ℕ} :
    agentBlockDiag (fun _ : V ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [agentBlockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs with h1 h2 h2 <;> simp_all

/-- `agentBlockDiag` of `1 : V → Matrix (Fin N) (Fin N) ℝ` equals `1`. -/
@[simp]
theorem agentBlockDiag_one' {V : Type*} [DecidableEq V] {N : ℕ} :
    agentBlockDiag (1 : V → Matrix (Fin N) (Fin N) ℝ) = 1 :=
  agentBlockDiag_one

/-- `agentBlockDiag` distributes over addition. -/
@[simp]
theorem agentBlockDiag_add {V : Type*} [DecidableEq V] {N : ℕ}
    (A B : V → Matrix (Fin N) (Fin N) ℝ) :
    agentBlockDiag (A + B) = agentBlockDiag A + agentBlockDiag B := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [agentBlockDiag_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `agentBlockDiag` distributes over subtraction. -/
@[simp]
theorem agentBlockDiag_sub {V : Type*} [DecidableEq V] {N : ℕ}
    (A B : V → Matrix (Fin N) (Fin N) ℝ) :
    agentBlockDiag (A - B) = agentBlockDiag A - agentBlockDiag B := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [agentBlockDiag_apply, Pi.sub_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- `agentBlockDiag` commutes with scalar multiplication. -/
@[simp]
theorem agentBlockDiag_smul {V : Type*} [DecidableEq V] {N : ℕ}
    (c : ℝ) (A : V → Matrix (Fin N) (Fin N) ℝ) :
    agentBlockDiag (c • A) = c • agentBlockDiag A := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [agentBlockDiag_apply, Pi.smul_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- `agentBlockDiag` preserves blockwise matrix multiplication. -/
@[simp]
theorem agentBlockDiag_mul {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (A B : V → Matrix (Fin N) (Fin N) ℝ) :
    agentBlockDiag (fun v ↦ A v * B v) = agentBlockDiag A * agentBlockDiag B := by
  ext ⟨u, i⟩ ⟨v, j⟩
  simp only [agentBlockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with huv
  · subst huv
    rw [Fintype.sum_eq_single u]
    · simp
    · intro w hwu
      simp [hwu.symm]
  · symm
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h1 h2
    · exact False.elim (huv (h1.trans h2))
    · simp
    · simp
    · simp

/-- If every block `A v` has L2 operator norm at most `C` (`0 ≤ C`), then `agentBlockDiag A` has
L2 operator norm at most `C`. -/
theorem l2_opNorm_agentBlockDiag_le {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (A : V → Matrix (Fin N) (Fin N) ℝ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, ‖A v‖ ≤ C) :
    ‖agentBlockDiag A‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  have hlhs :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (agentBlockDiag A) x‖ ^ 2 =
        ∑ v : V, ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
          (A v *ᵥ fun j ↦ x (v, j))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [agentBlockDiag_mulVec_apply, Real.norm_eq_abs, sq_abs]
  have hrhs :
      (C * ‖x‖) ^ 2 = ∑ v : V, C ^ 2 * ‖WithLp.toLp 2 (fun j : Fin N ↦ x (v, j))‖ ^ 2 := by
    calc (C * ‖x‖) ^ 2 = C ^ 2 * ‖x‖ ^ 2 := mul_pow C ‖x‖ 2
      _ = C ^ 2 * ∑ v : V, ‖WithLp.toLp 2 (fun j : Fin N ↦ x (v, j))‖ ^ 2 := by
            congr 1
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
      _ = ∑ v : V, C ^ 2 * ‖WithLp.toLp 2 (fun j : Fin N ↦ x (v, j))‖ ^ 2 :=
            Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let xv : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N ↦ x (v, j))
  have h1 : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (A v *ᵥ xv)‖ ^ 2 ≤ (‖A v‖ * ‖xv‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (A v) xv) 2
  have h2 : (‖A v‖ * ‖xv‖) ^ 2 ≤ C ^ 2 * ‖xv‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hbound v) 2) (sq_nonneg _)
  exact h1.trans h2

/-- The Kronecker consensus matrix $(I_{|V|} - \eta L(G)) \otimes I_N$ on `V × Fin N`. -/
def consensusMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (N : ℕ) (η : ℝ) : Matrix (V × Fin N) (V × Fin N) ℝ :=
  (1 - η • G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional unfolding of `consensusMatrix`. -/
lemma consensusMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (η : ℝ) :
    consensusMatrix G N η = (1 - η • G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) :=
  rfl

/-- `consensusMatrix G N η` is Hermitian (symmetric). -/
theorem isHermitian_consensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (η : ℝ) :
    (consensusMatrix G N η).IsHermitian := by
  rw [consensusMatrix, Matrix.kronecker_one, Matrix.isHermitian_blockDiagonal_iff]
  intro _
  exact Matrix.isHermitian_one.sub ((G.isHermitian_lapMatrix ℝ).smul (IsSelfAdjoint.all η))

private lemma consensusMatrix_mulVec_coord {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (η : ℝ)
    (x : V × Fin N → ℝ) (v : V) (i : Fin N) :
    (consensusMatrix G N η *ᵥ x) (v, i) =
      ((1 - η • G.lapMatrix ℝ) *ᵥ fun u ↦ x (u, i)) v := by
  simp only [consensusMatrix, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [hji.symm]

/-- Coordinatewise action of `consensusMatrix G N η` on a vector `x : V × Fin N → ℝ`. -/
theorem consensusMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (η : ℝ)
    (x : V × Fin N → ℝ) (v : V) (i : Fin N) :
    (consensusMatrix G N η *ᵥ x) (v, i) =
      x (v, i) + η * ∑ u ∈ G.neighborFinset v, (x (u, i) - x (v, i)) := by
  rw [consensusMatrix_mulVec_coord, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, G.lapMatrix_mulVec_apply']
  have hneg : ∑ u ∈ G.neighborFinset v, (x (u, i) - x (v, i)) =
      -∑ u ∈ G.neighborFinset v, (x (v, i) - x (u, i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hneg]
  ring

/-- If `η * G.maxLapEigenvalue < 1`, then `consensusMatrix G N η` is positive definite. -/
theorem posDef_consensusMatrix_of_mul_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) {η : ℝ} (hη : η * G.maxLapEigenvalue < 1) :
    (consensusMatrix G N η).PosDef := by
  by_cases hne : Nonempty V
  · have hmax : G.maxLapEigenvalue = maxEigenvalue (G.isHermitian_lapMatrix ℝ) := by
      simp only [SimpleGraph.maxLapEigenvalue_def, Fintype.card_pos, ↓reduceDIte]
      rfl
    have hB : (1 - η • G.lapMatrix ℝ).PosDef :=
      posDef_one_sub_smul_of_mul_lt_one (G.isHermitian_lapMatrix ℝ) (G.posSemidef_lapMatrix ℝ)
        (hmax ▸ hη)
    have hkron : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 - η • G.lapMatrix ℝ)).PosDef :=
      Matrix.PosDef.one_kronecker hB
    have hsub : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 - η • G.lapMatrix ℝ)).submatrix
        Prod.swap Prod.swap = consensusMatrix G N η := by
      ext ⟨u, i⟩ ⟨v, j⟩
      simp [consensusMatrix, mul_comm]
    simpa [hsub] using hkron.submatrix Prod.swap_injective
  · have : IsEmpty V := not_nonempty_iff.mp hne
    refine ⟨isHermitian_consensusMatrix G N η, fun x hx ↦ ?_⟩
    exact False.elim (hx (Subsingleton.elim x 0))

/-- For a nonempty vertex type `V`, positive coordinate dimension `NeZero N`, and
`0 ≤ η` with `η * G.maxLapEigenvalue ≤ 1`, the L2 operator norm of `consensusMatrix G N η`
equals `1`. -/
theorem l2_opNorm_consensusMatrix_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) [NeZero N] {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η * G.maxLapEigenvalue ≤ 1) :
    ‖consensusMatrix G N η‖ = 1 := by
  have hmax : G.maxLapEigenvalue = maxEigenvalue (G.isHermitian_lapMatrix ℝ) := by
    simp only [SimpleGraph.maxLapEigenvalue_def, Fintype.card_pos, ↓reduceDIte]
    rfl
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hB : ‖(1 : Matrix V V ℝ) - η • G.lapMatrix ℝ‖ = 1 :=
    l2_opNorm_one_sub_smul_eq_one (G.isHermitian_lapMatrix ℝ) (G.posSemidef_lapMatrix ℝ)
      (v₀ := (1 : V → ℝ)) (fun h ↦ by simpa using congr_fun h v₀)
      (G.lapMatrix_mulVec_one_eq_zero ℝ) hη0 (hmax ▸ hη1)
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hlhs :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMatrix G N η) x‖ ^ 2 =
          ∑ i : Fin N, ‖(EuclideanSpace.equiv V ℝ).symm
            (((1 : Matrix V V ℝ) - η • G.lapMatrix ℝ) *ᵥ fun u ↦ x (u, i))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [consensusMatrix_mulVec_coord, Real.norm_eq_abs, sq_abs]
    have hrhs : (1 * ‖x‖) ^ 2 =
        ∑ i : Fin N, ‖WithLp.toLp 2 (fun u : V ↦ x (u, i))‖ ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let xi : EuclideanSpace ℝ V := WithLp.toLp 2 (fun u : V ↦ x (u, i))
    have hmul := Matrix.l2_opNorm_mulVec ((1 : Matrix V V ℝ) - η • G.lapMatrix ℝ) xi
    rw [hB, one_mul] at hmul
    exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
  · let w₀ : V × Fin N → ℝ := fun (_, i) ↦ if i = 0 then 1 else 0
    let x₀ : EuclideanSpace ℝ (V × Fin N) := WithLp.toLp 2 w₀
    have hw₀ : w₀ ≠ 0 := fun h ↦ by
      have := congr_fun h (v₀, 0)
      simp [w₀] at this
    have hx₀ : x₀ ≠ 0 := fun h ↦ hw₀ (congrArg WithLp.ofLp h)
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hmulvec : consensusMatrix G N η *ᵥ x₀ = x₀ := by
      ext ⟨v, i⟩
      change (consensusMatrix G N η *ᵥ w₀) (v, i) = w₀ (v, i)
      rw [consensusMatrix_mulVec_apply]
      by_cases hi : i = 0
      · subst hi
        simp [w₀]
      · simp [w₀, hi]
    have hle : ‖x₀‖ ≤ ‖consensusMatrix G N η‖ * ‖x₀‖ := by
      simpa [hmulvec] using Matrix.l2_opNorm_mulVec (consensusMatrix G N η) x₀
    exact le_of_mul_le_mul_right (by simpa using hle) hnorm_pos

end AgentBlockAndConsensus

end Papers.arxiv_2011_11927
