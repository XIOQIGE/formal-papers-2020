module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua
   Qu, "Distributed algorithms to determine eigenvectors of matrices on spatially distributed
   networks", arXiv:2011.11223 (v1), https://arxiv.org/abs/2011.11223v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11223.PGDA
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Symmetric Preconditioned Gradient Descent Algorithm for Hermitian Matrices

This module formalizes the Symmetric Preconditioned Gradient Descent Algorithm (SPGDA) for
computing eigenvectors of positive semidefinite matrices and principal eigenvectors associated with
the minimal and maximal eigenvalues of Hermitian matrices on connected finite simple graphs,
following Section 3 of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu, *"Distributed algorithms
to determine eigenvectors of matrices on spatially distributed networks"* (`arXiv:2011.11223v1`).

## Main declarations

- **Diagonal-dominance positive semidefiniteness**: `Papers.arxiv_2011_11223.symPrecond_diag_pos`
  and `Papers.arxiv_2011_11223.symPrecond_posSemidef` (showing $\mathbf{Q}^{\mathrm{sym}} -
  \mathbf{A} \succeq 0$ via Hermitian row diagonal dominance).
- **Symmetric preconditioning square roots and SPGDA convergence**:
  `Papers.arxiv_2011_11223.symPrecondSqrt`, `Papers.arxiv_2011_11223.symPrecondInvSqrt`,
  `Papers.arxiv_2011_11223.spgdaStep`, `Papers.arxiv_2011_11223.spgdaIter`,
  `Papers.arxiv_2011_11223.spgdaContractionMatrix`, `Papers.arxiv_2011_11223.spgdaLimit`,
  `Papers.arxiv_2011_11223.spgda_weighted_norm_bound`,
  `Papers.arxiv_2011_11223.spgda_converges`, `Papers.arxiv_2011_11223.spgda_converges_tendsto`,
  `Papers.arxiv_2011_11223.spgdaLimit_eq_zero_iff`, and
  `Papers.arxiv_2011_11223.spgdaLimit_ae_ne_zero`.
- **Principal eigenvectors of Hermitian matrices**:
  `Papers.arxiv_2011_11223.hermitianMinEigenvalue`,
  `Papers.arxiv_2011_11223.hermitianMaxEigenvalue`,
  `Papers.arxiv_2011_11223.posSemidef_sub_hermitianMinEigenvalue`,
  `Papers.arxiv_2011_11223.posSemidef_hermitianMaxEigenvalue_sub`,
  `Papers.arxiv_2011_11223.exists_eigenvector_hermitianMinEigenvalue`,
  `Papers.arxiv_2011_11223.exists_eigenvector_hermitianMaxEigenvalue`,
  `Papers.arxiv_2011_11223.smul_one_sub_mulVec_eq_zero_iff`,
  `Papers.arxiv_2011_11223.spgda_minEigenvalue_converges`,
  `Papers.arxiv_2011_11223.spgda_maxEigenvalue_converges`,
  `Papers.arxiv_2011_11223.spgda_minEigenvalue_ae_ne_zero`, and
  `Papers.arxiv_2011_11223.spgda_maxEigenvalue_ae_ne_zero`.
- **Constructive distributed symmetric preconditioner**:
  `Papers.arxiv_2011_11223.distSymPrecondDiag`,
  `Papers.arxiv_2011_11223.distSymPrecondMatrix`,
  `Papers.arxiv_2011_11223.distSymPrecondMatrixC`,
  `Papers.arxiv_2011_11223.posSemidef_distSymPrecondMatrixC_sub`, and
  `Papers.arxiv_2011_11223.spgda_distSymPrecond_converges`.
- **Vertex-level message-passing realization**:
  `Papers.arxiv_2011_11223.spgdaAlgoPre`, `Papers.arxiv_2011_11223.spgdaAlgoStep`,
  `Papers.arxiv_2011_11223.spgdaAlgoIter`, and
  `Papers.arxiv_2011_11223.spgdaAlgoIter_eq_spgdaIter`.

## Source correspondence

- Section 3 (`EigenvaluesArXiv3.tex`, Theorem , eqs.
  `\eqref{symmetricmain.thm.eq1}`–`\eqref{symmetricmain.thm.pfeq1}`, lines 326–368):
  `symPrecond_posSemidef`, `spgdaStep`, `spgdaIter`, `spgdaContractionMatrix`, `spgdaLimit`,
  `spgda_weighted_norm_bound`, `spgda_converges`, `spgda_converges_tendsto`.
- Section 3 (`EigenvaluesArXiv3.tex`, lines 371–375): `hermitianMinEigenvalue`,
  `hermitianMaxEigenvalue`, `posSemidef_sub_hermitianMinEigenvalue`,
  `posSemidef_hermitianMaxEigenvalue_sub`, `spgda_minEigenvalue_converges`,
  `spgda_maxEigenvalue_converges`, `spgdaLimit_ae_ne_zero`, `spgda_minEigenvalue_ae_ne_zero`,
  `spgda_maxEigenvalue_ae_ne_zero`.
- Section 3 (`EigenvaluesArXiv3.tex`, eq. `\eqref{distributedQsymmetricii.def}`, lines 376–390):
  `distSymPrecondDiag`, `distSymPrecondMatrix`, `distSymPrecondMatrixC`,
  `posSemidef_distSymPrecondMatrixC_sub`, `spgda_distSymPrecond_converges`.
- Section 3 (`EigenvaluesArXiv3.tex`, Algorithm , lines 403–436):
  `spgdaAlgoPre`, `spgdaAlgoStep`, `spgdaAlgoIter`, `spgdaAlgoIter_eq_spgdaIter`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2011_11223

private lemma mulVec_assoc' {m n o α : Type*} [Fintype n] [Fintype o] [Semiring α]
    (M : Matrix m n α) (N : Matrix n o α) (v : o → α) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) :=
  (Matrix.mulVec_mulVec v M N).symm

private lemma vecMul_dotProduct' {m n α : Type*} [Fintype m] [Fintype n] [Semiring α]
    (v : m → α) (M : Matrix m n α) (w : n → α) :
    (v ᵥ* M) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) :=
  (Matrix.dotProduct_mulVec v M w).symm

private lemma inv_eq_diagonal_of_isDiag {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q) :
    Q⁻¹ = Matrix.diagonal (fun i ↦ (Q i i)⁻¹) := by
  have hdiag_unit : IsUnit (Matrix.diag Q) := by
    rw [← Matrix.isUnit_diagonal, hQ_diag.diagonal_diag]
    exact hQ_unit
  have hne : ∀ i : V, Q i i ≠ 0 := fun i ↦ (Pi.isUnit_iff.mp hdiag_unit i).ne_zero
  refine Matrix.inv_eq_left_inv ?_
  conv_lhs => rhs; rw [← hQ_diag.diagonal_diag]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, hne, Matrix.one_apply]

/-! ### 1. Diagonal-Dominance Positive Semidefiniteness of $\mathbf{Q}^{\rm sym} - \mathbf{A}$ -/

section SymPrecondPosSemidef

private lemma isHermitian_of_isDiag_im_eq_zero {V : Type*} {Q : Matrix V V ℂ}
    (hQ_diag : Q.IsDiag) (him : ∀ i : V, (Q i i).im = 0) :
    Q.IsHermitian := by
  classical
  rw [Matrix.IsHermitian, ← hQ_diag.diagonal_diag, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.ext rfl (by simp [him i])

/-- Every diagonal entry of a nonsingular real-diagonal row-sum dominating matrix has strictly
positive real part. -/
theorem symPrecond_diag_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag) (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (i : V) :
    0 < (Qsym i i).re := by
  have hdiag_unit : IsUnit (Matrix.diag Qsym) := by
    rw [← Matrix.isUnit_diagonal, hQ_diag.diagonal_diag]
    exact hQ_unit
  have hne : Qsym i i ≠ 0 := (Pi.isUnit_iff.mp hdiag_unit i).ne_zero
  have hnonneg : 0 ≤ (Qsym i i).re :=
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hQ_dom i).2
  have hre_ne : (Qsym i i).re ≠ 0 := by
    intro hre0
    exact hne (Complex.ext hre0 (hQ_dom i).1)
  exact lt_of_le_of_ne hnonneg (Ne.symm hre_ne)

/-- If `A` is positive semidefinite and `Qsym` is a real-diagonal matrix dominating the
geodesic-ball row `ℓ₁` sums of `A`, then `Qsym - A` is positive semidefinite. -/
theorem symPrecond_posSemidef {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re) :
    (Qsym - A).PosSemidef := by
  classical
  have hQ_herm : Qsym.IsHermitian :=
    isHermitian_of_isDiag_im_eq_zero hQ_diag fun i ↦ (hQ_dom i).1
  have hQA_herm : (Qsym - A).IsHermitian := hQ_herm.sub hA.isHermitian
  have hAii_props : ∀ i : V,
      (A i i).im = 0 ∧ 0 ≤ (A i i).re ∧ ‖A i i‖ = (A i i).re := by
    intro i
    have hnonneg : (0 : ℂ) ≤ A i i := hA.diag_nonneg
    rw [Complex.nonneg_iff] at hnonneg
    have hreal : A i i = ((A i i).re : ℂ) := Complex.ext rfl hnonneg.2.symm
    have hnorm : ‖A i i‖ = (A i i).re := by
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg.1]
    exact ⟨hnonneg.2.symm, hnonneg.1, hnorm⟩
  have hrow_sum : ∀ i : V, ∑ j : V, ‖A i j‖ ≤ (Qsym i i).re := by
    intro i
    have hsub : ∑ j : V, ‖A i j‖ = ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      rw [eq_zero_of_not_mem_hopBall (hasGeodesicWidthLe_geodesicWidth hG A) hj, norm_zero]
    exact hsub.trans_le (hQ_dom i).2
  have hdiag : ∀ i : V, 0 ≤ RCLike.re ((Qsym - A) i i) := by
    intro i
    obtain ⟨_, _, hnorm⟩ := hAii_props i
    have hle : ‖A i i‖ ≤ (Qsym i i).re :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (A i j))
        (Finset.mem_univ i)).trans (hrow_sum i)
    simp only [RCLike.re_to_complex, Matrix.sub_apply, Complex.sub_re]
    linarith
  have hdom : (Qsym - A).IsRowDiagDominant := by
    intro i
    rw [Matrix.offDiagRowSum_def]
    obtain ⟨hAim, _, hnorm⟩ := hAii_props i
    have hQAim : ((Qsym - A) i i).im = 0 := by
      simp [Matrix.sub_apply, (hQ_dom i).1, hAim]
    have hQAre_nonneg : 0 ≤ ((Qsym - A) i i).re := by
      simpa using hdiag i
    have hdiag_norm : ‖(Qsym - A) i i‖ = (Qsym i i).re - ‖A i i‖ := by
      have hreal : (Qsym - A) i i = (((Qsym - A) i i).re : ℂ) :=
        Complex.ext rfl hQAim
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQAre_nonneg,
        Matrix.sub_apply, Complex.sub_re, hnorm]
    have hoff_eq :
        (∑ j ∈ Finset.univ.erase i, ‖(Qsym - A) i j‖) =
          ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [Matrix.sub_apply, @hQ_diag i j hji.symm, zero_sub, norm_neg]
    have hsplit : ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ = ∑ j : V, ‖A i j‖ :=
      Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖) (Finset.mem_univ i)
    rw [hoff_eq, hdiag_norm]
    linarith [hrow_sum i]
  exact hQA_herm.posSemidef_of_isRowDiagDominant hdiag hdom

end SymPrecondPosSemidef

/-! ### 2. Diagonal Square Roots, SPGDA Iteration, and Convergence -/

section SymPrecondSqrt

variable {V : Type*} [DecidableEq V]

/-- Diagonal square-root matrix `(Qsym)^{1/2}` with real diagonal entries
`Real.sqrt (Qsym i i).re`. -/
noncomputable def symPrecondSqrt (Qsym : Matrix V V ℂ) : Matrix V V ℂ :=
  Matrix.diagonal fun i : V ↦ (Real.sqrt (Qsym i i).re : ℂ)

/-- Definitional expansion of `symPrecondSqrt`. -/
theorem symPrecondSqrt_def (Qsym : Matrix V V ℂ) :
    symPrecondSqrt Qsym = Matrix.diagonal fun i : V ↦ (Real.sqrt (Qsym i i).re : ℂ) :=
  rfl

/-- Diagonal entry evaluation of `symPrecondSqrt`. -/
@[simp, grind =]
theorem symPrecondSqrt_apply_self (Qsym : Matrix V V ℂ) (i : V) :
    symPrecondSqrt Qsym i i = (Real.sqrt (Qsym i i).re : ℂ) := by
  simp [symPrecondSqrt_def]

/-- Off-diagonal entry evaluation of `symPrecondSqrt`. -/
@[simp, grind =]
theorem symPrecondSqrt_apply_of_ne (Qsym : Matrix V V ℂ) {i j : V} (hij : i ≠ j) :
    symPrecondSqrt Qsym i j = 0 := by
  simp [symPrecondSqrt_def, hij]

/-- `symPrecondSqrt Qsym` is diagonal. -/
theorem symPrecondSqrt_isDiag (Qsym : Matrix V V ℂ) : (symPrecondSqrt Qsym).IsDiag := by
  rw [symPrecondSqrt_def]
  exact Matrix.isDiag_diagonal _

/-- `symPrecondSqrt Qsym` is Hermitian. -/
theorem symPrecondSqrt_isHermitian (Qsym : Matrix V V ℂ) :
    (symPrecondSqrt Qsym).IsHermitian := by
  rw [symPrecondSqrt_def, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

/-- Diagonal inverse-square-root matrix `(Qsym)^{-1/2}` with real diagonal entries
`(Real.sqrt (Qsym i i).re)⁻¹`. -/
noncomputable def symPrecondInvSqrt (Qsym : Matrix V V ℂ) : Matrix V V ℂ :=
  Matrix.diagonal fun i : V ↦ ((Real.sqrt (Qsym i i).re)⁻¹ : ℂ)

/-- Definitional expansion of `symPrecondInvSqrt`. -/
theorem symPrecondInvSqrt_def (Qsym : Matrix V V ℂ) :
    symPrecondInvSqrt Qsym = Matrix.diagonal fun i : V ↦ ((Real.sqrt (Qsym i i).re)⁻¹ : ℂ) :=
  rfl

/-- Diagonal entry evaluation of `symPrecondInvSqrt`. -/
@[simp, grind =]
theorem symPrecondInvSqrt_apply_self (Qsym : Matrix V V ℂ) (i : V) :
    symPrecondInvSqrt Qsym i i = ((Real.sqrt (Qsym i i).re)⁻¹ : ℂ) := by
  simp [symPrecondInvSqrt_def]

/-- Off-diagonal entry evaluation of `symPrecondInvSqrt`. -/
@[simp, grind =]
theorem symPrecondInvSqrt_apply_of_ne (Qsym : Matrix V V ℂ) {i j : V} (hij : i ≠ j) :
    symPrecondInvSqrt Qsym i j = 0 := by
  simp [symPrecondInvSqrt_def, hij]

/-- `symPrecondInvSqrt Qsym` is diagonal. -/
theorem symPrecondInvSqrt_isDiag (Qsym : Matrix V V ℂ) :
    (symPrecondInvSqrt Qsym).IsDiag := by
  rw [symPrecondInvSqrt_def]
  exact Matrix.isDiag_diagonal _

/-- `symPrecondInvSqrt Qsym` is Hermitian. -/
theorem symPrecondInvSqrt_isHermitian (Qsym : Matrix V V ℂ) :
    (symPrecondInvSqrt Qsym).IsHermitian := by
  rw [symPrecondInvSqrt_def, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

end SymPrecondSqrt

section SPGDAZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right inverse identity `symPrecondSqrt Qsym * symPrecondInvSqrt Qsym = 1` when every diagonal
entry of `Qsym` has positive real part. -/
theorem symPrecondSqrt_mul_symPrecondInvSqrt {Qsym : Matrix V V ℂ}
    (hpos : ∀ i : V, 0 < (Qsym i i).re) :
    symPrecondSqrt Qsym * symPrecondInvSqrt Qsym = 1 := by
  rw [symPrecondSqrt_def, symPrecondInvSqrt_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : Real.sqrt (Qsym i i).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos i)
    simp [hne]
  · simp [hij]

/-- Left inverse identity `symPrecondInvSqrt Qsym * symPrecondSqrt Qsym = 1` when every diagonal
entry of `Qsym` has positive real part. -/
theorem symPrecondInvSqrt_mul_symPrecondSqrt {Qsym : Matrix V V ℂ}
    (hpos : ∀ i : V, 0 < (Qsym i i).re) :
    symPrecondInvSqrt Qsym * symPrecondSqrt Qsym = 1 := by
  rw [symPrecondInvSqrt_def, symPrecondSqrt_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : Real.sqrt (Qsym i i).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos i)
    simp [hne]
  · simp [hij]

/-- Squaring `symPrecondSqrt Qsym` recovers `Qsym` when `Qsym` is real-diagonal with nonnegative
diagonal entries. -/
theorem symPrecondSqrt_mul_self {Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag)
    (hnonneg : ∀ i : V, (Qsym i i).im = 0 ∧ 0 ≤ (Qsym i i).re) :
    symPrecondSqrt Qsym * symPrecondSqrt Qsym = Qsym := by
  rw [symPrecondSqrt_def, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [← hQ_diag.diagonal_diag]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg i).2]
  exact Complex.ext rfl (by simp [(hnonneg i).1])

/-- Squaring `symPrecondInvSqrt Qsym` recovers `Qsym⁻¹` when `Qsym` is nonsingular and
real-diagonal with nonnegative diagonal entries. -/
theorem symPrecondInvSqrt_mul_self {Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym) (hnonneg : ∀ i : V, (Qsym i i).im = 0 ∧ 0 ≤ (Qsym i i).re) :
    symPrecondInvSqrt Qsym * symPrecondInvSqrt Qsym = Qsym⁻¹ := by
  rw [symPrecondInvSqrt_def, Matrix.diagonal_mul_diagonal,
    inv_eq_diagonal_of_isDiag hQ_diag hQ_unit]
  congr 1
  funext i
  have hreal : Qsym i i = ((Qsym i i).re : ℂ) := Complex.ext rfl (by simp [(hnonneg i).1])
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hnonneg i).2,
    Complex.ofReal_inv, ← hreal]

/-- One step of the symmetric preconditioned gradient descent algorithm:
`spgdaStep Qsym A x = (1 - Qsym⁻¹ * A) *ᵥ x`. -/
noncomputable def spgdaStep (Qsym A : Matrix V V ℂ) (x : V → ℂ) : V → ℂ :=
  (1 - Qsym⁻¹ * A) *ᵥ x

/-- Definitional expansion of `spgdaStep`. -/
theorem spgdaStep_def (Qsym A : Matrix V V ℂ) (x : V → ℂ) :
    spgdaStep Qsym A x = (1 - Qsym⁻¹ * A) *ᵥ x :=
  rfl

/-- Sequence of iterates produced by SPGDA starting from `x₀`. -/
noncomputable def spgdaIter (Qsym A : Matrix V V ℂ) (x₀ : V → ℂ) : ℕ → V → ℂ
  | 0 => x₀
  | n + 1 => spgdaStep Qsym A (spgdaIter Qsym A x₀ n)

/-- Zeroth iterate of `spgdaIter`. -/
@[simp]
theorem spgdaIter_zero (Qsym A : Matrix V V ℂ) (x₀ : V → ℂ) :
    spgdaIter Qsym A x₀ 0 = x₀ :=
  rfl

/-- Successor iterate of `spgdaIter`. -/
@[simp]
theorem spgdaIter_succ (Qsym A : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    spgdaIter Qsym A x₀ (n + 1) = spgdaStep Qsym A (spgdaIter Qsym A x₀ n) :=
  rfl

/-- Closed-form matrix power representation of `spgdaIter`. -/
theorem spgdaIter_eq_pow_mulVec (Qsym A : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    spgdaIter Qsym A x₀ n = (1 - Qsym⁻¹ * A) ^ n *ᵥ x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spgdaIter_succ, spgdaStep_def, ih, pow_succ' _ n,
      ← mulVec_assoc' (1 - Qsym⁻¹ * A) ((1 - Qsym⁻¹ * A) ^ n) x₀]

/-- Symmetrized iteration matrix
`B^{sym} = 1 - (Qsym)^{-1/2} * A * (Qsym)^{-1/2}` in `(Qsym)^{1/2}`-weighted coordinates. -/
noncomputable def spgdaContractionMatrix (Qsym A : Matrix V V ℂ) : Matrix V V ℂ :=
  1 - symPrecondInvSqrt Qsym * A * symPrecondInvSqrt Qsym

/-- Definitional expansion of `spgdaContractionMatrix`. -/
theorem spgdaContractionMatrix_def (Qsym A : Matrix V V ℂ) :
    spgdaContractionMatrix Qsym A =
      1 - symPrecondInvSqrt Qsym * A * symPrecondInvSqrt Qsym :=
  rfl

/-- `spgdaContractionMatrix Qsym A` is Hermitian whenever `A` is Hermitian. -/
theorem spgdaContractionMatrix_isHermitian {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (Qsym : Matrix V V ℂ) :
    (spgdaContractionMatrix Qsym A).IsHermitian := by
  rw [spgdaContractionMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (symPrecondInvSqrt_isHermitian Qsym).eq, hA.eq, Matrix.mul_assoc]

/-- Under positive semidefiniteness of `A` and row-sum domination by nonsingular real-diagonal
`Qsym`, `spgdaContractionMatrix Qsym A` is positive semidefinite. -/
theorem spgdaContractionMatrix_posSemidef {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re) :
    (spgdaContractionMatrix Qsym A).PosSemidef := by
  have hQ_pos : ∀ i : V, 0 < (Qsym i i).re :=
    symPrecond_diag_pos hG hQ_diag hQ_unit hQ_dom
  have hQA : (Qsym - A).PosSemidef := symPrecond_posSemidef hG hA hQ_diag hQ_dom
  have hcong :
      ((symPrecondInvSqrt Qsym)ᴴ * (Qsym - A) * symPrecondInvSqrt Qsym).PosSemidef :=
    hQA.conjTranspose_mul_mul_same (symPrecondInvSqrt Qsym)
  have heq :
      (symPrecondInvSqrt Qsym)ᴴ * (Qsym - A) * symPrecondInvSqrt Qsym =
        spgdaContractionMatrix Qsym A := by
    rw [(symPrecondInvSqrt_isHermitian Qsym).eq, Matrix.mul_sub, Matrix.sub_mul,
      spgdaContractionMatrix_def]
    congr 1
    calc symPrecondInvSqrt Qsym * Qsym * symPrecondInvSqrt Qsym
        = symPrecondInvSqrt Qsym * (symPrecondSqrt Qsym * symPrecondSqrt Qsym) *
            symPrecondInvSqrt Qsym := by
          rw [symPrecondSqrt_mul_self hQ_diag fun i ↦ ⟨(hQ_dom i).1, (hQ_pos i).le⟩]
      _ = (symPrecondInvSqrt Qsym * symPrecondSqrt Qsym) *
            (symPrecondSqrt Qsym * symPrecondInvSqrt Qsym) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [symPrecondInvSqrt_mul_symPrecondSqrt hQ_pos,
            symPrecondSqrt_mul_symPrecondInvSqrt hQ_pos]
      _ = 1 := one_mul 1
  exact heq ▸ hcong

/-- `1 - spgdaContractionMatrix Qsym A` is positive semidefinite whenever `A` is positive
semidefinite. -/
theorem one_sub_spgdaContractionMatrix_posSemidef {A : Matrix V V ℂ} (hA : A.PosSemidef)
    (Qsym : Matrix V V ℂ) :
    (1 - spgdaContractionMatrix Qsym A).PosSemidef := by
  have heq :
      1 - spgdaContractionMatrix Qsym A =
        (symPrecondInvSqrt Qsym)ᴴ * A * symPrecondInvSqrt Qsym := by
    rw [spgdaContractionMatrix_def, sub_sub_cancel, (symPrecondInvSqrt_isHermitian Qsym).eq]
  rw [heq]
  exact hA.conjTranspose_mul_mul_same (symPrecondInvSqrt Qsym)

/-- Explicit limit vector `u = (Qsym)^{-1/2} *ᵥ (P *ᵥ ((Qsym)^{1/2} *ᵥ x₀))` of SPGDA starting
at `x₀`, where `P = hermitianUnitProj hB` is the orthogonal projection onto the `1`-eigenspace
of `B^{sym} = 1 - (Qsym)^{-1/2} * A * (Qsym)^{-1/2}`. -/
noncomputable def spgdaLimit {G : SimpleGraph V} (_hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (_hQ_diag : Qsym.IsDiag)
    (_hQ_unit : IsUnit Qsym)
    (_hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth _hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) : V → ℂ :=
  symPrecondInvSqrt Qsym *ᵥ
    (hermitianUnitProj (spgdaContractionMatrix_isHermitian hA.isHermitian Qsym) *ᵥ
      (symPrecondSqrt Qsym *ᵥ x₀))

/-- Definitional expansion of `spgdaLimit`. -/
theorem spgdaLimit_def {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) :
    spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀ =
      symPrecondInvSqrt Qsym *ᵥ
        (hermitianUnitProj (spgdaContractionMatrix_isHermitian hA.isHermitian Qsym) *ᵥ
          (symPrecondSqrt Qsym *ᵥ x₀)) :=
  rfl

/-- The SPGDA limit `spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀` always satisfies `A *ᵥ u = 0`. -/
theorem mulVec_spgdaLimit_eq_zero {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) :
    A *ᵥ spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀ = 0 := by
  let hB : (spgdaContractionMatrix Qsym A).IsHermitian :=
    spgdaContractionMatrix_isHermitian hA.isHermitian Qsym
  let Sinv : Matrix V V ℂ := symPrecondInvSqrt Qsym
  let w : V → ℂ := hermitianUnitProj hB *ᵥ (symPrecondSqrt Qsym *ᵥ x₀)
  let u : V → ℂ := Sinv *ᵥ w
  have hBw : spgdaContractionMatrix Qsym A *ᵥ w = w := by
    dsimp only [w]
    rw [← mulVec_assoc' (spgdaContractionMatrix Qsym A) (hermitianUnitProj hB)
      (symPrecondSqrt Qsym *ᵥ x₀), mul_hermitianUnitProj hB]
  have h1Bw : (1 - spgdaContractionMatrix Qsym A) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBw, sub_self]
  have h1B_eq : 1 - spgdaContractionMatrix Qsym A = Sinv * A * Sinv := by
    rw [spgdaContractionMatrix_def, sub_sub_cancel]
  have hgram0 : (Sinv * A * Sinv) *ᵥ w = 0 := h1B_eq ▸ h1Bw
  have hdot0 : star u ⬝ᵥ (A *ᵥ u) = 0 := by
    calc star u ⬝ᵥ (A *ᵥ u)
        = (star w ᵥ* Sinvᴴ) ⬝ᵥ (A *ᵥ (Sinv *ᵥ w)) := by
          simp only [u, Matrix.star_mulVec]
      _ = (star w ᵥ* Sinv) ⬝ᵥ (A *ᵥ (Sinv *ᵥ w)) := by
          rw [(symPrecondInvSqrt_isHermitian Qsym).eq]
      _ = star w ⬝ᵥ (Sinv *ᵥ (A *ᵥ (Sinv *ᵥ w))) :=
          vecMul_dotProduct' (star w) Sinv (A *ᵥ (Sinv *ᵥ w))
      _ = star w ⬝ᵥ ((Sinv * A * Sinv) *ᵥ w) := by
          rw [← mulVec_assoc' A Sinv w, ← mulVec_assoc' Sinv (A * Sinv) w, Matrix.mul_assoc]
      _ = 0 := by rw [hgram0, dotProduct_zero]
  exact (hA.dotProduct_mulVec_zero_iff).mp hdot0

private lemma spgdaIter_eq_invSqrt_mulVec_contraction {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag) (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) (n : ℕ) :
    spgdaIter Qsym A x₀ n =
      symPrecondInvSqrt Qsym *ᵥ
        (spgdaContractionMatrix Qsym A ^ n *ᵥ (symPrecondSqrt Qsym *ᵥ x₀)) := by
  have hQ_pos : ∀ i : V, 0 < (Qsym i i).re :=
    symPrecond_diag_pos hG hQ_diag hQ_unit hQ_dom
  set S : Matrix V V ℂ := symPrecondSqrt Qsym
  set Sinv : Matrix V V ℂ := symPrecondInvSqrt Qsym
  set B : Matrix V V ℂ := spgdaContractionMatrix Qsym A
  have hSSinv : S * Sinv = 1 := symPrecondSqrt_mul_symPrecondInvSqrt hQ_pos
  have hSinvS : Sinv * S = 1 := symPrecondInvSqrt_mul_symPrecondSqrt hQ_pos
  have hSinv2 : Sinv * Sinv = Qsym⁻¹ :=
    symPrecondInvSqrt_mul_self hQ_diag hQ_unit fun i ↦ ⟨(hQ_dom i).1, (hQ_pos i).le⟩
  have hstep_mat : 1 - Qsym⁻¹ * A = Sinv * B * S := by
    dsimp only [B]
    rw [spgdaContractionMatrix_def, mul_sub, sub_mul, mul_one, hSinvS]
    have hmul : Sinv * (Sinv * A * Sinv) * S = Qsym⁻¹ * A := by
      calc Sinv * (Sinv * A * Sinv) * S
          = (Sinv * Sinv) * A * (Sinv * S) := by simp only [Matrix.mul_assoc]
        _ = Qsym⁻¹ * A * 1 := by rw [hSinv2, hSinvS]
        _ = Qsym⁻¹ * A := Matrix.mul_one _
    rw [hmul]
  have hpow_mat : (1 - Qsym⁻¹ * A) ^ n = Sinv * B ^ n * S := by
    rw [hstep_mat]
    induction n with
    | zero => simp [hSinvS]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (Sinv * B ^ n * S) * (Sinv * B * S)
          = Sinv * B ^ n * (S * Sinv) * B * S := by simp only [Matrix.mul_assoc]
        _ = Sinv * B ^ n * 1 * B * S := by rw [hSSinv]
        _ = Sinv * (B ^ n * B) * S := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [spgdaIter_eq_pow_mulVec, hpow_mat, mulVec_assoc' (Sinv * B ^ n) S x₀,
    mulVec_assoc' Sinv (B ^ n) (S *ᵥ x₀)]

/-- Quantitative `(Qsym)^{1/2}`-weighted exponential contraction bound for SPGDA. -/
theorem spgda_weighted_norm_bound {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ (x₀ : V → ℂ) (n : ℕ),
      let u := spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀
      Real.sqrt (∑ i : V,
        ‖(symPrecondSqrt Qsym *ᵥ (spgdaIter Qsym A x₀ n - u)) i‖ ^ 2) ≤
        r ^ n * Real.sqrt (∑ i : V, ‖(symPrecondSqrt Qsym *ᵥ x₀) i‖ ^ 2) := by
  have hQ_pos : ∀ i : V, 0 < (Qsym i i).re :=
    symPrecond_diag_pos hG hQ_diag hQ_unit hQ_dom
  have hB_nonneg := spgdaContractionMatrix_posSemidef hG hA hQ_diag hQ_unit hQ_dom
  have h1B_nonneg := one_sub_spgdaContractionMatrix_posSemidef hA Qsym
  obtain ⟨r, ⟨hr0, hr1⟩, hconv⟩ := hermitian_contraction_converges hB_nonneg h1B_nonneg
  refine ⟨r, ⟨hr0, hr1⟩, fun x₀ n ↦ ?_⟩
  set S : Matrix V V ℂ := symPrecondSqrt Qsym
  set Sinv : Matrix V V ℂ := symPrecondInvSqrt Qsym
  have hSSinv : S * Sinv = 1 := symPrecondSqrt_mul_symPrecondInvSqrt hQ_pos
  have hdiff :
      S *ᵥ (spgdaIter Qsym A x₀ n - spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀) =
        spgdaContractionMatrix Qsym A ^ n *ᵥ (S *ᵥ x₀) -
          hermitianUnitProj hB_nonneg.isHermitian *ᵥ (S *ᵥ x₀) := by
    rw [spgdaIter_eq_invSqrt_mulVec_contraction hG hQ_diag hQ_unit hQ_dom x₀ n,
      spgdaLimit_def, ← Matrix.mulVec_sub Sinv, ← mulVec_assoc' S Sinv, hSSinv,
      Matrix.one_mulVec]
  simpa [hdiff] using (hconv (S *ᵥ x₀) n).2

/-- Quantitative exponential convergence of SPGDA: there exists `0 ≤ r < 1` (depending only on `A`
and `Qsym`) such that for every initial vector `x₀ : V → ℂ`, `spgdaIter Qsym A x₀` converges
exponentially to `u := spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀`, which satisfies `A *ᵥ u = 0`. -/
theorem spgda_converges {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let u := spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀
      A *ᵥ u = 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A x₀) Filter.atTop (nhds u) := by
  have hB_nonneg := spgdaContractionMatrix_posSemidef hG hA hQ_diag hQ_unit hQ_dom
  have h1B_nonneg := one_sub_spgdaContractionMatrix_posSemidef hA Qsym
  obtain ⟨r, ⟨hr0, hr1⟩, hconv⟩ := hermitian_contraction_converges hB_nonneg h1B_nonneg
  have huniv_ne : (Finset.univ : Finset V).Nonempty := @Finset.univ_nonempty V _ hG.nonempty
  set M : ℝ := Finset.univ.sup' huniv_ne (fun i ↦ ‖(Real.sqrt (Qsym i i).re)⁻¹‖)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := hG.nonempty
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun i ↦ ‖(Real.sqrt (Qsym i i).re)⁻¹‖) (Finset.mem_univ i₀))
  have hM_le : ∀ i : V, ‖(Real.sqrt (Qsym i i).re)⁻¹‖ ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ ‖(Real.sqrt (Qsym j j).re)⁻¹‖) (Finset.mem_univ i)
  refine ⟨r, ⟨hr0, hr1⟩, fun x₀ ↦ ?_⟩
  set u : V → ℂ := spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀
  have hAu : A *ᵥ u = 0 := mulVec_spgdaLimit_eq_zero hG hA hQ_diag hQ_unit hQ_dom x₀
  set S : Matrix V V ℂ := symPrecondSqrt Qsym
  set Sinv : Matrix V V ℂ := symPrecondInvSqrt Qsym
  set C : ℝ := M * Real.sqrt (∑ i : V, ‖(S *ᵥ x₀) i‖ ^ 2)
  have hC_nonneg : 0 ≤ C := mul_nonneg hM_nonneg (Real.sqrt_nonneg _)
  have hbound : ∀ n : ℕ,
      Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n := by
    intro n
    set w := spgdaContractionMatrix Qsym A ^ n *ᵥ (S *ᵥ x₀) -
      hermitianUnitProj hB_nonneg.isHermitian *ᵥ (S *ᵥ x₀)
    have hdiff : spgdaIter Qsym A x₀ n - u = Sinv *ᵥ w := by
      dsimp only [u]
      rw [spgdaIter_eq_invSqrt_mulVec_contraction hG hQ_diag hQ_unit hQ_dom x₀ n,
        spgdaLimit_def, ← Matrix.mulVec_sub Sinv]
    have hsum_w :
        ∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2 ≤ M ^ 2 * ∑ i : V, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_eq :
          spgdaIter Qsym A x₀ n i - u i =
            (((Real.sqrt (Qsym i i).re)⁻¹ : ℝ) : ℂ) * w i := by
        simpa [Sinv, symPrecondInvSqrt_def, Matrix.mulVec_diagonal] using congr_fun hdiff i
      rw [hi_eq, norm_mul, Complex.norm_real, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hM_le i) 2) (sq_nonneg _)
    have hsqrt1 :
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) ≤
          M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := by
      calc Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ i : V, ‖w i‖ ^ 2) := Real.sqrt_le_sqrt hsum_w
        _ = M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nonneg]
    have hsqrt2 : Real.sqrt (∑ i : V, ‖w i‖ ^ 2) ≤
        r ^ n * Real.sqrt (∑ i : V, ‖(S *ᵥ x₀) i‖ ^ 2) :=
      (hconv (S *ᵥ x₀) n).2
    calc Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2)
        ≤ M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := hsqrt1
      _ ≤ M * (r ^ n * Real.sqrt (∑ i : V, ‖(S *ᵥ x₀) i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt2 hM_nonneg
      _ = C * r ^ n := by ring
  have htend : Filter.Tendsto (spgdaIter Qsym A x₀) Filter.atTop (nhds u) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
    have hsingle :
        ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2 ≤
          ∑ j : V, ‖spgdaIter Qsym A x₀ n j - u j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : V ↦ ‖spgdaIter Qsym A x₀ n j - u j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    calc ‖spgdaIter Qsym A x₀ n i - u i‖
        = Real.sqrt (‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : V, ‖spgdaIter Qsym A x₀ n j - u j‖ ^ 2) :=
          Real.sqrt_le_sqrt hsingle
      _ ≤ C * r ^ n := hbound n
  exact ⟨hAu, ⟨C, hC_nonneg, hbound⟩, htend⟩

/-- Topological limit statement for SPGDA: `spgdaIter Qsym A x₀` converges to
`spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀`. -/
theorem spgda_converges_tendsto {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) :
    Filter.Tendsto (spgdaIter Qsym A x₀) Filter.atTop
      (nhds (spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀)) := by
  obtain ⟨_, _, h⟩ := spgda_converges hG hA hQ_diag hQ_unit hQ_dom
  exact (h x₀).2.2

/-- Characterization of when the SPGDA limit vanishes: `spgdaLimit ... x₀ = 0` if and only if
`star x₀ ⬝ᵥ (Qsym *ᵥ v) = 0` for every `v ∈ ker A`. -/
theorem spgdaLimit_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (x₀ : V → ℂ) :
    spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀ = 0 ↔
      ∀ v : V → ℂ, A *ᵥ v = 0 → star x₀ ⬝ᵥ (Qsym *ᵥ v) = 0 := by
  have hQ_pos : ∀ i : V, 0 < (Qsym i i).re :=
    symPrecond_diag_pos hG hQ_diag hQ_unit hQ_dom
  set S : Matrix V V ℂ := symPrecondSqrt Qsym
  set Sinv : Matrix V V ℂ := symPrecondInvSqrt Qsym
  have hSSinv : S * Sinv = 1 := symPrecondSqrt_mul_symPrecondInvSqrt hQ_pos
  have hSinvS : Sinv * S = 1 := symPrecondInvSqrt_mul_symPrecondSqrt hQ_pos
  have hSS : S * S = Qsym :=
    symPrecondSqrt_mul_self hQ_diag fun i ↦ ⟨(hQ_dom i).1, (hQ_pos i).le⟩
  have hSherm : Sᴴ = S := (symPrecondSqrt_isHermitian Qsym).eq
  let hB : (spgdaContractionMatrix Qsym A).IsHermitian :=
    spgdaContractionMatrix_isHermitian hA.isHermitian Qsym
  let P : Matrix V V ℂ := hermitianUnitProj hB
  have hPherm : Pᴴ = P := (hermitianUnitProj_isHermitian hB).eq
  have hPidem : P * P = P := hermitianUnitProj_mul_self hB
  have hdot_eq : ∀ v : V → ℂ, star x₀ ⬝ᵥ (Qsym *ᵥ v) = star (S *ᵥ x₀) ⬝ᵥ (S *ᵥ v) := by
    intro v
    calc star x₀ ⬝ᵥ (Qsym *ᵥ v)
        = star x₀ ⬝ᵥ ((S * S) *ᵥ v) := by rw [hSS]
      _ = star x₀ ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ v)) := by rw [hSherm, mulVec_assoc' S S v]
      _ = (star x₀ ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ v) := (vecMul_dotProduct' (star x₀) Sᴴ (S *ᵥ v)).symm
      _ = star (S *ᵥ x₀) ⬝ᵥ (S *ᵥ v) := by rw [← Matrix.star_mulVec]
  constructor
  · intro hu0 v hv
    have hPy0 : P *ᵥ (S *ᵥ x₀) = 0 := by
      calc P *ᵥ (S *ᵥ x₀)
          = (S * Sinv) *ᵥ (P *ᵥ (S *ᵥ x₀)) := by rw [hSSinv, Matrix.one_mulVec]
        _ = S *ᵥ (Sinv *ᵥ (P *ᵥ (S *ᵥ x₀))) := mulVec_assoc' S Sinv (P *ᵥ (S *ᵥ x₀))
        _ = S *ᵥ spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀ := rfl
        _ = S *ᵥ 0 := by rw [hu0]
        _ = 0 := Matrix.mulVec_zero S
    have hBw : spgdaContractionMatrix Qsym A *ᵥ (S *ᵥ v) = S *ᵥ v := by
      rw [spgdaContractionMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
      have hterm : (Sinv * A * Sinv) *ᵥ (S *ᵥ v) = 0 := by
        calc (Sinv * A * Sinv) *ᵥ (S *ᵥ v)
            = (Sinv * A) *ᵥ (Sinv *ᵥ (S *ᵥ v)) := mulVec_assoc' (Sinv * A) Sinv (S *ᵥ v)
          _ = (Sinv * A) *ᵥ ((Sinv * S) *ᵥ v) := by rw [← mulVec_assoc' Sinv S v]
          _ = (Sinv * A) *ᵥ v := by rw [hSinvS, Matrix.one_mulVec]
          _ = Sinv *ᵥ (A *ᵥ v) := mulVec_assoc' Sinv A v
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      rw [hterm, sub_zero]
    have hPw : P *ᵥ (S *ᵥ v) = S *ᵥ v :=
      (mulVec_eq_self_iff_hermitianUnitProj_mulVec hB (S *ᵥ v)).mp hBw
    calc star x₀ ⬝ᵥ (Qsym *ᵥ v)
        = star (S *ᵥ x₀) ⬝ᵥ (S *ᵥ v) := hdot_eq v
      _ = star (S *ᵥ x₀) ⬝ᵥ (P *ᵥ (S *ᵥ v)) := by rw [hPw]
      _ = (star (S *ᵥ x₀) ᵥ* P) ⬝ᵥ (S *ᵥ v) :=
          (vecMul_dotProduct' (star (S *ᵥ x₀)) P (S *ᵥ v)).symm
      _ = (star (S *ᵥ x₀) ᵥ* Pᴴ) ⬝ᵥ (S *ᵥ v) := by rw [hPherm]
      _ = star (P *ᵥ (S *ᵥ x₀)) ⬝ᵥ (S *ᵥ v) := by rw [← Matrix.star_mulVec]
      _ = 0 := by rw [hPy0, star_zero, zero_dotProduct]
  · intro horth
    set u : V → ℂ := spgdaLimit hG hA hQ_diag hQ_unit hQ_dom x₀
    have hAu : A *ᵥ u = 0 := mulVec_spgdaLimit_eq_zero hG hA hQ_diag hQ_unit hQ_dom x₀
    have hSu : S *ᵥ u = P *ᵥ (S *ᵥ x₀) := by
      dsimp only [u]
      rw [spgdaLimit_def, ← mulVec_assoc' S Sinv (P *ᵥ (S *ᵥ x₀)), hSSinv, Matrix.one_mulVec]
    have hdot : star (P *ᵥ (S *ᵥ x₀)) ⬝ᵥ (P *ᵥ (S *ᵥ x₀)) = 0 := by
      calc star (P *ᵥ (S *ᵥ x₀)) ⬝ᵥ (P *ᵥ (S *ᵥ x₀))
          = (star (S *ᵥ x₀) ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ (S *ᵥ x₀)) := by rw [Matrix.star_mulVec]
        _ = star (S *ᵥ x₀) ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ (S *ᵥ x₀))) :=
            vecMul_dotProduct' (star (S *ᵥ x₀)) Pᴴ (P *ᵥ (S *ᵥ x₀))
        _ = star (S *ᵥ x₀) ⬝ᵥ ((Pᴴ * P) *ᵥ (S *ᵥ x₀)) := by
            rw [← mulVec_assoc' Pᴴ P (S *ᵥ x₀)]
        _ = star (S *ᵥ x₀) ⬝ᵥ ((P * P) *ᵥ (S *ᵥ x₀)) := by rw [hPherm]
        _ = star (S *ᵥ x₀) ⬝ᵥ (P *ᵥ (S *ᵥ x₀)) := by rw [hPidem]
        _ = star (S *ᵥ x₀) ⬝ᵥ (S *ᵥ u) := by rw [← hSu]
        _ = star x₀ ⬝ᵥ (Qsym *ᵥ u) := (hdot_eq u).symm
        _ = 0 := horth u hAu
    have hPy0 : P *ᵥ (S *ᵥ x₀) = 0 := dotProduct_star_self_eq_zero.mp hdot
    dsimp only [u]
    rw [spgdaLimit_def, hPy0, Matrix.mulVec_zero]

/-- When `ker A` is nontrivial, `spgdaLimit hG hA hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀)` is
nonzero almost surely with respect to `uniform01PiMeasure V`. -/
theorem spgdaLimit_ae_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    {A Qsym : Matrix V V ℂ} (hA : A.PosSemidef) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤ (Qsym i i).re)
    (hker : ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = 0) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      spgdaLimit hG hA hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀) ≠ 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := hker
  have hz_ne : Qsym *ᵥ v ≠ 0 := by
    intro hz0
    exact hv_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hQ_unit)
      (hz0.trans (Matrix.mulVec_zero Qsym).symm))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
  let L : (V → ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun x₀ ↦ ∑ i : V, (x₀ i : ℂ) * (Qsym *ᵥ v) i
    map_add' := fun x y ↦ by
      simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum,
        RingHom.id_apply]
      rfl
  }
  have hL_ne : L ≠ 0 := by
    intro hL0
    let e : V → ℝ := Pi.single i₀ 1
    have hval := LinearMap.congr_fun hL0 e
    have hsum : L e = (Qsym *ᵥ v) i₀ := by
      change (∑ i : V, (e i : ℂ) * (Qsym *ᵥ v) i) = (Qsym *ᵥ v) i₀
      rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · simp
    rw [hsum, LinearMap.zero_apply] at hval
    exact hi₀ hval
  refine (ae_ne_zero_of_linearFunctional L hL_ne).mono fun x₀ hLx₀ hlim ↦ hLx₀ ?_
  have horth :=
    (spgdaLimit_eq_zero_iff hG hA hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀)).mp hlim v hv_ker
  have hstar_real : star (Complex.ofReal ∘ x₀) = (Complex.ofReal ∘ x₀) := by
    funext i
    simp
  have hL_eq : L x₀ = star (Complex.ofReal ∘ x₀) ⬝ᵥ (Qsym *ᵥ v) := by
    rw [hstar_real]
    rfl
  rw [hL_eq, horth]

end SPGDAZero

/-! ### 3. Principal Eigenvectors for Minimal & Maximal Eigenvalues of Hermitian Matrices -/

section PrincipalEigenvectors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimal real eigenvalue `λ_min` of a Hermitian matrix `H` on a nonempty finite vertex type. -/
noncomputable def hermitianMinEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Definitional expansion of `hermitianMinEigenvalue`. -/
theorem hermitianMinEigenvalue_def [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    hermitianMinEigenvalue hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues :=
  rfl

/-- Maximal real eigenvalue `λ_max` of a Hermitian matrix `H` on a nonempty finite vertex type. -/
noncomputable def hermitianMaxEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Definitional expansion of `hermitianMaxEigenvalue`. -/
theorem hermitianMaxEigenvalue_def [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    hermitianMaxEigenvalue hH = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues :=
  rfl

/-- Every eigenvalue of a Hermitian matrix `H` is bounded below by `hermitianMinEigenvalue hH`. -/
theorem hermitianMinEigenvalue_le [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) (i : V) :
    hermitianMinEigenvalue hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

/-- Every eigenvalue of a Hermitian matrix `H` is bounded above by `hermitianMaxEigenvalue hH`. -/
theorem le_hermitianMaxEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) (i : V) :
    hH.eigenvalues i ≤ hermitianMaxEigenvalue hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

private lemma posSemidef_conjStarAlgAut_diagonal (U : Matrix.unitaryGroup V ℂ)
    {d : V → ℝ} (hd : ∀ i : V, 0 ≤ d i) :
    (Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) U
      (Matrix.diagonal fun i ↦ (d i : ℂ))).PosSemidef := by
  have hdiag : (Matrix.diagonal fun i : V ↦ (d i : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨hd i, rfl⟩
  have hconj := hdiag.conjTranspose_mul_mul_same
    ((star U : Matrix.unitaryGroup V ℂ) : Matrix V V ℂ)
  have heq :
      ((star U : Matrix.unitaryGroup V ℂ) : Matrix V V ℂ)ᴴ *
          (Matrix.diagonal fun i : V ↦ (d i : ℂ)) *
          ((star U : Matrix.unitaryGroup V ℂ) : Matrix V V ℂ) =
        Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) U (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact heq ▸ hconj

private lemma conjStarAlgAut_diagonal_sub_smul_one {H : Matrix V V ℂ}
    (hH : H.IsHermitian) (lam : ℝ) :
    H - (lam : ℂ) • (1 : Matrix V V ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i : V ↦ ((hH.eigenvalues i - lam : ℝ) : ℂ)) := by
  conv_lhs =>
    arg 1
    rw [hH.spectral_theorem]
  have h1 :
      (lam : ℂ) • (1 : Matrix V V ℂ) =
        Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun _ : V ↦ (lam : ℂ)) := by
    have hdiag1 : (Matrix.diagonal fun _ : V ↦ (lam : ℂ)) = (lam : ℂ) • (1 : Matrix V V ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, map_smul, map_one]
  rw [h1, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Shifting a Hermitian matrix `H` down by `hermitianMinEigenvalue hH` yields a positive
semidefinite matrix `H - λ_min • 1`. -/
theorem posSemidef_sub_hermitianMinEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    (H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)).PosSemidef := by
  rw [conjStarAlgAut_diagonal_sub_smul_one hH (hermitianMinEigenvalue hH)]
  exact posSemidef_conjStarAlgAut_diagonal hH.eigenvectorUnitary
    fun i ↦ sub_nonneg.mpr (hermitianMinEigenvalue_le hH i)

/-- Subtracting a Hermitian matrix `H` from `(hermitianMaxEigenvalue hH) • 1` yields a positive
semidefinite matrix `λ_max • 1 - H`. -/
theorem posSemidef_hermitianMaxEigenvalue_sub [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    ((hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H).PosSemidef := by
  have heq :
      (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H =
        Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun i : V ↦
            ((hermitianMaxEigenvalue hH - hH.eigenvalues i : ℝ) : ℂ)) := by
    have hsub := conjStarAlgAut_diagonal_sub_smul_one hH (hermitianMaxEigenvalue hH)
    have hneg :
        (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H =
          -(H - (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)) := by
      abel
    rw [hneg, hsub, ← map_neg]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact posSemidef_conjStarAlgAut_diagonal hH.eigenvectorUnitary
    fun i ↦ sub_nonneg.mpr (le_hermitianMaxEigenvalue hH i)

private lemma exists_eigenvector_of_eigenvalue_eq {H : Matrix V V ℂ}
    (hH : H.IsHermitian) (i₀ : V) :
    ∃ v : V → ℂ, v ≠ 0 ∧ H *ᵥ v = (hH.eigenvalues i₀ : ℂ) • v := by
  set v : V → ℂ := ⇑(hH.eigenvectorBasis i₀)
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have hnorm : ‖hH.eigenvectorBasis i₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hinner : ⟪hH.eigenvectorBasis i₀, hH.eigenvectorBasis i₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    change v ⬝ᵥ star v = 1 at hinner
    rw [hv0, zero_dotProduct] at hinner
    exact zero_ne_one hinner
  · have hmul := hH.mulVec_eigenvectorBasis i₀
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmul
    exact hmul

/-- `hermitianMinEigenvalue hH` is an eigenvalue of `H` with a nonzero eigenvector. -/
theorem exists_eigenvector_hermitianMinEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    ∃ v : V → ℂ, v ≠ 0 ∧ H *ᵥ v = (hermitianMinEigenvalue hH : ℂ) • v := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V)) hH.eigenvalues
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_eigenvalue_eq hH i₀
  exact ⟨v, hv_ne, by simpa [hermitianMinEigenvalue_def, hi₀] using hv_eig⟩

/-- `hermitianMaxEigenvalue hH` is an eigenvalue of `H` with a nonzero eigenvector. -/
theorem exists_eigenvector_hermitianMaxEigenvalue [Nonempty V] {H : Matrix V V ℂ}
    (hH : H.IsHermitian) :
    ∃ v : V → ℂ, v ≠ 0 ∧ H *ᵥ v = (hermitianMaxEigenvalue hH : ℂ) • v := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := V)) hH.eigenvalues
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_eigenvalue_eq hH i₀
  exact ⟨v, hv_ne, by simpa [hermitianMaxEigenvalue_def, hi₀] using hv_eig⟩

/-- Reverse-shifted kernel equivalence: `(lam • 1 - H) *ᵥ u = 0 ↔ H *ᵥ u = lam • u`. -/
theorem smul_one_sub_mulVec_eq_zero_iff (H : Matrix V V ℂ) (lam : ℂ) (u : V → ℂ) :
    (lam • (1 : Matrix V V ℂ) - H) *ᵥ u = 0 ↔ H *ᵥ u = lam • u := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- SPGDA applied to `A₁ = H - (hermitianMinEigenvalue hH) • 1` preserves `geodesicWidth` and
converges exponentially to a `hermitianMinEigenvalue hH`-eigenvector of `H`. -/
theorem spgda_minEigenvalue_converges [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    {H Qsym : Matrix V V ℂ} (hH : H.IsHermitian) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG (H - (hermitianMinEigenvalue hH : ℂ) • 1)),
        ‖(H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)) i j‖ ≤ (Qsym i i).re) :
    geodesicWidth hG (H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)) =
      geodesicWidth hG H ∧
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let A₁ := H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)
      let u := spgdaLimit hG (posSemidef_sub_hermitianMinEigenvalue hH)
        hQ_diag hQ_unit hQ_dom x₀
      H *ᵥ u = (hermitianMinEigenvalue hH : ℂ) • u ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A₁ x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A₁ x₀) Filter.atTop (nhds u) := by
  refine ⟨geodesicWidth_sub_smul_one hG H (hermitianMinEigenvalue hH : ℂ), ?_⟩
  obtain ⟨r, hr, hconv⟩ :=
    spgda_converges hG (posSemidef_sub_hermitianMinEigenvalue hH) hQ_diag hQ_unit hQ_dom
  refine ⟨r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hAu, hbound, htend⟩ := hconv x₀
  exact ⟨(sub_smul_one_mulVec_eq_zero_iff H (hermitianMinEigenvalue hH : ℂ) _).mp hAu,
    hbound, htend⟩

/-- SPGDA applied to `A₂ = (hermitianMaxEigenvalue hH) • 1 - H` preserves `geodesicWidth` and
converges exponentially to a `hermitianMaxEigenvalue hH`-eigenvector of `H`. -/
theorem spgda_maxEigenvalue_converges [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    {H Qsym : Matrix V V ℂ} (hH : H.IsHermitian) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG ((hermitianMaxEigenvalue hH : ℂ) • 1 - H)),
        ‖((hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H) i j‖ ≤ (Qsym i i).re) :
    geodesicWidth hG ((hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H) =
      geodesicWidth hG H ∧
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let A₂ := (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H
      let u := spgdaLimit hG (posSemidef_hermitianMaxEigenvalue_sub hH)
        hQ_diag hQ_unit hQ_dom x₀
      H *ᵥ u = (hermitianMaxEigenvalue hH : ℂ) • u ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A₂ x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A₂ x₀) Filter.atTop (nhds u) := by
  refine ⟨geodesicWidth_smul_one_sub hG H (hermitianMaxEigenvalue hH : ℂ), ?_⟩
  obtain ⟨r, hr, hconv⟩ :=
    spgda_converges hG (posSemidef_hermitianMaxEigenvalue_sub hH) hQ_diag hQ_unit hQ_dom
  refine ⟨r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hAu, hbound, htend⟩ := hconv x₀
  exact ⟨(smul_one_sub_mulVec_eq_zero_iff H (hermitianMaxEigenvalue hH : ℂ) _).mp hAu,
    hbound, htend⟩

/-- With i.i.d. `Uniform[0, 1]` initialization, SPGDA applied to `H - λ_min • 1` almost surely
converges to a nonzero principal eigenvector associated with `hermitianMinEigenvalue hH`. -/
theorem spgda_minEigenvalue_ae_ne_zero [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    {H Qsym : Matrix V V ℂ} (hH : H.IsHermitian) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG (H - (hermitianMinEigenvalue hH : ℂ) • 1)),
        ‖(H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)) i j‖ ≤ (Qsym i i).re) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := spgdaLimit hG (posSemidef_sub_hermitianMinEigenvalue hH)
        hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ H *ᵥ u = (hermitianMinEigenvalue hH : ℂ) • u := by
  have hker :
      ∃ v : V → ℂ, v ≠ 0 ∧
        (H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)) *ᵥ v = 0 := by
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_hermitianMinEigenvalue hH
    exact ⟨v, hv_ne,
      (sub_smul_one_mulVec_eq_zero_iff H (hermitianMinEigenvalue hH : ℂ) v).mpr hv_eig⟩
  have hae :=
    spgdaLimit_ae_ne_zero hG (posSemidef_sub_hermitianMinEigenvalue hH) hQ_diag hQ_unit hQ_dom hker
  refine hae.mono fun x₀ hx₀ ↦ ⟨hx₀, ?_⟩
  exact (sub_smul_one_mulVec_eq_zero_iff H (hermitianMinEigenvalue hH : ℂ) _).mp
    (mulVec_spgdaLimit_eq_zero hG (posSemidef_sub_hermitianMinEigenvalue hH)
      hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀))

/-- With i.i.d. `Uniform[0, 1]` initialization, SPGDA applied to `λ_max • 1 - H` almost surely
converges to a nonzero principal eigenvector associated with `hermitianMaxEigenvalue hH`. -/
theorem spgda_maxEigenvalue_ae_ne_zero [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    {H Qsym : Matrix V V ℂ} (hH : H.IsHermitian) (hQ_diag : Qsym.IsDiag)
    (hQ_unit : IsUnit Qsym)
    (hQ_dom : ∀ i : V, (Qsym i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG ((hermitianMaxEigenvalue hH : ℂ) • 1 - H)),
        ‖((hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H) i j‖ ≤ (Qsym i i).re) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := spgdaLimit hG (posSemidef_hermitianMaxEigenvalue_sub hH)
        hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ H *ᵥ u = (hermitianMaxEigenvalue hH : ℂ) • u := by
  have hker :
      ∃ v : V → ℂ, v ≠ 0 ∧
        ((hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H) *ᵥ v = 0 := by
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_hermitianMaxEigenvalue hH
    exact ⟨v, hv_ne,
      (smul_one_sub_mulVec_eq_zero_iff H (hermitianMaxEigenvalue hH : ℂ) v).mpr hv_eig⟩
  have hae :=
    spgdaLimit_ae_ne_zero hG (posSemidef_hermitianMaxEigenvalue_sub hH)
      hQ_diag hQ_unit hQ_dom hker
  refine hae.mono fun x₀ hx₀ ↦ ⟨hx₀, ?_⟩
  exact (smul_one_sub_mulVec_eq_zero_iff H (hermitianMaxEigenvalue hH : ℂ) _).mp
    (mulVec_spgdaLimit_eq_zero hG (posSemidef_hermitianMaxEigenvalue_sub hH)
      hQ_diag hQ_unit hQ_dom (Complex.ofReal ∘ x₀))

end PrincipalEigenvectors

/-! ### 4. Constructive Preconditioner $\mathbf{Q}_c^{\rm sym}$ and Algorithm Realization -/

section DistSymPrecond

variable {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜]

/-- Vertex-level diagonal entry `Q_c^{sym}(i, i) = max (∑ j ∈ B(i, w), ‖A i j‖) c`. -/
noncomputable def distSymPrecondDiag (G : SimpleGraph V) (A : Matrix V V 𝕜) (w : ℕ) (c : ℝ)
    (i : V) : ℝ :=
  max (∑ j ∈ hopBall G i w, ‖A i j‖) c

/-- Definitional expansion of `distSymPrecondDiag`. -/
theorem distSymPrecondDiag_def (G : SimpleGraph V) (A : Matrix V V 𝕜) (w : ℕ) (c : ℝ) (i : V) :
    distSymPrecondDiag G A w c i = max (∑ j ∈ hopBall G i w, ‖A i j‖) c :=
  rfl

/-- Real-valued constructive distributed symmetric diagonal preconditioner `Q_c^{sym}`. -/
noncomputable def distSymPrecondMatrix [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (distSymPrecondDiag G A (geodesicWidth hG A) c)

/-- Complex-valued constructive distributed symmetric diagonal preconditioner `Q_c^{sym}`. -/
noncomputable def distSymPrecondMatrixC [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) : Matrix V V 𝕜 :=
  Matrix.diagonal (RCLike.ofReal ∘ distSymPrecondDiag G A (geodesicWidth hG A) c)

/-- Definitional expansion of `distSymPrecondMatrix`. -/
theorem distSymPrecondMatrix_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distSymPrecondMatrix hG A c =
      Matrix.diagonal (distSymPrecondDiag G A (geodesicWidth hG A) c) :=
  rfl

/-- Definitional expansion of `distSymPrecondMatrixC`. -/
theorem distSymPrecondMatrixC_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distSymPrecondMatrixC hG A c =
      Matrix.diagonal (RCLike.ofReal ∘ distSymPrecondDiag G A (geodesicWidth hG A) c) :=
  rfl

/-- Diagonal entry evaluation of `distSymPrecondMatrix`. -/
@[simp, grind =]
theorem distSymPrecondMatrix_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) (i : V) :
    distSymPrecondMatrix hG A c i i = distSymPrecondDiag G A (geodesicWidth hG A) c i := by
  simp [distSymPrecondMatrix_def]

/-- Off-diagonal entry evaluation of `distSymPrecondMatrix`. -/
@[simp, grind =]
theorem distSymPrecondMatrix_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) {i j : V} (hij : i ≠ j) :
    distSymPrecondMatrix hG A c i j = 0 := by
  simp [distSymPrecondMatrix_def, hij]

/-- Diagonal entry evaluation of `distSymPrecondMatrixC`. -/
@[simp, grind =]
theorem distSymPrecondMatrixC_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) (i : V) :
    distSymPrecondMatrixC hG A c i i =
      RCLike.ofReal (distSymPrecondDiag G A (geodesicWidth hG A) c i) := by
  simp [distSymPrecondMatrixC_def]

/-- Off-diagonal entry evaluation of `distSymPrecondMatrixC`. -/
@[simp, grind =]
theorem distSymPrecondMatrixC_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) {i j : V} (hij : i ≠ j) :
    distSymPrecondMatrixC hG A c i j = 0 := by
  simp [distSymPrecondMatrixC_def, hij]

/-- `distSymPrecondMatrixC hG A c` equals `(distSymPrecondMatrix hG A c).map RCLike.ofReal`. -/
theorem distSymPrecondMatrixC_eq_map [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distSymPrecondMatrixC hG A c = (distSymPrecondMatrix hG A c).map RCLike.ofReal := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `distSymPrecondMatrixC hG A c` is a diagonal matrix. -/
theorem distSymPrecondMatrixC_isDiag [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    (distSymPrecondMatrixC hG A c).IsDiag := by
  rw [distSymPrecondMatrixC_def]
  exact Matrix.isDiag_diagonal _

/-- When `0 < c`, `distSymPrecondMatrixC hG A c` is nonsingular (`IsUnit`). -/
theorem isUnit_distSymPrecondMatrixC [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {c : ℝ} (hc : 0 < c) :
    IsUnit (distSymPrecondMatrixC hG A c) := by
  rw [distSymPrecondMatrixC_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine Ne.isUnit ?_
  simp only [Function.comp_apply, distSymPrecondDiag_def, ne_eq, RCLike.ofReal_eq_zero]
  exact ne_of_gt (lt_of_lt_of_le hc (le_max_right _ _))

/-- `distSymPrecondMatrixC hG A c` is real-diagonal and dominates the geodesic-ball row `ℓ₁` sums
of `A`. -/
theorem distSymPrecondMatrixC_dom [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) (c : ℝ) (i : V) :
    (distSymPrecondMatrixC hG A c i i).im = 0 ∧
      ∑ j ∈ hopBall G i (geodesicWidth hG A), ‖A i j‖ ≤
        (distSymPrecondMatrixC hG A c i i).re := by
  rw [distSymPrecondMatrixC_apply_self]
  exact ⟨Complex.ofReal_im _, le_max_left _ _⟩

/-- For any positive semidefinite `A : Matrix V V ℂ` and `c : ℝ`,
`distSymPrecondMatrixC hG A c - A` is positive semidefinite. -/
theorem posSemidef_distSymPrecondMatrixC_sub [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {A : Matrix V V ℂ} (hA : A.PosSemidef) (c : ℝ) :
    (distSymPrecondMatrixC hG A c - A).PosSemidef :=
  symPrecond_posSemidef hG hA (distSymPrecondMatrixC_isDiag hG A c)
    (distSymPrecondMatrixC_dom hG A c)

/-- SPGDA converges exponentially when using the constructive distributed symmetric preconditioner
`distSymPrecondMatrixC hG A c` for any `0 < c`. -/
theorem spgda_distSymPrecond_converges [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {A : Matrix V V ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let Qsym := distSymPrecondMatrixC hG A c
      let u := spgdaLimit hG hA (distSymPrecondMatrixC_isDiag hG A c)
        (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c) x₀
      A *ᵥ u = 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A x₀) Filter.atTop (nhds u) :=
  spgda_converges hG hA (distSymPrecondMatrixC_isDiag hG A c)
    (isUnit_distSymPrecondMatrixC hG A hc) (distSymPrecondMatrixC_dom hG A c)

/-- Constructive SPGDA convergence to a minimal-eigenvalue eigenvector of a Hermitian matrix `H`
using `distSymPrecondMatrixC` for `0 < c`. -/
theorem spgda_distSymPrecond_minEigenvalue_converges [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    let A₁ := H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)
    let Qsym := distSymPrecondMatrixC hG A₁ c
    geodesicWidth hG A₁ = geodesicWidth hG H ∧
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let u := spgdaLimit hG (posSemidef_sub_hermitianMinEigenvalue hH)
        (distSymPrecondMatrixC_isDiag hG A₁ c) (isUnit_distSymPrecondMatrixC hG A₁ hc)
        (distSymPrecondMatrixC_dom hG A₁ c) x₀
      H *ᵥ u = (hermitianMinEigenvalue hH : ℂ) • u ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A₁ x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A₁ x₀) Filter.atTop (nhds u) :=
  spgda_minEigenvalue_converges hG hH (distSymPrecondMatrixC_isDiag hG _ c)
    (isUnit_distSymPrecondMatrixC hG _ hc) (distSymPrecondMatrixC_dom hG _ c)

/-- Constructive SPGDA convergence to a maximal-eigenvalue eigenvector of a Hermitian matrix `H`
using `distSymPrecondMatrixC` for `0 < c`. -/
theorem spgda_distSymPrecond_maxEigenvalue_converges [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    let A₂ := (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H
    let Qsym := distSymPrecondMatrixC hG A₂ c
    geodesicWidth hG A₂ = geodesicWidth hG H ∧
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let u := spgdaLimit hG (posSemidef_hermitianMaxEigenvalue_sub hH)
        (distSymPrecondMatrixC_isDiag hG A₂ c) (isUnit_distSymPrecondMatrixC hG A₂ hc)
        (distSymPrecondMatrixC_dom hG A₂ c) x₀
      H *ᵥ u = (hermitianMaxEigenvalue hH : ℂ) • u ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖spgdaIter Qsym A₂ x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (spgdaIter Qsym A₂ x₀) Filter.atTop (nhds u) :=
  spgda_maxEigenvalue_converges hG hH (distSymPrecondMatrixC_isDiag hG _ c)
    (isUnit_distSymPrecondMatrixC hG _ hc) (distSymPrecondMatrixC_dom hG _ c)

/-- Constructive SPGDA with i.i.d. `Uniform[0, 1]` initialization almost surely converges to a
nonzero minimal-eigenvalue eigenvector of `H`. -/
theorem spgda_distSymPrecond_minEigenvalue_ae_ne_zero [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let A₁ := H - (hermitianMinEigenvalue hH : ℂ) • (1 : Matrix V V ℂ)
      let u := spgdaLimit hG (posSemidef_sub_hermitianMinEigenvalue hH)
        (distSymPrecondMatrixC_isDiag hG A₁ c) (isUnit_distSymPrecondMatrixC hG A₁ hc)
        (distSymPrecondMatrixC_dom hG A₁ c) (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ H *ᵥ u = (hermitianMinEigenvalue hH : ℂ) • u :=
  spgda_minEigenvalue_ae_ne_zero hG hH (distSymPrecondMatrixC_isDiag hG _ c)
    (isUnit_distSymPrecondMatrixC hG _ hc) (distSymPrecondMatrixC_dom hG _ c)

/-- Constructive SPGDA with i.i.d. `Uniform[0, 1]` initialization almost surely converges to a
nonzero maximal-eigenvalue eigenvector of `H`. -/
theorem spgda_distSymPrecond_maxEigenvalue_ae_ne_zero [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let A₂ := (hermitianMaxEigenvalue hH : ℂ) • (1 : Matrix V V ℂ) - H
      let u := spgdaLimit hG (posSemidef_hermitianMaxEigenvalue_sub hH)
        (distSymPrecondMatrixC_isDiag hG A₂ c) (isUnit_distSymPrecondMatrixC hG A₂ hc)
        (distSymPrecondMatrixC_dom hG A₂ c) (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ H *ᵥ u = (hermitianMaxEigenvalue hH : ℂ) • u :=
  spgda_maxEigenvalue_ae_ne_zero hG hH (distSymPrecondMatrixC_isDiag hG _ c)
    (isUnit_distSymPrecondMatrixC hG _ hc) (distSymPrecondMatrixC_dom hG _ c)

end DistSymPrecond

section SymAlgorithmPre

/-- Pre-iteration locally scaled matrix entry `\tilde A(i, j) = (Qsym i i)⁻¹ * A i j` stored at
vertex `i`. -/
noncomputable def spgdaAlgoPre {V : Type*} (Qsym A : Matrix V V ℂ) (i j : V) : ℂ :=
  (Qsym i i)⁻¹ * A i j

/-- Definitional expansion of `spgdaAlgoPre`. -/
theorem spgdaAlgoPre_def {V : Type*} (Qsym A : Matrix V V ℂ) (i j : V) :
    spgdaAlgoPre Qsym A i j = (Qsym i i)⁻¹ * A i j :=
  rfl

end SymAlgorithmPre

section SymAlgorithmRealization

variable {V : Type*} [Fintype V]

/-- One synchronous 1-round `hopBall` message-passing iteration of SPGDA at vertex `i`:
after exchanging `x(k)` with neighbors `k ∈ B(i, ω(A)) \ {i}`, vertex `i` updates
`x(i) - ∑ j ∈ B(i, ω(A)), \tilde A(i, j) * x(j)`. -/
noncomputable def spgdaAlgoStep {G : SimpleGraph V} (hG : G.Connected)
    (A Qsym : Matrix V V ℂ) (x : V → ℂ) (i : V) : ℂ :=
  x i - ∑ j ∈ hopBall G i (geodesicWidth hG A), spgdaAlgoPre Qsym A i j * x j

/-- Definitional expansion of `spgdaAlgoStep`. -/
theorem spgdaAlgoStep_def {G : SimpleGraph V} (hG : G.Connected)
    (A Qsym : Matrix V V ℂ) (x : V → ℂ) (i : V) :
    spgdaAlgoStep hG A Qsym x i =
      x i - ∑ j ∈ hopBall G i (geodesicWidth hG A), spgdaAlgoPre Qsym A i j * x j :=
  rfl

/-- Sequence of iterates produced by the vertex-level distributed realization of SPGDA. -/
noncomputable def spgdaAlgoIter {G : SimpleGraph V} (hG : G.Connected)
    (A Qsym : Matrix V V ℂ) (x₀ : V → ℂ) : ℕ → V → ℂ
  | 0 => x₀
  | n + 1 => spgdaAlgoStep hG A Qsym (spgdaAlgoIter hG A Qsym x₀ n)

/-- Zeroth iterate of `spgdaAlgoIter`. -/
@[simp]
theorem spgdaAlgoIter_zero {G : SimpleGraph V} (hG : G.Connected)
    (A Qsym : Matrix V V ℂ) (x₀ : V → ℂ) :
    spgdaAlgoIter hG A Qsym x₀ 0 = x₀ :=
  rfl

/-- Successor iterate of `spgdaAlgoIter`. -/
@[simp]
theorem spgdaAlgoIter_succ {G : SimpleGraph V} (hG : G.Connected)
    (A Qsym : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    spgdaAlgoIter hG A Qsym x₀ (n + 1) =
      spgdaAlgoStep hG A Qsym (spgdaAlgoIter hG A Qsym x₀ n) :=
  rfl

private lemma spgdaAlgoStep_eq_spgdaStep [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) {Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag) (hQ_unit : IsUnit Qsym)
    (x : V → ℂ) :
    spgdaAlgoStep hG A Qsym x = spgdaStep Qsym A x := by
  have hwA : HasGeodesicWidthLe G A (geodesicWidth hG A) :=
    hasGeodesicWidthLe_geodesicWidth hG A
  have hQinv_diag : Qsym⁻¹ = Matrix.diagonal (fun i ↦ (Qsym i i)⁻¹) :=
    inv_eq_diagonal_of_isDiag hQ_diag hQ_unit
  funext i
  rw [spgdaAlgoStep_def, spgdaStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  have hsum :
      (∑ j ∈ hopBall G i (geodesicWidth hG A), spgdaAlgoPre Qsym A i j * x j) =
        ∑ j : V, (Qsym i i)⁻¹ * (A i j * x j) := by
    simp_rw [spgdaAlgoPre_def, mul_assoc]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [eq_zero_of_not_mem_hopBall hwA hj, zero_mul, mul_zero]
  rw [hsum, ← Finset.mul_sum]
  calc (Qsym i i)⁻¹ * ∑ j : V, A i j * x j
      = (Qsym i i)⁻¹ * (A *ᵥ x) i := by
        simp [Matrix.mulVec_apply, dotProduct]
    _ = (Qsym⁻¹ *ᵥ (A *ᵥ x)) i := by
        rw [hQinv_diag, Matrix.mulVec_diagonal]
    _ = ((Qsym⁻¹ * A) *ᵥ x) i := by
        rw [← mulVec_assoc' Qsym⁻¹ A x]

/-- Exact equivalence between the vertex-level distributed 1-round `hopBall` algorithm
`spgdaAlgoIter` and the centralized matrix iteration `spgdaIter Qsym A`. -/
theorem spgdaAlgoIter_eq_spgdaIter [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) {Qsym : Matrix V V ℂ} (hQ_diag : Qsym.IsDiag) (hQ_unit : IsUnit Qsym)
    (x₀ : V → ℂ) (n : ℕ) :
    spgdaAlgoIter hG A Qsym x₀ n = spgdaIter Qsym A x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spgdaAlgoIter_succ, spgdaIter_succ, ih]
    exact spgdaAlgoStep_eq_spgdaStep hG A hQ_diag hQ_unit _

end SymAlgorithmRealization

end Papers.arxiv_2011_11223
