module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Brittany A. Erickson,
   Lucas C. Wilcox, "Hybridized Summation-by-Parts Finite Difference Methods", arXiv:2002.00116,
   https://arxiv.org/abs/2002.00116, DOI: https://doi.org/10.1007/s10915-021-01448-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2002_00116.LocalProblem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hybridized Positive Definiteness and Neumann Boundary Elimination

This module completes the local symmetric positive definiteness theory from Jeremy E. Kozdon,
Brittany A. Erickson, and Lucas C. Wilcox,
*Hybridized Summation-by-Parts Finite Difference Methods* (`arXiv:2002.00116`, Sections 4.1–4.2
and Appendices A.1–A.2):

* **Face Gram matrices and nullspace coercivity**: `faceFluxGram`, `faceCouplingGram`,
  `facePenaltyMatrix_eq_faceCouplingGram_sub_faceFluxGram`, derivation of
  $d_0^T \mathbf{1} = d_N^T \mathbf{1} = 0$ from borrowing and remainder compatibility
  (`dot_ones1D_eq_zero_of_borrowing`), and strict positivity of `faceCouplingGram` on nonzero
  constant vectors (`ones2D_dotProduct_faceCouplingGram_pos`).
* **Sub-unit eigenvalue borrowing shift**: scaling homogeneity of `borrowMin*`, existence of
  $\theta \in (0, 1)$ preserving the strict penalty threshold (`exists_theta_tauLowerBound_lt`),
  and positive semidefiniteness of the borrowed face-flux difference
  (`face_borrowed_sub_flux_posSemidef`).
* **Theorem 1 and Corollary 1**: symmetric positive definiteness of the local hybridized matrix
  `localMatrix` under the explicit penalty bounds (`localMatrix_posDef`,
  `localMatrix_posDef_of_large`) and unique solvability of both the local matrix system
  (`local_unique_solution`) and the strong-form SAT discretization
  (`local_discretization_unique_solution`).
* **Neumann boundary elimination and Theorem 2**: explicit trace elimination `neumannTraceElim`,
  the Neumann-modified local matrix `localMatrixNeumann`, system equivalence under elimination
  (`neumann_elimination_iff`), positive semidefiniteness for any boundary partition
  (`localMatrixNeumann_posSemidef`), strict positive definiteness whenever at least one face is
  non-Neumann (`localMatrixNeumann_posDef`), and constant-mode nullspace failure when all four
  faces are Neumann (`not_posDef_localMatrixNeumann_allNeumann`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

private theorem conjTranspose_real {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp

private theorem inv_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  let u : (n → ℝ)ˣ := ⟨d, fun i ↦ (d i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hd i),
    funext fun i ↦ inv_mul_cancel₀ (hd i)⟩
  change (Matrix.diagonal (u : n → ℝ))⁻¹ = _
  rw [Matrix.inv_diagonal, Ring.inverse_unit]; rfl

private theorem diagonal_mul_inv_eq_one {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := n) (α := ℝ) using 2
  ext i; exact mul_inv_cancel₀ (hd i)

private theorem dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B₁ B₂ : Matrix m n ℝ) (M : Matrix m m ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((B₁ᵀ * M * B₂) *ᵥ u) = (B₁ *ᵥ u) ⬝ᵥ (M *ᵥ (B₂ *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem diag_inv_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {τk : Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ m, 0 < τk m) :
    (H⁻¹ * (Matrix.diagonal τk)⁻¹).PosSemidef := by
  rw [hH, inv_diagonal_real (fun m ↦ (hw m).ne'), inv_diagonal_real (fun m ↦ (hτ m).ne'),
    Matrix.diagonal_mul_diagonal]
  exact Matrix.PosSemidef.diagonal fun m ↦ mul_nonneg (inv_nonneg.mpr (hw m).le)
    (inv_nonneg.mpr (hτ m).le)

/-! ## 1. Face Flux and Coupling Gram Matrices -/

/-- Boundary-flux Gram matrix
$\mathbf{G}_k^T H^{-1} \tau_k^{-1} \mathbf{G}_k$ on face `k : Fin 4`. -/
noncomputable def faceFluxGram {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ) (k : Fin 4) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)ᵀ * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
    bndDerivOp H Q d0 dN cRR cSS cRS cSR k

theorem faceFluxGram_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ) (k : Fin 4) :
    faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k =
      (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)ᵀ * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR k := by rfl

@[simp, grind =] theorem faceFluxGram_apply {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (k : Fin 4) (p q : Fin (N + 1) × Fin (N + 1)) :
    faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k p q =
      ((bndDerivOp H Q d0 dN cRR cSS cRS cSR k)ᵀ * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR k) p q := by rfl

/-- Positive semidefiniteness of `faceFluxGram` for positive diagonal norm and penalty weights. -/
theorem faceFluxGram_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {k : Fin 4} (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ m, 0 < τ k m) :
    (faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k).PosSemidef := by
  rw [faceFluxGram_def, ← conjTranspose_real (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)]
  exact (diag_inv_posSemidef hH hw hτ).conjTranspose_mul_mul_same _

/-- Face-coupling Gram matrix
$\mathbf{F}_k H^{-1} \tau_k^{-1} \mathbf{F}_k^T$ on face `k : Fin 4`. -/
noncomputable def faceCouplingGram {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ) (k : Fin 4) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *
    (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
    (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k))ᵀ

theorem faceCouplingGram_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ) (k : Fin 4) :
    faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k =
      faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *
        (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
        (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
          (τ k))ᵀ := by rfl

@[simp, grind =] theorem faceCouplingGram_apply {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (k : Fin 4) (p q : Fin (N + 1) × Fin (N + 1)) :
    faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k p q =
      (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *
        (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
        (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
          (τ k))ᵀ) p q := by rfl

/-- Positive semidefiniteness of `faceCouplingGram` for positive diagonal norm and penalty
weights. -/
theorem faceCouplingGram_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {k : Fin 4} (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ m, 0 < τ k m) :
    (faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k).PosSemidef := by
  let F := faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k)
  rw [faceCouplingGram_def]
  change (F * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) * Fᵀ).PosSemidef
  rw [show F = Fᵀᴴ from by rw [conjTranspose_real, Matrix.transpose_transpose]]
  exact (diag_inv_posSemidef hH hw hτ).conjTranspose_mul_mul_same Fᵀ

/-- Completion-of-squares decomposition $\mathbf{C}_k = \mathbf{F}_k H^{-1} \tau_k^{-1}
\mathbf{F}_k^T - \mathbf{G}_k^T H^{-1} \tau_k^{-1} \mathbf{G}_k$. -/
theorem facePenaltyMatrix_eq_faceCouplingGram_sub_faceFluxGram {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {k : Fin 4} (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ m, τ k m ≠ 0) :
    facePenaltyMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) =
      faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k -
        faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k := by
  rw [faceCouplingGram_def, faceFluxGram_def]
  exact facePenaltyMatrix_eq_faceCouplingMatrix (faceExtract N k)
    (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) hH hw hτ

/-- Constant-mode orthogonality $d_0^T \mathbf{1} = 0$ and $d_N^T \mathbf{1} = 0$ derived from
family remainder compatibility and boundary-derivative borrowing at unit diffusivity. -/
theorem dot_ones1D_eq_zero_of_borrowing {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D) :
    d0 ⬝ᵥ ones1D N = 0 ∧ dN ⬝ᵥ ones1D N = 0 := by
  let onesC : Fin (N + 1) → Fin (N + 1) → ℝ := fun _ _ ↦ 1
  have h0 : ∀ i j, 0 ≤ onesC i j := fun _ _ ↦ zero_le_one
  have hNull : stiffRR H A1D onesC *ᵥ ones2D N = 0 :=
    ((isRemainderCompatible_iff H D A1D onesC onesC).mp
      ((isRemainderCompatibleFamily_iff H D A1D).mp hRem onesC onesC h0 h0)).2.2.1
  obtain ⟨ArrTilde, _, hArrPSD, _, hEq, _⟩ :=
    (hasBorrowingEqualities_iff l h β H d0 dN A1D onesC onesC).mp
      ((hasBorrowingEqualitiesFamily_iff l h β H d0 dN A1D).mp hBorrow onesC onesC h0 h0)
  have hB1 : borrowMinR0 l onesC = 1 := by
    ext i j; simp only [borrowMinR0_apply, onesC, Matrix.one_apply]
    split_ifs
    · exact le_antisymm (Finset.inf'_le (f := fun _ ↦ (1 : ℝ)) (b := (0 : Fin (N + 1))) (by simp))
        (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    · rfl
  have hBN1 : borrowMinRN l onesC = 1 := by
    ext i j; simp only [borrowMinRN_apply, onesC, Matrix.one_apply]
    split_ifs
    · exact le_antisymm
        (Finset.inf'_le (f := fun _ ↦ (1 : ℝ)) (b := Fin.last N) (by simp))
        (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    · rfl
  have hQuad0 : ones2D N ⬝ᵥ (stiffRR H A1D onesC *ᵥ ones2D N) = 0 := by
    rw [hNull, dotProduct_zero]
  have hTerm (d : Fin (N + 1) → ℝ) :
      ones2D N ⬝ᵥ (((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d)ᵀ *
          (H * 1) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d) *ᵥ ones2D N) =
        ∑ j : Fin (N + 1), hW j * (d ⬝ᵥ ones1D N) ^ 2 := by
    rw [dotProduct_transpose_mul_mul_mulVec, Matrix.mul_one, hH]
    have hKv : kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d *ᵥ ones2D N =
        fun _ ↦ d ⬝ᵥ ones1D N := by
      ext j; rw [kronRightRow_mulVec, Matrix.one_mulVec]; congr 1; ext c; simp
    rw [hKv]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hArr0 : 0 ≤ ones2D N ⬝ᵥ (ArrTilde *ᵥ ones2D N) := by
    simpa only [star_trivial] using hArrPSD.dotProduct_mulVec_nonneg (ones2D N)
  have hExpand : ones2D N ⬝ᵥ (stiffRR H A1D onesC *ᵥ ones2D N) =
      (h * β) * (∑ j : Fin (N + 1), hW j * (d0 ⬝ᵥ ones1D N) ^ 2) +
        (h * β) * (∑ j : Fin (N + 1), hW j * (dN ⬝ᵥ ones1D N) ^ 2) +
        ones2D N ⬝ᵥ (ArrTilde *ᵥ ones2D N) := by
    rw [hEq, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hB1, hBN1, hTerm d0, hTerm dN]
  have hSum0Nonneg : 0 ≤ (h * β) * ∑ j : Fin (N + 1), hW j * (d0 ⬝ᵥ ones1D N) ^ 2 :=
    mul_nonneg (mul_pos hh hβ).le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw j).le (sq_nonneg _))
  have hSumNNonneg : 0 ≤ (h * β) * ∑ j : Fin (N + 1), hW j * (dN ⬝ᵥ ones1D N) ^ 2 :=
    mul_nonneg (mul_pos hh hβ).le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw j).le (sq_nonneg _))
  have hZeroD (d : Fin (N + 1) → ℝ)
      (hSumLe : (h * β) * ∑ j : Fin (N + 1), hW j * (d ⬝ᵥ ones1D N) ^ 2 ≤ 0) :
      d ⬝ᵥ ones1D N = 0 := by
    have hNonneg : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        0 ≤ hW j * (d ⬝ᵥ ones1D N) ^ 2 :=
      fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)
    have hSum0 : ∑ j : Fin (N + 1), hW j * (d ⬝ᵥ ones1D N) ^ 2 = 0 :=
      le_antisymm (by nlinarith [mul_pos hh hβ]) (Finset.sum_nonneg hNonneg)
    have hEntry0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum0 0 (Finset.mem_univ 0)
    have hSq0 := (mul_eq_zero.mp hEntry0).resolve_left (hw 0).ne'
    exact sq_eq_zero_iff.mp hSq0
  exact ⟨hZeroD d0 (by linarith), hZeroD dN (by linarith)⟩

/-- Action of `F_k^T` on the constant grid vector `ones2D N`:
$\mathbf{F}_k^T \mathbf{1} = -H \tau_k$. -/
theorem faceCouplingMatrix_transpose_mulVec_ones2D {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {k : Fin 4} (hH : H = Matrix.diagonal hW) (hd0 : d0 ⬝ᵥ ones1D N = 0)
    (hdN : dN ⬝ᵥ ones1D N = 0) (hQ : Q *ᵥ ones1D N = 0) :
    (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
        (τ k))ᵀ *ᵥ ones2D N =
      -(H *ᵥ τ k) := by
  rw [faceCouplingMatrix_def, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mulVec,
    bndDerivOp_mulVec_ones2D H cRR cSS cRS cSR hd0 hdN hQ k, zero_sub, ← Matrix.mulVec_mulVec,
    faceExtract_mulVec_ones2D, hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  congr 1; ext m; simp [Matrix.mulVec_diagonal]

/-- Strict positivity of the face-coupling Gram quadratic form on nonzero constant vectors
$\alpha \mathbf{1}$. -/
theorem ones2D_dotProduct_faceCouplingGram_pos {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {k : Fin 4} {α : ℝ} (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m)
    (hτ : ∀ m, 0 < τ k m) (hd0 : d0 ⬝ᵥ ones1D N = 0) (hdN : dN ⬝ᵥ ones1D N = 0)
    (hQ : Q *ᵥ ones1D N = 0) (hα : α ≠ 0) :
    0 < (α • ones2D N) ⬝ᵥ
      (faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k *ᵥ (α • ones2D N)) := by
  let F := faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k)
  have hFT : Fᵀ *ᵥ ones2D N = -(H *ᵥ τ k) :=
    faceCouplingMatrix_transpose_mulVec_ones2D hH hd0 hdN hQ
  have hQuad : (α • ones2D N) ⬝ᵥ
        (faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k *ᵥ (α • ones2D N)) =
      α ^ 2 * ∑ m : Fin (N + 1), hW m * τ k m := by
    rw [faceCouplingGram_def]
    change (α • ones2D N) ⬝ᵥ ((F * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) * Fᵀ) *ᵥ (α • ones2D N)) =
      _
    rw [show F = Fᵀᵀ from (Matrix.transpose_transpose F).symm,
      dotProduct_transpose_mul_mul_mulVec, Matrix.transpose_transpose, Matrix.mulVec_smul, hFT,
      smul_neg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hH,
      inv_diagonal_real (fun m ↦ (hw m).ne'), inv_diagonal_real (fun m ↦ (hτ m).ne'),
      Matrix.diagonal_mul_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hSum : ∑ m : Fin (N + 1),
          hW m * τ k m * ((hW m)⁻¹ * (τ k m)⁻¹ * (hW m * τ k m)) =
        ∑ m : Fin (N + 1), hW m * τ k m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc hW m * τ k m * ((hW m)⁻¹ * (τ k m)⁻¹ * (hW m * τ k m))
          = (hW m * (hW m)⁻¹) * (τ k m * (τ k m)⁻¹) * (hW m * τ k m) := by ring
        _ = hW m * τ k m := by
            rw [mul_inv_cancel₀ (hw m).ne', mul_inv_cancel₀ (hτ m).ne', one_mul, one_mul]
    rw [hSum]; ring
  rw [hQuad]
  have hSumPos : 0 < ∑ m : Fin (N + 1), hW m * τ k m :=
    lt_of_lt_of_le (mul_pos (hw 0) (hτ 0))
      (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hw m).le (hτ m).le) (Finset.mem_univ 0))
  exact mul_pos (sq_pos_of_ne_zero hα) hSumPos

/-! ## 2. Borrowing Threshold Shift and Face-Flux Positivity -/

private theorem inf'_const_mul_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {θ : ℝ} (hθ : 0 ≤ θ) (f : ι → ℝ) :
    s.inf' hs (fun k ↦ θ * f k) = θ * s.inf' hs f := by
  apply le_antisymm
  · obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hEq]
    exact Finset.inf'_le (fun k ↦ θ * f k) hk₀
  · exact Finset.le_inf' hs _ fun k hk ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hk) hθ

theorem borrowMinR0_smul_pos {N : ℕ} (l : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (ψ : Fin (N + 1) → Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    borrowMinR0 l (θ • ψ) j j = θ * borrowMinR0 l ψ j j := by
  simp only [borrowMinR0_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  exact inf'_const_mul_of_nonneg _ ⟨0, by simp⟩ hθ.le fun k ↦ ψ k j

theorem borrowMinRN_smul_pos {N : ℕ} (l : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (ψ : Fin (N + 1) → Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    borrowMinRN l (θ • ψ) j j = θ * borrowMinRN l ψ j j := by
  simp only [borrowMinRN_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  exact inf'_const_mul_of_nonneg _ ⟨Fin.last N, by simp⟩ hθ.le fun k ↦ ψ k j

theorem borrowMinS0_smul_pos {N : ℕ} (l : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (ψ : Fin (N + 1) → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    borrowMinS0 l (θ • ψ) i i = θ * borrowMinS0 l ψ i i := by
  simp only [borrowMinS0_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  exact inf'_const_mul_of_nonneg _ ⟨0, by simp⟩ hθ.le fun k ↦ ψ i k

theorem borrowMinSN_smul_pos {N : ℕ} (l : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (ψ : Fin (N + 1) → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    borrowMinSN l (θ • ψ) i i = θ * borrowMinSN l ψ i i := by
  simp only [borrowMinSN_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  exact inf'_const_mul_of_nonneg _ ⟨Fin.last N, by simp⟩ hθ.le fun k ↦ ψ i k

/-- Strict penalty bounds $\tau_{k,m}^* < \tau_k^m$ persist after scaling $\tau$ down by a
uniform factor $\theta \in (0, 1)$. -/
theorem exists_theta_tauLowerBound_lt {N l : ℕ} {h β α : ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hα : 0 < α) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hTau : ∀ k m, tauLowerBound l h β α cRR cSS cRS k m < τ k m) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ k m, tauLowerBound l h β α cRR cSS cRS k m < θ * τ k m := by
  let ratio : Fin 4 × Fin (N + 1) → ℝ := fun p ↦
    tauLowerBound l h β α cRR cSS cRS p.1 p.2 / τ p.1 p.2
  have hNe : (Finset.univ : Finset (Fin 4 × Fin (N + 1))).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let q := Finset.univ.sup' hNe ratio
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hNe ratio
  have hPos (p : Fin 4 × Fin (N + 1)) : 0 < ratio p :=
    div_pos (tauLowerBound_pos hh hβ hα hEll p.1 p.2)
      (lt_trans (tauLowerBound_pos hh hβ hα hEll p.1 p.2) (hTau p.1 p.2))
  have hLtOne (p : Fin 4 × Fin (N + 1)) : ratio p < 1 :=
    (div_lt_one (lt_trans (tauLowerBound_pos hh hβ hα hEll p.1 p.2) (hTau p.1 p.2))).mpr
      (hTau p.1 p.2)
  have hqPos : 0 < q := by dsimp only [q]; rw [hp₀]; exact hPos p₀
  have hqLt : q < 1 := by dsimp only [q]; rw [hp₀]; exact hLtOne p₀
  refine ⟨(q + 1) / 2, by linarith, by linarith, fun k m ↦ ?_⟩
  have hτPos : 0 < τ k m :=
    lt_trans (tauLowerBound_pos hh hβ hα hEll k m) (hTau k m)
  have hLe : ratio (k, m) < (q + 1) / 2 :=
    lt_of_le_of_lt (Finset.le_sup' ratio (Finset.mem_univ (k, m))) (by linarith)
  have hMul := mul_lt_mul_of_pos_right hLe hτPos
  simpa only [ratio, div_mul_cancel₀ _ hτPos.ne'] using hMul

private theorem gridDiag2D_mul_kronecker_diag {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D c * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) =
      Matrix.diagonal (fun p : Fin (N + 1) × Fin (N + 1) ↦ hW p.1 * hW p.2 * c p.2 p.1) := by
  rw [gridDiag2D_def, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal]
  ext p q; simp only [Matrix.diagonal_apply]; split_ifs <;> ring

private theorem stiffRR_posSemidef_of_rem {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hcRR : ∀ i j, 0 ≤ cRR i j) (hRem : IsRemainderCompatible H D A1D cRR cSS) :
    (stiffRR H A1D cRR).PosSemidef := by
  obtain ⟨Rrr, hRrr, hEq⟩ := ((isRemainderCompatible_iff H D A1D cRR cSS).mp hRem).1
  subst hH; rw [hEq]
  have hDiag : (gridDiag2D cRR * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)).PosSemidef := by
    rw [gridDiag2D_mul_kronecker_diag]
    exact Matrix.PosSemidef.diagonal fun p ↦
      mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (hcRR p.2 p.1)
  have hB : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D)ᴴ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ := by
    rw [conjTranspose_real, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hMain : (((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) *
      (gridDiag2D cRR * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D)).PosSemidef := by
    rw [← hB]
    exact hDiag.conjTranspose_mul_mul_same _
  rw [Matrix.mul_assoc ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) (gridDiag2D cRR)]
  exact hMain.add hRrr

private theorem stiffSS_posSemidef_of_rem {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hcSS : ∀ i j, 0 ≤ cSS i j) (hRem : IsRemainderCompatible H D A1D cRR cSS) :
    (stiffSS H A1D cSS).PosSemidef := by
  obtain ⟨Rss, hRss, hEq⟩ := ((isRemainderCompatible_iff H D A1D cRR cSS).mp hRem).2.1
  subst hH; rw [hEq]
  have hDiag : (gridDiag2D cSS * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)).PosSemidef := by
    rw [gridDiag2D_mul_kronecker_diag]
    exact Matrix.PosSemidef.diagonal fun p ↦
      mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (hcSS p.2 p.1)
  have hB : (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᴴ =
      Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    rw [conjTranspose_real, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hMain : ((Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
      (gridDiag2D cSS * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) *
      (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))).PosSemidef := by
    rw [← hB]
    exact hDiag.conjTranspose_mul_mul_same _
  rw [Matrix.mul_assoc (Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) (gridDiag2D cSS)]
  exact hMain.add hRss

private theorem quad_diag_eq_sum {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hB : B = Matrix.diagonal fun m ↦ B m m)
    (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ ((Matrix.diagonal hW * B) *ᵥ v) = ∑ m : Fin (N + 1), hW m * B m m * v m ^ 2 := by
  conv_lhs => rhs; lhs; rhs; rw [hB]
  rw [Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private theorem quad_invDiag_eq_sum {N : ℕ} (hW τm c1 c2 v w : Fin (N + 1) → ℝ)
    (hτ : ∀ m, τm m ≠ 0) :
    (Matrix.diagonal c1 *ᵥ v + Matrix.diagonal c2 *ᵥ w) ⬝ᵥ
        ((Matrix.diagonal hW * (Matrix.diagonal τm)⁻¹) *ᵥ
          (Matrix.diagonal c1 *ᵥ v + Matrix.diagonal c2 *ᵥ w)) =
      ∑ m : Fin (N + 1), hW m * ((τm m)⁻¹ * (c1 m * v m + c2 m * w m) ^ 2) := by
  rw [inv_diagonal_real hτ, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.add_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private theorem face_quadForm_nonneg {N : ℕ} {h θ g1 g2 : ℝ} {hW : Fin (N + 1) → ℝ}
    (v w c1 c2 b τm : Fin (N + 1) → ℝ) (hh : 0 < h) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hθ : 0 < θ) (hw : ∀ m, 0 < hW m) (hb : ∀ m, 0 < b m) (hτ : ∀ m, 0 < τm m)
    (hBound : ∀ m, 2 * c1 m ^ 2 / (h * g1 * b m) + 2 * c2 m ^ 2 / (h * g2 * b m) ≤ θ * τm m) :
    0 ≤ ∑ m : Fin (N + 1),
      hW m * ((1 / 2 : ℝ) * (h * g1 * (θ * b m) * v m ^ 2 + h * g2 * (θ * b m) * w m ^ 2) -
        (τm m)⁻¹ * (c1 m * v m + c2 m * w m) ^ 2) := by
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m).le ?_
  have hψPos : 0 < θ * b m := mul_pos hθ (hb m)
  obtain ⟨hQuad, hHatSq⟩ := rescaledFaceMatrix_quadForm_eq (v := v m) (w := w m) (c1 := c1 m)
    (c2 := c2 m) (τ := τm m) hh hg1 hg2 hψPos
  rw [hQuad]
  have hHatBound :
      (c1 m * √(2 / (h * g1 * (θ * b m)))) ^ 2 + (c2 m * √(2 / (h * g2 * (θ * b m)))) ^ 2 ≤
        τm m := by
    rw [hHatSq]
    have hEq : 2 * c1 m ^ 2 / (h * g1 * (θ * b m)) + 2 * c2 m ^ 2 / (h * g2 * (θ * b m)) =
        (2 * c1 m ^ 2 / (h * g1 * b m) + 2 * c2 m ^ 2 / (h * g2 * b m)) / θ := by
      field_simp
    rw [hEq, div_le_iff₀ hθ]
    simpa only [mul_comm (τm m) θ] using hBound m
  have hPSD := (rescaledFaceMatrix_posSemidef_iff (hτ m)).mpr hHatBound
  simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg _

/-- Positive semidefiniteness of the borrowed diagonal stiffness minus the four boundary-flux
Gram matrices under the penalty threshold $\tau_{k,m}^* \le \theta \tau_k^m$. -/
theorem face_borrowed_sub_flux_posSemidef {N l : ℕ} {h β θ : ℝ}
    {hW d0 dN : Fin (N + 1) → ℝ} {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β) (hθ : 0 < θ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hTau : ∀ k m, tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS k m ≤ θ * τ k m) :
    let ψθ := θ • gridPsiMin cRR cSS cRS
    (stiffRR H A1D ψθ + stiffSS H A1D ψθ -
      ∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k).PosSemidef := by
  dsimp only
  let ψ := gridPsiMin cRR cSS cRS
  let ψθ := θ • ψ
  let α := cornerAlpha h H
  have hα : 0 < α := cornerAlpha_pos hh hH hw
  have hψ : ∀ i j, 0 < ψ i j := gridPsiMin_pos hEll
  have hψθ0 : ∀ i j, 0 ≤ ψθ i j := fun i j ↦ (mul_pos hθ (hψ i j)).le
  have hRemPsi := (isRemainderCompatibleFamily_iff H D A1D).mp hRem ψθ ψθ hψθ0 hψθ0
  have hBorrowPsi := (hasBorrowingEqualitiesFamily_iff l h β H d0 dN A1D).mp hBorrow ψθ ψθ
    hψθ0 hψθ0
  have hτPos (k : Fin 4) (m : Fin (N + 1)) : 0 < τ k m :=
    pos_of_mul_pos_right
      (lt_of_lt_of_le (tauLowerBound_pos hh hβ hα hEll k m) (hTau k m)) hθ.le
  have hHerm : (stiffRR H A1D ψθ + stiffSS H A1D ψθ -
      ∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k).IsHermitian := by
    have hRR := (stiffRR_posSemidef_of_rem hH (fun i ↦ (hw i).le) hψθ0 hRemPsi).isHermitian
    have hSS := (stiffSS_posSemidef_of_rem hH (fun i ↦ (hw i).le) hψθ0 hRemPsi).isHermitian
    have hFlux : (∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k).IsHermitian :=
      (Matrix.posSemidef_sum Finset.univ fun k _ ↦
        faceFluxGram_posSemidef hH hw (hτPos k)).isHermitian
    exact (hRR.add hSS).sub hFlux
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  rw [star_trivial]
  obtain ⟨hBrr, hBss⟩ := lemma_bound_deriv_theta hN hh hβ hθ hH hw hEll hRemPsi hBorrowPsi u
  have hwNe : ∀ m, hW m ≠ 0 := fun m ↦ (hw m).ne'
  have hF0 := bndDerivOp_quadForm_zero d0 dN cRR cSS cRS cRS (τ 0) hH hwNe hQ u
  have hF1 := bndDerivOp_quadForm_one d0 dN cRR cSS cRS cRS (τ 1) hH hwNe hQ u
  have hF2 := bndDerivOp_quadForm_two d0 dN cRR cSS cRS cRS (τ 2) hH hwNe hQ u
  have hF3 := bndDerivOp_quadForm_three d0 dN cRR cSS cRS cRS (τ 3) hH hwNe hQ u
  have hDR0 : borrowMinR0 l ψθ = Matrix.diagonal fun m ↦ borrowMinR0 l ψθ m m := by
    ext a b; simp [borrowMinR0_apply, Matrix.diagonal_apply]
  have hDRN : borrowMinRN l ψθ = Matrix.diagonal fun m ↦ borrowMinRN l ψθ m m := by
    ext a b; simp [borrowMinRN_apply, Matrix.diagonal_apply]
  have hDS0 : borrowMinS0 l ψθ = Matrix.diagonal fun m ↦ borrowMinS0 l ψθ m m := by
    ext a b; simp [borrowMinS0_apply, Matrix.diagonal_apply]
  have hDSN : borrowMinSN l ψθ = Matrix.diagonal fun m ↦ borrowMinSN l ψθ m m := by
    ext a b; simp [borrowMinSN_apply, Matrix.diagonal_apply]
  subst hH
  rw [quad_diag_eq_sum hW _ hDR0, quad_diag_eq_sum hW _ hDRN, quad_diag_eq_sum hW _ hDS0,
    quad_diag_eq_sum hW _ hDSN] at hBrr hBss
  rw [sliceS_def, sliceS_def, quad_invDiag_eq_sum hW (τ 0) _ _ _ _ fun m ↦ (hτPos 0 m).ne']
    at hF0
  rw [sliceS_def, sliceS_def, quad_invDiag_eq_sum hW (τ 1) _ _ _ _ fun m ↦ (hτPos 1 m).ne']
    at hF1
  rw [sliceR_def, sliceR_def, quad_invDiag_eq_sum hW (τ 2) _ _ _ _ fun m ↦ (hτPos 2 m).ne']
    at hF2
  rw [sliceR_def, sliceR_def, quad_invDiag_eq_sum hW (τ 3) _ _ _ _ fun m ↦ (hτPos 3 m).ne']
    at hF3
  have hQ0 := face_quadForm_nonneg (vr0 d0 u) (ws0 D u) (fun m ↦ cRR 0 m) (fun m ↦ cRS 0 m)
    (fun m ↦ borrowMinR0 l ψ m m) (τ 0) hh hβ hα hθ hw (borrowMinR0_diag_pos l hψ) (hτPos 0)
    fun m ↦ by simpa only [α, tauLowerBound_zero] using hTau 0 m
  have hQ1 := face_quadForm_nonneg (vrN dN u) (wsN D u) (fun m ↦ cRR (Fin.last N) m)
    (fun m ↦ cRS (Fin.last N) m) (fun m ↦ borrowMinRN l ψ m m) (τ 1) hh hβ hα hθ hw
    (borrowMinRN_diag_pos l hψ) (hτPos 1) fun m ↦ by
      simpa only [α, tauLowerBound_one] using hTau 1 m
  have hQ2 := face_quadForm_nonneg (wr0 D u) (vs0 d0 u) (fun m ↦ cRS m 0) (fun m ↦ cSS m 0)
    (fun m ↦ borrowMinS0 l ψ m m) (τ 2) hh hα hβ hθ hw (borrowMinS0_diag_pos l hψ) (hτPos 2)
    fun m ↦ by simpa only [α, tauLowerBound_two] using hTau 2 m
  have hQ3 := face_quadForm_nonneg (wrN D u) (vsN dN u) (fun m ↦ cRS m (Fin.last N))
    (fun m ↦ cSS m (Fin.last N)) (fun m ↦ borrowMinSN l ψ m m) (τ 3) hh hα hβ hθ hw
    (borrowMinSN_diag_pos l hψ) (hτPos 3) fun m ↦ by
      simpa only [α, tauLowerBound_three] using hTau 3 m
  have hScale (f1 f2 : Fin (N + 1) → ℝ) :
      (∑ m, hW m * (f1 m - f2 m)) = (∑ m, hW m * f1 m) - (∑ m, hW m * f2 m) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hFaceSum (c1 c2 : ℝ) (b1 b2 v1 v2 : Fin (N + 1) → ℝ) :
      (∑ m : Fin (N + 1),
          hW m * ((1 / 2 : ℝ) * (c1 * b1 m * v1 m ^ 2 + c2 * b2 m * v2 m ^ 2))) =
        (1 / 2 : ℝ) * (c1 * ∑ m : Fin (N + 1), hW m * b1 m * v1 m ^ 2) +
          (1 / 2 : ℝ) * (c2 * ∑ m : Fin (N + 1), hW m * b2 m * v2 m ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hComm2 : ∑ m, hW m * ((τ 2 m)⁻¹ * (cRS m 0 * wr0 D u m + cSS m 0 * vs0 d0 u m) ^ 2) =
      ∑ m, hW m * ((τ 2 m)⁻¹ * (cSS m 0 * vs0 d0 u m + cRS m 0 * wr0 D u m) ^ 2) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  have hComm3 : ∑ m, hW m * ((τ 3 m)⁻¹ *
        (cRS m (Fin.last N) * wrN D u m + cSS m (Fin.last N) * vsN dN u m) ^ 2) =
      ∑ m, hW m * ((τ 3 m)⁻¹ *
        (cSS m (Fin.last N) * vsN dN u m + cRS m (Fin.last N) * wrN D u m) ^ 2) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [hScale, ← borrowMinR0_smul_pos l hθ ψ, ← borrowMinRN_smul_pos l hθ ψ,
    ← borrowMinS0_smul_pos l hθ ψ, ← borrowMinSN_smul_pos l hθ ψ, hFaceSum] at hQ0 hQ1 hQ2 hQ3
  rw [hComm2] at hQ2; rw [hComm3] at hQ3
  rw [mul_add (1 / 2 : ℝ), mul_add (1 / 2 : ℝ)] at hBrr hBss
  have hSplitM : u ⬝ᵥ ((stiffRR (Matrix.diagonal hW) A1D ψθ +
        stiffSS (Matrix.diagonal hW) A1D ψθ -
        ∑ k : Fin 4, faceFluxGram (Matrix.diagonal hW) Q d0 dN cRR cSS cRS cRS τ k) *ᵥ u) =
      u ⬝ᵥ (stiffRR (Matrix.diagonal hW) A1D ψθ *ᵥ u) +
        u ⬝ᵥ (stiffSS (Matrix.diagonal hW) A1D ψθ *ᵥ u) -
        (u ⬝ᵥ (faceFluxGram (Matrix.diagonal hW) Q d0 dN cRR cSS cRS cRS τ 0 *ᵥ u) +
          u ⬝ᵥ (faceFluxGram (Matrix.diagonal hW) Q d0 dN cRR cSS cRS cRS τ 1 *ᵥ u) +
          u ⬝ᵥ (faceFluxGram (Matrix.diagonal hW) Q d0 dN cRR cSS cRS cRS τ 2 *ᵥ u) +
          u ⬝ᵥ (faceFluxGram (Matrix.diagonal hW) Q d0 dN cRR cSS cRS cRS τ 3 *ᵥ u)) := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Fin.sum_univ_four,
      dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add]
  rw [hSplitM]; change _ at hF0 hF1 hF2 hF3
  simp only [faceFluxGram_def]
  rw [hF0, hF1, hF2, hF3]
  dsimp only [α, ψθ, ψ] at hBrr hBss hQ0 hQ1 hQ2 hQ3 ⊢
  linarith

/-- Splitting of the local matrix `localMatrix` at any shift `δ` into `shiftedVolumeMatrix`,
the borrowed face-flux difference, and the four face coupling Gram matrices. -/
theorem localMatrix_eq_theta_decomp {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ k m, τ k m ≠ 0)
    (hLin : IsCoeffLinear2D H A1D) :
    localMatrix H Q d0 dN A1D cRR cSS cRS cRS τ =
      shiftedVolumeMatrix H Q A1D cRR cSS cRS δ +
        (stiffRR H A1D δ + stiffSS H A1D δ -
          ∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k) +
        ∑ k : Fin 4, faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k := by
  rw [localMatrix_def, volumeMatrix_eq_shiftedVolumeMatrix_add H Q cRR cSS cRS δ hLin]
  have hPen (k : Fin 4) :
      facePenaltyMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cRS k) (τ k) =
        faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k -
          faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k :=
    facePenaltyMatrix_eq_faceCouplingGram_sub_faceFluxGram hH hw (hτ k)
  simp_rw [hPen, Finset.sum_sub_distrib]; abel

private theorem posDef_of_theta_decomp {N : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ}
    (hM₁ : M₁.PosSemidef) (hKer : ∀ u, M₁ *ᵥ u = 0 ↔ ∃ α : ℝ, u = α • ones2D N)
    (hM₂ : M₂.PosSemidef) (hM₃ : M₃.PosSemidef)
    (hPos₃ : ∀ α : ℝ, α ≠ 0 → 0 < (α • ones2D N) ⬝ᵥ (M₃ *ᵥ (α • ones2D N))) :
    (M₁ + M₂ + M₃).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((hM₁.isHermitian.add hM₂.isHermitian).add hM₃.isHermitian) fun u hu ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have h1 : 0 ≤ u ⬝ᵥ (M₁ *ᵥ u) := by
    simpa only [star_trivial] using hM₁.dotProduct_mulVec_nonneg u
  have h2 : 0 ≤ u ⬝ᵥ (M₂ *ᵥ u) := by
    simpa only [star_trivial] using hM₂.dotProduct_mulVec_nonneg u
  have h3 : 0 ≤ u ⬝ᵥ (M₃ *ᵥ u) := by
    simpa only [star_trivial] using hM₃.dotProduct_mulVec_nonneg u
  by_cases hConst : ∃ α : ℝ, u = α • ones2D N
  · obtain ⟨α, rfl⟩ := hConst
    have hα : α ≠ 0 := by rintro rfl; exact hu (zero_smul ℝ _)
    linarith [hPos₃ α hα]
  · have hM₁u : M₁ *ᵥ u ≠ 0 := fun hZero ↦ hConst ((hKer u).mp hZero)
    have hPos1 : 0 < u ⬝ᵥ (M₁ *ᵥ u) :=
      lt_of_le_of_ne h1 (Ne.symm fun hEq ↦ hM₁u (hM₁.dotProduct_mulVec_zero_iff.mp (by simpa)))
    linarith

private theorem theta_split_setup {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hLin : IsCoeffLinear2D H A1D) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hTau : ∀ k m, tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS k m < τ k m) :
    ∃ δ : Fin (N + 1) → Fin (N + 1) → ℝ,
      (shiftedVolumeMatrix H Q A1D cRR cSS cRS δ).PosSemidef ∧
      (∀ u, shiftedVolumeMatrix H Q A1D cRR cSS cRS δ *ᵥ u = 0 ↔ ∃ α : ℝ, u = α • ones2D N) ∧
      (stiffRR H A1D δ + stiffSS H A1D δ -
        ∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k).PosSemidef ∧
      (∀ k m, 0 < τ k m) := by
  let α := cornerAlpha h H
  have hα : 0 < α := cornerAlpha_pos hh hH hw
  obtain ⟨θ, hθ0, hθ1, hTauθ⟩ := exists_theta_tauLowerBound_lt hh hβ hα hEll hTau
  have hτPos (k : Fin 4) (m : Fin (N + 1)) : 0 < τ k m :=
    lt_trans (tauLowerBound_pos hh hβ hα hEll k m) (hTau k m)
  obtain ⟨_, hM₁, _, _, hKer⟩ := lemma_split_theta_psiMin hH hw hQ hD_ker hRem hLin hEll hθ0 hθ1
  exact ⟨θ • gridPsiMin cRR cSS cRS, hM₁, hKer,
    face_borrowed_sub_flux_posSemidef hN hh hβ hθ0 hH hw hQ hEll hRem hBorrow
      fun k m ↦ (hTauθ k m).le, hτPos⟩

/-! ## 3. Local Positive Definiteness (Theorem 1) and Uniqueness (Corollary 1) -/

/-- **Theorem 1** (`thm:loc:PD`): the local hybridized matrix `localMatrix` is symmetric positive
definite when all face penalty parameters strictly exceed `tauLowerBound`. -/
theorem localMatrix_posDef {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hLin : IsCoeffLinear2D H A1D) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hTau : ∀ k m, tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS k m < τ k m) :
    (localMatrix H Q d0 dN A1D cRR cSS cRS cRS τ).PosDef := by
  obtain ⟨ψθ, hM₁, hKer, hM₂, hτPos⟩ :=
    theta_split_setup hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau
  have hM₃ : (∑ k : Fin 4, faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ faceCouplingGram_posSemidef hH hw (hτPos k)
  obtain ⟨hd0, hdN⟩ := dot_ones1D_eq_zero_of_borrowing hh hβ hH hw hRem hBorrow
  have hD_ones : D *ᵥ ones1D N = 0 := (hD_ker (ones1D N)).mpr ⟨1, (one_smul ℝ _).symm⟩
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  rw [localMatrix_eq_theta_decomp cRR cSS cRS ψθ τ hH (fun m ↦ (hw m).ne')
    (fun k m ↦ (hτPos k m).ne') hLin]
  refine posDef_of_theta_decomp hM₁ hKer hM₂ hM₃ fun a ha ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have hTermNonneg (k : Fin 4) : 0 ≤ (a • ones2D N) ⬝ᵥ
      (faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k *ᵥ (a • ones2D N)) := by
    simpa only [star_trivial] using
      (faceCouplingGram_posSemidef hH hw (hτPos k)).dotProduct_mulVec_nonneg (a • ones2D N)
  exact lt_of_lt_of_le
    (ones2D_dotProduct_faceCouplingGram_pos hH hw (hτPos 0) hd0 hdN hQ_ones ha)
    (Finset.single_le_sum (fun k _ ↦ hTermNonneg k) (Finset.mem_univ (0 : Fin 4)))

/-- Existential threshold form of **Theorem 1**: `localMatrix` is symmetric positive definite
whenever all penalty parameters exceed an explicit positive lower-bound grid `τ₀`. -/
theorem localMatrix_posDef_of_large {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hLin : IsCoeffLinear2D H A1D) (hEll : IsEllipticGridCoeff cRR cSS cRS) :
    ∃ τ₀ : Fin 4 → Fin (N + 1) → ℝ, ∀ τ : Fin 4 → Fin (N + 1) → ℝ,
      (∀ k m, τ₀ k m < τ k m) → (localMatrix H Q d0 dN A1D cRR cSS cRS cRS τ).PosDef :=
  ⟨tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS,
    fun _ hTau ↦ localMatrix_posDef hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau⟩

/-- **Corollary 1**: a positive definite local matrix `localMatrix` uniquely determines the local
solution `u` for any `Jdiag`, `f`, and trace data `lam`. -/
theorem local_unique_solution {N : ℕ} {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN : Fin (N + 1) → ℝ} {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hM : (localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ).PosDef)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ) :
    ∃! u : Fin (N + 1) × Fin (N + 1) → ℝ,
      localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ *ᵥ u =
        localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f lam := by
  let M := localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ
  let q := localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f lam
  refine ⟨M⁻¹ *ᵥ q, ?_, fun v hv ↦ hM.mulVec_injective ?_⟩
  · change M *ᵥ (M⁻¹ *ᵥ q) = q
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit, Matrix.one_mulVec]
  · change M *ᵥ v = q at hv
    change M *ᵥ v = M *ᵥ (M⁻¹ *ᵥ q)
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit,
      Matrix.one_mulVec]

/-- Strong-form SAT unique solvability corresponding to **Corollary 1** via
`local_discretization_iff`. -/
theorem local_discretization_unique_solution {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {D1D A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (hM : (localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ).PosDef)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ)
    (b : (Fin (N + 1) × Fin (N + 1) → ℝ) → Fin 4 → Fin (N + 1) × Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) (hFirst : IsFirstDerivSBP H D)
    (hRR : ∀ j, IsSecondDerivSBP H d0 dN (fun i ↦ cRR i j)
      (D1D (fun i ↦ cRR i j)) (A1D (fun i ↦ cRR i j)))
    (hSS : ∀ i, IsSecondDerivSBP H d0 dN (fun j ↦ cSS i j)
      (D1D (fun j ↦ cSS i j)) (A1D (fun j ↦ cSS i j)))
    (hb : ∀ u (k : Fin 4), (H ⊗ₖ H) *ᵥ b u k = faceCouplingMatrix H (faceExtract N k)
      (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ (faceExtract N k *ᵥ u - lam k)) :
    ∃! u : Fin (N + 1) × Fin (N + 1) → ℝ,
      (-derivRR D1D cRR - derivRS D cRS - derivSR D cSR - derivSS D1D cSS) *ᵥ u =
        Jdiag *ᵥ f + ∑ k : Fin 4, b u k := by
  obtain ⟨u, hu, hUniq⟩ := local_unique_solution hM Jdiag f lam
  refine ⟨u, (local_discretization_iff cRR cSS cRS cSR τ Jdiag f u lam (b u) hH hQ hFirst
    hRR hSS (hb u)).mpr hu, fun v hv ↦ hUniq v ?_⟩
  exact (local_discretization_iff cRR cSS cRS cSR τ Jdiag f v lam (b v) hH hQ hFirst
    hRR hSS (hb v)).mp hv

/-! ## 4. Neumann Boundary Elimination and Positive Definiteness (Theorem 2) -/

/-- Eliminated Neumann boundary trace formula
$\lambda_k = L_k u + \tau_k^{-1} (S_{J,k} g_{N,k} - H^{-1} G_k u)$. -/
noncomputable def neumannTraceElim {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (SJ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  L *ᵥ u + (Matrix.diagonal τ)⁻¹ *ᵥ (SJ *ᵥ gN - H⁻¹ *ᵥ (G *ᵥ u))

theorem neumannTraceElim_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (SJ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    neumannTraceElim H L G τ SJ gN u =
      L *ᵥ u + (Matrix.diagonal τ)⁻¹ *ᵥ (SJ *ᵥ gN - H⁻¹ *ᵥ (G *ᵥ u)) := by rfl

@[simp, grind =] theorem neumannTraceElim_apply {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (SJ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    neumannTraceElim H L G τ SJ gN u m =
      (L *ᵥ u) m + ((Matrix.diagonal τ)⁻¹ *ᵥ (SJ *ᵥ gN - H⁻¹ *ᵥ (G *ᵥ u))) m := by rfl

/-- Substituting `neumannTraceElim` into `weightedIPFlux` satisfies the Neumann boundary
flux condition $H \hat{\sigma}_k = H S_{J,k} g_{N,k}$. -/
theorem weightedIPFlux_neumannTraceElim {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) {τ : Fin (N + 1) → ℝ}
    (SJ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (hH : H = Matrix.diagonal hW)
    (hw : ∀ m, hW m ≠ 0) (hτ : ∀ m, τ m ≠ 0) :
    weightedIPFlux H L G τ u (neumannTraceElim H L G τ SJ gN u) = H *ᵥ (SJ *ᵥ gN) := by
  subst hH
  rw [weightedIPFlux_def, neumannTraceElim_def, sub_add_cancel_left, Matrix.mulVec_neg,
    inv_diagonal_real hτ, Matrix.mulVec_mulVec, Matrix.mul_assoc, diagonal_mul_inv_eq_one hτ,
    Matrix.mul_one, Matrix.mulVec_sub, inv_diagonal_real hw]
  have hCancel : Matrix.diagonal hW *ᵥ ((Matrix.diagonal fun i ↦ (hW i)⁻¹) *ᵥ (G *ᵥ u)) =
      G *ᵥ u := by
    rw [Matrix.mulVec_mulVec, diagonal_mul_inv_eq_one hw, Matrix.one_mulVec]
  rw [hCancel]; abel

/-- Uniqueness of the Neumann trace solution: `weightedIPFlux H L G τ u lam = H *ᵥ (SJ *ᵥ gN)` if
and only if `lam = neumannTraceElim H L G τ SJ gN u`. -/
theorem neumannTraceElim_eq_iff {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) {τ : Fin (N + 1) → ℝ}
    (SJ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ m, τ m ≠ 0) :
    weightedIPFlux H L G τ u lam = H *ᵥ (SJ *ᵥ gN) ↔
      lam = neumannTraceElim H L G τ SJ gN u := by
  subst hH
  constructor
  · intro hEq
    have hDiff : (Matrix.diagonal hW * Matrix.diagonal τ) *ᵥ
        (lam - neumannTraceElim (Matrix.diagonal hW) L G τ SJ gN u) = 0 := by
      have hW0 := hEq.trans (weightedIPFlux_neumannTraceElim L G SJ gN u rfl hw hτ).symm
      simp only [weightedIPFlux_def] at hW0
      have hSub : (Matrix.diagonal hW * Matrix.diagonal τ) *ᵥ (L *ᵥ u - lam) =
          (Matrix.diagonal hW * Matrix.diagonal τ) *ᵥ
            (L *ᵥ u - neumannTraceElim (Matrix.diagonal hW) L G τ SJ gN u) := by
        ext m; have hm := congrFun hW0 m; simp only [Pi.sub_apply] at hm; linarith
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub] at hSub
      rw [Matrix.mulVec_sub]
      ext m; have hm := congrFun hSub m; simp only [Pi.sub_apply, Pi.zero_apply] at hm ⊢
      linarith
    have hPos : (Matrix.diagonal fun m ↦ hW m * τ m) *ᵥ
        (lam - neumannTraceElim (Matrix.diagonal hW) L G τ SJ gN u) = 0 := by
      rwa [Matrix.diagonal_mul_diagonal] at hDiff
    have hInj : Function.Injective (Matrix.diagonal fun m ↦ hW m * τ m).mulVec := by
      intro x y hxy; ext m
      have hm := congrFun hxy m
      simp only [Matrix.mulVec_diagonal] at hm
      exact mul_left_cancel₀ (mul_ne_zero (hw m) (hτ m)) hm
    exact sub_eq_zero.mp (hInj (hPos.trans (Matrix.mulVec_zero _).symm))
  · rintro rfl; exact weightedIPFlux_neumannTraceElim L G SJ gN u rfl hw hτ

/-- Neumann-modified local matrix obtained by eliminating the trace variables on all faces with
`isNeumann k = true`: $\mathbf{M} - \sum_{k : \text{Neumann}} \mathbf{F}_k H^{-1} \tau_k^{-1}
\mathbf{F}_k^T$. -/
noncomputable def localMatrixNeumann {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (isNeumann : Fin 4 → Bool) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ -
    ∑ k : Fin 4, if isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k else 0

theorem localMatrixNeumann_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (isNeumann : Fin 4 → Bool) :
    localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ isNeumann =
      localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ -
        ∑ k : Fin 4,
          if isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k else 0 := by
  rfl

@[simp, grind =] theorem localMatrixNeumann_apply {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (isNeumann : Fin 4 → Bool) (p q : Fin (N + 1) × Fin (N + 1)) :
    localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ isNeumann p q =
      volumeMatrix H Q A1D cRR cSS cRS cSR p q +
        (∑ k : Fin 4, facePenaltyMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) p q) -
        ∑ k : Fin 4, if isNeumann k then
          (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
            (τ k) * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) *
            (faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k))ᵀ) p q
        else 0 := by
  rw [localMatrixNeumann_def, Matrix.sub_apply, localMatrix_apply, Matrix.sum_apply]
  congr 1; congr 1; ext k; split_ifs <;> simp [faceCouplingGram_apply]

@[simp] theorem localMatrixNeumann_false {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ) :
    localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ (fun _ ↦ false) =
      localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ := by
  simp [localMatrixNeumann_def]

/-- Equivalence between substituting the eliminated Neumann traces `neumannTraceElim` into the
original local system and the reduced Neumann-modified system `localMatrixNeumann *ᵥ u = ...`. -/
theorem neumann_elimination_iff {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (isNeumann : Fin 4 → Bool)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ)
    (SJ : Fin 4 → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (gN : Fin 4 → Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ k m, τ k m ≠ 0) :
    localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ *ᵥ u =
        localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f
          (fun k ↦ if isNeumann k then
            neumannTraceElim H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) (SJ k) (gN k) u
          else lam k) ↔
      localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ isNeumann *ᵥ u =
        ((H ⊗ₖ H) * Jdiag) *ᵥ f - ∑ k : Fin 4,
          if isNeumann k then
            faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) *ᵥ ((Matrix.diagonal (τ k))⁻¹ *ᵥ (SJ k *ᵥ gN k))
          else
            faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) *ᵥ lam k := by
  have hFace (k : Fin 4) :
      faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ
          neumannTraceElim H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
            (τ k) (SJ k) (gN k) u =
        -(faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k *ᵥ u) +
          faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ
            ((Matrix.diagonal (τ k))⁻¹ *ᵥ (SJ k *ᵥ gN k)) := by
    let L := faceExtract N k
    let G := bndDerivOp H Q d0 dN cRR cSS cRS cSR k
    let F := faceCouplingMatrix H L G (τ k)
    have hFT : Fᵀ = G - (H * Matrix.diagonal (τ k)) * L := by
      rw [show F = Gᵀ - Lᵀ * (H * Matrix.diagonal (τ k)) from faceCouplingMatrix_def H L G (τ k),
        Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_mul, hH, Matrix.diagonal_transpose,
        Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; rw [show Matrix.diagonal (fun i ↦ τ k i * hW i) =
        Matrix.diagonal hW * Matrix.diagonal (τ k) by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring]
    have hInvProd : (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) * Fᵀ =
        (Matrix.diagonal (τ k))⁻¹ * H⁻¹ * G - L := by
      rw [hFT, Matrix.mul_sub, ← Matrix.mul_assoc _ (H * Matrix.diagonal (τ k)) L,
        show (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) * (H * Matrix.diagonal (τ k)) = 1 by
          rw [hH, inv_diagonal_real hw, inv_diagonal_real (hτ k), Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; field_simp [hw i, hτ k i]
          · rfl,
        Matrix.one_mul]
      congr 1; rw [hH, inv_diagonal_real hw, inv_diagonal_real (hτ k)]
      congr 1; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    have hGram : faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k *ᵥ u =
        F *ᵥ ((Matrix.diagonal (τ k))⁻¹ *ᵥ (H⁻¹ *ᵥ (G *ᵥ u)) - L *ᵥ u) := by
      rw [faceCouplingGram_def]
      change (F * (H⁻¹ * (Matrix.diagonal (τ k))⁻¹) * Fᵀ) *ᵥ u = _
      rw [Matrix.mul_assoc F, ← Matrix.mulVec_mulVec, hInvProd,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [neumannTraceElim_def]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub] at hGram ⊢
    rw [hGram]; abel
  have hRHS :
      localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f
          (fun k ↦ if isNeumann k then
            neumannTraceElim H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) (SJ k) (gN k) u
          else lam k) =
        ((H ⊗ₖ H) * Jdiag) *ᵥ f -
          (∑ k : Fin 4,
            if isNeumann k then
              faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
                (τ k) *ᵥ ((Matrix.diagonal (τ k))⁻¹ *ᵥ (SJ k *ᵥ gN k))
            else
              faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
                (τ k) *ᵥ lam k) +
          (∑ k : Fin 4,
            if isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k else 0) *ᵥ u := by
    rw [localRHS_def, Matrix.sum_mulVec]
    have hTerm (k : Fin 4) :
        faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ
            (if isNeumann k then
              neumannTraceElim H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
                (τ k) (SJ k) (gN k) u
            else lam k) =
          (if isNeumann k then
            faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) *ᵥ ((Matrix.diagonal (τ k))⁻¹ *ᵥ (SJ k *ᵥ gN k))
          else
            faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k)
              (τ k) *ᵥ lam k) -
          (if isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k else 0) *ᵥ u := by
      cases isNeumann k <;> simp [hFace k]; ring
    simp_rw [hTerm, Finset.sum_sub_distrib]; abel
  rw [hRHS, localMatrixNeumann_def, Matrix.sub_mulVec]
  constructor <;> intro hEq
  · rw [hEq]; abel
  · rw [← hEq]; abel

/-- Splitting of `localMatrixNeumann` at any shift `δ` into `shiftedVolumeMatrix`, the borrowed
face-flux difference, and the `faceCouplingGram` terms on non-Neumann faces. -/
theorem localMatrixNeumann_eq_theta_decomp {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (isNeumann : Fin 4 → Bool) (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0)
    (hτ : ∀ k m, τ k m ≠ 0) (hLin : IsCoeffLinear2D H A1D) :
    localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cRS τ isNeumann =
      shiftedVolumeMatrix H Q A1D cRR cSS cRS δ +
        (stiffRR H A1D δ + stiffSS H A1D δ -
          ∑ k : Fin 4, faceFluxGram H Q d0 dN cRR cSS cRS cRS τ k) +
        ∑ k : Fin 4,
          if !isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0 := by
  rw [localMatrixNeumann_def, localMatrix_eq_theta_decomp cRR cSS cRS δ τ hH hw hτ hLin]
  have hDiff :
      (∑ k : Fin 4, faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k) -
          (∑ k : Fin 4, if isNeumann k then
            faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0) =
        ∑ k : Fin 4,
          if !isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases isNeumann k <;> simp
  rw [← hDiff]; abel

/-- Positive semidefiniteness of `localMatrixNeumann` under the penalty bounds regardless of how
many faces are Neumann (including the pure-Neumann case). -/
theorem localMatrixNeumann_posSemidef {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (isNeumann : Fin 4 → Bool) (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hLin : IsCoeffLinear2D H A1D) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hTau : ∀ k m, tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS k m < τ k m) :
    (localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cRS τ isNeumann).PosSemidef := by
  obtain ⟨ψθ, hM₁, _, hM₂, hτPos⟩ :=
    theta_split_setup hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau
  have hM₃ : (∑ k : Fin 4,
      if !isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
      cases isNeumann k
      · exact faceCouplingGram_posSemidef hH hw (hτPos k)
      · exact Matrix.PosSemidef.zero
  rw [localMatrixNeumann_eq_theta_decomp cRR cSS cRS ψθ τ isNeumann hH (fun m ↦ (hw m).ne')
    (fun k m ↦ (hτPos k m).ne') hLin]
  exact (hM₁.add hM₂).add hM₃

/-- **Theorem 2** (`thm:Neumann:loc:PD`): `localMatrixNeumann` is symmetric positive definite
whenever the penalty bounds hold and at least one face is non-Neumann (`isNeumann k = false`). -/
theorem localMatrixNeumann_posDef {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    (isNeumann : Fin 4 → Bool) (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hLin : IsCoeffLinear2D H A1D) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hTau : ∀ k m, tauLowerBound l h β (cornerAlpha h H) cRR cSS cRS k m < τ k m)
    (hNonNeumann : ∃ k : Fin 4, isNeumann k = false) :
    (localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cRS τ isNeumann).PosDef := by
  obtain ⟨ψθ, hM₁, hKer, hM₂, hτPos⟩ :=
    theta_split_setup hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau
  have hTermPSD (k : Fin 4) :
      (if !isNeumann k then
        faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0).PosSemidef := by
    cases isNeumann k
    · exact faceCouplingGram_posSemidef hH hw (hτPos k)
    · exact Matrix.PosSemidef.zero
  have hM₃ : (∑ k : Fin 4,
      if !isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k else 0).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ hTermPSD k
  obtain ⟨hd0, hdN⟩ := dot_ones1D_eq_zero_of_borrowing hh hβ hH hw hRem hBorrow
  have hD_ones : D *ᵥ ones1D N = 0 := (hD_ker (ones1D N)).mpr ⟨1, (one_smul ℝ _).symm⟩
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  obtain ⟨k₀, hk₀⟩ := hNonNeumann
  rw [localMatrixNeumann_eq_theta_decomp cRR cSS cRS ψθ τ isNeumann hH (fun m ↦ (hw m).ne')
    (fun k m ↦ (hτPos k m).ne') hLin]
  refine posDef_of_theta_decomp hM₁ hKer hM₂ hM₃ fun a ha ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have hk₀Term : (a • ones2D N) ⬝ᵥ
        ((if !isNeumann k₀ then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k₀ else 0) *ᵥ
          (a • ones2D N)) =
      (a • ones2D N) ⬝ᵥ (faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k₀ *ᵥ (a • ones2D N)) := by
    simp [hk₀]
  have hPosK₀ : 0 < (a • ones2D N) ⬝ᵥ
      ((if !isNeumann k₀ then faceCouplingGram H Q d0 dN cRR cSS cRS cRS τ k₀ else 0) *ᵥ
        (a • ones2D N)) := by
    rw [hk₀Term]
    exact ones2D_dotProduct_faceCouplingGram_pos hH hw (hτPos k₀) hd0 hdN hQ_ones ha
  exact lt_of_lt_of_le hPosK₀ (Finset.single_le_sum (fun k _ ↦ by
    simpa only [star_trivial] using (hTermPSD k).dotProduct_mulVec_nonneg (a • ones2D N))
    (Finset.mem_univ k₀))

/-- When all four faces are Neumann (`∀ k, isNeumann k = true`), the constant grid vector
`ones2D N` lies in the nullspace of `localMatrixNeumann`. -/
theorem localMatrixNeumann_allNeumann_mulVec_ones2D {N l : ℕ} {h β : ℝ}
    {hW d0 dN : Fin (N + 1) → ℝ} {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {isNeumann : Fin 4 → Bool} (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 < hW i) (hQ : Q = H * D) (hD_ones : D *ᵥ ones1D N = 0)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hcRR : ∀ i j, 0 ≤ cRR i j) (hcSS : ∀ i j, 0 ≤ cSS i j)
    (hτ : ∀ k m, τ k m ≠ 0) (hAll : ∀ k : Fin 4, isNeumann k = true) :
    localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ isNeumann *ᵥ ones2D N = 0 := by
  obtain ⟨hd0, hdN⟩ := dot_ones1D_eq_zero_of_borrowing hh hβ hH hw hRem hBorrow
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  have hRemC := (isRemainderCompatible_iff H D A1D cRR cSS).mp
    ((isRemainderCompatibleFamily_iff H D A1D).mp hRem cRR cSS hcRR hcSS)
  have hVol : volumeMatrix H Q A1D cRR cSS cRS cSR *ᵥ ones2D N = 0 := by
    rw [volumeMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      hRemC.2.2.1, hRemC.2.2.2, stiffRS_mulVec_ones2D cRS hQ_ones,
      stiffSR_mulVec_ones2D cSR hQ_ones]
    simp
  have hPen (k : Fin 4) :
      facePenaltyMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) -
          (if isNeumann k then faceCouplingGram H Q d0 dN cRR cSS cRS cSR τ k else 0) =
        -faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k := by
    simp [hAll k,
      facePenaltyMatrix_eq_faceCouplingGram_sub_faceFluxGram hH (fun m ↦ (hw m).ne') (hτ k)]
  have hFlux (k : Fin 4) : faceFluxGram H Q d0 dN cRR cSS cRS cSR τ k *ᵥ ones2D N = 0 := by
    rw [faceFluxGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      bndDerivOp_mulVec_ones2D H cRR cSS cRS cSR hd0 hdN hQ_ones k, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  rw [localMatrixNeumann_def, localMatrix_def, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp_rw [hPen, Finset.sum_neg_distrib, Matrix.add_mulVec, hVol, Matrix.neg_mulVec,
    Matrix.sum_mulVec, hFlux, Finset.sum_const_zero, neg_zero, add_zero]

/-- Sharpness of the non-Neumann hypothesis in **Theorem 2**: a purely Neumann local block
(`∀ k, isNeumann k = true`) is never positive definite. -/
theorem not_posDef_localMatrixNeumann_allNeumann {N l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ} {τ : Fin 4 → Fin (N + 1) → ℝ}
    {isNeumann : Fin 4 → Bool} (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 < hW i) (hQ : Q = H * D) (hD_ones : D *ᵥ ones1D N = 0)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hcRR : ∀ i j, 0 ≤ cRR i j) (hcSS : ∀ i j, 0 ≤ cSS i j)
    (hτ : ∀ k m, τ k m ≠ 0) (hAll : ∀ k : Fin 4, isNeumann k = true) :
    ¬ (localMatrixNeumann H Q d0 dN A1D cRR cSS cRS cSR τ isNeumann).PosDef := by
  intro hPD
  have hNe : ones2D N ≠ 0 := fun hZero ↦ by
    have h0 := congrFun hZero (0, 0)
    simp at h0
  have hPos := hPD.dotProduct_mulVec_pos hNe
  rw [localMatrixNeumann_allNeumann_mulVec_ones2D hh hβ hH hw hQ hD_ones hRem hBorrow hcRR hcSS hτ
    hAll, dotProduct_zero] at hPos
  exact lt_irrefl 0 hPos

end Papers.arxiv_2002_00116
