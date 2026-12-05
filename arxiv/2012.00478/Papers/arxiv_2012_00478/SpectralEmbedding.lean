module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones,
"Farthest sampling segmentation of triangulated surfaces",
arXiv:2012.00478 (v1), https://arxiv.org/abs/2012.00478v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral Embedding, Statistical Leverage, and Frobenius Approximation Error

This module formalizes the spectral low-rank embedding, Eckart–Young Frobenius optimality,
column-space orthogonal projection, statistical leverage scores with descending-order top-$k$
column selection, and Frobenius absolute approximation error from Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, and Valia Guerra-Ones, *"Farthest sampling
segmentation of triangulated surfaces"* (`arXiv:2012.00478v1`,
https://arxiv.org/abs/2012.00478v1), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Orthogonal column-space range projector**: `Papers.arxiv_2012_00478.rangeProj`,
  `Papers.arxiv_2012_00478.rangeProj_mul_eq_self`,
  `Papers.arxiv_2012_00478.isSymm_rangeProj`,
  `Papers.arxiv_2012_00478.rangeProj_mul_self`,
  `Papers.arxiv_2012_00478.rangeProj_eq_of_isUnit_right`.
- **Spectral embedding & Eckart–Young optimality**: `Papers.arxiv_2012_00478.scaledEigenFrame`,
  `Papers.arxiv_2012_00478.spectralApprox`, `Papers.arxiv_2012_00478.isSymm_spectralApprox`,
  `Papers.arxiv_2012_00478.posSemidef_spectralApprox`,
  `Papers.arxiv_2012_00478.rank_spectralApprox_le`,
  `Papers.arxiv_2012_00478.spectralApprox_eq_mul_diagonal_mul_transpose`,
  `Papers.arxiv_2012_00478.scaledEigenFrame_mul_diagonal_inv_sqrt`,
  `Papers.arxiv_2012_00478.pinv_eq_transpose_of_transpose_mul_self_eq_one`,
  `Papers.arxiv_2012_00478.rangeProj_mul_eq_spectralApprox`,
  `Papers.arxiv_2012_00478.frobenius_norm_sub_truncatedSVD_le_of_rank_le`,
  `Papers.arxiv_2012_00478.frobenius_norm_sub_truncatedSVD_le_self_mul_transpose`,
  `Papers.arxiv_2012_00478.frobenius_norm_sub_spectralApprox_topEigen_eq_truncatedSVD`.
- **Column-space projection**: `Papers.arxiv_2012_00478.colSpaceProj`,
  `Papers.arxiv_2012_00478.colSpaceProj_eq_rangeProj_mul`,
  `Papers.arxiv_2012_00478.rank_colSpaceProj_le`.
- **Statistical leverage scores & column selection**:
  `Papers.arxiv_2012_00478.normalizedLeverageScore`,
  `Papers.arxiv_2012_00478.sum_normalizedLeverageScore_eq_one`,
  `Papers.arxiv_2012_00478.normalizedLeverageScore_eq_leverageScorePMF_toReal`,
  `Papers.arxiv_2012_00478.selectedCols`, `Papers.arxiv_2012_00478.exists_antitone_equiv`,
  `Papers.arxiv_2012_00478.descendingScoreEquiv`,
  `Papers.arxiv_2012_00478.antitone_descendingScoreEquiv`,
  `Papers.arxiv_2012_00478.topLeverageCols`,
  `Papers.arxiv_2012_00478.topLeverageCols_antitone_score`,
  `Papers.arxiv_2012_00478.leverageProj`, `Papers.arxiv_2012_00478.rank_leverageProj_le`.
- **Frobenius absolute error**: `Papers.arxiv_2012_00478.frobeniusAbsError`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_truncatedSVD_le_of_rank_le`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_truncatedSVD_le_colSpaceProj`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_truncatedSVD_le_leverageProj`.

## Source correspondence

- `main.tex` (`arXiv:2012.00478v1`):
  - Section 3.1 (, lines 193–230):
    - Eq. `(\ref{eigmatrix})`: `rangeProj`, `scaledEigenFrame`, `spectralApprox`,
      `isSymm_spectralApprox`, `posSemidef_spectralApprox`, `rank_spectralApprox_le`,
      `spectralApprox_eq_mul_diagonal_mul_transpose`, `scaledEigenFrame_mul_diagonal_inv_sqrt`,
      `pinv_eq_transpose_of_transpose_mul_self_eq_one`, `mul_pinv_mul_eq_mul_transpose_mul`,
      `rangeProj_mul_eq_mul_transpose_mul`, `mul_transpose_mul_eq_spectralApprox`,
      `rangeProj_mul_eq_spectralApprox`.
    - Eq. `(\ref{mejoraprox})`: `frobenius_norm_sub_truncatedSVD_le_of_rank_le`,
      `frobenius_norm_sub_truncatedSVD_le_self_mul_transpose`,
      `frobenius_norm_sub_spectralApprox_topEigen_eq_truncatedSVD`.
  - Section 3.2 (lines 354–388):
    - Eq. `(\ref{leveragej})`: `normalizedLeverageScore`, `normalizedLeverageScore_eq_sum_sq`,
      `normalizedLeverageScore_nonneg`, `sum_normalizedLeverageScore_eq_one`,
      `normalizedLeverageScore_le_one`, `normalizedLeverageScore_eq_leverageScorePMF_toReal`.
    - Descending-order top-leverage column selection (lines 379–381): `selectedCols`,
      `exists_antitone_equiv`, `descendingScoreEquiv`, `antitone_descendingScoreEquiv`,
      `topLeverageCols`, `topLeverageCols_antitone_score`.
    - Eq. `(\ref{proyleverage})`: `colSpaceProj`, `leverageProj`, `rank_leverageProj_le`.
  - Section 5.1 (, lines 611–636):
    - Eq. `(\ref{errorabsoluto})`: `frobeniusAbsError`, `frobeniusAbsError_self`,
      `frobeniusAbsError_nonneg`, `frobeniusAbsError_symm`,
      `frobeniusAbsError_truncatedSVD_le_of_rank_le`,
      `frobeniusAbsError_truncatedSVD_le_colSpaceProj`,
      `frobeniusAbsError_truncatedSVD_le_leverageProj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_00478

open Matrix

/-! ### 1. Orthogonal Column-Space Range Projector -/

section RangeProjector

variable {m n : Type*}

/-- Orthogonal projector `A * A.pinv` onto the column space of `A : Matrix m n ℝ`. -/
noncomputable def rangeProj [Fintype m] [Fintype n] (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A * A.pinv

/-- Definitional formula for `rangeProj`. -/
theorem rangeProj_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    rangeProj A = A * A.pinv := by rfl

/-- Entrywise expansion of `rangeProj`. -/
@[simp, grind =]
theorem rangeProj_apply [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i j : m) :
    rangeProj A i j = ∑ r : n, A i r * A.pinv r j := by
  rw [rangeProj_def, Matrix.mul_apply]

/-- The range projector of the zero matrix is zero. -/
@[simp, grind =]
theorem rangeProj_zero [Fintype m] [Fintype n] :
    rangeProj (0 : Matrix m n ℝ) = 0 := by
  rw [rangeProj_def, Matrix.zero_mul]

/-- The range projector acts as the identity on columns of `A`: `rangeProj A * A = A`. -/
@[simp]
theorem rangeProj_mul_eq_self [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    rangeProj A * A = A := by
  rw [rangeProj_def, mul_pinv_mul_self]

/-- The range projector `rangeProj A` is symmetric. -/
theorem isSymm_rangeProj [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (rangeProj A).IsSymm := by
  simpa only [rangeProj_def, IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    isHermitian_mul_pinv A

/-- The range projector `rangeProj A` is idempotent: `rangeProj A * rangeProj A = rangeProj A`. -/
@[simp]
theorem rangeProj_mul_self [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    rangeProj A * rangeProj A = rangeProj A := by
  rw [rangeProj_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Right-multiplication by an invertible matrix `U` preserves the column-space orthogonal
projector: `rangeProj (A * U) = rangeProj A`. -/
theorem rangeProj_eq_of_isUnit_right [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {U : Matrix n n ℝ} (hU : IsUnit U) :
    rangeProj (A * U) = rangeProj A := by
  rcases hU with ⟨u, rfl⟩
  let B : Matrix m m ℝ := rangeProj A
  let P : Matrix m m ℝ := rangeProj (A * (u : Matrix n n ℝ))
  have hBP : B * P = P := by
    dsimp only [B, P]
    rw [rangeProj_def (A * (u : Matrix n n ℝ)), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rangeProj_mul_eq_self]
  have hPA : P * A = A := by
    calc P * A = P * ((A * (u : Matrix n n ℝ)) * (↑u⁻¹ : Matrix n n ℝ)) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (P * (A * (u : Matrix n n ℝ))) * (↑u⁻¹ : Matrix n n ℝ) := by
          rw [← Matrix.mul_assoc]
      _ = (A * (u : Matrix n n ℝ)) * (↑u⁻¹ : Matrix n n ℝ) := by
          rw [rangeProj_mul_eq_self]
      _ = A := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hPB : P * B = B := by
    dsimp only [B]
    rw [rangeProj_def A, ← Matrix.mul_assoc, hPA]
  calc P = B * P := hBP.symm
    _ = Bᵀ * Pᵀ := by rw [(isSymm_rangeProj A).eq, (isSymm_rangeProj _).eq]
    _ = (P * B)ᵀ := (transpose_mul P B).symm
    _ = Bᵀ := by rw [hPB]
    _ = B := (isSymm_rangeProj A).eq

end RangeProjector

/-! ### 2. Spectral Embedding and Eckart–Young Optimality -/

section SpectralEmbedding

variable {n k : Type*}

/-- The scaled eigenvector frame `Uk * diagonal (fun r ↦ Real.sqrt (lam r))` built from a column
frame `Uk : Matrix n k ℝ` and eigenvalues `lam : k → ℝ`. -/
noncomputable def scaledEigenFrame [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) : Matrix n k ℝ :=
  Uk * diagonal (fun r ↦ Real.sqrt (lam r))

/-- Definitional formula for `scaledEigenFrame`. -/
theorem scaledEigenFrame_def [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) :
    scaledEigenFrame Uk lam = Uk * diagonal (fun r ↦ Real.sqrt (lam r)) := by rfl

/-- Entrywise evaluation of `scaledEigenFrame`. -/
@[simp, grind =]
theorem scaledEigenFrame_apply [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) (i : n) (r : k) :
    scaledEigenFrame Uk lam i r = Uk i r * Real.sqrt (lam r) := by
  rw [scaledEigenFrame_def, mul_diagonal]

/-- Scaling the zero frame yields the zero frame. -/
@[simp, grind =]
theorem scaledEigenFrame_zero_left [Fintype k] [DecidableEq k] (lam : k → ℝ) :
    scaledEigenFrame (0 : Matrix n k ℝ) lam = 0 := by
  rw [scaledEigenFrame_def, Matrix.zero_mul]

/-- Scaling by identically zero eigenvalues yields the zero frame. -/
@[simp, grind =]
theorem scaledEigenFrame_zero_right [Fintype k] [DecidableEq k] (Uk : Matrix n k ℝ) :
    scaledEigenFrame Uk 0 = 0 := by
  ext i r
  simp

/-- Rescaling `scaledEigenFrame Uk lam` on the right by `(Real.sqrt (lam r))⁻¹` recovers `Uk`
whenever all eigenvalues `lam r` are strictly positive. -/
theorem scaledEigenFrame_mul_diagonal_inv_sqrt [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) {lam : k → ℝ} (hlam : ∀ r, 0 < lam r) :
    scaledEigenFrame Uk lam * diagonal (fun r ↦ (Real.sqrt (lam r))⁻¹) = Uk := by
  rw [scaledEigenFrame_def, Matrix.mul_assoc, diagonal_mul_diagonal]
  have hdiag :
      diagonal (fun r ↦ Real.sqrt (lam r) * (Real.sqrt (lam r))⁻¹) =
        (1 : Matrix k k ℝ) := by
    rw [← diagonal_one]
    congr 1
    ext r
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam r)).ne'
  rw [hdiag, Matrix.mul_one]

/-- The spectral approximant `scaledEigenFrame Uk lam * (scaledEigenFrame Uk lam)ᵀ` of rank at most
`Fintype.card k`. -/
noncomputable def spectralApprox [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) : Matrix n n ℝ :=
  scaledEigenFrame Uk lam * (scaledEigenFrame Uk lam)ᵀ

/-- Definitional formula for `spectralApprox`. -/
theorem spectralApprox_def [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) :
    spectralApprox Uk lam = scaledEigenFrame Uk lam * (scaledEigenFrame Uk lam)ᵀ := by rfl

/-- Entrywise expansion of `spectralApprox`. -/
@[simp, grind =]
theorem spectralApprox_apply [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) (i j : n) :
    spectralApprox Uk lam i j =
      ∑ r : k, Uk i r * Real.sqrt (lam r) * (Uk j r * Real.sqrt (lam r)) := by
  rw [spectralApprox_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [transpose_apply, scaledEigenFrame_apply, scaledEigenFrame_apply]

/-- The spectral approximant of the zero frame is zero. -/
@[simp, grind =]
theorem spectralApprox_zero_left [Fintype k] [DecidableEq k] (lam : k → ℝ) :
    spectralApprox (0 : Matrix n k ℝ) lam = 0 := by
  rw [spectralApprox_def, scaledEigenFrame_zero_left, Matrix.zero_mul]

/-- The spectral approximant for identically zero eigenvalues is zero. -/
@[simp, grind =]
theorem spectralApprox_zero_right [Fintype k] [DecidableEq k] (Uk : Matrix n k ℝ) :
    spectralApprox Uk 0 = 0 := by
  rw [spectralApprox_def, scaledEigenFrame_zero_right, Matrix.zero_mul]

/-- `spectralApprox Uk lam` is symmetric. -/
theorem isSymm_spectralApprox [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) :
    (spectralApprox Uk lam).IsSymm := by
  rw [IsSymm, spectralApprox_def, transpose_mul, transpose_transpose]

/-- `spectralApprox Uk lam` is positive semidefinite. -/
theorem posSemidef_spectralApprox [Finite n] [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) :
    (spectralApprox Uk lam).PosSemidef := by
  simpa only [spectralApprox_def, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (scaledEigenFrame Uk lam)

/-- The matrix rank of `spectralApprox Uk lam` is at most `Fintype.card k`. -/
theorem rank_spectralApprox_le [Fintype n] [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) (lam : k → ℝ) :
    (spectralApprox Uk lam).rank ≤ Fintype.card k := by
  classical
  rw [spectralApprox_def]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-- When all eigenvalues `lam r` are nonnegative, `spectralApprox Uk lam` equals
`Uk * diagonal lam * Ukᵀ`. -/
theorem spectralApprox_eq_mul_diagonal_mul_transpose [Fintype k] [DecidableEq k]
    (Uk : Matrix n k ℝ) {lam : k → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    spectralApprox Uk lam = Uk * diagonal lam * Ukᵀ := by
  have hdiag :
      diagonal (fun r ↦ Real.sqrt (lam r)) * diagonal (fun r ↦ Real.sqrt (lam r)) =
        diagonal lam := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext r
    exact Real.mul_self_sqrt (hlam r)
  rw [spectralApprox_def, scaledEigenFrame_def, transpose_mul, diagonal_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc Uk, hdiag]

/-- If `Uk : Matrix n k ℝ` has orthonormal columns (`Ukᵀ * Uk = 1`), then its Moore–Penrose
pseudoinverse equals its transpose `Ukᵀ`. -/
theorem pinv_eq_transpose_of_transpose_mul_self_eq_one [Fintype n] [Fintype k] [DecidableEq k]
    {Uk : Matrix n k ℝ} (hUk : Ukᵀ * Uk = 1) :
    Uk.pinv = Ukᵀ := by
  have hinj : Function.Injective Uk.mulVec := fun x y hxy ↦ by
    have h1 := congrArg (Ukᵀ *ᵥ ·) hxy
    simpa only [mulVec_mulVec, hUk, one_mulVec] using h1
  rw [pinv_eq_of_mulVec_injective hinj, conjTranspose_eq_transpose_of_trivial, hUk, inv_one,
    Matrix.one_mul]

/-- For `Uk : Matrix n k ℝ` with orthonormal columns (`Ukᵀ * Uk = 1`),
`Uk * Uk.pinv * W = Uk * Ukᵀ * W`. -/
theorem mul_pinv_mul_eq_mul_transpose_mul [Fintype n] [Fintype k] [DecidableEq k]
    {Uk : Matrix n k ℝ} (hUk : Ukᵀ * Uk = 1) (W : Matrix n n ℝ) :
    Uk * Uk.pinv * W = Uk * Ukᵀ * W := by
  rw [pinv_eq_transpose_of_transpose_mul_self_eq_one hUk]

/-- For `Uk : Matrix n k ℝ` with orthonormal columns (`Ukᵀ * Uk = 1`),
`rangeProj Uk * W = Uk * Ukᵀ * W`. -/
theorem rangeProj_mul_eq_mul_transpose_mul [Fintype n] [Fintype k] [DecidableEq k]
    {Uk : Matrix n k ℝ} (hUk : Ukᵀ * Uk = 1) (W : Matrix n n ℝ) :
    rangeProj Uk * W = Uk * Ukᵀ * W := by
  rw [rangeProj_def, mul_pinv_mul_eq_mul_transpose_mul hUk]

/-- If `Ukᵀ * W = diagonal lam * Ukᵀ` and all `lam r ≥ 0`, then
`Uk * Ukᵀ * W = spectralApprox Uk lam`. -/
theorem mul_transpose_mul_eq_spectralApprox [Fintype n] [Fintype k] [DecidableEq k]
    {Uk : Matrix n k ℝ} {W : Matrix n n ℝ} {lam : k → ℝ}
    (heig : Ukᵀ * W = diagonal lam * Ukᵀ) (hlam : ∀ r, 0 ≤ lam r) :
    Uk * Ukᵀ * W = spectralApprox Uk lam := by
  rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc,
    spectralApprox_eq_mul_diagonal_mul_transpose Uk hlam]

/-- **Spectral projection identity**: if `Uk : Matrix n k ℝ` has orthonormal columns
(`Ukᵀ * Uk = 1`) that are eigenvectors of a symmetric matrix `W` (`W * Uk = Uk * diagonal lam`)
with nonnegative eigenvalues `lam`, then `rangeProj Uk * W = spectralApprox Uk lam`. -/
theorem rangeProj_mul_eq_spectralApprox [Fintype n] [Fintype k] [DecidableEq k]
    {Uk : Matrix n k ℝ} {W : Matrix n n ℝ} {lam : k → ℝ}
    (hUk : Ukᵀ * Uk = 1) (hW : W.IsSymm) (heig : W * Uk = Uk * diagonal lam)
    (hlam : ∀ r, 0 ≤ lam r) :
    rangeProj Uk * W = spectralApprox Uk lam := by
  have heigT : Ukᵀ * W = diagonal lam * Ukᵀ := by
    calc Ukᵀ * W = Ukᵀ * Wᵀ := by rw [hW.eq]
      _ = (W * Uk)ᵀ := (transpose_mul W Uk).symm
      _ = (Uk * diagonal lam)ᵀ := by rw [heig]
      _ = diagonal lam * Ukᵀ := by rw [transpose_mul, diagonal_transpose]
  rw [rangeProj_mul_eq_mul_transpose_mul hUk,
    mul_transpose_mul_eq_spectralApprox heigT hlam]

section EckartYoung

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- **Mirsky–Eckart–Young Frobenius optimality**: for any matrix `W : Matrix n n ℝ`, target rank
`k : ℕ`, and matrix `B : Matrix n n ℝ` with `B.rank ≤ k`, the Frobenius approximation error of
`W.truncatedSVD k` is at most that of `B`. -/
theorem frobenius_norm_sub_truncatedSVD_le_of_rank_le [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) {k : ℕ} {B : Matrix n n ℝ} (hB : B.rank ≤ k) :
    ‖W - W.truncatedSVD k‖ ≤ ‖W - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq W k]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le W hB

/-- **Symmetric factor Frobenius optimality**: for any `W : Matrix n n ℝ`, `k : ℕ`, and
`X : Matrix n (Fin k) ℝ`, the rank-`k` truncated SVD of `W` achieves Frobenius error at most
`‖W - X * Xᵀ‖`. -/
theorem frobenius_norm_sub_truncatedSVD_le_self_mul_transpose [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (k : ℕ) (X : Matrix n (Fin k) ℝ) :
    ‖W - W.truncatedSVD k‖ ≤ ‖W - X * Xᵀ‖ := by
  have hrank : (X * Xᵀ).rank ≤ k :=
    (rank_mul_le_left X Xᵀ).trans ((rank_le_card_width X).trans_eq (Fintype.card_fin k))
  exact frobenius_norm_sub_truncatedSVD_le_of_rank_le W hrank

private lemma frobenius_norm_sq_eq_trace_transpose_mul [Fintype n] (A : Matrix n n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- **Eckart–Young attainment by top eigenvectors of a positive semidefinite matrix**: for any
positive semidefinite matrix `W : Matrix n n ℝ` and `k : ℕ`, there exist an orthonormal frame
`Uk : Matrix n (Fin (min k (Fintype.card n))) ℝ` (`Ukᵀ * Uk = 1`) and antitone nonnegative
eigenvalues `lam` with `W * Uk = Uk * diagonal lam` such that `rangeProj Uk * W =
spectralApprox Uk lam`, the Frobenius error matches `W.truncatedSVD k`, and
`‖W - spectralApprox Uk lam‖` is the minimum of `‖W - X * Xᵀ‖` over all
`X : Matrix n (Fin k) ℝ`. -/
theorem frobenius_norm_sub_spectralApprox_topEigen_eq_truncatedSVD [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) (k : ℕ) :
    ∃ (Uk : Matrix n (Fin (min k (Fintype.card n))) ℝ)
      (lam : Fin (min k (Fintype.card n)) → ℝ),
      Ukᵀ * Uk = 1 ∧ W * Uk = Uk * diagonal lam ∧ (∀ r, 0 ≤ lam r) ∧
      Antitone lam ∧
      rangeProj Uk * W = spectralApprox Uk lam ∧
      ‖W - spectralApprox Uk lam‖ = ‖W - W.truncatedSVD k‖ ∧
      IsLeast {r : ℝ | ∃ X : Matrix n (Fin k) ℝ, r = ‖W - X * Xᵀ‖}
        ‖W - spectralApprox Uk lam‖ := by
  let N := Fintype.card n
  let m := min k N
  have hmN : m ≤ N := Nat.min_le_right k N
  have hmk : m ≤ k := Nat.min_le_left k N
  have hNdim : Module.finrank ℝ (EuclideanSpace ℝ n) = N := finrank_euclideanSpace
  have hS : W.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ n) := hS.eigenvectorBasis hNdim
  let mu : Fin N → ℝ := hS.eigenvalues hNdim
  have hmu_nonneg : ∀ j : Fin N, 0 ≤ mu j := fun j ↦ by
    have heig : W.toEuclideanLin (b j) = mu j • b j := hS.apply_eigenvectorBasis hNdim j
    have hinner : mu j = @inner ℝ (EuclideanSpace ℝ n) _ (b j) (W.toEuclideanLin (b j)) := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one j, one_pow, mul_one]
    rw [hinner, PiLp.inner_apply]
    simp only [RCLike.inner_apply', conj_trivial]
    simpa only [toEuclideanLin, toLpLin_apply, dotProduct, mul_comm, star_trivial] using
      hW.dotProduct_mulVec_nonneg (WithLp.ofLp (b j))
  have hadj : LinearMap.adjoint W.toEuclideanLin = W.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hW.isHermitian.eq]
  have hgram_eig : ∀ j : Fin N,
      (LinearMap.adjoint W.toEuclideanLin ∘ₗ W.toEuclideanLin) (b j) = (mu j ^ 2) • b j :=
    fun j ↦ by
      dsimp only [b, mu]
      rw [hadj, LinearMap.comp_apply, hS.apply_eigenvectorBasis hNdim j, map_smul,
        hS.apply_eigenvectorBasis hNdim j, smul_smul, sq]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hmu_sq_anti : Antitone (fun j : Fin N ↦ mu j ^ 2) := fun _ _ hij ↦
    pow_le_pow_left₀ (hmu_nonneg _) (hS.eigenvalues_antitone hNdim hij) 2
  have hsing : ∀ j : Fin N, W.toEuclideanLin.singularValues j ^ 2 = mu j ^ 2 := fun j ↦
    W.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hmu_sq_anti
      hgram_eig j
  let Uk : Matrix n (Fin m) ℝ := Matrix.of fun i r ↦ (WithLp.ofLp (b (Fin.castLE hmN r))) i
  let lam : Fin m → ℝ := fun r ↦ mu (Fin.castLE hmN r)
  have hUk : Ukᵀ * Uk = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := (orthonormal_iff_ite.mp b.orthonormal) (Fin.castLE hmN r) (Fin.castLE hmN s)
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply', conj_trivial, (Fin.castLE_injective hmN).eq_iff] at horth
    simpa only [transpose_apply, Uk, Matrix.of_apply, mul_comm] using horth
  have hWeig : W * Uk = Uk * diagonal lam := by
    ext i r
    rw [Matrix.mul_apply, mul_diagonal]
    have heig := congrFun (congrArg WithLp.ofLp (hS.apply_eigenvectorBasis hNdim
      (Fin.castLE hmN r))) i
    simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mulVec, dotProduct] at heig
    simpa only [Uk, lam, Matrix.of_apply, b, mu, mul_comm, RCLike.ofReal_real_eq_id, id_eq] using
      heig
  have hlam_nn : ∀ r : Fin m, 0 ≤ lam r := fun r ↦ hmu_nonneg _
  have hlam_anti : Antitone lam := fun _ _ hrs ↦
    hS.eigenvalues_antitone hNdim hrs
  have hWS : W.IsSymm := hW.isHermitian.isSymm
  have hproj_eq : rangeProj Uk * W = spectralApprox Uk lam :=
    rangeProj_mul_eq_spectralApprox hUk hWS hWeig hlam_nn
  have hspec_eq : spectralApprox Uk lam = Uk * Ukᵀ * W :=
    hproj_eq.symm.trans (rangeProj_mul_eq_mul_transpose_mul hUk W)
  have hWnorm : ‖W‖ ^ 2 = ∑ j : Fin N, mu j ^ 2 := by
    have h0 := W.frobenius_norm_sub_truncatedSVD_sq 0
    rw [truncatedSVD_zero, sub_zero] at h0
    rw [h0]
    have hcard : min N N = N := min_self N
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.cast_injective hcard h
    · intro j _; exact ⟨Fin.cast hcard.symm j, by simp, by ext; rfl⟩
    · intro j _; rw [← hsing]; rfl
  have hdiff_sq : ‖W - spectralApprox Uk lam‖ ^ 2 = ‖W‖ ^ 2 - ∑ r : Fin m, lam r ^ 2 := by
    let P : Matrix n n ℝ := Uk * Ukᵀ
    have hPT : Pᵀ = P := by simp [P, transpose_mul]
    have hPP : P * P = P := by
      dsimp [P]
      rw [Matrix.mul_assoc Uk Ukᵀ, ← Matrix.mul_assoc Ukᵀ Uk Ukᵀ, hUk, Matrix.one_mul]
    have h1PT : (1 - P)ᵀ * (1 - P) = 1 - P := by
      simp only [transpose_sub, transpose_one, hPT, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
    have hexp : (W - P * W)ᵀ * (W - P * W) = Wᵀ * W - Wᵀ * P * W := by
      calc (W - P * W)ᵀ * (W - P * W)
          = ((1 - P) * W)ᵀ * ((1 - P) * W) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = Wᵀ * ((1 - P)ᵀ * (1 - P)) * W := by
            rw [transpose_mul, Matrix.mul_assoc Wᵀ (1 - P)ᵀ, ← Matrix.mul_assoc (1 - P)ᵀ,
              ← Matrix.mul_assoc Wᵀ]
        _ = Wᵀ * (1 - P) * W := by rw [h1PT]
        _ = Wᵀ * W - Wᵀ * P * W := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have htrP : (Wᵀ * P * W).trace = ∑ r : Fin m, lam r ^ 2 := by
      have hWUkT : Ukᵀ * W = diagonal lam * Ukᵀ := by
        calc Ukᵀ * W = Ukᵀ * Wᵀ := by rw [hWS.eq]
          _ = (W * Uk)ᵀ := (transpose_mul W Uk).symm
          _ = (Uk * diagonal lam)ᵀ := by rw [hWeig]
          _ = diagonal lam * Ukᵀ := by rw [transpose_mul, diagonal_transpose]
      calc (Wᵀ * P * W).trace
          = (Wᵀ * Uk * (Ukᵀ * W)).trace := by dsimp [P]; simp only [Matrix.mul_assoc]
        _ = ((Ukᵀ * W) * (Wᵀ * Uk)).trace := trace_mul_comm (Wᵀ * Uk) (Ukᵀ * W)
        _ = ((diagonal lam * Ukᵀ) * (Uk * diagonal lam)).trace := by
            rw [hWUkT, hWS.eq, hWeig]
        _ = (diagonal lam * (Ukᵀ * Uk) * diagonal lam).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun r ↦ lam r ^ 2)).trace := by
            rw [hUk, Matrix.mul_one, diagonal_mul_diagonal]
            simp [sq]
        _ = ∑ r : Fin m, lam r ^ 2 := trace_diagonal _
    rw [hspec_eq]
    change ‖W - P * W‖ ^ 2 = _
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hexp, trace_sub, htrP,
      ← frobenius_norm_sq_eq_trace_transpose_mul]
  have htrunc_sq : ‖W - spectralApprox Uk lam‖ ^ 2 = ‖W - W.truncatedSVD k‖ ^ 2 := by
    rw [hdiff_sq, hWnorm, frobenius_norm_sub_truncatedSVD_sq]
    have hsum_split :
        ∑ j : Fin N, mu j ^ 2 =
          (∑ r : Fin m, lam r ^ 2) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ (j : ℕ)), mu j ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ (j : ℕ) < k)
        (fun j ↦ mu j ^ 2)]
      congr 1
      · symm
        refine Finset.sum_bij (fun r _ ↦ Fin.castLE hmN r) ?_ ?_ ?_ ?_
        · intro r _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
          exact lt_of_lt_of_le r.isLt hmk
        · intro _ _ _ _ h; exact Fin.castLE_injective hmN h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, lt_min hj j.isLt⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
      · refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have hcard : min N N = N := min_self N
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ (j : ℕ)), mu j ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (min N N) ↦ k ≤ (j : ℕ)),
            W.toEuclideanLin.singularValues j ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
      · intro _ _ _ _ h; exact Fin.cast_injective hcard.symm h
      · intro j hj
        refine ⟨Fin.cast hcard j, ?_, by ext; rfl⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
      · intro j _; exact (hsing j).symm
    linarith [hsum_split, htail]
  have hnorm_eq : ‖W - spectralApprox Uk lam‖ = ‖W - W.truncatedSVD k‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp htrunc_sq
  have hX0 : ∃ X : Matrix n (Fin k) ℝ, X * Xᵀ = spectralApprox Uk lam := by
    let X₀ : Matrix n (Fin k) ℝ := Matrix.of fun i r ↦
      if hr : (r : ℕ) < m then scaledEigenFrame Uk lam i ⟨r, hr⟩ else 0
    refine ⟨X₀, ?_⟩
    ext i j
    rw [Matrix.mul_apply, spectralApprox_def, Matrix.mul_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ (r : ℕ) < m)]
    have hzero :
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬(r : ℕ) < m), X₀ i r * X₀ᵀ r j = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp [X₀, hr]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun r _ ↦ Fin.castLE hmk r) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
      exact r.isLt
    · intro _ _ _ _ h; exact Fin.castLE_injective hmk h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r, hr⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro r _
      simp [X₀]
  have hleast :
      IsLeast {r : ℝ | ∃ X : Matrix n (Fin k) ℝ, r = ‖W - X * Xᵀ‖}
        ‖W - spectralApprox Uk lam‖ := by
    refine ⟨?_, ?_⟩
    · rcases hX0 with ⟨X₀, hX₀⟩
      exact ⟨X₀, by rw [hX₀]⟩
    · rintro _ ⟨X, rfl⟩
      rw [hnorm_eq]
      exact frobenius_norm_sub_truncatedSVD_le_self_mul_transpose W k X
  exact ⟨Uk, lam, hUk, hWeig, hlam_nn, hlam_anti, hproj_eq, hnorm_eq, hleast⟩

end EckartYoung

end SpectralEmbedding

/-! ### 3. Column-Space Orthogonal Projection -/

section ColSpaceProj

variable {n k : Type*}

/-- Orthogonal projection of `W : Matrix n n ℝ` onto the column space of `S : Matrix n k ℝ`,
defined by `S * S.pinv * W`. -/
noncomputable def colSpaceProj [Fintype n] [Fintype k]
    (S : Matrix n k ℝ) (W : Matrix n n ℝ) : Matrix n n ℝ :=
  S * S.pinv * W

/-- Definitional formula for `colSpaceProj`. -/
theorem colSpaceProj_def [Fintype n] [Fintype k]
    (S : Matrix n k ℝ) (W : Matrix n n ℝ) :
    colSpaceProj S W = S * S.pinv * W := by rfl

/-- Expression of `colSpaceProj S W` in terms of `rangeProj S`. -/
theorem colSpaceProj_eq_rangeProj_mul [Fintype n] [Fintype k]
    (S : Matrix n k ℝ) (W : Matrix n n ℝ) :
    colSpaceProj S W = rangeProj S * W := by
  rw [colSpaceProj_def, rangeProj_def]

/-- Entrywise expansion of `colSpaceProj`. -/
@[simp, grind =]
theorem colSpaceProj_apply [Fintype n] [Fintype k]
    (S : Matrix n k ℝ) (W : Matrix n n ℝ) (i j : n) :
    colSpaceProj S W i j = ∑ l : n, (S * S.pinv) i l * W l j := by
  rw [colSpaceProj_def, Matrix.mul_apply]

/-- Projection onto the column space of the zero matrix is zero. -/
@[simp, grind =]
theorem colSpaceProj_zero_left [Fintype n] [Fintype k] (W : Matrix n n ℝ) :
    colSpaceProj (0 : Matrix n k ℝ) W = 0 := by
  rw [colSpaceProj_def, Matrix.zero_mul, Matrix.zero_mul]

/-- Projecting the zero matrix yields the zero matrix. -/
@[simp, grind =]
theorem colSpaceProj_zero_right [Fintype n] [Fintype k] (S : Matrix n k ℝ) :
    colSpaceProj S 0 = 0 := by
  rw [colSpaceProj_def, Matrix.mul_zero]

/-- The matrix rank of `colSpaceProj S W` is at most `Fintype.card k`. -/
theorem rank_colSpaceProj_le [Fintype n] [Fintype k]
    (S : Matrix n k ℝ) (W : Matrix n n ℝ) :
    (colSpaceProj S W).rank ≤ Fintype.card k := by
  classical
  rw [colSpaceProj_def, Matrix.mul_assoc]
  exact (rank_mul_le_left S (S.pinv * W)).trans (rank_le_card_width S)

end ColSpaceProj

/-! ### 4. Statistical Leverage Scores and Descending Column Selection -/

section LeverageScores

variable {n k : Type*}

/-- The normalized statistical leverage score `Matrix.leverageScore V j / (Fintype.card k : ℝ)` of
column `j` with respect to a matrix `V : Matrix n k ℝ` of right singular vectors. -/
noncomputable def normalizedLeverageScore [Fintype k] (V : Matrix n k ℝ) (j : n) : ℝ :=
  Matrix.leverageScore V j / (Fintype.card k : ℝ)

/-- Definitional formula for `normalizedLeverageScore`. -/
theorem normalizedLeverageScore_def [Fintype k] (V : Matrix n k ℝ) (j : n) :
    normalizedLeverageScore V j = Matrix.leverageScore V j / (Fintype.card k : ℝ) := by rfl

/-- Explicit sum-of-squares formula for `normalizedLeverageScore`. -/
theorem normalizedLeverageScore_eq_sum_sq [Fintype k] (V : Matrix n k ℝ) (j : n) :
    normalizedLeverageScore V j = (∑ i : k, (V j i) ^ 2) / (Fintype.card k : ℝ) := by
  rw [normalizedLeverageScore_def, Matrix.leverageScore_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Normalized leverage scores of the zero matrix vanish. -/
@[simp, grind =]
theorem normalizedLeverageScore_zero [Fintype k] (j : n) :
    normalizedLeverageScore (0 : Matrix n k ℝ) j = 0 := by
  rw [normalizedLeverageScore_def, Matrix.leverageScore_zero, zero_div]

/-- Normalized statistical leverage scores are nonnegative. -/
theorem normalizedLeverageScore_nonneg [Fintype k] (V : Matrix n k ℝ) (j : n) :
    0 ≤ normalizedLeverageScore V j := by
  rw [normalizedLeverageScore_def]
  exact div_nonneg (Matrix.leverageScore_nonneg V j) (Nat.cast_nonneg _)

/-- When `V : Matrix n k ℝ` has orthonormal columns (`Vᵀ * V = 1`) and `k` is nonempty, the
normalized leverage scores sum to `1` over `j : n`. -/
theorem sum_normalizedLeverageScore_eq_one [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    {V : Matrix n k ℝ} (hV : Vᵀ * V = 1) :
    ∑ j : n, normalizedLeverageScore V j = 1 := by
  have hVh : Vᴴ * V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV
  have hk_ne : (Fintype.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [normalizedLeverageScore_def, ← Finset.sum_div]
  rw [Matrix.sum_leverageScore_eq_card hVh, div_self hk_ne]

/-- When `V : Matrix n k ℝ` has orthonormal columns (`Vᵀ * V = 1`), every normalized leverage score
is at most `1`. -/
theorem normalizedLeverageScore_le_one [Fintype n] [Fintype k] [DecidableEq k]
    {V : Matrix n k ℝ} (hV : Vᵀ * V = 1) (j : n) :
    normalizedLeverageScore V j ≤ 1 := by
  by_cases hne : Nonempty k
  · have hsum := sum_normalizedLeverageScore_eq_one hV
    rw [← hsum]
    exact Finset.single_le_sum (fun j' _ ↦ normalizedLeverageScore_nonneg V j') (Finset.mem_univ j)
  · have hk_empty : IsEmpty k := not_nonempty_iff.mp hne
    rw [normalizedLeverageScore_def, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact zero_le_one

/-- For `V : Matrix n k ℝ` with orthonormal columns (`Vᴴ * V = 1`) and nonempty `k`,
`normalizedLeverageScore V j` agrees with the canonical probability mass
`(Matrix.leverageScorePMF hV j).toReal`. -/
theorem normalizedLeverageScore_eq_leverageScorePMF_toReal
    [Fintype n] [Fintype k] [DecidableEq k] [Nonempty k]
    {V : Matrix n k ℝ} (hV : Vᴴ * V = 1) (j : n) :
    normalizedLeverageScore V j = (Matrix.leverageScorePMF hV j).toReal := by
  rw [normalizedLeverageScore_def, Matrix.leverageScorePMF_toReal]

/-- Submatrix `Matrix.of fun i r ↦ W i (sel r)` formed by selecting columns of `W` via
`sel : k → n`. -/
def selectedCols (W : Matrix n n ℝ) (sel : k → n) : Matrix n k ℝ :=
  Matrix.of fun i r ↦ W i (sel r)

/-- Definitional formula for `selectedCols`. -/
theorem selectedCols_def (W : Matrix n n ℝ) (sel : k → n) :
    selectedCols W sel = Matrix.of fun i r ↦ W i (sel r) := by rfl

/-- Entrywise evaluation of `selectedCols`. -/
@[simp, grind =]
theorem selectedCols_apply (W : Matrix n n ℝ) (sel : k → n) (i : n) (r : k) :
    selectedCols W sel i r = W i (sel r) := by rfl

/-- Column selection from the zero matrix yields the zero matrix. -/
@[simp, grind =]
theorem selectedCols_zero (sel : k → n) :
    selectedCols (0 : Matrix n n ℝ) sel = 0 := by
  ext i r
  simp

/-- Equivalence between `selectedCols W sel` and `W.submatrix id sel`. -/
theorem selectedCols_eq_submatrix (W : Matrix n n ℝ) (sel : k → n) :
    selectedCols W sel = W.submatrix id sel := by rfl

/-- Every real-valued score function `π : n → ℝ` on a finite type `n` admits a bijection
`e : Fin (Fintype.card n) ≃ n` arranging its values in nonincreasing order (`Antitone (π ∘ e)`). -/
theorem exists_antitone_equiv [Fintype n] (π : n → ℝ) :
    ∃ e : Fin (Fintype.card n) ≃ n, Antitone (π ∘ e) := by
  classical
  let e₀ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let f : Fin (Fintype.card n) → ℝᵒᵈ := fun i ↦ OrderDual.toDual (π (e₀ i))
  let σ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sort f
  refine ⟨σ.trans e₀, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort f hij

/-- A canonical bijection `Fin (Fintype.card n) ≃ n` ordering indices by nonincreasing values of
`π : n → ℝ`. -/
noncomputable def descendingScoreEquiv [Fintype n] (π : n → ℝ) : Fin (Fintype.card n) ≃ n :=
  (exists_antitone_equiv π).choose

/-- The permutation `descendingScoreEquiv π` orders `π` in nonincreasing order. -/
theorem antitone_descendingScoreEquiv [Fintype n] (π : n → ℝ) :
    Antitone (π ∘ descendingScoreEquiv π) :=
  (exists_antitone_equiv π).choose_spec

/-- The `n × m` submatrix of `W` formed by selecting the `m` columns with largest normalized
statistical leverage scores relative to `V : Matrix n k ℝ`. -/
noncomputable def topLeverageCols [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (V : Matrix n k ℝ) {m : ℕ} (hm : m ≤ Fintype.card n) :
    Matrix n (Fin m) ℝ :=
  selectedCols W (fun r ↦ descendingScoreEquiv (normalizedLeverageScore V) (Fin.castLE hm r))

/-- Definitional formula for `topLeverageCols`. -/
theorem topLeverageCols_def [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (V : Matrix n k ℝ) {m : ℕ} (hm : m ≤ Fintype.card n) :
    topLeverageCols W V hm =
      selectedCols W
        (fun r ↦ descendingScoreEquiv (normalizedLeverageScore V) (Fin.castLE hm r)) := by rfl

/-- Entrywise evaluation of `topLeverageCols`. -/
@[simp, grind =]
theorem topLeverageCols_apply [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (V : Matrix n k ℝ) {m : ℕ} (hm : m ≤ Fintype.card n)
    (i : n) (r : Fin m) :
    topLeverageCols W V hm i r =
      W i (descendingScoreEquiv (normalizedLeverageScore V) (Fin.castLE hm r)) := by rfl

/-- The columns selected by `topLeverageCols` are ordered by nonincreasing normalized leverage
score. -/
theorem topLeverageCols_antitone_score [Fintype n] [Fintype k]
    (V : Matrix n k ℝ) {m : ℕ} (hm : m ≤ Fintype.card n) :
    Antitone (fun r : Fin m ↦
      normalizedLeverageScore V
        (descendingScoreEquiv (normalizedLeverageScore V) (Fin.castLE hm r))) :=
  fun _ _ hrs ↦ antitone_descendingScoreEquiv (normalizedLeverageScore V) hrs

/-- Orthogonal projection `colSpaceProj (selectedCols W sel) W` of `W` onto the column space
generated by the selected column submatrix `selectedCols W sel`. -/
noncomputable def leverageProj [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (sel : k → n) : Matrix n n ℝ :=
  colSpaceProj (selectedCols W sel) W

/-- Definitional formula for `leverageProj`. -/
theorem leverageProj_def [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (sel : k → n) :
    leverageProj W sel = colSpaceProj (selectedCols W sel) W := by rfl

/-- Entrywise expansion of `leverageProj`. -/
@[simp, grind =]
theorem leverageProj_apply [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (sel : k → n) (i j : n) :
    leverageProj W sel i j =
      ∑ l : n, (selectedCols W sel * (selectedCols W sel).pinv) i l * W l j := by
  rw [leverageProj_def, colSpaceProj_apply]

/-- Range-projector expansion of `leverageProj`. -/
theorem leverageProj_eq_rangeProj_mul [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (sel : k → n) :
    leverageProj W sel = rangeProj (selectedCols W sel) * W := by
  rw [leverageProj_def, colSpaceProj_eq_rangeProj_mul]

/-- The leverage projection of the zero matrix is zero. -/
@[simp, grind =]
theorem leverageProj_zero [Fintype n] [Fintype k] (sel : k → n) :
    leverageProj (0 : Matrix n n ℝ) sel = 0 := by
  rw [leverageProj_def, selectedCols_zero, colSpaceProj_zero_left]

/-- The matrix rank of `leverageProj W sel` is at most `Fintype.card k`. -/
theorem rank_leverageProj_le [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (sel : k → n) :
    (leverageProj W sel).rank ≤ Fintype.card k :=
  rank_colSpaceProj_le _ _

end LeverageScores

/-! ### 5. Frobenius Absolute Approximation Error -/

section FrobeniusError

variable {n k : Type*}

open scoped Matrix.Norms.Frobenius in
/-- Frobenius absolute approximation error `‖W - Ak‖` between a matrix `W` and an approximant
`Ak`. -/
noncomputable def frobeniusAbsError [Fintype n] (W Ak : Matrix n n ℝ) : ℝ :=
  ‖W - Ak‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `frobeniusAbsError`. -/
theorem frobeniusAbsError_def [Fintype n] (W Ak : Matrix n n ℝ) :
    frobeniusAbsError W Ak = ‖W - Ak‖ := by rfl

/-- The Frobenius error between a matrix and itself is zero. -/
@[simp, grind =]
theorem frobeniusAbsError_self [Fintype n] (W : Matrix n n ℝ) :
    frobeniusAbsError W W = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusAbsError_def, sub_self, norm_zero]

/-- The Frobenius absolute approximation error is nonnegative. -/
theorem frobeniusAbsError_nonneg [Fintype n] (W Ak : Matrix n n ℝ) :
    0 ≤ frobeniusAbsError W Ak := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusAbsError_def]
  exact norm_nonneg _

/-- Symmetry of the Frobenius absolute approximation error. -/
theorem frobeniusAbsError_symm [Fintype n] (W Ak : Matrix n n ℝ) :
    frobeniusAbsError W Ak = frobeniusAbsError Ak W := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusAbsError_def, frobeniusAbsError_def, norm_sub_rev]

/-- **Eckart–Young lower bound for arbitrary low-rank approximants**: any matrix `B` with
`B.rank ≤ k` satisfies `frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W B`. -/
theorem frobeniusAbsError_truncatedSVD_le_of_rank_le [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) {k : ℕ} {B : Matrix n n ℝ} (hB : B.rank ≤ k) :
    frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W B := by
  rw [frobeniusAbsError_def, frobeniusAbsError_def]
  exact frobenius_norm_sub_truncatedSVD_le_of_rank_le W hB

/-- **Eckart–Young optimality against arbitrary `k`-column projections**: for any
`S : Matrix n (Fin k) ℝ`,
`frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W (colSpaceProj S W)`. -/
theorem frobeniusAbsError_truncatedSVD_le_colSpaceProj [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (k : ℕ) (S : Matrix n (Fin k) ℝ) :
    frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W (colSpaceProj S W) :=
  frobeniusAbsError_truncatedSVD_le_of_rank_le W
    ((rank_colSpaceProj_le S W).trans_eq (Fintype.card_fin k))

/-- **Eckart–Young optimality against leverage-score column projections**: for any selection map
`sel : Fin k → n`,
`frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W (leverageProj W sel)`. -/
theorem frobeniusAbsError_truncatedSVD_le_leverageProj [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (k : ℕ) (sel : Fin k → n) :
    frobeniusAbsError W (W.truncatedSVD k) ≤ frobeniusAbsError W (leverageProj W sel) :=
  frobeniusAbsError_truncatedSVD_le_colSpaceProj W k (selectedCols W sel)

end FrobeniusError

end Papers.arxiv_2012_00478
