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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Matrix Frobenius Least Squares, Penrose Normal Identities, and Block Projections

This module develops Moore–Penrose normal and projector identities, general bilinear matrix
Frobenius least-squares minimization, block-partitioned Frobenius norm decompositions, and subspace
projector monotonicity over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), supporting the EDMD, KDMD, and
mode-selection formulations of Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`).

## Main declarations

- **Gram & Moore–Penrose normal identities** (over arbitrary star-ordered fields `R`):
  `pinv_conjTranspose_mul_self_eq`, `isMoorePenroseInverse_pinv_mul_pinv_conjTranspose`,
  `pinv_self_mul_conjTranspose_eq`, `conjTranspose_mul_pinv_self_mul_conjTranspose_eq`,
  `self_mul_conjTranspose_mul_pinv_eq`, `pinv_self_mul_conjTranspose_mul_self_eq`,
  `conjTranspose_mul_one_sub_mul_pinv`, `one_sub_pinv_mul_mul_conjTranspose`,
  `conjTranspose_pinv_mul_pinv_mul`, `mul_pinv_mul_conjTranspose_pinv`,
  `mul_pinv_mul_eq_self_of_range_le`.
- **General bilinear matrix Frobenius least squares (`‖B - L * K * R‖ ^ 2`)**:
  `frobenius_inner_sub_pinv_bilinear_mul`, `frobenius_norm_sq_bilinear_sub_eq`,
  `frobenius_norm_bilinear_sub_pinv_le`, `isMin_frobenius_norm_sq_bilinear_sub`,
  `frobenius_norm_sq_bilinear_sub_eq_iff`, `bilinear_mul_eq_pinv_iff_normal_eq`,
  `frobenius_norm_sq_min_norm_bilinear`, `minNorm_frobenius_bilinear_sub_iff_eq`,
  `existsUnique_minNorm_frobenius_bilinear_sub`, and left (`R = 1`) and right (`L = 1`)
  specializations `frobenius_norm_sq_left_sub_eq`, `isMin_frobenius_norm_sq_left_sub`,
  `existsUnique_minNorm_frobenius_left_sub`,
  `eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective`, `frobenius_norm_sq_right_sub_eq`,
  `isMin_frobenius_norm_sq_right_sub`, `existsUnique_minNorm_frobenius_right_sub`,
  `eq_of_isMin_frobenius_norm_right_sub_of_vecMul_injective`.
- **Block Frobenius identities & projector monotonicity**:
  `frobenius_norm_sq_fromRows`, `frobenius_norm_sq_fromCols`, `frobenius_norm_sq_fromBlocks`,
  `add_conjTranspose_eq_one_of_fromCols_mem_unitaryGroup`,
  `frobenius_norm_sq_eq_conjTranspose_fromCols_mul`, `frobenius_norm_sq_eq_mul_fromCols`,
  `frobenius_norm_sq_eq_conjTranspose_fromCols_mul_of_mem_unitaryGroup`,
  `frobenius_norm_sq_eq_mul_fromCols_of_mem_unitaryGroup`,
  `frobenius_norm_sq_orthProj_sub_of_range_le`, `frobenius_norm_orthProj_sub_le_of_range_le`.
- **Complex `Fin 2` / `Fin 3` witnesses**:
  `exists_rankDeficient_bilinear_frobenius_leastSquares_witness`,
  `exists_fullColRank_left_frobenius_leastSquares_witness`.

## Source correspondence

- **Section 2.1.1, Eqs. (2.4), (2.7), (2.10), and (2.13)** (discrete-time EDMD cost, general and
  standard solutions, and Koopman mode least-squares fit): `frobenius_norm_sq_bilinear_sub_eq`,
  `existsUnique_minNorm_frobenius_bilinear_sub`, `self_mul_conjTranspose_mul_pinv_eq`,
  `frobenius_norm_sq_left_sub_eq`.
- **Section 2.2.1, Eqs. (2.18)–(2.22), and Appendix A** (unitary Frobenius splitting, reduced KDMD
  minimizer, and projection-invariance identity): `frobenius_norm_sq_eq_conjTranspose_fromCols_mul`,
  `frobenius_norm_sq_eq_conjTranspose_fromCols_mul_of_mem_unitaryGroup`,
  `conjTranspose_mul_pinv_self_mul_conjTranspose_eq`, `mul_pinv_mul_eq_self_of_range_le`.
- **Sections 3.1–3.2, Eq. (3.4)** (normalized reconstruction error, monotonic error under
  dictionary expansion, and unbiased refit least squares):
  `frobenius_norm_sq_orthProj_sub_of_range_le`, `frobenius_norm_orthProj_sub_le_of_range_le`,
  `eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective`.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace ComplexOrder

namespace Papers.arxiv_2002_10637

/-! ### 1. Gram & Moore–Penrose Normal Identities -/

section StarOrderedGram

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
variable [Fintype m] [Fintype n]

/-- Over a star-ordered field `R`, `(Aᴴ * A).pinv = A.pinv * A.pinvᴴ` for every
`A : Matrix m n R`. -/
theorem pinv_conjTranspose_mul_self_eq (A : Matrix m n R) :
    (Aᴴ * A).pinv = A.pinv * A.pinvᴴ := by
  have hpinvH : (Aᴴ * A).pinvᴴ = (Aᴴ * A).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hright : A * (Aᴴ * A).pinv = A.pinvᴴ := by
    have h := congrArg Matrix.conjTranspose (pinv_conjTranspose_mul_self_mul_conjTranspose A)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hpinvH] using h
  calc (Aᴴ * A).pinv
      = (Aᴴ * A).pinv * (Aᴴ * A) * (Aᴴ * A).pinv := (pinv_mul_self_mul_pinv (Aᴴ * A)).symm
    _ = ((Aᴴ * A).pinv * Aᴴ) * (A * (Aᴴ * A).pinv) := by simp only [Matrix.mul_assoc]
    _ = A.pinv * A.pinvᴴ := by rw [pinv_conjTranspose_mul_self_mul_conjTranspose, hright]

/-- Over a star-ordered field `R`, `A.pinv * A.pinvᴴ` is a Moore–Penrose inverse of `Aᴴ * A`. -/
theorem isMoorePenroseInverse_pinv_mul_pinv_conjTranspose (A : Matrix m n R) :
    IsMoorePenroseInverse (Aᴴ * A) (A.pinv * A.pinvᴴ) :=
  pinv_conjTranspose_mul_self_eq A ▸ isMoorePenroseInverse_pinv (Aᴴ * A)

/-- Over a star-ordered field `R`, `(A * Aᴴ).pinv = A.pinvᴴ * A.pinv` for every
`A : Matrix m n R`. -/
theorem pinv_self_mul_conjTranspose_eq (A : Matrix m n R) :
    (A * Aᴴ).pinv = A.pinvᴴ * A.pinv := by
  simpa only [conjTranspose_conjTranspose, pinv_conjTranspose] using
    pinv_conjTranspose_mul_self_eq Aᴴ

/-- Over a star-ordered field `R`, `Aᴴ * (A * Aᴴ).pinv = A.pinv` for every `A : Matrix m n R`. -/
theorem conjTranspose_mul_pinv_self_mul_conjTranspose_eq (A : Matrix m n R) :
    Aᴴ * (A * Aᴴ).pinv = A.pinv := by
  have h := congrArg Matrix.conjTranspose (pinv_conjTranspose_mul_self_mul_conjTranspose Aᴴ)
  have hpinvH : (A * Aᴴ).pinvᴴ = (A * Aᴴ).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose, hpinvH] using h

/-- Over a star-ordered field `R`, `(A * Aᴴ) * (A * Aᴴ).pinv = A * A.pinv` for every
`A : Matrix m n R`. -/
theorem self_mul_conjTranspose_mul_pinv_eq (A : Matrix m n R) :
    (A * Aᴴ) * (A * Aᴴ).pinv = A * A.pinv := by
  rw [Matrix.mul_assoc, conjTranspose_mul_pinv_self_mul_conjTranspose_eq]

/-- Over a star-ordered field `R`, `(A * Aᴴ).pinv * (A * Aᴴ) = A * A.pinv` for every
`A : Matrix m n R`. -/
theorem pinv_self_mul_conjTranspose_mul_self_eq (A : Matrix m n R) :
    (A * Aᴴ).pinv * (A * Aᴴ) = A * A.pinv := by
  have hpinvH : (A * Aᴴ).pinvᴴ = (A * Aᴴ).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h := congrArg Matrix.conjTranspose (self_mul_conjTranspose_mul_pinv_eq A)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hpinvH,
    (isHermitian_mul_pinv A).eq] using h

/-- Orthogonal residual projection identity: `Lᴴ * (1 - L * L.pinv) = 0`. -/
theorem conjTranspose_mul_one_sub_mul_pinv [DecidableEq m] [Fintype p] (L : Matrix m p R) :
    Lᴴ * (1 - L * L.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv, sub_self]

/-- Dual orthogonal projection identity: `(1 - A.pinv * A) * Aᴴ = 0`. -/
theorem one_sub_pinv_mul_mul_conjTranspose [DecidableEq n] [Fintype q] (A : Matrix q n R) :
    (1 - A.pinv * A) * Aᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_mul_one_sub_mul_pinv Aᴴ)
  simpa only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    pinv_conjTranspose, conjTranspose_zero] using h

/-- For any `L : Matrix m p R`, `L.pinvᴴ * (L.pinv * L) = L.pinvᴴ`. -/
theorem conjTranspose_pinv_mul_pinv_mul [Fintype p] (L : Matrix m p R) :
    L.pinvᴴ * (L.pinv * L) = L.pinvᴴ := by
  calc L.pinvᴴ * (L.pinv * L)
      = L.pinvᴴ * (L.pinv * L)ᴴ := by rw [(isHermitian_pinv_mul L).eq]
    _ = (L.pinv * L * L.pinv)ᴴ := (conjTranspose_mul (L.pinv * L) L.pinv).symm
    _ = L.pinvᴴ := by rw [pinv_mul_self_mul_pinv]

/-- For any `A : Matrix q n R`, `(A * A.pinv) * A.pinvᴴ = A.pinvᴴ`. -/
theorem mul_pinv_mul_conjTranspose_pinv [Fintype q] (A : Matrix q n R) :
    (A * A.pinv) * A.pinvᴴ = A.pinvᴴ := by
  calc (A * A.pinv) * A.pinvᴴ
      = (A * A.pinv)ᴴ * A.pinvᴴ := by rw [(isHermitian_mul_pinv A).eq]
    _ = (A.pinv * (A * A.pinv))ᴴ := (conjTranspose_mul A.pinv (A * A.pinv)).symm
    _ = A.pinvᴴ := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- If the column space of `Φ₁` is contained in the column space of `Φ₂`, then left projection
onto `Φ₂` fixes `Φ₁`: `Φ₂ * Φ₂.pinv * Φ₁ = Φ₁`. -/
theorem mul_pinv_mul_eq_self_of_range_le {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {Φ₁ : Matrix m n₁ R} {Φ₂ : Matrix m n₂ R}
    (hrange : LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin) :
    Φ₂ * Φ₂.pinv * Φ₁ = Φ₁ := by
  classical
  ext i j
  obtain ⟨w, hw⟩ := hrange ⟨Pi.single j 1, rfl⟩
  have hw' : Φ₂ *ᵥ w = Φ₁ *ᵥ Pi.single j 1 := hw
  have hcol : (Φ₂ * Φ₂.pinv * Φ₁) *ᵥ Pi.single j 1 = Φ₁ *ᵥ Pi.single j 1 := by
    calc (Φ₂ * Φ₂.pinv * Φ₁) *ᵥ Pi.single j 1
        = (Φ₂ * Φ₂.pinv) *ᵥ (Φ₁ *ᵥ Pi.single j 1) := by rw [mulVec_mulVec]
      _ = (Φ₂ * Φ₂.pinv) *ᵥ (Φ₂ *ᵥ w) := by rw [hw']
      _ = (Φ₂ * Φ₂.pinv * Φ₂) *ᵥ w := by rw [mulVec_mulVec]
      _ = Φ₂ *ᵥ w := by rw [mul_pinv_mul_self]
      _ = Φ₁ *ᵥ Pi.single j 1 := hw'
  simpa only [mulVec_single_one, col_apply] using congrFun hcol i

end StarOrderedGram

/-! ### 2. General Bilinear Matrix Frobenius Least Squares -/

section BilinearFrobeniusLeastSquares

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

private lemma conjTranspose_mul_pinv_mul_conjTranspose (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) :
    Lᴴ * (L * (L.pinv * B * R.pinv) * R) * Rᴴ = Lᴴ * B * Rᴴ := by
  have hR : (R.pinv * R) * Rᴴ = Rᴴ := by
    calc (R.pinv * R) * Rᴴ
        = (R.pinv * R)ᴴ * Rᴴ := by rw [(isHermitian_pinv_mul R).eq]
      _ = (R * (R.pinv * R))ᴴ := (conjTranspose_mul R (R.pinv * R)).symm
      _ = (R * R.pinv * R)ᴴ := by rw [← Matrix.mul_assoc]
      _ = Rᴴ := by rw [mul_pinv_mul_self]
  calc Lᴴ * (L * (L.pinv * B * R.pinv) * R) * Rᴴ
      = (Lᴴ * L * L.pinv) * B * ((R.pinv * R) * Rᴴ) := by simp only [Matrix.mul_assoc]
    _ = Lᴴ * B * Rᴴ := by rw [conjTranspose_mul_self_mul_pinv, hR]

/-- **Normal orthogonality for bilinear Frobenius least squares**: for any `L`, `B`, `R`, `D`,
the optimal residual `B - L * (L.pinv * B * R.pinv) * R` is Frobenius-orthogonal to `L * D * R`. -/
theorem frobenius_inner_sub_pinv_bilinear_mul (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (D : Matrix p q 𝕜) :
    ⟪B - L * (L.pinv * B * R.pinv) * R, L * D * R⟫_𝕜 = 0 := by
  let E : Matrix m n 𝕜 := B - L * (L.pinv * B * R.pinv) * R
  have hLER : Lᴴ * E * Rᴴ = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul_pinv_mul_conjTranspose, sub_self]
  have hREL : R * Eᴴ * L = 0 := by
    have h := congrArg Matrix.conjTranspose hLER
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      Matrix.mul_assoc] using h
  rw [frobenius_inner_eq_trace_conjTranspose_mul]
  calc (Eᴴ * (L * D * R)).trace
      = ((Eᴴ * L) * (D * R)).trace := by simp only [Matrix.mul_assoc]
    _ = ((D * R) * (Eᴴ * L)).trace := Matrix.trace_mul_comm (Eᴴ * L) (D * R)
    _ = (D * (R * Eᴴ * L)).trace := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hREL, Matrix.mul_zero, trace_zero]

/-- **Pythagorean splitting for bilinear Frobenius least squares**: for every `K : Matrix p q 𝕜`,
`‖B - L * K * R‖ ^ 2 =
  ‖L * (K - L.pinv * B * R.pinv) * R‖ ^ 2 + ‖B - L * (L.pinv * B * R.pinv) * R‖ ^ 2`. -/
theorem frobenius_norm_sq_bilinear_sub_eq (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    ‖B - L * K * R‖ ^ 2 =
      ‖L * (K - L.pinv * B * R.pinv) * R‖ ^ 2 + ‖B - L * (L.pinv * B * R.pinv) * R‖ ^ 2 := by
  let K₀ : Matrix p q 𝕜 := L.pinv * B * R.pinv
  have hdecomp : B - L * K * R = (B - L * K₀ * R) + -(L * (K - K₀) * R) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdecomp, norm_add_sq (𝕜 := 𝕜), inner_neg_right, frobenius_inner_sub_pinv_bilinear_mul,
    neg_zero, map_zero, mul_zero, add_zero, norm_neg, add_comm]

/-- `L.pinv * B * R.pinv` minimizes `K ↦ ‖B - L * K * R‖` in Frobenius norm. -/
theorem frobenius_norm_bilinear_sub_pinv_le (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    ‖B - L * (L.pinv * B * R.pinv) * R‖ ≤ ‖B - L * K * R‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_bilinear_sub_eq L B R K]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `L.pinv * B * R.pinv` minimizes `K ↦ ‖B - L * K * R‖ ^ 2`. -/
theorem isMin_frobenius_norm_sq_bilinear_sub (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    ‖B - L * (L.pinv * B * R.pinv) * R‖ ^ 2 ≤ ‖B - L * K * R‖ ^ 2 := by
  rw [frobenius_norm_sq_bilinear_sub_eq L B R K]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A matrix `K` attains the minimal bilinear Frobenius residual if and only if
`L * K * R = L * (L.pinv * B * R.pinv) * R`. -/
theorem frobenius_norm_sq_bilinear_sub_eq_iff (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    ‖B - L * K * R‖ ^ 2 = ‖B - L * (L.pinv * B * R.pinv) * R‖ ^ 2 ↔
      L * K * R = L * (L.pinv * B * R.pinv) * R := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : ‖L * (K - L.pinv * B * R.pinv) * R‖ ^ 2 = 0 := by
    have hsplit := frobenius_norm_sq_bilinear_sub_eq L B R K
    linarith
  have hzero : L * (K - L.pinv * B * R.pinv) * R = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at hzero
  exact hzero

private lemma isMin_frobenius_norm_bilinear_sub_iff (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    (∀ K' : Matrix p q 𝕜, ‖B - L * K * R‖ ≤ ‖B - L * K' * R‖) ↔
      L * K * R = L * (L.pinv * B * R.pinv) * R := by
  refine ⟨fun hmin ↦ ?_, fun h K' ↦ ?_⟩
  · have hle := hmin (L.pinv * B * R.pinv)
    have hge := frobenius_norm_bilinear_sub_pinv_le L B R K
    exact (frobenius_norm_sq_bilinear_sub_eq_iff L B R K).mp
      (congrArg (· ^ 2) (le_antisymm hle hge))
  · rw [h]
    exact frobenius_norm_bilinear_sub_pinv_le L B R K'

/-- **Normal equations equivalence for bilinear Frobenius least squares**:
`L * K * R = L * (L.pinv * B * R.pinv) * R` if and only if
`Lᴴ * L * K * (R * Rᴴ) = Lᴴ * B * Rᴴ`. -/
theorem bilinear_mul_eq_pinv_iff_normal_eq (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K : Matrix p q 𝕜) :
    L * K * R = L * (L.pinv * B * R.pinv) * R ↔
      Lᴴ * L * K * (R * Rᴴ) = Lᴴ * B * Rᴴ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun M ↦ Lᴴ * M * Rᴴ) h
    rw [conjTranspose_mul_pinv_mul_conjTranspose] at h1
    simpa only [Matrix.mul_assoc] using h1
  · have hL : L.pinvᴴ * Lᴴ * L = L := by
      rw [← conjTranspose_mul, (isHermitian_mul_pinv L).eq, mul_pinv_mul_self]
    have hR : R * (Rᴴ * R.pinvᴴ) = R := by
      rw [← conjTranspose_mul, (isHermitian_pinv_mul R).eq, ← Matrix.mul_assoc, mul_pinv_mul_self]
    have h1 := congrArg (fun M ↦ L.pinvᴴ * M * R.pinvᴴ) h
    calc L * K * R
        = (L.pinvᴴ * Lᴴ * L) * K * (R * (Rᴴ * R.pinvᴴ)) := by rw [hL, hR]
      _ = L.pinvᴴ * (Lᴴ * L * K * (R * Rᴴ)) * R.pinvᴴ := by simp only [Matrix.mul_assoc]
      _ = L.pinvᴴ * (Lᴴ * B * Rᴴ) * R.pinvᴴ := h1
      _ = (L.pinvᴴ * Lᴴ) * B * (Rᴴ * R.pinvᴴ) := by simp only [Matrix.mul_assoc]
      _ = (L * L.pinv) * B * (R.pinv * R) := by
            rw [← conjTranspose_mul, (isHermitian_mul_pinv L).eq,
              ← conjTranspose_mul, (isHermitian_pinv_mul R).eq]
      _ = L * (L.pinv * B * R.pinv) * R := by simp only [Matrix.mul_assoc]

/-- **Pythagorean minimum-norm splitting**: if `L * K * R = L * (L.pinv * B * R.pinv) * R`, then
`‖K‖ ^ 2 = ‖L.pinv * B * R.pinv‖ ^ 2 + ‖K - L.pinv * B * R.pinv‖ ^ 2`. -/
theorem frobenius_norm_sq_min_norm_bilinear {L : Matrix m p 𝕜} {B : Matrix m n 𝕜}
    {R : Matrix q n 𝕜} {K : Matrix p q 𝕜}
    (h : L * K * R = L * (L.pinv * B * R.pinv) * R) :
    ‖K‖ ^ 2 = ‖L.pinv * B * R.pinv‖ ^ 2 + ‖K - L.pinv * B * R.pinv‖ ^ 2 := by
  let K₀ : Matrix p q 𝕜 := L.pinv * B * R.pinv
  let D : Matrix p q 𝕜 := K - K₀
  have hLDR : L * D * R = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h, sub_self]
  have horth : ⟪K₀, D⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    have hK₀H : K₀ᴴ =
        R * (R.pinv * R.pinvᴴ * Bᴴ * L.pinvᴴ * L.pinv) * L := by
      calc K₀ᴴ
          = R.pinvᴴ * Bᴴ * L.pinvᴴ := by simp only [K₀, conjTranspose_mul, Matrix.mul_assoc]
        _ = ((R * R.pinv) * R.pinvᴴ) * Bᴴ * (L.pinvᴴ * (L.pinv * L)) := by
              rw [mul_pinv_mul_conjTranspose_pinv, conjTranspose_pinv_mul_pinv_mul]
        _ = R * (R.pinv * R.pinvᴴ * Bᴴ * L.pinvᴴ * L.pinv) * L := by
              simp only [Matrix.mul_assoc]
    calc (K₀ᴴ * D).trace
        = (R * ((R.pinv * R.pinvᴴ * Bᴴ * L.pinvᴴ * L.pinv) * (L * D))).trace := by
            rw [hK₀H]; simp only [Matrix.mul_assoc]
      _ = (((R.pinv * R.pinvᴴ * Bᴴ * L.pinvᴴ * L.pinv) * (L * D)) * R).trace :=
            Matrix.trace_mul_comm R _
      _ = ((R.pinv * R.pinvᴴ * Bᴴ * L.pinvᴴ * L.pinv) * (L * D * R)).trace := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLDR, Matrix.mul_zero, trace_zero]
  have hdecomp : K = K₀ + D := (add_sub_cancel K₀ K).symm
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- Characterization of the unique minimum-norm bilinear Frobenius least-squares solution. -/
theorem minNorm_frobenius_bilinear_sub_iff_eq (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) (K₀ : Matrix p q 𝕜) :
    ((∀ K : Matrix p q 𝕜, ‖B - L * K₀ * R‖ ≤ ‖B - L * K * R‖) ∧
      ∀ K : Matrix p q 𝕜,
        (∀ K' : Matrix p q 𝕜, ‖B - L * K * R‖ ≤ ‖B - L * K' * R‖) → ‖K₀‖ ≤ ‖K‖) ↔
      K₀ = L.pinv * B * R.pinv := by
  refine ⟨fun ⟨hmin, hnorm⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmul := (isMin_frobenius_norm_bilinear_sub_iff L B R K₀).mp hmin
    have hpyth := frobenius_norm_sq_min_norm_bilinear hmul
    have hle := hnorm (L.pinv * B * R.pinv) (frobenius_norm_bilinear_sub_pinv_le L B R)
    have hsq_le : ‖K₀‖ ^ 2 ≤ ‖L.pinv * B * R.pinv‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have hdiff : ‖K₀ - L.pinv * B * R.pinv‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · subst h
    refine ⟨frobenius_norm_bilinear_sub_pinv_le L B R, fun K hK ↦ ?_⟩
    have hmul := (isMin_frobenius_norm_bilinear_sub_iff L B R K).mp hK
    have hpyth := frobenius_norm_sq_min_norm_bilinear hmul
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖K - L.pinv * B * R.pinv‖]

/-- **Unique minimum-norm bilinear Frobenius least-squares minimizer**: there is a unique
`K₀ : Matrix p q 𝕜` minimizing `K ↦ ‖B - L * K * R‖` that also has minimal Frobenius norm `‖K₀‖`
among all minimizers (namely `K₀ = L.pinv * B * R.pinv`). -/
theorem existsUnique_minNorm_frobenius_bilinear_sub (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (R : Matrix q n 𝕜) :
    ∃! K₀ : Matrix p q 𝕜,
      (∀ K : Matrix p q 𝕜, ‖B - L * K₀ * R‖ ≤ ‖B - L * K * R‖) ∧
      ∀ K : Matrix p q 𝕜,
        (∀ K' : Matrix p q 𝕜, ‖B - L * K * R‖ ≤ ‖B - L * K' * R‖) → ‖K₀‖ ≤ ‖K‖ :=
  ⟨L.pinv * B * R.pinv, (minNorm_frobenius_bilinear_sub_iff_eq L B R _).mpr rfl,
    fun K hK ↦ (minNorm_frobenius_bilinear_sub_iff_eq L B R K).mp hK⟩

/-- **Left Frobenius least-squares Pythagorean splitting** (`R = 1`):
`‖B - L * K‖ ^ 2 = ‖L * (K - L.pinv * B)‖ ^ 2 + ‖B - L * (L.pinv * B)‖ ^ 2`. -/
theorem frobenius_norm_sq_left_sub_eq (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (K : Matrix p n 𝕜) :
    ‖B - L * K‖ ^ 2 = ‖L * (K - L.pinv * B)‖ ^ 2 + ‖B - L * (L.pinv * B)‖ ^ 2 := by
  classical
  simpa only [pinv_one, Matrix.mul_one] using
    frobenius_norm_sq_bilinear_sub_eq L B (1 : Matrix n n 𝕜) K

/-- `L.pinv * B` minimizes `K ↦ ‖B - L * K‖ ^ 2`. -/
theorem isMin_frobenius_norm_sq_left_sub (L : Matrix m p 𝕜) (B : Matrix m n 𝕜)
    (K : Matrix p n 𝕜) :
    ‖B - L * (L.pinv * B)‖ ^ 2 ≤ ‖B - L * K‖ ^ 2 := by
  rw [frobenius_norm_sq_left_sub_eq L B K]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Unique minimum-norm left Frobenius least-squares minimizer (`K₀ = L.pinv * B`). -/
theorem existsUnique_minNorm_frobenius_left_sub (L : Matrix m p 𝕜) (B : Matrix m n 𝕜) :
    ∃! K₀ : Matrix p n 𝕜,
      (∀ K : Matrix p n 𝕜, ‖B - L * K₀‖ ≤ ‖B - L * K‖) ∧
      ∀ K : Matrix p n 𝕜,
        (∀ K' : Matrix p n 𝕜, ‖B - L * K‖ ≤ ‖B - L * K'‖) → ‖K₀‖ ≤ ‖K‖ := by
  classical
  simpa only [pinv_one, Matrix.mul_one] using
    existsUnique_minNorm_frobenius_bilinear_sub L B (1 : Matrix n n 𝕜)

/-- When `L` has full column rank (`Function.Injective L.mulVec`), every Frobenius least-squares
minimizer of `K ↦ ‖B - L * K‖` equals `(Lᴴ * L)⁻¹ * Lᴴ * B`. -/
theorem eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective [DecidableEq p]
    {L : Matrix m p 𝕜} {B : Matrix m n 𝕜} {K : Matrix p n 𝕜}
    (hL : Function.Injective L.mulVec)
    (hmin : ∀ K' : Matrix p n 𝕜, ‖B - L * K‖ ≤ ‖B - L * K'‖) :
    K = (Lᴴ * L)⁻¹ * Lᴴ * B := by
  have hle := hmin (L.pinv * B)
  have hsq_le : ‖B - L * K‖ ^ 2 ≤ ‖B - L * (L.pinv * B)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hzero : L * (K - L.pinv * B) = 0 := by
    have hsplit := frobenius_norm_sq_left_sub_eq L B K
    have hsq : ‖L * (K - L.pinv * B)‖ ^ 2 = 0 := by linarith [sq_nonneg ‖L * (K - L.pinv * B)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hunit : IsUnit (Lᴴ * L).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL)
  have hpinvL : L.pinv * L = 1 := by
    rw [pinv_eq_of_mulVec_injective hL, Matrix.mul_assoc, nonsing_inv_mul _ hunit]
  have hdiff : K - L.pinv * B = 0 := by
    calc K - L.pinv * B
        = (L.pinv * L) * (K - L.pinv * B) := by rw [hpinvL, Matrix.one_mul]
      _ = L.pinv * (L * (K - L.pinv * B)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  rw [sub_eq_zero.mp hdiff, pinv_eq_of_mulVec_injective hL]

/-- **Right Frobenius least-squares Pythagorean splitting** (`L = 1`):
`‖B - K * R‖ ^ 2 = ‖(K - B * R.pinv) * R‖ ^ 2 + ‖B - (B * R.pinv) * R‖ ^ 2`. -/
theorem frobenius_norm_sq_right_sub_eq (B : Matrix m n 𝕜) (R : Matrix q n 𝕜)
    (K : Matrix m q 𝕜) :
    ‖B - K * R‖ ^ 2 = ‖(K - B * R.pinv) * R‖ ^ 2 + ‖B - (B * R.pinv) * R‖ ^ 2 := by
  classical
  simpa only [pinv_one, Matrix.one_mul, Matrix.mul_one] using
    frobenius_norm_sq_bilinear_sub_eq (1 : Matrix m m 𝕜) B R K

/-- `B * R.pinv` minimizes `K ↦ ‖B - K * R‖ ^ 2`. -/
theorem isMin_frobenius_norm_sq_right_sub (B : Matrix m n 𝕜) (R : Matrix q n 𝕜)
    (K : Matrix m q 𝕜) :
    ‖B - (B * R.pinv) * R‖ ^ 2 ≤ ‖B - K * R‖ ^ 2 := by
  rw [frobenius_norm_sq_right_sub_eq B R K]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Unique minimum-norm right Frobenius least-squares minimizer (`K₀ = B * R.pinv`). -/
theorem existsUnique_minNorm_frobenius_right_sub (B : Matrix m n 𝕜) (R : Matrix q n 𝕜) :
    ∃! K₀ : Matrix m q 𝕜,
      (∀ K : Matrix m q 𝕜, ‖B - K₀ * R‖ ≤ ‖B - K * R‖) ∧
      ∀ K : Matrix m q 𝕜,
        (∀ K' : Matrix m q 𝕜, ‖B - K * R‖ ≤ ‖B - K' * R‖) → ‖K₀‖ ≤ ‖K‖ := by
  classical
  simpa only [pinv_one, Matrix.one_mul, Matrix.mul_one] using
    existsUnique_minNorm_frobenius_bilinear_sub (1 : Matrix m m 𝕜) B R

/-- When `R` has full row rank (`Function.Injective R.vecMul`), every Frobenius least-squares
minimizer of `K ↦ ‖B - K * R‖` equals `B * Rᴴ * (R * Rᴴ)⁻¹`. -/
theorem eq_of_isMin_frobenius_norm_right_sub_of_vecMul_injective [DecidableEq q]
    {B : Matrix m n 𝕜} {R : Matrix q n 𝕜} {K : Matrix m q 𝕜}
    (hR : Function.Injective R.vecMul)
    (hmin : ∀ K' : Matrix m q 𝕜, ‖B - K * R‖ ≤ ‖B - K' * R‖) :
    K = B * Rᴴ * (R * Rᴴ)⁻¹ := by
  have hle := hmin (B * R.pinv)
  have hsq_le : ‖B - K * R‖ ^ 2 ≤ ‖B - (B * R.pinv) * R‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hzero : (K - B * R.pinv) * R = 0 := by
    have hsplit := frobenius_norm_sq_right_sub_eq B R K
    have hsq : ‖(K - B * R.pinv) * R‖ ^ 2 = 0 := by linarith [sq_nonneg ‖(K - B * R.pinv) * R‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hunit : IsUnit (R * Rᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mpr hR)
  have hRpinv : R * R.pinv = 1 := by
    rw [pinv_eq_of_vecMul_injective hR, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit]
  have hdiff : K - B * R.pinv = 0 := by
    calc K - B * R.pinv
        = (K - B * R.pinv) * (R * R.pinv) := by rw [hRpinv, Matrix.mul_one]
      _ = ((K - B * R.pinv) * R) * R.pinv := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.zero_mul]
  rw [sub_eq_zero.mp hdiff, pinv_eq_of_vecMul_injective hR, ← Matrix.mul_assoc]

end BilinearFrobeniusLeastSquares

/-! ### 3. Block Frobenius Identities & Projector Monotonicity -/

section BlockFrobenius

private lemma frobenius_norm_sq_eq_sum {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- Squared Frobenius norm of a row-partitioned matrix `fromRows A₁ A₂`. -/
theorem frobenius_norm_sq_fromRows {α m₁ m₂ n : Type*} [SeminormedAddCommGroup α]
    [Fintype m₁] [Fintype m₂] [Fintype n] (A₁ : Matrix m₁ n α) (A₂ : Matrix m₂ n α) :
    ‖fromRows A₁ A₂‖ ^ 2 = ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_sum_type]
  rfl

/-- Squared Frobenius norm of a column-partitioned matrix `fromCols B₁ B₂`. -/
theorem frobenius_norm_sq_fromCols {α m n₁ n₂ : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n₁] [Fintype n₂] (B₁ : Matrix m n₁ α) (B₂ : Matrix m n₂ α) :
    ‖fromCols B₁ B₂‖ ^ 2 = ‖B₁‖ ^ 2 + ‖B₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- Squared Frobenius norm of a `2 × 2` block matrix `fromBlocks B₁₁ B₁₂ B₂₁ B₂₂`. -/
theorem frobenius_norm_sq_fromBlocks {α m₁ m₂ n₁ n₂ : Type*} [SeminormedAddCommGroup α]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (B₁₁ : Matrix m₁ n₁ α) (B₁₂ : Matrix m₁ n₂ α)
    (B₂₁ : Matrix m₂ n₁ α) (B₂₂ : Matrix m₂ n₂ α) :
    ‖fromBlocks B₁₁ B₁₂ B₂₁ B₂₂‖ ^ 2 =
      ‖B₁₁‖ ^ 2 + ‖B₁₂‖ ^ 2 + ‖B₂₁‖ ^ 2 + ‖B₂₂‖ ^ 2 := by
  rw [← fromRows_fromCols_eq_fromBlocks, frobenius_norm_sq_fromRows, frobenius_norm_sq_fromCols,
    frobenius_norm_sq_fromCols]
  ring

end BlockFrobenius

section UnitarySplittingAndProjectorMonotonicity

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma frobenius_norm_sq_coe_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) :
    ((‖M‖ : 𝕜) ^ 2) = (Mᴴ * M).trace := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]

/-- If `fromCols Q₁ Q₂` is unitary, then `Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1`. -/
theorem add_conjTranspose_eq_one_of_fromCols_mem_unitaryGroup {r₁ r₂ : Type*}
    [Fintype r₁] [Fintype r₂] [DecidableEq r₁] [DecidableEq r₂]
    {Q₁ : Matrix (r₁ ⊕ r₂) r₁ 𝕜} {Q₂ : Matrix (r₁ ⊕ r₂) r₂ 𝕜}
    (hU : fromCols Q₁ Q₂ ∈ unitaryGroup (r₁ ⊕ r₂) 𝕜) :
    Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1 := by
  have hmul : fromCols Q₁ Q₂ * (fromCols Q₁ Q₂)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rwa [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows] at hmul

/-- Left orthogonal subspace splitting of the squared Frobenius norm: whenever
`Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1`, `‖M‖ ^ 2 = ‖Q₁ᴴ * M‖ ^ 2 + ‖Q₂ᴴ * M‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_conjTranspose_fromCols_mul {m n r₁ r₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype r₁] [Fintype r₂]
    {Q₁ : Matrix m r₁ 𝕜} {Q₂ : Matrix m r₂ 𝕜}
    (hQ : Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1) (M : Matrix m n 𝕜) :
    ‖M‖ ^ 2 = ‖Q₁ᴴ * M‖ ^ 2 + ‖Q₂ᴴ * M‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  push_cast
  rw [frobenius_norm_sq_coe_eq_trace, frobenius_norm_sq_coe_eq_trace,
    frobenius_norm_sq_coe_eq_trace]
  calc (Mᴴ * M).trace
      = (Mᴴ * (Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ) * M).trace := by rw [hQ, Matrix.mul_one]
    _ = ((Q₁ᴴ * M)ᴴ * (Q₁ᴴ * M) + (Q₂ᴴ * M)ᴴ * (Q₂ᴴ * M)).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((Q₁ᴴ * M)ᴴ * (Q₁ᴴ * M)).trace + ((Q₂ᴴ * M)ᴴ * (Q₂ᴴ * M)).trace := trace_add _ _

/-- Right orthogonal subspace splitting of the squared Frobenius norm: whenever
`Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1`, `‖M‖ ^ 2 = ‖M * Q₁‖ ^ 2 + ‖M * Q₂‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_mul_fromCols {m n r₁ r₂ : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r₁] [Fintype r₂]
    {Q₁ : Matrix n r₁ 𝕜} {Q₂ : Matrix n r₂ 𝕜}
    (hQ : Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ = 1) (M : Matrix m n 𝕜) :
    ‖M‖ ^ 2 = ‖M * Q₁‖ ^ 2 + ‖M * Q₂‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  push_cast
  rw [frobenius_norm_sq_coe_eq_trace, frobenius_norm_sq_coe_eq_trace,
    frobenius_norm_sq_coe_eq_trace, Matrix.trace_mul_comm Mᴴ M,
    Matrix.trace_mul_comm (M * Q₁)ᴴ (M * Q₁), Matrix.trace_mul_comm (M * Q₂)ᴴ (M * Q₂)]
  calc (M * Mᴴ).trace
      = (M * (Q₁ * Q₁ᴴ + Q₂ * Q₂ᴴ) * Mᴴ).trace := by rw [hQ, Matrix.mul_one]
    _ = ((M * Q₁) * (M * Q₁)ᴴ + (M * Q₂) * (M * Q₂)ᴴ).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = ((M * Q₁) * (M * Q₁)ᴴ).trace + ((M * Q₂) * (M * Q₂)ᴴ).trace := trace_add _ _

/-- Unitary left block Frobenius splitting: when `fromCols Q₁ Q₂ ∈ unitaryGroup (r₁ ⊕ r₂) 𝕜`,
`‖M‖ ^ 2 = ‖Q₁ᴴ * M‖ ^ 2 + ‖Q₂ᴴ * M‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_conjTranspose_fromCols_mul_of_mem_unitaryGroup {n r₁ r₂ : Type*}
    [Fintype n] [Fintype r₁] [Fintype r₂] [DecidableEq r₁] [DecidableEq r₂]
    {Q₁ : Matrix (r₁ ⊕ r₂) r₁ 𝕜} {Q₂ : Matrix (r₁ ⊕ r₂) r₂ 𝕜}
    (hU : fromCols Q₁ Q₂ ∈ unitaryGroup (r₁ ⊕ r₂) 𝕜) (M : Matrix (r₁ ⊕ r₂) n 𝕜) :
    ‖M‖ ^ 2 = ‖Q₁ᴴ * M‖ ^ 2 + ‖Q₂ᴴ * M‖ ^ 2 :=
  frobenius_norm_sq_eq_conjTranspose_fromCols_mul
    (add_conjTranspose_eq_one_of_fromCols_mem_unitaryGroup hU) M

/-- Unitary right block Frobenius splitting: when `fromCols Q₁ Q₂ ∈ unitaryGroup (r₁ ⊕ r₂) 𝕜`,
`‖M‖ ^ 2 = ‖M * Q₁‖ ^ 2 + ‖M * Q₂‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_mul_fromCols_of_mem_unitaryGroup {m r₁ r₂ : Type*}
    [Fintype m] [Fintype r₁] [Fintype r₂] [DecidableEq r₁] [DecidableEq r₂]
    {Q₁ : Matrix (r₁ ⊕ r₂) r₁ 𝕜} {Q₂ : Matrix (r₁ ⊕ r₂) r₂ 𝕜}
    (hU : fromCols Q₁ Q₂ ∈ unitaryGroup (r₁ ⊕ r₂) 𝕜) (M : Matrix m (r₁ ⊕ r₂) 𝕜) :
    ‖M‖ ^ 2 = ‖M * Q₁‖ ^ 2 + ‖M * Q₂‖ ^ 2 :=
  frobenius_norm_sq_eq_mul_fromCols
    (add_conjTranspose_eq_one_of_fromCols_mem_unitaryGroup hU) M

/-- **Pythagorean projector splitting under range inclusion**: if
`LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin`, then
`‖(1 - Φ₂ * Φ₂.pinv) * X‖ ^ 2 + ‖(Φ₂ * Φ₂.pinv - Φ₁ * Φ₁.pinv) * X‖ ^ 2 =
  ‖(1 - Φ₁ * Φ₁.pinv) * X‖ ^ 2`. -/
theorem frobenius_norm_sq_orthProj_sub_of_range_le {m n₁ n₂ k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n₁] [Fintype n₂] [Fintype k]
    {Φ₁ : Matrix m n₁ 𝕜} {Φ₂ : Matrix m n₂ 𝕜}
    (hrange : LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin) (X : Matrix m k 𝕜) :
    ‖(1 - Φ₂ * Φ₂.pinv) * X‖ ^ 2 + ‖(Φ₂ * Φ₂.pinv - Φ₁ * Φ₁.pinv) * X‖ ^ 2 =
      ‖(1 - Φ₁ * Φ₁.pinv) * X‖ ^ 2 := by
  let P₁ : Matrix m m 𝕜 := Φ₁ * Φ₁.pinv
  let P₂ : Matrix m m 𝕜 := Φ₂ * Φ₂.pinv
  have hP₂P₁ : P₂ * P₁ = P₁ := by
    calc P₂ * P₁
        = (Φ₂ * Φ₂.pinv * Φ₁) * Φ₁.pinv := by simp only [P₁, P₂, Matrix.mul_assoc]
      _ = Φ₁ * Φ₁.pinv := by rw [mul_pinv_mul_eq_self_of_range_le hrange]
  have hP₂sq : P₂ * P₂ = P₂ := by
    calc P₂ * P₂
        = (Φ₂ * Φ₂.pinv * Φ₂) * Φ₂.pinv := by simp only [P₂, Matrix.mul_assoc]
      _ = Φ₂ * Φ₂.pinv := by rw [mul_pinv_mul_self]
  have hP₂H : P₂ᴴ = P₂ := (isHermitian_mul_pinv Φ₂).eq
  have horth_mat : (1 - P₂)ᴴ * (P₂ - P₁) = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, hP₂H, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, hP₂sq, hP₂P₁, sub_sub_sub_cancel_left, sub_self]
  have horth : ⟪(1 - P₂) * X, (P₂ - P₁) * X⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 - P₂)ᴴ, horth_mat, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  have hdecomp : (1 - P₁) * X = (1 - P₂) * X + (P₂ - P₁) * X := by
    rw [← Matrix.add_mul]
    congr 1
    abel
  rw [hdecomp, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- **Monotonicity of orthogonal-complement reconstruction error under range inclusion**: if
`LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin`, then
`‖(1 - Φ₂ * Φ₂.pinv) * X‖ ≤ ‖(1 - Φ₁ * Φ₁.pinv) * X‖`. -/
theorem frobenius_norm_orthProj_sub_le_of_range_le {m n₁ n₂ k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n₁] [Fintype n₂] [Fintype k]
    {Φ₁ : Matrix m n₁ 𝕜} {Φ₂ : Matrix m n₂ 𝕜}
    (hrange : LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin) (X : Matrix m k 𝕜) :
    ‖(1 - Φ₂ * Φ₂.pinv) * X‖ ≤ ‖(1 - Φ₁ * Φ₁.pinv) * X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobenius_norm_sq_orthProj_sub_of_range_le hrange X]
  exact le_add_of_nonneg_right (sq_nonneg _)

end UnitarySplittingAndProjectorMonotonicity

/-! ### 4. Nontrivial Complex `Fin 2` / `Fin 3` Witnesses -/

section ComplexWitnesses

/-- Rank-deficient complex bilinear Frobenius least-squares witness on `Matrix (Fin 2) (Fin 2) ℂ`:
there exist rank-deficient `L`, `R` and inconsistent target `B` admitting two distinct
Frobenius minimizers `K₀ = L.pinv * B * R.pinv` and `K₁` with nonzero optimal residual and
strict minimum-norm separation `‖K₀‖ < ‖K₁‖`. -/
theorem exists_rankDeficient_bilinear_frobenius_leastSquares_witness :
    ∃ (L B R K₀ K₁ : Matrix (Fin 2) (Fin 2) ℂ),
      K₀ = L.pinv * B * R.pinv ∧
      K₀ ≠ K₁ ∧
      (∀ K, ‖B - L * K₀ * R‖ ≤ ‖B - L * K * R‖) ∧
      (∀ K, ‖B - L * K₁ * R‖ ≤ ‖B - L * K * R‖) ∧
      ‖B - L * K₀ * R‖ ≠ 0 ∧
      ‖K₀‖ < ‖K₁‖ := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![-Complex.I, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![Complex.I, 0]]
  let Lp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 / 2 : ℂ), 0], ![-Complex.I / 2, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-Complex.I, 0], ![1, 0]]
  have hLpinv : L.pinv = Lp := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        exact Complex.ext
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
    · ext i j; fin_cases i <;> fin_cases j <;>
        exact Complex.ext
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
    · rw [IsHermitian]
      ext i j; fin_cases i <;> fin_cases j <;>
        exact Complex.ext
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
    · rw [IsHermitian]
      ext i j; fin_cases i <;> fin_cases j <;>
        exact Complex.ext
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
          (by norm_num [L, Lp, Matrix.mul_apply, Fin.sum_univ_two])
  have hR_eq : R = Lᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, L]
  have hRpinv : R.pinv = Lpᴴ := by
    rw [hR_eq, pinv_conjTranspose, hLpinv]
  let K₀ : Matrix (Fin 2) (Fin 2) ℂ := L.pinv * B * R.pinv
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := K₀ + D
  have hK₀_ne : K₀ ≠ K₁ := fun h ↦ by
    have hD0 : D = 0 := by simpa [K₁] using (sub_eq_zero.mpr h).symm
    have h10 : D 1 0 = 0 := congrFun (congrFun hD0 1) 0
    simp [D] at h10
  have hLD : L * D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, D, Matrix.mul_apply, Fin.sum_univ_two]
  have hK₁_mul : L * K₁ * R = L * K₀ * R := by
    simp only [K₁, Matrix.mul_add, hLD, add_zero]
  have hres0 : (B - L * K₀ * R) 0 1 ≠ 0 := by
    dsimp only [K₀]
    rw [hLpinv, hRpinv]
    simp [L, Lp, R, B]
  have hres_norm : ‖B - L * K₀ * R‖ ≠ 0 := fun h ↦
    hres0 (norm_eq_zero.mp (le_antisymm (h ▸ norm_apply_le_frobenius_norm _ 0 1) (norm_nonneg _)))
  have hD_norm : ‖D‖ ≠ 0 := fun h ↦ by
    have h10 : ‖D 1 0‖ ≤ 0 := h ▸ norm_apply_le_frobenius_norm D 1 0
    have h10' : (1 : ℝ) ≤ 0 := by simpa [D] using h10
    linarith
  have hlt : ‖K₀‖ < ‖K₁‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hpyth := frobenius_norm_sq_min_norm_bilinear hK₁_mul
    have hD_pos : 0 < ‖K₁ - K₀‖ ^ 2 := by
      simpa [K₁] using sq_pos_of_ne_zero hD_norm
    linarith
  refine ⟨L, B, R, K₀, K₁, rfl, hK₀_ne, frobenius_norm_bilinear_sub_pinv_le L B R,
    fun K ↦ ?_, hres_norm, hlt⟩
  rw [hK₁_mul]
  exact frobenius_norm_bilinear_sub_pinv_le L B R K

/-- Full-column-rank complex least-squares witness on `Matrix (Fin 3) (Fin 2) ℂ`:
there exist full-column-rank `L` and inconsistent target `B` such that `L.pinv = (Lᴴ * L)⁻¹ * Lᴴ`,
`(Lᴴ * L)⁻¹ * Lᴴ * B` is the unique Frobenius least-squares minimizer of `K ↦ ‖B - L * K‖`, and
the optimal residual is nonzero. -/
theorem exists_fullColRank_left_frobenius_leastSquares_witness :
    ∃ (L : Matrix (Fin 3) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 2) ℂ),
      Function.Injective L.mulVec ∧
      L.pinv = (Lᴴ * L)⁻¹ * Lᴴ ∧
      B - L * ((Lᴴ * L)⁻¹ * Lᴴ * B) ≠ 0 ∧
      ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (∀ K' : Matrix (Fin 2) (Fin 2) ℂ, ‖B - L * K‖ ≤ ‖B - L * K'‖) ↔
          K = (Lᴴ * L)⁻¹ * Lᴴ * B := by
  let L : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![Complex.I, 1], ![0, Complex.I]]
  let B : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, Complex.I], ![1, 1]]
  have hL_inj : Function.Injective L.mulVec := by
    intro v w hvw
    ext i
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0 h1
    fin_cases i
    · exact h0
    · rw [h0] at h1
      exact add_left_cancel h1
  have hLpinv : L.pinv = (Lᴴ * L)⁻¹ * Lᴴ := pinv_eq_of_mulVec_injective hL_inj
  have hres : B - L * ((Lᴴ * L)⁻¹ * Lᴴ * B) ≠ 0 := by
    intro h0
    let K : Matrix (Fin 2) (Fin 2) ℂ := (Lᴴ * L)⁻¹ * Lᴴ * B
    have hLK : L * K = B := (sub_eq_zero.mp h0).symm
    have h01 : K 0 1 = 0 := by
      simpa [L, B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hLK 0) 1
    have h11 : Complex.I * K 0 1 + K 1 1 = Complex.I := by
      simpa [L, B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hLK 1) 1
    have h21 : Complex.I * K 1 1 = 1 := by
      simpa [L, B, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hLK 2) 1
    have hK11 : K 1 1 = Complex.I := by
      rw [h01, mul_zero, zero_add] at h11
      exact h11
    rw [hK11, Complex.I_mul_I] at h21
    norm_num at h21
  refine ⟨L, B, hL_inj, hLpinv, hres, fun K ↦ ⟨fun hmin ↦ ?_, fun hK K' ↦ ?_⟩⟩
  · exact eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective hL_inj hmin
  · rw [hK, ← hLpinv]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (isMin_frobenius_norm_sq_left_sub L B K')

end ComplexWitnesses

end Papers.arxiv_2002_10637
