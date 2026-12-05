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

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.Statistics.Whitening.Procedures
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Appendix Matrix, Least-Squares, Schur Complement, and QCQP Lemmas

Formalization of the matrix identities and optimization lemmas in the Appendix and Section 4 of
Katewa, Anguluri, and Pasqualetti (`arXiv:2006.13416v1`):

- **Moore–Penrose & Gram identities**: `(Aᵀ * A).pinv = A.pinv * A.pinvᵀ`, normal-equation
  absorption identities, invariance of the row-space projector `(Hᵀ * Σ⁻¹ * H).pinv * (Hᵀ * Σ⁻¹ * H)
  = H.pinv * H` for positive-definite `Σ`, and Hartwig's Loewner inequality
  `A * B.pinv * A ≤ A` for `0 ≤ A ≤ B` (`[REH:78, Lemma 1]`).
- **Weighted least squares (Lemma A.1)**: quadratic objective `wlsObj H Σ y x`, affine family of
  global minimizers `x* = H̃⁺ Hᵀ Σ⁻¹ y + (I - H̃⁺ H̃) d`, and optimal cost
  `yᵀ (Σ⁻¹ - Σ⁻¹ H H̃⁺ Hᵀ Σ⁻¹) y`.
- **Block-inverse Schur complement bound (Lemma A.2)**:
  `fromBlocks (A + M)⁻¹ 0 0 0 ≤ (fromBlocks A B Bᵀ D)⁻¹` for positive-definite `fromBlocks A B Bᵀ D`
  and positive-semidefinite `M`, via congruence monotonicity (`PosSemidef.conj_mul_le`).
- **Precision-matrix sandwich inequality (Lemma A.3)**:
  `S * (Sᵀ * Σ * S + Σa)⁻¹ * Sᵀ ≤ Σ⁻¹` for positive-definite `Σ`, positive-semidefinite `Σa`, and
  full-column-rank `S`.
- **Quadratically constrained quadratic program (Lemma A.4)**: sharp generalized-eigenvalue
  bounds and attainment when `M₂ > 0`, subspace repair on `range M₂` when `M₂ ≥ 0` with
  `ker M₂ ≤ ker M₁`, and explicit `2 × 2` counterexamples showing unboundedness and continuum
  generalized spectra when `M₂` is singular without kernel compatibility.
- **Full-row-rank weighted Gram pseudoinverse (Lemma A.5)**:
  `(Hᵀ * Σ⁻¹ * H).pinv = H.pinv * Σ * H.pinvᵀ` for positive-definite `Σ` and full-row-rank `H`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix
open scoped MatrixOrder

/-! ### 1. Moore–Penrose Pseudoinverse, Gram, and Loewner Helpers -/

section MoorePenroseGram

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma isUnit_of_mul_transpose_isUnit [DecidableEq m] {R : Matrix m m ℝ}
    (h : IsUnit (R * Rᵀ)) : IsUnit R := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  rw [det_mul] at h
  exact isUnit_of_mul_isUnit_left h

private lemma transpose_mul_self_mul_pinv (A : Matrix m n ℝ) :
    Aᵀ * A * A.pinv = Aᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mul_pinv A

private lemma transpose_mul_self_mul_pinv_mul_transpose (A : Matrix m n ℝ) :
    (Aᵀ * A) * (A.pinv * A.pinvᵀ) = A.pinv * A := by
  calc (Aᵀ * A) * (A.pinv * A.pinvᵀ)
      = (Aᵀ * A * A.pinv) * A.pinvᵀ := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * A.pinvᵀ := by rw [transpose_mul_self_mul_pinv]
    _ = (A.pinv * A)ᵀ := (transpose_mul A.pinv A).symm
    _ = A.pinv * A := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            (isHermitian_pinv_mul A).eq

private lemma pinv_mul_transpose_mul_transpose_mul_self (A : Matrix m n ℝ) :
    (A.pinv * A.pinvᵀ) * (Aᵀ * A) = A.pinv * A := by
  have h := congrArg Matrix.transpose (transpose_mul_self_mul_pinv_mul_transpose A)
  have hsym : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  simpa only [transpose_mul, transpose_transpose, hsym, Matrix.mul_assoc] using h

/-- For any real matrix `A : Matrix m n ℝ`, `(Aᵀ * A).pinv = A.pinv * A.pinvᵀ`. -/
theorem pinv_transpose_mul_self (A : Matrix m n ℝ) :
    (Aᵀ * A).pinv = A.pinv * A.pinvᵀ := by
  refine (IsMoorePenroseInverse.eq_pinv (A := Aᵀ * A) (G := A.pinv * A.pinvᵀ) ?_).symm
  have hL : (Aᵀ * A) * (A.pinv * A.pinvᵀ) = A.pinv * A :=
    transpose_mul_self_mul_pinv_mul_transpose A
  have hR : (A.pinv * A.pinvᵀ) * (Aᵀ * A) = A.pinv * A :=
    pinv_mul_transpose_mul_transpose_mul_self A
  have hHerm : (A.pinv * A).IsHermitian := isHermitian_pinv_mul A
  have hsym : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hHerm.eq
  refine ⟨?_, ?_, hL.symm ▸ hHerm, hR.symm ▸ hHerm⟩
  · calc (Aᵀ * A) * (A.pinv * A.pinvᵀ) * (Aᵀ * A)
        = (A.pinv * A) * (Aᵀ * A) := by rw [hL]
      _ = ((A.pinv * A)ᵀ * Aᵀ) * A := by
            rw [hsym]
            simp only [Matrix.mul_assoc]
      _ = (A * (A.pinv * A))ᵀ * A := by
            conv_rhs => rw [transpose_mul]
      _ = (A * A.pinv * A)ᵀ * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [mul_pinv_mul_self]
  · calc (A.pinv * A.pinvᵀ) * (Aᵀ * A) * (A.pinv * A.pinvᵀ)
        = (A.pinv * A) * (A.pinv * A.pinvᵀ) := by rw [hR]
      _ = (A.pinv * A * A.pinv) * A.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = A.pinv * A.pinvᵀ := by rw [pinv_mul_self_mul_pinv]

/-- Row-space projector identity `(Aᵀ * A).pinv * (Aᵀ * A) = A.pinv * A`. -/
theorem pinv_transpose_mul_self_mul_self (A : Matrix m n ℝ) :
    (Aᵀ * A).pinv * (Aᵀ * A) = A.pinv * A := by
  rw [pinv_transpose_mul_self, pinv_mul_transpose_mul_transpose_mul_self]

/-- Symmetric Gram projector identity `(Aᵀ * A) * (Aᵀ * A).pinv = A.pinv * A`. -/
theorem transpose_mul_self_mul_pinv_transpose_mul_self (A : Matrix m n ℝ) :
    (Aᵀ * A) * (Aᵀ * A).pinv = A.pinv * A := by
  rw [pinv_transpose_mul_self, transpose_mul_self_mul_pinv_mul_transpose]

/-- Right normal-equation identity `(Aᵀ * A) * (Aᵀ * A).pinv * Aᵀ = Aᵀ`. -/
theorem mul_pinv_mul_transpose_self_eq (A : Matrix m n ℝ) :
    (Aᵀ * A) * (Aᵀ * A).pinv * Aᵀ = Aᵀ := by
  have hsym : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  calc (Aᵀ * A) * (Aᵀ * A).pinv * Aᵀ
      = (A.pinv * A) * Aᵀ := by rw [transpose_mul_self_mul_pinv_transpose_mul_self]
    _ = (A.pinv * A)ᵀ * Aᵀ := by rw [hsym]
    _ = (A * (A.pinv * A))ᵀ := (transpose_mul A (A.pinv * A)).symm
    _ = (A * A.pinv * A)ᵀ := by rw [Matrix.mul_assoc]
    _ = Aᵀ := by rw [mul_pinv_mul_self]

private lemma pinv_mul_self_eq_of_isUnit_mul [DecidableEq m] {U : Matrix m m ℝ}
    (hU : IsUnit U) (H : Matrix m n ℝ) :
    (U * H).pinv * (U * H) = H.pinv * H := by
  obtain ⟨u, rfl⟩ := hU
  set B : Matrix m n ℝ := (u : Matrix m m ℝ) * H
  have hHB : H * (B.pinv * B) = H := by
    calc H * (B.pinv * B)
        = ((↑u⁻¹ : Matrix m m ℝ) * B) * (B.pinv * B) := by
            simp [B, ← Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix m m ℝ) * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix m m ℝ) * B := by rw [mul_pinv_mul_self]
      _ = H := by simp [B, ← Matrix.mul_assoc]
  have hBH : B * (H.pinv * H) = B := by
    calc B * (H.pinv * H)
        = (u : Matrix m m ℝ) * (H * H.pinv * H) := by simp only [B, Matrix.mul_assoc]
      _ = B := by rw [mul_pinv_mul_self]
  have h1 : (H.pinv * H) * (B.pinv * B) = H.pinv * H := by
    rw [Matrix.mul_assoc, hHB]
  have h2 : (B.pinv * B) * (H.pinv * H) = B.pinv * B := by
    rw [Matrix.mul_assoc, hBH]
  have hsymH : (H.pinv * H)ᵀ = H.pinv * H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H).eq
  have hsymB : (B.pinv * B)ᵀ = B.pinv * B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul B).eq
  have h1t := congrArg Matrix.transpose h1
  rw [transpose_mul, hsymH, hsymB] at h1t
  exact h2.symm.trans h1t

private lemma posDefInvSqrt_mul_self_eq_inv [DecidableEq m]
    {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) :
    posDefInvSqrt Sigma * posDefInvSqrt Sigma = Sigma⁻¹ := by
  let W : Matrix m m ℝ := posDefInvSqrt Sigma
  let C : Matrix m m ℝ := covSqrt Sigma
  have hCW : C * W = 1 := hSigma.covSqrt_mul_posDefInvSqrt
  have hWC : W * C = 1 := hSigma.posDefInvSqrt_mul_covSqrt
  have hCC : C * C = Sigma := hSigma.posSemidef.covSqrt_mul_self
  have hWWSigma : (W * W) * Sigma = 1 := by
    calc (W * W) * Sigma = (W * W) * (C * C) := by rw [hCC]
      _ = W * ((W * C) * C) := by
            rw [Matrix.mul_assoc W W (C * C), ← Matrix.mul_assoc W C C]
      _ = W * C := by
            conv_lhs => rw [hWC, Matrix.one_mul]
      _ = 1 := hWC
  have hSigmaDet : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  calc W * W = (W * W) * (Sigma * Sigma⁻¹) := by
            rw [Sigma.mul_nonsing_inv hSigmaDet, Matrix.mul_one]
    _ = ((W * W) * Sigma) * Sigma⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Sigma⁻¹ := by rw [hWWSigma, Matrix.one_mul]

/-- Row-space projector, null-space, and normal-equation identities for the weighted Gram matrix
`H̃ = Hᵀ * Σ⁻¹ * H` when `Σ : Matrix m m ℝ` is positive definite. -/
theorem pinv_mul_self_of_posDef_gram [DecidableEq m] [DecidableEq n]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    Htilde.pinv * Htilde = H.pinv * H ∧
      H * (1 - Htilde.pinv * Htilde) = 0 ∧
      Htilde * Htilde.pinv * Hᵀ * Sigma⁻¹ = Hᵀ * Sigma⁻¹ ∧
      LinearMap.ker Htilde.mulVecLin = LinearMap.ker H.mulVecLin := by
  intro Htilde
  let R : Matrix m m ℝ := posDefInvSqrt Sigma
  have hRsymm : Rᵀ = R := hSigma.isSymm_posDefInvSqrt.eq
  have hRR : R * Rᵀ = Sigma⁻¹ := by
    rw [hRsymm]
    exact posDefInvSqrt_mul_self_eq_inv hSigma
  have hRunit : IsUnit R := isUnit_of_mul_transpose_isUnit (hRR ▸ hSigma.inv.isUnit)
  have hRtunit : IsUnit Rᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hRunit
  let B : Matrix m n ℝ := Rᵀ * H
  have hHtildeB : Htilde = Bᵀ * B := by
    calc Htilde = Hᵀ * (R * Rᵀ) * H := by simp only [Htilde, hRR]
      _ = (Rᵀ * H)ᵀ * (Rᵀ * H) := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hproj : Htilde.pinv * Htilde = H.pinv * H := by
    rw [hHtildeB, pinv_transpose_mul_self_mul_self, pinv_mul_self_eq_of_isUnit_mul hRtunit H]
  have hHzero : H * (1 - Htilde.pinv * Htilde) = 0 := by
    rw [hproj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
  have hHtildeSym : Htilde.IsSymm := by
    rw [hHtildeB]
    have hHermB : (Bᵀ * B).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self B
    exact hHermB.isSymm
  have hHtildePinvComm : Htilde * Htilde.pinv = Htilde.pinv * Htilde := by
    have h1 : (Htilde * Htilde.pinv)ᵀ = Htilde * Htilde.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv Htilde).eq
    have h2 : Htilde.pinvᵀ = Htilde.pinv := by
      refine IsMoorePenroseInverse.eq_pinv (A := Htilde) (G := Htilde.pinvᵀ) ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hmp := congrArg Matrix.transpose (mul_pinv_mul_self Htilde)
        simpa only [transpose_mul, hHtildeSym.eq, Matrix.mul_assoc] using hmp
      · have hmp := congrArg Matrix.transpose (pinv_mul_self_mul_pinv Htilde)
        simpa only [transpose_mul, hHtildeSym.eq, Matrix.mul_assoc] using hmp
      · have hmp := congrArg Matrix.transpose (isHermitian_pinv_mul Htilde).eq
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hHtildeSym.eq] at hmp
        rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact hmp
      · have hmp := congrArg Matrix.transpose (isHermitian_mul_pinv Htilde).eq
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hHtildeSym.eq] at hmp
        rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact hmp
    rw [← h1, transpose_mul, h2, hHtildeSym.eq]
  have hnorm : Htilde * Htilde.pinv * Hᵀ * Sigma⁻¹ = Hᵀ * Sigma⁻¹ := by
    have h1 : H * (H.pinv * H) = H := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    have h2 : (H * (H.pinv * H))ᵀ = Hᵀ := congrArg Matrix.transpose h1
    have hsymH : (H.pinv * H)ᵀ = H.pinv * H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H).eq
    rw [transpose_mul, hsymH] at h2
    calc Htilde * Htilde.pinv * Hᵀ * Sigma⁻¹
        = (Htilde.pinv * Htilde) * Hᵀ * Sigma⁻¹ := by rw [hHtildePinvComm]
      _ = ((H.pinv * H) * Hᵀ) * Sigma⁻¹ := by rw [hproj]
      _ = Hᵀ * Sigma⁻¹ := by rw [h2]
  have hker : LinearMap.ker Htilde.mulVecLin = LinearMap.ker H.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hHproj : H * (Htilde.pinv * Htilde) = H := by
        rw [hproj, ← Matrix.mul_assoc, mul_pinv_mul_self]
      calc H *ᵥ x = (H * (Htilde.pinv * Htilde)) *ᵥ x := by rw [hHproj]
        _ = (H * Htilde.pinv) *ᵥ (Htilde *ᵥ x) := by rw [← Matrix.mul_assoc, ← mulVec_mulVec]
        _ = 0 := by rw [hx, mulVec_zero]
    · calc Htilde *ᵥ x = (Hᵀ * Sigma⁻¹) *ᵥ (H *ᵥ x) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hx, mulVec_zero]
  exact ⟨hproj, hHzero, hnorm, hker⟩

end MoorePenroseGram

section LoewnerHelpers

variable {n : Type*} [Fintype n]

/-- Congruence monotonicity in the Loewner order: if `A ≤ B`, then `Pᵀ * A * P ≤ Pᵀ * B * P`. -/
theorem PosSemidef.mul_conj_le {m : Type*} [Finite m]
    {A B : Matrix n n ℝ} (hAB : A ≤ B) (P : Matrix n m ℝ) :
    Pᵀ * A * P ≤ Pᵀ * B * P := by
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Pᵀ * B * P - Pᵀ * A * P = Pᵀ * (B - A) * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hAB.conjTranspose_mul_mul_same P

/-- Right-transposed congruence monotonicity: if `A ≤ B`, then `P * A * Pᵀ ≤ P * B * Pᵀ`. -/
theorem PosSemidef.conj_mul_le {m : Type*} [Finite m]
    {A B : Matrix n n ℝ} (hAB : A ≤ B) (P : Matrix m n ℝ) :
    P * A * Pᵀ ≤ P * B * Pᵀ := by
  simpa only [transpose_transpose] using PosSemidef.mul_conj_le hAB Pᵀ

/-- **Hartwig's Loewner pseudoinverse inequality (`[REH:78, Lemma 1]`, `main.tex:1085`)**:
if `A` is positive semidefinite and `A ≤ B`, then `A * B.pinv * A ≤ A`. -/
theorem hartwig_pinv_le {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) :
    A * B.pinv * A ≤ A := by
  classical
  have hBsubA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBsubA
  have hAA : (fromBlocks A A Aᵀ A).PosSemidef := by
    rw [hA.fromBlocks_transpose_iff_pinv₂₂ A A]
    have hA_symm : Aᵀ = A := hA.isHermitian.eq
    refine ⟨?_, ?_⟩
    · rw [hA_symm, Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
    · rw [hA_symm, mul_pinv_mul_self, sub_self]
      exact PosSemidef.zero
  have h0BA : (fromBlocks (0 : Matrix n n ℝ) 0 0 (B - A)).PosSemidef :=
    PosSemidef.fromBlocks_diagonal_iff.mpr ⟨PosSemidef.zero, hBsubA⟩
  have hsum : fromBlocks A A Aᵀ A + fromBlocks 0 0 0 (B - A) = fromBlocks A A Aᵀ B := by
    rw [fromBlocks_add]
    simp only [add_zero, add_sub_cancel]
  have hBlock : (fromBlocks A A Aᵀ B).PosSemidef := hsum ▸ hAA.add h0BA
  have hSchur := ((hB.fromBlocks_transpose_iff_pinv₂₂ A A).mp hBlock).2
  have hA_symm : Aᵀ = A := hA.isHermitian.eq
  rw [hA_symm] at hSchur
  exact Matrix.le_iff.mpr hSchur

end LoewnerHelpers

/-! ### 2. Appendix Lemma A.1 (Weighted Least Squares) -/

section WeightedLeastSquares

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Weighted least-squares quadratic objective `J(x) = (y - H x)ᵀ Σ⁻¹ (y - H x)`. -/
@[expose] noncomputable def wlsObj [DecidableEq m]
    (H : Matrix m n ℝ) (Sigma : Matrix m m ℝ) (y : m → ℝ) (x : n → ℝ) : ℝ :=
  (y - H *ᵥ x) ⬝ᵥ (Sigma⁻¹ *ᵥ (y - H *ᵥ x))

theorem wlsObj_def [DecidableEq m]
    (H : Matrix m n ℝ) (Sigma : Matrix m m ℝ) (y : m → ℝ) (x : n → ℝ) :
    wlsObj H Sigma y x = (y - H *ᵥ x) ⬝ᵥ (Sigma⁻¹ *ᵥ (y - H *ᵥ x)) :=
  rfl

@[simp]
theorem wlsObj_apply [DecidableEq m]
    (H : Matrix m n ℝ) (Sigma : Matrix m m ℝ) (y : m → ℝ) (x : n → ℝ) :
    wlsObj H Sigma y x = (y - H *ᵥ x) ⬝ᵥ (Sigma⁻¹ *ᵥ (y - H *ᵥ x)) :=
  rfl

private lemma wls_residual_orth [DecidableEq m]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) (y : m → ℝ) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    let x₀ := (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y
    (Hᵀ * Sigma⁻¹) *ᵥ (y - H *ᵥ x₀) = 0 := by
  classical
  intro Htilde x₀
  obtain ⟨_, _, hnorm, _⟩ := pinv_mul_self_of_posDef_gram H hSigma
  have hrx : (Hᵀ * Sigma⁻¹) *ᵥ (H *ᵥ x₀) = (Hᵀ * Sigma⁻¹) *ᵥ y := by
    calc (Hᵀ * Sigma⁻¹) *ᵥ (H *ᵥ x₀)
        = (Hᵀ * Sigma⁻¹ * H) *ᵥ x₀ := by rw [mulVec_mulVec]
      _ = Htilde *ᵥ ((Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y) := rfl
      _ = (Htilde * Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (Hᵀ * Sigma⁻¹) *ᵥ y := by rw [hnorm]
  rw [mulVec_sub, hrx, sub_self]

private lemma wlsObj_eq_add_quad [DecidableEq m]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) (y : m → ℝ) (x : n → ℝ) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    let x₀ := (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y
    wlsObj H Sigma y x = wlsObj H Sigma y x₀ + (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) := by
  classical
  intro Htilde x₀
  set r₀ : m → ℝ := y - H *ᵥ x₀
  set δ : n → ℝ := x - x₀
  have hdiff : y - H *ᵥ x = r₀ - H *ᵥ δ := by
    simp only [r₀, δ, mulVec_sub]
    abel
  have hSigmaInvSymm : (Sigma⁻¹)ᵀ = Sigma⁻¹ := hSigma.inv.isHermitian.eq
  have horth : (Hᵀ * Sigma⁻¹) *ᵥ r₀ = 0 := wls_residual_orth H hSigma y
  have hcross1 : (H *ᵥ δ) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) = 0 := by
    calc (H *ᵥ δ) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀)
        = (δ ᵥ* Hᵀ) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) := by rw [vecMul_transpose]
      _ = δ ⬝ᵥ (Hᵀ *ᵥ (Sigma⁻¹ *ᵥ r₀)) := (dotProduct_mulVec δ Hᵀ (Sigma⁻¹ *ᵥ r₀)).symm
      _ = δ ⬝ᵥ ((Hᵀ * Sigma⁻¹) *ᵥ r₀) := by rw [mulVec_mulVec]
      _ = 0 := by rw [horth, dotProduct_zero]
  have hcross2 : r₀ ⬝ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ)) = 0 := by
    calc r₀ ⬝ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ))
        = (r₀ ᵥ* Sigma⁻¹) ⬝ᵥ (H *ᵥ δ) := dotProduct_mulVec r₀ Sigma⁻¹ (H *ᵥ δ)
      _ = (Sigma⁻¹ᵀ *ᵥ r₀) ⬝ᵥ (H *ᵥ δ) := by rw [mulVec_transpose]
      _ = (Sigma⁻¹ *ᵥ r₀) ⬝ᵥ (H *ᵥ δ) := by rw [hSigmaInvSymm]
      _ = (H *ᵥ δ) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) := dotProduct_comm _ _
      _ = 0 := hcross1
  have hquad : (H *ᵥ δ) ⬝ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ)) = δ ⬝ᵥ (Htilde *ᵥ δ) := by
    calc (H *ᵥ δ) ⬝ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ))
        = (δ ᵥ* Hᵀ) ⬝ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ)) := by rw [vecMul_transpose]
      _ = δ ⬝ᵥ (Hᵀ *ᵥ (Sigma⁻¹ *ᵥ (H *ᵥ δ))) :=
            (dotProduct_mulVec δ Hᵀ (Sigma⁻¹ *ᵥ (H *ᵥ δ))).symm
      _ = δ ⬝ᵥ ((Hᵀ * Sigma⁻¹ * H) *ᵥ δ) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [wlsObj_apply, wlsObj_apply, hdiff, sub_dotProduct, mulVec_sub, dotProduct_sub,
    dotProduct_sub, hcross1, hcross2, hquad]
  ring

omit [Fintype n] in
private lemma posSemidef_weighted_gram [DecidableEq m] [Finite n]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) :
    (Hᵀ * Sigma⁻¹ * H).PosSemidef := by
  let R : Matrix m m ℝ := posDefInvSqrt Sigma
  have hRsymm : Rᵀ = R := hSigma.isSymm_posDefInvSqrt.eq
  have hRR : R * Rᵀ = Sigma⁻¹ := by
    rw [hRsymm]
    exact posDefInvSqrt_mul_self_eq_inv hSigma
  have hgram : Hᵀ * Sigma⁻¹ * H = (Rᵀ * H)ᵀ * (Rᵀ * H) := by
    calc Hᵀ * Sigma⁻¹ * H = Hᵀ * (R * Rᵀ) * H := by rw [hRR]
      _ = (Rᵀ * H)ᵀ * (Rᵀ * H) := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hgram]
  exact posSemidef_transpose_mul_self (Rᵀ * H)

/-- **Appendix Lemma A.1 (optimal value, Eq. (46))**: for any `d : n → ℝ`, evaluating
`wlsObj` at `x₀ + (1 - H̃.pinv * H̃) *ᵥ d` yields
`y ⬝ᵥ ((Σ⁻¹ - Σ⁻¹ * H * H̃.pinv * Hᵀ * Σ⁻¹) *ᵥ y)`. -/
theorem wls_opt_cost [DecidableEq m] [DecidableEq n]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) (y : m → ℝ) (d : n → ℝ) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    let x₀ := (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y
    wlsObj H Sigma y (x₀ + (1 - Htilde.pinv * Htilde) *ᵥ d) =
      y ⬝ᵥ ((Sigma⁻¹ - Sigma⁻¹ * H * Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y) := by
  intro Htilde x₀
  set x : n → ℝ := x₀ + (1 - Htilde.pinv * Htilde) *ᵥ d
  have hquad_eq := wlsObj_eq_add_quad H hSigma y x
  have hδ : x - x₀ = (1 - Htilde.pinv * Htilde) *ᵥ d := add_sub_cancel_left x₀ _
  have hHtildeδ : Htilde *ᵥ (x - x₀) = 0 := by
    rw [hδ, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_pinv_mul_self, sub_self, zero_mulVec]
  rw [hquad_eq, hHtildeδ, dotProduct_zero, add_zero]
  set r₀ : m → ℝ := y - H *ᵥ x₀
  have horth : (Hᵀ * Sigma⁻¹) *ᵥ r₀ = 0 := wls_residual_orth H hSigma y
  have hx₀r₀ : (H *ᵥ x₀) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) = 0 := by
    calc (H *ᵥ x₀) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀)
        = (x₀ ᵥ* Hᵀ) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) := by rw [vecMul_transpose]
      _ = x₀ ⬝ᵥ (Hᵀ *ᵥ (Sigma⁻¹ *ᵥ r₀)) := (dotProduct_mulVec x₀ Hᵀ (Sigma⁻¹ *ᵥ r₀)).symm
      _ = x₀ ⬝ᵥ ((Hᵀ * Sigma⁻¹) *ᵥ r₀) := by rw [mulVec_mulVec]
      _ = 0 := by rw [horth, dotProduct_zero]
  calc wlsObj H Sigma y x₀
      = (y - H *ᵥ x₀) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) := rfl
    _ = y ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) - (H *ᵥ x₀) ⬝ᵥ (Sigma⁻¹ *ᵥ r₀) :=
          sub_dotProduct y (H *ᵥ x₀) (Sigma⁻¹ *ᵥ r₀)
    _ = y ⬝ᵥ (Sigma⁻¹ *ᵥ (y - H *ᵥ ((Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y))) := by
          rw [hx₀r₀, sub_zero]
    _ = y ⬝ᵥ ((Sigma⁻¹ - Sigma⁻¹ * H * Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y) := by
          simp only [mulVec_sub, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]

/-- **Appendix Lemma A.1 (global optimality)**: for all `x : n → ℝ`,
`wlsObj H Σ y x₀ ≤ wlsObj H Σ y x`. -/
theorem wls_isMin [DecidableEq m]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) (y : m → ℝ) (x : n → ℝ) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    let x₀ := (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y
    wlsObj H Sigma y x₀ ≤ wlsObj H Sigma y x := by
  classical
  intro Htilde x₀
  rw [wlsObj_eq_add_quad H hSigma y x]
  have hnonneg : 0 ≤ (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) :=
    (posSemidef_weighted_gram H hSigma).re_dotProduct_nonneg (x - x₀)
  linarith

/-- **Appendix Lemma A.1 (full characterization of minimizers, Eq. (45))**:
`wlsObj H Σ y x ≤ wlsObj H Σ y x₀ ↔ ∃ d : n → ℝ, x = x₀ + (1 - H̃.pinv * H̃) *ᵥ d`. -/
theorem wls_minimizer_iff [DecidableEq m] [DecidableEq n]
    (H : Matrix m n ℝ) {Sigma : Matrix m m ℝ} (hSigma : Sigma.PosDef) (y : m → ℝ) (x : n → ℝ) :
    let Htilde := Hᵀ * Sigma⁻¹ * H
    let x₀ := (Htilde.pinv * Hᵀ * Sigma⁻¹) *ᵥ y
    wlsObj H Sigma y x ≤ wlsObj H Sigma y x₀ ↔
      ∃ d : n → ℝ, x = x₀ + (1 - Htilde.pinv * Htilde) *ᵥ d := by
  intro Htilde x₀
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hnonneg : 0 ≤ (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) :=
      (posSemidef_weighted_gram H hSigma).re_dotProduct_nonneg (x - x₀)
    rw [wlsObj_eq_add_quad H hSigma y x] at hle
    have hq_le : (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) ≤ 0 := by
      have hsub : wlsObj H Sigma y x₀ + (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) ≤
          wlsObj H Sigma y x₀ := hle
      linarith
    have hq0 : (x - x₀) ⬝ᵥ (Htilde *ᵥ (x - x₀)) = 0 := le_antisymm hq_le hnonneg
    let R : Matrix m m ℝ := posDefInvSqrt Sigma
    have hRsymm : Rᵀ = R := hSigma.isSymm_posDefInvSqrt.eq
    have hRR : R * Rᵀ = Sigma⁻¹ := by
      rw [hRsymm]
      exact posDefInvSqrt_mul_self_eq_inv hSigma
    let B : Matrix m n ℝ := Rᵀ * H
    have hHtildeB : Htilde = Bᵀ * B := by
      calc Htilde = Hᵀ * (R * Rᵀ) * H := by simp only [Htilde, hRR]
        _ = (Rᵀ * H)ᵀ * (Rᵀ * H) := by
              simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hB0 : (B *ᵥ (x - x₀)) ⬝ᵥ (B *ᵥ (x - x₀)) = 0 := by
      calc (B *ᵥ (x - x₀)) ⬝ᵥ (B *ᵥ (x - x₀))
          = ((x - x₀) ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ (x - x₀)) := by rw [vecMul_transpose]
        _ = (x - x₀) ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ (x - x₀))) :=
              (dotProduct_mulVec (x - x₀) Bᵀ (B *ᵥ (x - x₀))).symm
        _ = (x - x₀) ⬝ᵥ ((Bᵀ * B) *ᵥ (x - x₀)) := by rw [mulVec_mulVec]
        _ = 0 := by rwa [← hHtildeB]
    have hBv : B *ᵥ (x - x₀) = 0 := dotProduct_self_eq_zero.mp hB0
    have hHtildeV : Htilde *ᵥ (x - x₀) = 0 := by
      rw [hHtildeB, ← mulVec_mulVec, hBv, mulVec_zero]
    refine ⟨x - x₀, ?_⟩
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hHtildeV, mulVec_zero, sub_zero, add_sub_cancel]
  · rintro ⟨d, rfl⟩
    have h0 := wls_opt_cost H hSigma y 0
    simp only [mulVec_zero, add_zero] at h0
    rw [wls_opt_cost H hSigma y d, h0]

end WeightedLeastSquares

/-! ### 3. Appendix Lemma A.2 (Block Inverse Lower Bound) -/

section SchurCompBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Appendix Lemma A.2 (`main.tex:1563-1583`)**: if `fromBlocks A B Bᵀ D` is
positive definite (which implies `D.PosSemidef`), `A > 0`, and `M ≥ 0`, then
`fromBlocks (A + M)⁻¹ 0 0 0 ≤ (fromBlocks A B Bᵀ D)⁻¹`. -/
theorem inv_fromBlocks_ge_diag_add_inv
    {A M : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hBlock : (fromBlocks A B Bᵀ D).PosDef)
    (hA : A.PosDef) (hM : M.PosSemidef) :
    fromBlocks (A + M)⁻¹ (0 : Matrix m n ℝ) 0 0 ≤ (fromBlocks A B Bᵀ D)⁻¹ := by
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAAinv : A * A⁻¹ = 1 := A.mul_nonsing_inv hAdet
  have hAinvA : A⁻¹ * A = 1 := A.nonsing_inv_mul hAdet
  have hAinvSymm : (A⁻¹)ᵀ = A⁻¹ := hA.inv.isHermitian.eq
  let S : Matrix n n ℝ := D - Bᵀ * A⁻¹ * B
  have hS : S.PosDef := by
    have hSchur := ((PosDef.fromBlocks_iff_pinv₁₁ A B D).mp hBlock).2
    simpa only [S, conjTranspose_eq_transpose_of_trivial, IsUnit.pinv_eq_inv hA.isUnit] using hSchur
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSSinv : S * S⁻¹ = 1 := S.mul_nonsing_inv hSdet
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := blockUpperShear (-A⁻¹ * B)
  have hUt : Uᵀ = blockLowerShear (-Bᵀ * A⁻¹) := by
    simp only [U, transpose_blockUpperShear, transpose_mul, transpose_neg, hAinvSymm]
    rw [show Bᵀ * -A⁻¹ = -Bᵀ * A⁻¹ by rw [Matrix.mul_neg, ← Matrix.neg_mul]]
  let G : Matrix (m ⊕ n) (m ⊕ n) ℝ := U * fromBlocks A⁻¹ 0 0 S⁻¹ * Uᵀ
  have hBlockG : fromBlocks A B Bᵀ D * G = 1 := by
    have h1 : fromBlocks A B Bᵀ D * blockUpperShear (-A⁻¹ * B) = fromBlocks A 0 Bᵀ S := by
      rw [blockUpperShear_def, fromBlocks_multiply]
      simp [← Matrix.mul_assoc, hAAinv, S, sub_eq_add_neg, add_comm]
    have h2 : fromBlocks A 0 Bᵀ S * fromBlocks A⁻¹ 0 0 S⁻¹ = fromBlocks 1 0 (Bᵀ * A⁻¹) 1 := by
      rw [fromBlocks_multiply]
      simp [hAAinv, hSSinv]
    have h3 : fromBlocks 1 0 (Bᵀ * A⁻¹) 1 * blockLowerShear (-Bᵀ * A⁻¹) = 1 := by
      rw [blockLowerShear_def, fromBlocks_multiply, ← fromBlocks_one]
      simp
    calc fromBlocks A B Bᵀ D * G
        = (fromBlocks A B Bᵀ D * blockUpperShear (-A⁻¹ * B)) *
            fromBlocks A⁻¹ 0 0 S⁻¹ * blockLowerShear (-Bᵀ * A⁻¹) := by
              simp only [G, U, hUt, Matrix.mul_assoc]
      _ = fromBlocks A 0 Bᵀ S * fromBlocks A⁻¹ 0 0 S⁻¹ *
            blockLowerShear (-Bᵀ * A⁻¹) := by rw [h1]
      _ = fromBlocks 1 0 (Bᵀ * A⁻¹) 1 * blockLowerShear (-Bᵀ * A⁻¹) := by rw [h2]
      _ = 1 := h3
  have hBlockInv : (fromBlocks A B Bᵀ D)⁻¹ = G :=
    inv_eq_right_inv hBlockG
  have hDiagShear : fromBlocks (A + M)⁻¹ (0 : Matrix m n ℝ) 0 0 =
      U * fromBlocks (A + M)⁻¹ 0 0 0 * Uᵀ := by
    dsimp only [U]
    rw [hUt, blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hAleAM : A ≤ A + M := by
    rw [Matrix.le_iff]
    simpa only [add_sub_cancel_left] using hM
  have hAMinv : (A + M)⁻¹ ≤ A⁻¹ := PosDef.inv_le_inv hA hAleAM
  have hMid : (fromBlocks (A⁻¹ - (A + M)⁻¹) (0 : Matrix m n ℝ) 0 S⁻¹).PosSemidef :=
    PosSemidef.fromBlocks_diagonal_iff.mpr ⟨Matrix.le_iff.mp hAMinv, hS.inv.posSemidef⟩
  have hBlockSub : fromBlocks A⁻¹ (0 : Matrix m n ℝ) 0 S⁻¹ -
      fromBlocks (A + M)⁻¹ (0 : Matrix m n ℝ) 0 0 =
      fromBlocks (A⁻¹ - (A + M)⁻¹) (0 : Matrix m n ℝ) 0 S⁻¹ := by
    ext i j
    cases i <;> cases j <;> simp
  have hDiff : (fromBlocks A B Bᵀ D)⁻¹ - fromBlocks (A + M)⁻¹ (0 : Matrix m n ℝ) 0 0 =
      U * fromBlocks (A⁻¹ - (A + M)⁻¹) 0 0 S⁻¹ * Uᵀ := by
    rw [hBlockInv, hDiagShear]
    calc U * fromBlocks A⁻¹ 0 0 S⁻¹ * Uᵀ - U * fromBlocks (A + M)⁻¹ 0 0 0 * Uᵀ
        = U * (fromBlocks A⁻¹ 0 0 S⁻¹ - fromBlocks (A + M)⁻¹ 0 0 0) * Uᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * fromBlocks (A⁻¹ - (A + M)⁻¹) 0 0 S⁻¹ * Uᵀ := by rw [hBlockSub]
  rw [Matrix.le_iff, hDiff]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hMid.conjTranspose_mul_mul_same Uᵀ

end SchurCompBound

/-! ### 4. Appendix Lemma A.3 (Precision Sandwich Inequality) -/

section SigmaOrdering

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If `Σ > 0`, `Σa ≥ 0`, and `S` has full column rank (`Function.Injective S.mulVec`), then
`Sᵀ * Σ * S + Σa` is positive definite. -/
theorem posDef_transpose_mul_posDef_mul_add_posSemidef
    {Sigma : Matrix n n ℝ} {SigmaA : Matrix m m ℝ} {S : Matrix n m ℝ}
    (hSigma : Sigma.PosDef) (hSigmaA : SigmaA.PosSemidef) (hS : Function.Injective S.mulVec) :
    (Sᵀ * Sigma * S + SigmaA).PosDef := by
  have hgram : (Sᵀ * Sigma * S).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSigma.conjTranspose_mul_mul_same hS
  refine PosDef.of_dotProduct_mulVec_pos (hgram.isHermitian.add hSigmaA.isHermitian) fun x hx ↦ ?_
  rw [star_trivial, add_mulVec, dotProduct_add]
  have h1 : 0 < x ⬝ᵥ ((Sᵀ * Sigma * S) *ᵥ x) := by
    simpa only [star_trivial] using hgram.dotProduct_mulVec_pos hx
  exact add_pos_of_pos_of_nonneg h1 (hSigmaA.re_dotProduct_nonneg x)

/-- **Appendix Lemma A.3 (`main.tex:1585-1618`)**: if `Σ > 0`, `Σa ≥ 0`, and `S`
has full column rank (`Function.Injective S.mulVec`), then
`S * (Sᵀ * Σ * S + Σa)⁻¹ * Sᵀ ≤ Σ⁻¹`. -/
theorem posDef_inv_ge_of_fullColRank [DecidableEq m] [DecidableEq n]
    {Sigma : Matrix n n ℝ} {SigmaA : Matrix m m ℝ} {S : Matrix n m ℝ}
    (hSigma : Sigma.PosDef) (hSigmaA : SigmaA.PosSemidef) (hS : Function.Injective S.mulVec) :
    S * (Sᵀ * Sigma * S + SigmaA)⁻¹ * Sᵀ ≤ Sigma⁻¹ := by
  have hQ : (Sᵀ * Sigma * S + SigmaA).PosDef :=
    posDef_transpose_mul_posDef_mul_add_posSemidef hSigma hSigmaA hS
  have hSigmaInvInv : (Sigma⁻¹)⁻¹ = Sigma :=
    Matrix.nonsing_inv_nonsing_inv Sigma (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')
  have hBlock : (fromBlocks Sigma⁻¹ S Sᵀ (Sᵀ * Sigma * S + SigmaA)).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial (A := S),
      PosSemidef.fromBlocks_iff_of_posDef₁₁ hSigma.inv S (Sᴴ * Sigma * S + SigmaA)]
    simpa only [conjTranspose_eq_transpose_of_trivial, hSigmaInvInv, add_sub_cancel_left] using
      hSigmaA
  have hSchur := (PosSemidef.fromBlocks_iff_of_posDef₂₂ Sigma⁻¹ S hQ).mp hBlock
  rw [Matrix.le_iff]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hSchur

end SigmaOrdering

/-! ### 5. Appendix Lemma A.4 (Generalized Rayleigh Quotient QCQP) -/

section Qcqp

/-- A real scalar `μ` is a *generalized eigenvalue* of `(M₁, M₂)` if `M₁ - μ • M₂` is singular
(`(M₁ - μ • M₂).det = 0`), matching `main.tex:299-300`. -/
def IsGenEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  (M₁ - μ • M₂).det = 0

theorem isGenEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : Matrix ι ι ℝ) (μ : ℝ) :
    IsGenEigenvalue M₁ M₂ μ ↔ (M₁ - μ • M₂).det = 0 :=
  Iff.rfl

@[simp]
theorem isGenEigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} {μ : ℝ} :
    IsGenEigenvalue M₁ M₂ μ ↔ (M₁ - μ • M₂).det = 0 :=
  Iff.rfl

private lemma eigenvalues₀_spec_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    let eCard : Fin (Fintype.card ι) ≃ ι :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    let u : ι → ℝ := fun i ↦ U i (eCard k)
    u ⬝ᵥ u = 1 ∧ A *ᵥ u = hA.eigenvalues₀ k • u := by
  intro eCard U u
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ ↦ M (eCard k) (eCard k)) hUtU
    simpa only [u, Matrix.mul_apply, transpose_apply, dotProduct, one_apply_eq] using h
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have heig : hA.eigenvalues (eCard k) = hA.eigenvalues₀ k := by
    simp only [eCard, IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have hUtu : Uᵀ *ᵥ u = Pi.single (eCard k) 1 := by
    ext j
    have h := congrArg (fun M : Matrix ι ι ℝ ↦ M j (eCard k)) hUtU
    by_cases hjk : j = eCard k
    · subst hjk
      simpa [u, Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using h
    · simpa [u, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, hjk] using h
  have hAu : A *ᵥ u = hA.eigenvalues₀ k • u := by
    have hdiag : diagonal hA.eigenvalues *ᵥ Pi.single (eCard k) 1 =
        Pi.single (eCard k) (hA.eigenvalues₀ k) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; exact heig
      · rfl
    calc A *ᵥ u
        = (U * diagonal hA.eigenvalues * Uᵀ) *ᵥ u := by conv_lhs => rw [hspec]
      _ = (U * diagonal hA.eigenvalues) *ᵥ (Uᵀ *ᵥ u) := by rw [mulVec_mulVec]
      _ = U *ᵥ (diagonal hA.eigenvalues *ᵥ Pi.single (eCard k) 1) := by rw [hUtu, ← mulVec_mulVec]
      _ = U *ᵥ Pi.single (eCard k) (hA.eigenvalues₀ k) := by rw [hdiag]
      _ = hA.eigenvalues₀ k • u := by
            ext i
            simp [u, mulVec, dotProduct, Pi.single_apply, mul_comm]
  exact ⟨hu_norm, hAu⟩

private lemma dotProduct_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (A : Matrix m m ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Bᵀ * A * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by
  calc v ⬝ᵥ ((Bᵀ * A * B) *ᵥ v)
      = v ⬝ᵥ (Bᵀ *ᵥ (A *ᵥ (B *ᵥ v))) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (v ᵥ* Bᵀ) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := dotProduct_mulVec v Bᵀ (A *ᵥ (B *ᵥ v))
    _ = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by rw [vecMul_transpose]

private lemma dotProduct_symm_mulVec_comm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  calc u ⬝ᵥ (A *ᵥ v)
      = (u ᵥ* A) ⬝ᵥ v := dotProduct_mulVec u A v
    _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
    _ = v ⬝ᵥ (A *ᵥ u) := by rw [hA.eq, dotProduct_comm]

/-- **Sharp positive-definite repair of Appendix Lemma A.4 (`main.tex:1620-1641`)**:
when `M₁` is symmetric, `M₂ > 0`, and `M₂ ≤ M₁`, there exist generalized eigenvalues
`1 ≤ μMin ≤ μMax` bounding all generalized eigenvalues and enclosing `x ⬝ᵥ (M₁ *ᵥ x)` in
`[lam * μMin, lam * μMax]` for every `lam : ℝ` and `x` satisfying `x ⬝ᵥ (M₂ *ᵥ x) = lam`. -/
theorem qcqp_posDef_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.PosDef) (hle : M₂ ≤ M₁) :
    ∃ μMin μMax : ℝ,
      1 ≤ μMin ∧ μMin ≤ μMax ∧
      IsGenEigenvalue M₁ M₂ μMin ∧ IsGenEigenvalue M₁ M₂ μMax ∧
      (∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ → μMin ≤ μ ∧ μ ≤ μMax) ∧
      ∀ (lam : ℝ) (x : ι → ℝ), x ⬝ᵥ (M₂ *ᵥ x) = lam →
        lam * μMin ≤ x ⬝ᵥ (M₁ *ᵥ x) ∧ x ⬝ᵥ (M₁ *ᵥ x) ≤ lam * μMax := by
  let W : Matrix ι ι ℝ := posDefInvSqrt M₂
  let C : Matrix ι ι ℝ := covSqrt M₂
  have hWsymm : Wᵀ = W := hM₂.isSymm_posDefInvSqrt.eq
  have hCsymm : Cᵀ = C := (isSymm_covSqrt M₂).eq
  have hCW : C * W = 1 := hM₂.covSqrt_mul_posDefInvSqrt
  have hWC : W * C = 1 := hM₂.posDefInvSqrt_mul_covSqrt
  have hCC : C * C = M₂ := hM₂.posSemidef.covSqrt_mul_self
  have hWMW : W * M₂ * W = 1 := by
    calc W * M₂ * W = W * (C * C) * W := by rw [hCC]
      _ = (W * C) * (C * W) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWC, hCW, Matrix.mul_one]
  let A : Matrix ι ι ℝ := W * M₁ * W
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [A, transpose_mul, hWsymm, hM₁.eq, Matrix.mul_assoc]
  have hCAC : C * A * C = M₁ := by
    calc C * A * C = (C * W) * M₁ * (W * C) := by simp only [A, Matrix.mul_assoc]
      _ = M₁ := by rw [hCW, hWC, Matrix.one_mul, Matrix.mul_one]
  have hfactor : ∀ μ : ℝ, M₁ - μ • M₂ = C * (A - μ • 1) * C := by
    intro μ
    calc M₁ - μ • M₂
        = C * A * C - μ • (C * C) := by rw [hCAC, hCC]
      _ = C * (A - μ • 1) * C := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
  have hgen_iff : ∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ ↔ (A - μ • 1).det = 0 := by
    intro μ
    have hCdet : C.det ≠ 0 := hM₂.posDef_covSqrt.det_pos.ne'
    rw [isGenEigenvalue_iff, hfactor μ, det_mul, det_mul]
    simp [hCdet]
  let kMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let kMin : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let μMin : ℝ := hA.eigenvalues₀ kMin
  let μMax : ℝ := hA.eigenvalues₀ kMax
  have hμ_le : μMin ≤ μMax := hA.eigenvalues₀_antitone (Fin.zero_le kMin)
  let eCard : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hgen_of_k : ∀ k : Fin (Fintype.card ι), IsGenEigenvalue M₁ M₂ (hA.eigenvalues₀ k) := by
    intro k
    obtain ⟨hu1, hAu⟩ := eigenvalues₀_spec_vec hA k
    have hu_ne : (fun i ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ) i (eCard k)) ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at hu1
      exact zero_ne_one hu1
    rw [hgen_iff]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hu_ne, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAu, sub_self]
  obtain ⟨huMin1, hAuMin⟩ := eigenvalues₀_spec_vec hA kMin
  set uMin := fun i ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ) i (eCard kMin)
  have h1leμMin : 1 ≤ μMin := by
    have h1leA : (1 : Matrix ι ι ℝ) ≤ A := by
      rw [← hWMW]
      simpa only [hWsymm] using PosSemidef.mul_conj_le hle W
    have hnonneg : 0 ≤ uMin ⬝ᵥ ((A - 1) *ᵥ uMin) :=
      (Matrix.le_iff.mp h1leA).re_dotProduct_nonneg uMin
    rw [sub_mulVec, one_mulVec, dotProduct_sub, hAuMin, dotProduct_smul, huMin1,
      smul_eq_mul, mul_one] at hnonneg
    linarith
  have hspec_bounds : ∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ → μMin ≤ μ ∧ μ ≤ μMax := by
    intro μ hμ
    rw [hgen_iff] at hμ
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec] using hv)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hy_ne : y ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
    have hynorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
    obtain ⟨hlow, hhigh⟩ := hA.rayleigh_sandwich_toEuclideanLin y
    have hinner : inner ℝ y (A.toEuclideanLin y) = μ * ‖y‖ ^ 2 := by
      have h1 : inner ℝ y (A.toEuclideanLin y) = v ⬝ᵥ (A *ᵥ v) := by
        simp only [y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toEuclideanLin, toLpLin_apply]
        exact dotProduct_comm _ _
      have h2 : ‖y‖ ^ 2 = v ⬝ᵥ v := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [h1, hAv, dotProduct_smul, smul_eq_mul, h2]
    rw [hinner] at hlow hhigh
    exact ⟨le_of_mul_le_mul_right hlow hynorm_pos, le_of_mul_le_mul_right hhigh hynorm_pos⟩
  have hquad_bounds : ∀ (lam : ℝ) (x : ι → ℝ), x ⬝ᵥ (M₂ *ᵥ x) = lam →
      lam * μMin ≤ x ⬝ᵥ (M₁ *ᵥ x) ∧ x ⬝ᵥ (M₁ *ᵥ x) ≤ lam * μMax := by
    intro lam x hx
    let z : ι → ℝ := C *ᵥ x
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 z
    have hynorm : ‖y‖ ^ 2 = lam := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [y, z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      calc (C *ᵥ x) ⬝ᵥ (C *ᵥ x)
          = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
              have h := (dotProduct_transpose_mul_mulVec C (1 : Matrix ι ι ℝ) x).symm
              simpa only [Matrix.mul_one, one_mulVec] using h
        _ = x ⬝ᵥ ((C * C) *ᵥ x) := by rw [hCsymm]
        _ = lam := by rw [hCC, hx]
    have hinner : inner ℝ y (A.toEuclideanLin y) = x ⬝ᵥ (M₁ *ᵥ x) := by
      have h1 : inner ℝ y (A.toEuclideanLin y) = z ⬝ᵥ (A *ᵥ z) := by
        simp only [y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toEuclideanLin, toLpLin_apply]
        exact dotProduct_comm _ _
      rw [h1]
      calc (C *ᵥ x) ⬝ᵥ (A *ᵥ (C *ᵥ x))
          = x ⬝ᵥ ((Cᵀ * A * C) *ᵥ x) := (dotProduct_transpose_mul_mulVec C A x).symm
        _ = x ⬝ᵥ ((C * A * C) *ᵥ x) := by rw [hCsymm]
        _ = x ⬝ᵥ (M₁ *ᵥ x) := by rw [hCAC]
    obtain ⟨hlow, hhigh⟩ := hA.rayleigh_sandwich_toEuclideanLin y
    rw [hynorm, hinner, mul_comm μMin lam] at hlow
    rw [hynorm, hinner, mul_comm μMax lam] at hhigh
    exact ⟨hlow, hhigh⟩
  exact ⟨μMin, μMax, h1leμMin, hμ_le, hgen_of_k kMin, hgen_of_k kMax, hspec_bounds, hquad_bounds⟩

/-- **Attainment for positive-definite Lemma A.4 (`main.tex:1620-1641`)**:
the sharp lower and upper bounds `lam * μMin` and `lam * μMax` in `qcqp_posDef_bounds` are attained
on `{x | x ⬝ᵥ (M₂ *ᵥ x) = lam}` for every `lam ≥ 0`. -/
theorem qcqp_posDef_attainment {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.PosDef) (hle : M₂ ≤ M₁) :
    ∃ μMin μMax : ℝ,
      1 ≤ μMin ∧ μMin ≤ μMax ∧
      IsGenEigenvalue M₁ M₂ μMin ∧ IsGenEigenvalue M₁ M₂ μMax ∧
      (∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ → μMin ≤ μ ∧ μ ≤ μMax) ∧
      ∀ {lam : ℝ}, 0 ≤ lam →
        (∀ x : ι → ℝ, x ⬝ᵥ (M₂ *ᵥ x) = lam →
          lam * μMin ≤ x ⬝ᵥ (M₁ *ᵥ x) ∧ x ⬝ᵥ (M₁ *ᵥ x) ≤ lam * μMax) ∧
        (∃ xMin : ι → ℝ, xMin ⬝ᵥ (M₂ *ᵥ xMin) = lam ∧ xMin ⬝ᵥ (M₁ *ᵥ xMin) = lam * μMin) ∧
        (∃ xMax : ι → ℝ, xMax ⬝ᵥ (M₂ *ᵥ xMax) = lam ∧ xMax ⬝ᵥ (M₁ *ᵥ xMax) = lam * μMax) := by
  obtain ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec, hbounds⟩ :=
    qcqp_posDef_bounds hM₁ hM₂ hle
  let W : Matrix ι ι ℝ := posDefInvSqrt M₂
  let C : Matrix ι ι ℝ := covSqrt M₂
  have hWsymm : Wᵀ = W := hM₂.isSymm_posDefInvSqrt.eq
  have hCW : C * W = 1 := hM₂.covSqrt_mul_posDefInvSqrt
  have hWC : W * C = 1 := hM₂.posDefInvSqrt_mul_covSqrt
  have hCC : C * C = M₂ := hM₂.posSemidef.covSqrt_mul_self
  have hWMW : W * M₂ * W = 1 := by
    calc W * M₂ * W = W * (C * C) * W := by rw [hCC]
      _ = (W * C) * (C * W) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWC, hCW, Matrix.mul_one]
  let A : Matrix ι ι ℝ := W * M₁ * W
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [A, transpose_mul, hWsymm, hM₁.eq, Matrix.mul_assoc]
  have hCAC : C * A * C = M₁ := by
    calc C * A * C = (C * W) * M₁ * (W * C) := by simp only [A, Matrix.mul_assoc]
      _ = M₁ := by rw [hCW, hWC, Matrix.one_mul, Matrix.mul_one]
  have hfactor : ∀ μ : ℝ, M₁ - μ • M₂ = C * (A - μ • 1) * C := by
    intro μ
    calc M₁ - μ • M₂
        = C * A * C - μ • (C * C) := by rw [hCAC, hCC]
      _ = C * (A - μ • 1) * C := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
  have hattain_of_gen : ∀ {lam : ℝ}, 0 ≤ lam → ∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ →
      ∃ x : ι → ℝ, x ⬝ᵥ (M₂ *ᵥ x) = lam ∧ x ⬝ᵥ (M₁ *ᵥ x) = lam * μ := by
    intro lam hlam μ hμ
    have hCdet : C.det ≠ 0 := hM₂.posDef_covSqrt.det_pos.ne'
    have hAdet : (A - μ • 1).det = 0 := by
      rw [isGenEigenvalue_iff, hfactor μ, det_mul, det_mul] at hμ
      simpa [hCdet] using hμ
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet
    have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec] using hv)
    have hvv_pos : 0 < v ⬝ᵥ v := dotProduct_self_star_pos_iff.mpr hv_ne
    let α : ℝ := Real.sqrt (lam / (v ⬝ᵥ v))
    have hα_sq : α ^ 2 = lam / (v ⬝ᵥ v) := Real.sq_sqrt (div_nonneg hlam hvv_pos.le)
    let x : ι → ℝ := α • (W *ᵥ v)
    have hxM₂ : x ⬝ᵥ (M₂ *ᵥ x) = lam := by
      calc x ⬝ᵥ (M₂ *ᵥ x)
          = α ^ 2 * ((W *ᵥ v) ⬝ᵥ (M₂ *ᵥ (W *ᵥ v))) := by
              simp only [x, sq, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
              ring
        _ = α ^ 2 * (v ⬝ᵥ ((Wᵀ * M₂ * W) *ᵥ v)) := by
              rw [dotProduct_transpose_mul_mulVec W M₂ v]
        _ = (lam / (v ⬝ᵥ v)) * (v ⬝ᵥ v) := by rw [hα_sq, hWsymm, hWMW, one_mulVec]
        _ = lam := div_mul_cancel₀ lam hvv_pos.ne'
    have hxM₁ : x ⬝ᵥ (M₁ *ᵥ x) = lam * μ := by
      calc x ⬝ᵥ (M₁ *ᵥ x)
          = α ^ 2 * ((W *ᵥ v) ⬝ᵥ (M₁ *ᵥ (W *ᵥ v))) := by
              simp only [x, sq, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
              ring
        _ = α ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
              rw [← dotProduct_transpose_mul_mulVec W M₁ v, hWsymm]
        _ = ((lam / (v ⬝ᵥ v)) * (v ⬝ᵥ v)) * μ := by
              rw [hα_sq, hAv, dotProduct_smul, smul_eq_mul]
              ring
        _ = lam * μ := by rw [div_mul_cancel₀ lam hvv_pos.ne']
    exact ⟨x, hxM₂, hxM₁⟩
  exact ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec, fun {lam} hlam ↦
    ⟨hbounds lam, hattain_of_gen hlam μMin hgMin, hattain_of_gen hlam μMax hgMax⟩⟩

private lemma orth_submatrix_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUUt : U * Uᵀ = 1) {d : ι → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hM_zero : ∀ i, d i = 0 → M *ᵥ (U.col i) = 0)
    (y : {i : ι // 0 < d i} → ℝ) :
    let V : Matrix ι {i : ι // 0 < d i} ℝ := U.submatrix id Subtype.val
    M *ᵥ (V *ᵥ y) = V *ᵥ ((Vᵀ * M * V) *ᵥ y) := by
  intro V
  let P := {i : ι // 0 < d i}
  have horth_col : ∀ i : ι, d i = 0 → U.col i ⬝ᵥ (M *ᵥ (V *ᵥ y)) = 0 := by
    intro i hdi
    rw [dotProduct_symm_mulVec_comm hM (U.col i) (V *ᵥ y), hM_zero i hdi, dotProduct_zero]
  have hxU : M *ᵥ (V *ᵥ y) = U *ᵥ (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) := by
    calc M *ᵥ (V *ᵥ y)
        = (U * Uᵀ) *ᵥ (M *ᵥ (V *ᵥ y)) := by rw [hUUt, one_mulVec]
      _ = U *ᵥ (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) := (mulVec_mulVec _ U Uᵀ).symm
  have hVtMV : (Vᵀ * M * V) *ᵥ y = Vᵀ *ᵥ (M *ᵥ (V *ᵥ y)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  ext r
  have hsum1 : (U *ᵥ (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y)))) r =
      ∑ i : ι, (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) i * U.col i r := by
    simp [mulVec, dotProduct, col_apply, mul_comm]
  have hsum2 : (V *ᵥ ((Vᵀ * M * V) *ᵥ y)) r =
      ∑ p : P, (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) p.1 * U.col p.1 r := by
    rw [hVtMV]
    unfold Matrix.mulVec dotProduct
    simp only [V, transpose_apply, submatrix_apply, col_apply, id_eq]
    refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hxU, hsum1, hsum2, ← Finset.sum_subtype (Finset.univ.filter (fun i : ι ↦ 0 < d i))
    (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
    (fun i ↦ (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) i * U.col i r)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < d i), add_eq_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_filter, not_lt] at hi
  have hdi : d i = 0 := le_antisymm hi.2 (hd_nonneg i)
  have hcomp : (Uᵀ *ᵥ (M *ᵥ (V *ᵥ y))) i = 0 := by
    simpa [mulVec, dotProduct, col_apply] using horth_col i hdi
  rw [hcomp, zero_mul]

/-- **Subspace repair of Appendix Lemma A.4 (`main.tex:1620-1641`)**:
when `M₁` is symmetric, `M₂ ≥ 0` is nonzero, `M₂ ≤ M₁`, and `ker M₂ ≤ ker M₁`, there exist
generalized eigenvalues `1 ≤ μMin ≤ μMax` bounding all restricted generalized eigenvalues on
`LinearMap.range M₂.mulVecLin` and realizing the global minimum and maximum of `x ⬝ᵥ (M₁ *ᵥ x)`
subject to `x ⬝ᵥ (M₂ *ᵥ x) = lam` (for every `0 ≤ lam`), attained in
`LinearMap.range M₂.mulVecLin`. -/
theorem qcqp_posSemidef_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.PosSemidef) (hle : M₂ ≤ M₁)
    (hne : M₂ ≠ 0) (hker : LinearMap.ker M₂.mulVecLin ≤ LinearMap.ker M₁.mulVecLin) :
    ∃ μMin μMax : ℝ,
      1 ≤ μMin ∧ μMin ≤ μMax ∧
      IsGenEigenvalue M₁ M₂ μMin ∧ IsGenEigenvalue M₁ M₂ μMax ∧
      (∀ μ : ℝ,
        (∃ v ∈ LinearMap.range M₂.mulVecLin, v ≠ 0 ∧ (M₁ - μ • M₂) *ᵥ v = 0) →
        μMin ≤ μ ∧ μ ≤ μMax) ∧
      ∀ {lam : ℝ}, 0 ≤ lam →
        (∀ x : ι → ℝ, x ⬝ᵥ (M₂ *ᵥ x) = lam →
          lam * μMin ≤ x ⬝ᵥ (M₁ *ᵥ x) ∧ x ⬝ᵥ (M₁ *ᵥ x) ≤ lam * μMax) ∧
        (∃ xMin ∈ LinearMap.range M₂.mulVecLin,
          xMin ⬝ᵥ (M₂ *ᵥ xMin) = lam ∧ xMin ⬝ᵥ (M₁ *ᵥ xMin) = lam * μMin) ∧
        (∃ xMax ∈ LinearMap.range M₂.mulVecLin,
          xMax ⬝ᵥ (M₂ *ᵥ xMax) = lam ∧ xMax ⬝ᵥ (M₁ *ᵥ xMax) = lam * μMax) := by
  let hH₂ : M₂.IsHermitian := hM₂.isHermitian
  let U : Matrix ι ι ℝ := (hH₂.eigenvectorUnitary : Matrix ι ι ℝ)
  let d : ι → ℝ := hH₂.eigenvalues
  have hd_nonneg : ∀ i : ι, 0 ≤ d i := hM₂.eigenvalues_nonneg
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hH₂.eigenvectorUnitary.2).1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hH₂.eigenvectorUnitary.2).2
  have hspec : M₂ = U * diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH₂.spectral_theorem
  let P := {i : ι // 0 < d i}
  have hP_nonempty : Nonempty P := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hd0 : d = 0 := funext fun i ↦ le_antisymm
      (not_lt.mp fun hpos ↦ hempty.false ⟨i, hpos⟩) (hd_nonneg i)
    apply hne
    simp [hspec, hd0]
  let V : Matrix ι P ℝ := U.submatrix id Subtype.val
  have hVtV : Vᵀ * V = 1 := by
    ext p q
    have h := congrArg (fun M : Matrix ι ι ℝ ↦ M p.1 q.1) hUtU
    by_cases hpq : p = q
    · subst hpq
      simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hpq' : p.1 ≠ q.1 := Subtype.coe_ne_coe.mpr hpq
      simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply, hpq, hpq'] using h
  have hM₂_col : ∀ i : ι, M₂ *ᵥ (U.col i) = d i • U.col i := by
    intro i
    have hUti : Uᵀ *ᵥ (U.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix ι ι ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji
        simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc M₂ *ᵥ (U.col i)
        = (U * diagonal d) *ᵥ (Uᵀ *ᵥ (U.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U.col i := by
            ext r
            simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  have hM₂_zero_col : ∀ i : ι, d i = 0 → M₂ *ᵥ (U.col i) = 0 := by
    intro i hdi
    rw [hM₂_col i, hdi, zero_smul]
  have hM₁_zero_col : ∀ i : ι, d i = 0 → M₁ *ᵥ (U.col i) = 0 := by
    intro i hdi
    have hmem₂ : U.col i ∈ LinearMap.ker M₂.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      exact hM₂_zero_col i hdi
    have hmem₁ := hker hmem₂
    rwa [LinearMap.mem_ker, mulVecLin_apply] at hmem₁
  have hproj_diff : ∀ x : ι → ℝ, M₁ *ᵥ x = M₁ *ᵥ (V *ᵥ (Vᵀ *ᵥ x)) ∧
      M₂ *ᵥ x = M₂ *ᵥ (V *ᵥ (Vᵀ *ᵥ x)) := by
    intro x
    have hx_decomp : x - V *ᵥ (Vᵀ *ᵥ x) =
        ∑ i : ι, if 0 < d i then 0 else (Uᵀ *ᵥ x) i • U.col i := by
      have hxU : x = U *ᵥ (Uᵀ *ᵥ x) := by rw [mulVec_mulVec, hUUt, one_mulVec]
      ext r
      have h1 : (U *ᵥ (Uᵀ *ᵥ x)) r = ∑ i : ι, (Uᵀ *ᵥ x) i * U.col i r := by
        simp [mulVec, dotProduct, col_apply, mul_comm]
      have h2 : (V *ᵥ (Vᵀ *ᵥ x)) r = ∑ p : P, (Uᵀ *ᵥ x) p.1 * U.col p.1 r := by
        simp [V, mulVec, dotProduct, transpose_apply, submatrix_apply, col_apply, mul_comm]
      calc (x - V *ᵥ (Vᵀ *ᵥ x)) r
          = (U *ᵥ (Uᵀ *ᵥ x)) r - (V *ᵥ (Vᵀ *ᵥ x)) r := by
              conv_lhs => enter [1]; rw [hxU]
              rfl
        _ = (∑ i : ι, (Uᵀ *ᵥ x) i * U.col i r) -
              ∑ p : P, (Uᵀ *ᵥ x) p.1 * U.col p.1 r := by rw [h1, h2]
        _ = (∑ i : ι, if 0 < d i then 0 else (Uᵀ *ᵥ x) i • U.col i) r := by
              rw [← Finset.sum_subtype (Finset.univ.filter (fun i : ι ↦ 0 < d i))
                (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
                (fun i ↦ (Uᵀ *ᵥ x) i * U.col i r)]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < d i),
                add_sub_cancel_left, Finset.sum_apply, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp [smul_eq_mul]
    have hM₁_sub : M₁ *ᵥ (x - V *ᵥ (Vᵀ *ᵥ x)) = 0 := by
      rw [hx_decomp, mulVec_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hpos
      · exact mulVec_zero M₁
      · have hdi : d i = 0 := le_antisymm (not_lt.mp hpos) (hd_nonneg i)
        rw [mulVec_smul, hM₁_zero_col i hdi, smul_zero]
    have hM₂_sub : M₂ *ᵥ (x - V *ᵥ (Vᵀ *ᵥ x)) = 0 := by
      rw [hx_decomp, mulVec_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hpos
      · exact mulVec_zero M₂
      · have hdi : d i = 0 := le_antisymm (not_lt.mp hpos) (hd_nonneg i)
        rw [mulVec_smul, hM₂_zero_col i hdi, smul_zero]
    exact ⟨sub_eq_zero.mp (by simpa [mulVec_sub] using hM₁_sub),
      sub_eq_zero.mp (by simpa [mulVec_sub] using hM₂_sub)⟩
  let M₁' : Matrix P P ℝ := Vᵀ * M₁ * V
  let M₂' : Matrix P P ℝ := Vᵀ * M₂ * V
  have hM₁' : M₁'.IsSymm := by
    simp only [M₁', IsSymm, transpose_mul, transpose_transpose, hM₁.eq, Matrix.mul_assoc]
  have hM₂'_diag : M₂' = diagonal (fun p : P ↦ d p.1) := by
    ext p q
    have hVcol : V.col q = U.col q.1 := rfl
    have hdot : V.col p ⬝ᵥ (M₂ *ᵥ V.col q) = d q.1 * (V.col p ⬝ᵥ V.col q) := by
      rw [hVcol, hM₂_col q.1, dotProduct_smul, smul_eq_mul]
    have hVpVq : V.col p ⬝ᵥ V.col q = if p = q then 1 else 0 := by
      have h := congrArg (fun M : Matrix P P ℝ ↦ M p q) hVtV
      by_cases hpq : p = q
      · subst hpq
        simpa [Matrix.mul_apply, transpose_apply, col_apply, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, dotProduct, hpq] using h
    have hleft : M₂' p q = V.col p ⬝ᵥ (M₂ *ᵥ V.col q) := by
      simp only [M₂', Matrix.mul_apply, mulVec, dotProduct, col_apply, transpose_apply,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hleft, hdot, hVpVq, diagonal_apply]
    split_ifs with hpq
    · subst hpq; ring
    · simp
  have hM₂' : M₂'.PosDef := by
    rw [hM₂'_diag]
    exact PosDef.diagonal fun p : P ↦ p.2
  have hle' : M₂' ≤ M₁' := PosSemidef.mul_conj_le hle V
  obtain ⟨μMin, μMax, h1, h12, hgMin', hgMax', hspec', hlam_all'⟩ :=
    qcqp_posDef_attainment hM₁' hM₂' hle'
  have hgen_lift : ∀ μ : ℝ, IsGenEigenvalue M₁' M₂' μ → IsGenEigenvalue M₁ M₂ μ := by
    intro μ hμ
    obtain ⟨y, hy_ne, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hVy_ne : V *ᵥ y ≠ 0 := by
      intro h0
      apply hy_ne
      calc y = (Vᵀ * V) *ᵥ y := by rw [hVtV, one_mulVec]
        _ = Vᵀ *ᵥ (V *ᵥ y) := (mulVec_mulVec y Vᵀ V).symm
        _ = 0 := by rw [h0, mulVec_zero]
    have hM₁_Vy : M₁ *ᵥ (V *ᵥ y) = V *ᵥ (M₁' *ᵥ y) :=
      orth_submatrix_commute hUUt hd_nonneg hM₁ hM₁_zero_col y
    have hM₂_Vy : M₂ *ᵥ (V *ᵥ y) = V *ᵥ (M₂' *ᵥ y) :=
      orth_submatrix_commute hUUt hd_nonneg hM₂.isHermitian hM₂_zero_col y
    rw [isGenEigenvalue_iff]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨V *ᵥ y, hVy_ne, ?_⟩
    rw [sub_mulVec, smul_mulVec, hM₁_Vy, hM₂_Vy, ← mulVec_smul, ← mulVec_sub]
    have hy' : (M₁' - μ • M₂') *ᵥ y = 0 := hy
    rw [sub_mulVec, smul_mulVec] at hy'
    rw [hy', mulVec_zero]
  have hMV : M₂ * V = V * diagonal (fun p : P ↦ d p.1) := by
    ext r q
    have hcol := congrFun (hM₂_col q.1) r
    simp only [V, Matrix.mul_apply, mulVec, dotProduct, col_apply, diagonal_apply,
      submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcol ⊢
    simp [hcol, mul_comm]
  have hspec_lift : ∀ μ : ℝ,
      (∃ v ∈ LinearMap.range M₂.mulVecLin, v ≠ 0 ∧ (M₁ - μ • M₂) *ᵥ v = 0) →
      μMin ≤ μ ∧ μ ≤ μMax := by
    intro μ ⟨v, ⟨w, hw⟩, hv_ne, hv_eq⟩
    let y : P → ℝ := diagonal (fun p : P ↦ d p.1) *ᵥ (Vᵀ *ᵥ w)
    have hVy : V *ᵥ y = v := by
      calc V *ᵥ y
          = V *ᵥ (diagonal (fun p : P ↦ d p.1) *ᵥ (Vᵀ *ᵥ w)) := rfl
        _ = (V * diagonal (fun p : P ↦ d p.1)) *ᵥ (Vᵀ *ᵥ w) :=
            mulVec_mulVec (Vᵀ *ᵥ w) V (diagonal (fun p : P ↦ d p.1))
        _ = (M₂ * V) *ᵥ (Vᵀ *ᵥ w) := by rw [hMV]
        _ = M₂ *ᵥ (V *ᵥ (Vᵀ *ᵥ w)) := (mulVec_mulVec (Vᵀ *ᵥ w) M₂ V).symm
        _ = M₂ *ᵥ w := (hproj_diff w).2.symm
        _ = v := hw
    have hy_ne : y ≠ 0 := fun h0 ↦ hv_ne (by rw [← hVy, h0, mulVec_zero])
    have hM₁_Vy : M₁ *ᵥ (V *ᵥ y) = V *ᵥ (M₁' *ᵥ y) :=
      orth_submatrix_commute hUUt hd_nonneg hM₁ hM₁_zero_col y
    have hM₂_Vy : M₂ *ᵥ (V *ᵥ y) = V *ᵥ (M₂' *ᵥ y) :=
      orth_submatrix_commute hUUt hd_nonneg hM₂.isHermitian hM₂_zero_col y
    have hsub_y : (M₁' - μ • M₂') *ᵥ y = 0 := by
      have hVsub : V *ᵥ ((M₁' - μ • M₂') *ᵥ y) = 0 := by
        rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, ← hM₁_Vy, ← hM₂_Vy,
          hVy, ← smul_mulVec, ← sub_mulVec, hv_eq]
      calc (M₁' - μ • M₂') *ᵥ y
          = (Vᵀ * V) *ᵥ ((M₁' - μ • M₂') *ᵥ y) := by rw [hVtV, one_mulVec]
        _ = Vᵀ *ᵥ (V *ᵥ ((M₁' - μ • M₂') *ᵥ y)) :=
            (mulVec_mulVec ((M₁' - μ • M₂') *ᵥ y) Vᵀ V).symm
        _ = 0 := by rw [hVsub, mulVec_zero]
    exact hspec' μ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hsub_y⟩)
  have hrange_V : ∀ y : P → ℝ, V *ᵥ y ∈ LinearMap.range M₂.mulVecLin := by
    intro y
    refine ⟨V *ᵥ (diagonal (fun p : P ↦ (d p.1)⁻¹) *ᵥ y), ?_⟩
    rw [mulVecLin_apply]
    have hdiag_y : diagonal (fun p : P ↦ d p.1) *ᵥ
        (diagonal (fun p : P ↦ (d p.1)⁻¹) *ᵥ y) = y := by
      ext p
      simp only [mulVec_diagonal]
      exact mul_inv_cancel_left₀ p.2.ne' (y p)
    rw [mulVec_mulVec, hMV, ← mulVec_mulVec, hdiag_y]
  have hquad_lift : ∀ {lam : ℝ},
      (∀ x : P → ℝ, x ⬝ᵥ (M₂' *ᵥ x) = lam →
        lam * μMin ≤ x ⬝ᵥ (M₁' *ᵥ x) ∧ x ⬝ᵥ (M₁' *ᵥ x) ≤ lam * μMax) →
      ∀ x : ι → ℝ, x ⬝ᵥ (M₂ *ᵥ x) = lam →
        lam * μMin ≤ x ⬝ᵥ (M₁ *ᵥ x) ∧ x ⬝ᵥ (M₁ *ᵥ x) ≤ lam * μMax := by
    intro lam hbounds' x hx
    let y : P → ℝ := Vᵀ *ᵥ x
    obtain ⟨hM₁x, hM₂x⟩ := hproj_diff x
    have hyM₂ : y ⬝ᵥ (M₂' *ᵥ y) = lam := by
      have h1' : y ⬝ᵥ (M₂' *ᵥ y) = (V *ᵥ y) ⬝ᵥ (M₂ *ᵥ (V *ᵥ y)) :=
        dotProduct_transpose_mul_mulVec V M₂ y
      have h2' : (V *ᵥ y) ⬝ᵥ (M₂ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ (V *ᵥ y)) :=
        dotProduct_symm_mulVec_comm hM₂.isHermitian (V *ᵥ y) x
      rw [h1', ← hM₂x, h2', ← hM₂x, hx]
    have hyM₁ : y ⬝ᵥ (M₁' *ᵥ y) = x ⬝ᵥ (M₁ *ᵥ x) := by
      have h1' : y ⬝ᵥ (M₁' *ᵥ y) = (V *ᵥ y) ⬝ᵥ (M₁ *ᵥ (V *ᵥ y)) :=
        dotProduct_transpose_mul_mulVec V M₁ y
      have h2' : (V *ᵥ y) ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₁ *ᵥ (V *ᵥ y)) :=
        dotProduct_symm_mulVec_comm hM₁ (V *ᵥ y) x
      rw [h1', ← hM₁x, h2', ← hM₁x]
    simpa only [hyM₁] using hbounds' y hyM₂
  refine ⟨μMin, μMax, h1, h12, hgen_lift μMin hgMin', hgen_lift μMax hgMax', hspec_lift, ?_⟩
  intro lam hlam
  obtain ⟨hbounds', hattainMin', hattainMax'⟩ := hlam_all' hlam
  obtain ⟨yMin, hyMin₂, hyMin₁⟩ := hattainMin'
  obtain ⟨yMax, hyMax₂, hyMax₁⟩ := hattainMax'
  exact ⟨hquad_lift hbounds',
    ⟨V *ᵥ yMin, hrange_V yMin,
      (dotProduct_transpose_mul_mulVec V M₂ yMin).symm.trans hyMin₂,
      (dotProduct_transpose_mul_mulVec V M₁ yMin).symm.trans hyMin₁⟩,
    ⟨V *ᵥ yMax, hrange_V yMax,
      (dotProduct_transpose_mul_mulVec V M₂ yMax).symm.trans hyMax₂,
      (dotProduct_transpose_mul_mulVec V M₁ yMax).symm.trans hyMax₁⟩⟩

/-- **Counterexample 1 to unguarded Appendix Lemma A.4 (`main.tex:1620-1641`)**:
for `M₁ = diag(2, 1)`, `M₂ = diag(1, 0)`, and `lam = 1`, we have `0 ≤ M₂ ≤ M₁`, the unique real
generalized eigenvalue of `(M₁, M₂)` is `μ = 2` (so `μMax = 2`), yet `x ⬝ᵥ (M₁ *ᵥ x)` is unbounded
above on `{x | x ⬝ᵥ (M₂ *ᵥ x) = 1}`. -/
theorem qcqp_singular_unbounded_counterexample :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let lam : ℝ := 1
    M₁.IsSymm ∧ M₂.PosSemidef ∧ M₂ ≤ M₁ ∧ 0 ≤ lam ∧
      (∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ ↔ μ = 2) ∧
      (∀ C : ℝ, ∃ x : Fin 2 → ℝ, x ⬝ᵥ (M₂ *ᵥ x) = lam ∧ C < x ⬝ᵥ (M₁ *ᵥ x)) := by
  intro M₁ M₂ lam
  refine ⟨isSymm_diagonal _, PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_,
    zero_le_one, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub : M₁ - M₂ = diagonal ![1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂]; norm_num
    rw [hsub]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · intro μ
    have hmat : M₁ - μ • M₂ = diagonal ![2 - μ, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
    rw [isGenEigenvalue_iff, hmat, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, sub_eq_zero]
    exact eq_comm
  · intro C
    let t : ℝ := Real.sqrt (max 0 C)
    refine ⟨![1, t], ?_, ?_⟩
    · simp [M₂, lam, dotProduct, mulVec, Fin.sum_univ_two]
    · have ht2 : t ^ 2 = max 0 C := Real.sq_sqrt (le_max_left 0 C)
      have hquad : (![1, t] : Fin 2 → ℝ) ⬝ᵥ (M₁ *ᵥ ![1, t]) = 2 + t ^ 2 := by
        simp [M₁, dotProduct, mulVec, Fin.sum_univ_two, sq]
      rw [hquad, ht2]
      have hleC : C ≤ max 0 C := le_max_right 0 C
      linarith

/-- **Counterexample 2 to unguarded Appendix Lemma A.4 (`main.tex:1620-1641`)**:
for `M₁ = diag(2, 0)` and `M₂ = diag(1, 0)`, we have `0 ≤ M₂ ≤ M₁`, yet every `μ : ℝ` is a
generalized eigenvalue of `(M₁, M₂)`, so no largest or smallest generalized eigenvalue exists. -/
theorem qcqp_common_nullspace_counterexample :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    M₁.IsSymm ∧ M₂.PosSemidef ∧ M₂ ≤ M₁ ∧ ∀ μ : ℝ, IsGenEigenvalue M₁ M₂ μ := by
  intro M₁ M₂
  refine ⟨isSymm_diagonal _, PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub : M₁ - M₂ = diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂]; norm_num
    rw [hsub]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · intro μ
    have hmat : M₁ - μ • M₂ = diagonal ![2 - μ, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
    rw [isGenEigenvalue_iff, hmat, det_diagonal, Fin.prod_univ_two]
    simp

end Qcqp

/-! ### 6. Appendix Lemma A.5 (Full-Row-Rank Weighted Gram Pseudoinverse) -/

section FullRowRankGramPinv

variable {p q : Type*} [Fintype p] [Fintype q]

/-- **Appendix Lemma A.5 (`main.tex:1643-1653`)**: if `Σ : Matrix p p ℝ` is positive
definite and `H : Matrix p q ℝ` has full row rank (`Function.Injective H.vecMul`), then
`(Hᵀ * Σ⁻¹ * H).pinv = H.pinv * Σ * H.pinvᵀ`. -/
theorem gram_inv_pinv_eq [DecidableEq p]
    (H : Matrix p q ℝ) {Sigma : Matrix p p ℝ} (hSigma : Sigma.PosDef)
    (hH : Function.Injective H.vecMul) :
    (Hᵀ * Sigma⁻¹ * H).pinv = H.pinv * Sigma * H.pinvᵀ := by
  classical
  have hHHt_unit : IsUnit (H * Hᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_self_mul_conjTranspose_iff_vecMul_injective H).mpr hH
  have hHHt_det : IsUnit (H * Hᵀ).det := (isUnit_iff_isUnit_det _).mp hHHt_unit
  have hHpinv : H.pinv = Hᵀ * (H * Hᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hH
  have hH_mul_pinv : H * H.pinv = 1 := by
    rw [hHpinv, ← Matrix.mul_assoc, (H * Hᵀ).mul_nonsing_inv hHHt_det]
  have hpinvt_mul_Ht : H.pinvᵀ * Hᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hH_mul_pinv
  have hSigmaDet : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hSigmaInvSigma : Sigma⁻¹ * Sigma = 1 := Sigma.nonsing_inv_mul hSigmaDet
  have hSigmaSigmaInv : Sigma * Sigma⁻¹ = 1 := Sigma.mul_nonsing_inv hSigmaDet
  let A : Matrix q q ℝ := Hᵀ * Sigma⁻¹ * H
  let G : Matrix q q ℝ := H.pinv * Sigma * H.pinvᵀ
  have hAG : A * G = H.pinv * H := by
    calc (Hᵀ * Sigma⁻¹ * H) * (H.pinv * Sigma * H.pinvᵀ)
        = Hᵀ * Sigma⁻¹ * (H * H.pinv) * Sigma * H.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * (Sigma⁻¹ * Sigma) * H.pinvᵀ := by
            simp only [hH_mul_pinv, Matrix.mul_one, Matrix.mul_assoc]
      _ = (H.pinv * H)ᵀ := by simp only [hSigmaInvSigma, Matrix.mul_one, transpose_mul]
      _ = H.pinv * H := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H).eq
  have hGA : G * A = H.pinv * H := by
    calc (H.pinv * Sigma * H.pinvᵀ) * (Hᵀ * Sigma⁻¹ * H)
        = H.pinv * Sigma * (H.pinvᵀ * Hᵀ) * Sigma⁻¹ * H := by simp only [Matrix.mul_assoc]
      _ = H.pinv * (Sigma * Sigma⁻¹) * H := by
            simp only [hpinvt_mul_Ht, Matrix.mul_one, Matrix.mul_assoc]
      _ = H.pinv * H := by rw [hSigmaSigmaInv, Matrix.mul_one]
  have hHerm : (H.pinv * H).IsHermitian := isHermitian_pinv_mul H
  have hsymH : (H.pinv * H)ᵀ = H.pinv * H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hHerm.eq
  refine (IsMoorePenroseInverse.eq_pinv (A := A) (G := G)
    ⟨?_, ?_, hAG.symm ▸ hHerm, hGA.symm ▸ hHerm⟩).symm
  · calc A * G * A
        = (H.pinv * H) * (Hᵀ * Sigma⁻¹ * H) := by rw [hAG]
      _ = ((H.pinv * H)ᵀ * Hᵀ) * Sigma⁻¹ * H := by
            rw [hsymH]
            simp only [Matrix.mul_assoc]
      _ = (H * (H.pinv * H))ᵀ * Sigma⁻¹ * H := by
            conv_rhs => rw [transpose_mul]
      _ = (H * H.pinv * H)ᵀ * Sigma⁻¹ * H := by simp only [Matrix.mul_assoc]
      _ = A := by rw [mul_pinv_mul_self]
  · calc G * A * G
        = (H.pinv * H) * (H.pinv * Sigma * H.pinvᵀ) := by rw [hGA]
      _ = (H.pinv * H * H.pinv) * Sigma * H.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = G := by rw [pinv_mul_self_mul_pinv]

end FullRowRankGramPinv

end Papers.arxiv_2006_13416
