module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Matrix Commutators, Adjoint Exponentials, and First Exponential Differential Operator

This module develops the matrix Lie-bracket and adjoint operator calculus underlying the
Itô-stochastic Magnus expansion over real or complex scalars (`[RCLike 𝕜]`):

1. **Matrix commutator (`Papers.arxiv_2001_01098.matComm`)**: algebraic bilinearity,
   skew-symmetry, the Jacobi identity, compatibility with ring homomorphisms, and spectral and
   Frobenius norm bounds.
2. **Iterated adjoint operators (`Papers.arxiv_2001_01098.adOp`,
   `Papers.arxiv_2001_01098.adPow`)**: bundled continuous linear endomorphisms `M ↦ [A, M]` and
   their iterates `ad_A^j`, scalar homogeneity, operator-norm bounds
   `‖adPow 𝕜 A j‖ ≤ (2 * ‖A‖) ^ j`, and real-to-complex compatibility.
3. **Exponential adjoint operator (`Papers.arxiv_2001_01098.expAd`)**: convergent power series
   `∑' n, (n!)⁻¹ • ad_A^n`, the conjugation identity `expAd 𝕜 A M = exp A * M * exp (-A)`, norm
   bounds, joint continuity, and real-to-complex compatibility.
4. **First differential operator (`Papers.arxiv_2001_01098.dExpOp`)**: convergent power series
   `∑' n, ((n + 1)!)⁻¹ • ad_A^n`, the integral representation
   `dExpOp 𝕜 A M = ∫ τ in (0 : ℝ)..1, expAd 𝕜 ((τ : 𝕜) • A) M`, norm bounds, joint continuity, and
   real-to-complex compatibility.

## Main declarations

- `Papers.arxiv_2001_01098.matComm`, `Papers.arxiv_2001_01098.norm_matComm_le`,
  `Papers.arxiv_2001_01098.matrixFrobNorm_matComm_le`,
  `Papers.arxiv_2001_01098.matComm_jacobi`, `Papers.arxiv_2001_01098.map_matComm`.
- `Papers.arxiv_2001_01098.adOp`, `Papers.arxiv_2001_01098.adPow`,
  `Papers.arxiv_2001_01098.norm_adOp_le`, `Papers.arxiv_2001_01098.norm_adPow_le`,
  `Papers.arxiv_2001_01098.map_ofReal_adPow`.
- `Papers.arxiv_2001_01098.expAd`, `Papers.arxiv_2001_01098.summable_expAd_term`,
  `Papers.arxiv_2001_01098.hasSum_expAd`, `Papers.arxiv_2001_01098.expAd_apply_eq_conj`,
  `Papers.arxiv_2001_01098.continuous_expAd_comp`,
  `Papers.arxiv_2001_01098.map_ofReal_expAd`.
- `Papers.arxiv_2001_01098.dExpOp`, `Papers.arxiv_2001_01098.summable_dExpOp_term`,
  `Papers.arxiv_2001_01098.hasSum_dExpOp`,
  `Papers.arxiv_2001_01098.dExpOp_apply_eq_integral`,
  `Papers.arxiv_2001_01098.norm_dExpOp_le`,
  `Papers.arxiv_2001_01098.continuous_dExpOp_comp`,
  `Papers.arxiv_2001_01098.map_ofReal_dExpOp`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`), `\label{sec:prel}`:
  - Matrix Lie bracket and iterated adjoint: `Papers.arxiv_2001_01098.matComm`,
    `Papers.arxiv_2001_01098.adOp`, `Papers.arxiv_2001_01098.adPow`.
  - `\label{eq:ad_operator}`: `Papers.arxiv_2001_01098.expAd`,
    `Papers.arxiv_2001_01098.hasSum_expAd`, `Papers.arxiv_2001_01098.expAd_apply_eq_conj`.
  - `\label{eq:operator_deB}`: `Papers.arxiv_2001_01098.dExpOp`,
    `Papers.arxiv_2001_01098.dExpOp_apply_eq_tsum`,
    `Papers.arxiv_2001_01098.dExpOp_apply_eq_integral`.
-/

public section

namespace Papers.arxiv_2001_01098

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Matrix Commutator (`matComm`) -/

section Commutator

variable {R : Type*} [Ring R] {d : ℕ}

/-- The associative matrix commutator (Lie bracket) `[M, N] = M * N - N * M` on `(d × d)`
matrices over a ring `R`. -/
@[expose] def matComm (M N : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  M * N - N * M

/-- Definitional expansion of `matComm`. -/
theorem matComm_def (M N : Matrix (Fin d) (Fin d) R) :
    matComm M N = M * N - N * M := rfl

@[simp, grind =]
theorem matComm_self (M : Matrix (Fin d) (Fin d) R) :
    matComm M M = 0 :=
  sub_self (M * M)

@[simp, grind =]
theorem matComm_zero_left (N : Matrix (Fin d) (Fin d) R) :
    matComm 0 N = 0 := by
  simp [matComm_def]

@[simp, grind =]
theorem matComm_zero_right (M : Matrix (Fin d) (Fin d) R) :
    matComm M 0 = 0 := by
  simp [matComm_def]

/-- Left additivity of `matComm`. -/
theorem matComm_add_left (M₁ M₂ N : Matrix (Fin d) (Fin d) R) :
    matComm (M₁ + M₂) N = matComm M₁ N + matComm M₂ N := by
  simp only [matComm_def]
  noncomm_ring

/-- Right additivity of `matComm`. -/
theorem matComm_add_right (M N₁ N₂ : Matrix (Fin d) (Fin d) R) :
    matComm M (N₁ + N₂) = matComm M N₁ + matComm M N₂ := by
  simp only [matComm_def]
  noncomm_ring

/-- Left subtraction linearity of `matComm`. -/
theorem matComm_sub_left (M₁ M₂ N : Matrix (Fin d) (Fin d) R) :
    matComm (M₁ - M₂) N = matComm M₁ N - matComm M₂ N := by
  simp only [matComm_def]
  noncomm_ring

/-- Right subtraction linearity of `matComm`. -/
theorem matComm_sub_right (M N₁ N₂ : Matrix (Fin d) (Fin d) R) :
    matComm M (N₁ - N₂) = matComm M N₁ - matComm M N₂ := by
  simp only [matComm_def]
  noncomm_ring

/-- Left negation rule for `matComm`. -/
theorem matComm_neg_left (M N : Matrix (Fin d) (Fin d) R) :
    matComm (-M) N = -matComm M N := by
  simp only [matComm_def]
  noncomm_ring

/-- Right negation rule for `matComm`. -/
theorem matComm_neg_right (M N : Matrix (Fin d) (Fin d) R) :
    matComm M (-N) = -matComm M N := by
  simp only [matComm_def]
  noncomm_ring

/-- Skew-symmetry (anticommutativity) of `matComm`. -/
theorem matComm_anticomm (M N : Matrix (Fin d) (Fin d) R) :
    matComm M N = -matComm N M := by
  simp only [matComm_def]
  noncomm_ring

/-- The Jacobi identity for `matComm`. -/
theorem matComm_jacobi (L M N : Matrix (Fin d) (Fin d) R) :
    matComm L (matComm M N) + matComm M (matComm N L) + matComm N (matComm L M) = 0 := by
  simp only [matComm_def]
  noncomm_ring

section SMul

variable {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R] [SMulCommClass S R R]

/-- Left scalar homogeneity of `matComm`. -/
theorem matComm_smul_left (c : S) (M N : Matrix (Fin d) (Fin d) R) :
    matComm (c • M) N = c • matComm M N := by
  rw [matComm_def, matComm_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Right scalar homogeneity of `matComm`. -/
theorem matComm_smul_right (c : S) (M N : Matrix (Fin d) (Fin d) R) :
    matComm M (c • N) = c • matComm M N := by
  rw [matComm_def, matComm_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end SMul

/-- Entrywise ring homomorphisms preserve `matComm`. -/
theorem map_matComm {S : Type*} [Ring S] (f : R →+* S) (M N : Matrix (Fin d) (Fin d) R) :
    (matComm M N).map f = matComm (M.map f) (N.map f) := by
  ext i j
  change f (∑ k, M i k * N k j - ∑ k, N i k * M k j) =
    ∑ k, f (M i k) * f (N k j) - ∑ k, f (N i k) * f (M k j)
  simp [map_sum]

end Commutator

section CommutatorNorms

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Spectral operator-norm bound `‖[M, N]‖ ≤ 2 * ‖M‖ * ‖N‖`. -/
theorem norm_matComm_le (M N : Matrix (Fin d) (Fin d) 𝕜) :
    ‖matComm M N‖ ≤ 2 * ‖M‖ * ‖N‖ := by
  calc
    ‖matComm M N‖ = ‖M * N - N * M‖ := rfl
    _ ≤ ‖M * N‖ + ‖N * M‖ := norm_sub_le _ _
    _ ≤ ‖M‖ * ‖N‖ + ‖N‖ * ‖M‖ := add_le_add (norm_mul_le M N) (norm_mul_le N M)
    _ = 2 * ‖M‖ * ‖N‖ := by ring

/-- Mixed spectral-Frobenius bound `‖[M, N]‖_F ≤ 2 * ‖M‖ * ‖N‖_F`. -/
theorem matrixFrobNorm_matComm_le_l2_opNorm_mul (M N : Matrix (Fin d) (Fin d) 𝕜) :
    matrixFrobNorm (matComm M N) ≤ 2 * ‖M‖ * matrixFrobNorm N := by
  calc
    matrixFrobNorm (matComm M N) = matrixFrobNorm (M * N + -(N * M)) := by
      rw [matComm_def, sub_eq_add_neg]
    _ ≤ matrixFrobNorm (M * N) + matrixFrobNorm (-(N * M)) := matrixFrobNorm_add_le _ _
    _ = matrixFrobNorm (M * N) + matrixFrobNorm (N * M) := by rw [matrixFrobNorm_neg]
    _ ≤ ‖M‖ * matrixFrobNorm N + matrixFrobNorm N * ‖M‖ :=
      add_le_add (matrixFrobNorm_mul_le_l2_opNorm_mul M N)
        (matrixFrobNorm_mul_le_mul_l2_opNorm N M)
    _ = 2 * ‖M‖ * matrixFrobNorm N := by ring

/-- Mixed Frobenius-spectral bound `‖[M, N]‖_F ≤ 2 * ‖M‖_F * ‖N‖`. -/
theorem matrixFrobNorm_matComm_le_mul_l2_opNorm (M N : Matrix (Fin d) (Fin d) 𝕜) :
    matrixFrobNorm (matComm M N) ≤ 2 * matrixFrobNorm M * ‖N‖ := by
  rw [matComm_anticomm, matrixFrobNorm_neg]
  calc
    matrixFrobNorm (matComm N M) ≤ 2 * ‖N‖ * matrixFrobNorm M :=
      matrixFrobNorm_matComm_le_l2_opNorm_mul N M
    _ = 2 * matrixFrobNorm M * ‖N‖ := by ring

/-- Frobenius norm bound `‖[M, N]‖_F ≤ 2 * ‖M‖_F * ‖N‖_F`. -/
theorem matrixFrobNorm_matComm_le (M N : Matrix (Fin d) (Fin d) 𝕜) :
    matrixFrobNorm (matComm M N) ≤ 2 * matrixFrobNorm M * matrixFrobNorm N :=
  (matrixFrobNorm_matComm_le_l2_opNorm_mul M N).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2_opNorm_le_matrixFrobNorm M) zero_le_two)
      (matrixFrobNorm_nonneg N)

end CommutatorNorms

/-! ### 2. Iterated Adjoint Operators (`adOp`, `adPow`) -/

section Adjoint

/-- The continuous `𝕜`-linear adjoint operator `ad_A : M ↦ [A, M]` on `(d × d)` matrices. -/
@[expose] noncomputable def adOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜) A -
    (ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜)).flip A

/-- The `j`-th iterated adjoint operator `ad_A^j` on `(d × d)` matrices, defined by
`ad_A^0 = id` and `ad_A^{j+1} = ad_A ∘ ad_A^j`. -/
@[expose] noncomputable def adPow (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    ℕ → (Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜)
  | 0 => ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜)
  | j + 1 => (adOp 𝕜 A).comp (adPow 𝕜 A j)

section AdjointAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Definitional expansion of `adOp` as the difference of left and right multiplication. -/
theorem adOp_def (A : Matrix (Fin d) (Fin d) 𝕜) :
    adOp 𝕜 A = ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜) A -
      (ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜)).flip A := rfl

@[simp, grind =]
theorem adOp_apply (A M : Matrix (Fin d) (Fin d) 𝕜) :
    adOp 𝕜 A M = matComm A M := rfl

@[simp, grind =]
theorem adPow_zero (A : Matrix (Fin d) (Fin d) 𝕜) :
    adPow 𝕜 A 0 = ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := rfl

@[simp, grind =]
theorem adPow_succ (A : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 A (j + 1) = (adOp 𝕜 A).comp (adPow 𝕜 A j) := rfl

/-- Characterization of `adPow` as the `j`-th power of `adOp` in the endomorphism algebra. -/
theorem adPow_def (A : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 A j = adOp 𝕜 A ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [adPow_succ, ih, pow_succ']
    rfl

/-- Pointwise evaluation of `adPow 𝕜 A 0`. -/
theorem adPow_zero_apply (A M : Matrix (Fin d) (Fin d) 𝕜) :
    adPow 𝕜 A 0 M = M := rfl

/-- Pointwise recursion `adPow 𝕜 A (j + 1) M = [A, adPow 𝕜 A j M]`. -/
theorem adPow_succ_apply (A M : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 A (j + 1) M = matComm A (adPow 𝕜 A j M) := rfl

/-- Pointwise evaluation `adPow 𝕜 A 1 M = [A, M]`. -/
theorem adPow_one_apply (A M : Matrix (Fin d) (Fin d) 𝕜) :
    adPow 𝕜 A 1 M = matComm A M := rfl

@[simp, grind =]
theorem adOp_zero : adOp 𝕜 (0 : Matrix (Fin d) (Fin d) 𝕜) = 0 := by
  ext M
  simp

/-- Scalar homogeneity of `adOp`. -/
theorem adOp_smul (c : 𝕜) (A : Matrix (Fin d) (Fin d) 𝕜) :
    adOp 𝕜 (c • A) = c • adOp 𝕜 A := by
  ext M
  simp [matComm_smul_left]

/-- Negation rule for `adOp`. -/
theorem adOp_neg (A : Matrix (Fin d) (Fin d) 𝕜) :
    adOp 𝕜 (-A) = -adOp 𝕜 A := by
  ext M
  simp [matComm_neg_left]

/-- Degree-`j` scalar homogeneity `adPow 𝕜 (c • A) j = (c ^ j) • adPow 𝕜 A j`. -/
theorem adPow_smul (c : 𝕜) (A : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 (c • A) j = (c ^ j) • adPow 𝕜 A j := by
  induction j with
  | zero =>
    ext M
    simp
  | succ j ih =>
    ext M
    simp [adOp_smul, ih, pow_succ, mul_comm, smul_smul]

/-- Pointwise degree-`j` scalar homogeneity `adPow 𝕜 (c • A) j M = (c ^ j) • adPow 𝕜 A j M`. -/
theorem adPow_smul_apply (c : 𝕜) (A M : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 (c • A) j M = (c ^ j) • adPow 𝕜 A j M := by
  rw [adPow_smul, FunLike.coe_smul, Pi.smul_apply]

/-- Negation parity rule `adPow 𝕜 (-A) j = ((-1) ^ j) • adPow 𝕜 A j`. -/
theorem adPow_neg (A : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    adPow 𝕜 (-A) j = ((-1 : 𝕜) ^ j) • adPow 𝕜 A j := by
  simpa using adPow_smul (-1 : 𝕜) A j

/-- Operator-norm bound `‖adOp 𝕜 A‖ ≤ 2 * ‖A‖`. -/
theorem norm_adOp_le (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖adOp 𝕜 A‖ ≤ 2 * ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ norm_matComm_le A M

/-- Operator-norm bound `‖adPow 𝕜 A j‖ ≤ (2 * ‖A‖) ^ j`. -/
theorem norm_adPow_le (A : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    ‖adPow 𝕜 A j‖ ≤ (2 * ‖A‖) ^ j := by
  induction j with
  | zero =>
    simpa only [adPow_zero, pow_zero] using
      ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := Matrix (Fin d) (Fin d) 𝕜)
  | succ j ih =>
    calc
      ‖adPow 𝕜 A (j + 1)‖ = ‖(adOp 𝕜 A).comp (adPow 𝕜 A j)‖ := rfl
      _ ≤ ‖adOp 𝕜 A‖ * ‖adPow 𝕜 A j‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * ‖A‖) * (2 * ‖A‖) ^ j :=
        mul_le_mul (norm_adOp_le A) ih (norm_nonneg _) (by positivity)
      _ = (2 * ‖A‖) ^ (j + 1) := (pow_succ' _ _).symm

/-- Pointwise spectral-norm bound `‖adPow 𝕜 A j M‖ ≤ (2 * ‖A‖) ^ j * ‖M‖`. -/
theorem norm_adPow_apply_le (A M : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    ‖adPow 𝕜 A j M‖ ≤ (2 * ‖A‖) ^ j * ‖M‖ :=
  ((adPow 𝕜 A j).le_opNorm M).trans
    (mul_le_mul_of_nonneg_right (norm_adPow_le A j) (norm_nonneg M))

/-- Pointwise Frobenius-norm bound
`matrixFrobNorm (adPow 𝕜 A j M) ≤ (2 * ‖A‖) ^ j * matrixFrobNorm M`. -/
theorem matrixFrobNorm_adPow_apply_le (A M : Matrix (Fin d) (Fin d) 𝕜) (j : ℕ) :
    matrixFrobNorm (adPow 𝕜 A j M) ≤ (2 * ‖A‖) ^ j * matrixFrobNorm M := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      matrixFrobNorm (adPow 𝕜 A (j + 1) M)
          = matrixFrobNorm (matComm A (adPow 𝕜 A j M)) := rfl
      _ ≤ 2 * ‖A‖ * matrixFrobNorm (adPow 𝕜 A j M) :=
        matrixFrobNorm_matComm_le_l2_opNorm_mul A _
      _ ≤ 2 * ‖A‖ * ((2 * ‖A‖) ^ j * matrixFrobNorm M) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖A‖) ^ (j + 1) * matrixFrobNorm M := by rw [← mul_assoc, pow_succ']

end AdjointAPI

/-- Compatibility of `adPow` with complexification `Complex.ofRealHom`. -/
theorem map_ofReal_adPow {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) :
    (adPow ℝ A j M).map Complex.ofRealHom =
      adPow ℂ (A.map Complex.ofRealHom) j (M.map Complex.ofRealHom) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [adPow_succ_apply, adPow_succ_apply, map_matComm, ih]

end Adjoint

/-! ### 3. Exponential Adjoint Operator (`expAd`) -/

section ExpAd

/-- The exponential adjoint operator `e^{ad_A} = ∑' n, (n!)⁻¹ • ad_A^n` as a continuous `𝕜`-linear
endomorphism on `(d × d)` matrices. -/
@[expose] noncomputable def expAd (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  ∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n

section ExpAdAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Definitional series expansion of `expAd`. -/
theorem expAd_def (A : Matrix (Fin d) (Fin d) 𝕜) :
    expAd 𝕜 A = ∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n := rfl

/-- The operator-valued power series defining `expAd` is unconditionally summable. -/
theorem summable_expAd_term (A : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * ‖A‖)) fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_adPow_le A n) (by positivity)

/-- Pointwise summability of the power series defining `expAd`. -/
theorem summable_expAd_apply (A M : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) :=
  (summable_expAd_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)

/-- Pointwise evaluation of `expAd` as a convergent series. -/
theorem expAd_apply_eq_tsum (A M : Matrix (Fin d) (Fin d) 𝕜) :
    expAd 𝕜 A M = ∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n M :=
  (ContinuousLinearMap.apply 𝕜 _ M).map_tsum (summable_expAd_term A)

private lemma mulLeftCLM_pow_apply (A M : Matrix (Fin d) (Fin d) 𝕜) (n : ℕ) :
    (ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜) A ^ n) M = A ^ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change A * ((ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜) A ^ n) M) = _
    rw [ih, pow_succ', mul_assoc]

private lemma neg_mulRightCLM_pow_apply (A M : Matrix (Fin d) (Fin d) 𝕜) (n : ℕ) :
    ((-(ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜)).flip A) ^ n) M =
      M * (-A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change -((((-(ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜)).flip A) ^ n) M) * A) = _
    rw [ih, pow_succ, mul_neg, mul_neg, mul_assoc]

/-- **Conjugation identity for `expAd`**: `e^{ad_A}(M) = e^A * M * e^{-A}`. -/
theorem expAd_apply_eq_conj (A M : Matrix (Fin d) (Fin d) 𝕜) :
    expAd 𝕜 A M = exp A * M * exp (-A) := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ 𝕜 E
  let +nondep : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 (E →L[𝕜] E)
  let L : E →L[𝕜] E := ContinuousLinearMap.mul 𝕜 E A
  let R : E →L[𝕜] E := (ContinuousLinearMap.mul 𝕜 E).flip A
  have hcomm : Commute L (-R) := by
    ext X
    simp [L, R, mul_assoc]
  have hexp_ad : expAd 𝕜 A = exp (adOp 𝕜 A) := by
    rw [NormedSpace.exp_eq_tsum 𝕜, expAd_def]
    exact tsum_congr fun n ↦ by rw [adPow_def]
  have had_split : adOp 𝕜 A = L + (-R) := sub_eq_add_neg L R
  have hexpL (N : E) : exp L N = exp A * N := by
    have hsumL : Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • L ^ n) :=
      expSeries_summable' (𝕂 := 𝕜) L
    have hsumA : Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • A ^ n) :=
      expSeries_summable' (𝕂 := 𝕜) A
    have happ := (ContinuousLinearMap.apply 𝕜 E N).map_tsum hsumL
    have hmul := ((ContinuousLinearMap.mul 𝕜 E).flip N).map_tsum hsumA
    calc
      exp L N = (∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • L ^ n) N := by
        rw [NormedSpace.exp_eq_tsum 𝕜]
      _ = ∑' n : ℕ, (((n.factorial : 𝕜)⁻¹) • L ^ n) N := happ
      _ = ∑' n : ℕ, (((ContinuousLinearMap.mul 𝕜 E).flip N) (((n.factorial : 𝕜)⁻¹) • A ^ n)) :=
        tsum_congr fun n ↦ by
          change ((n.factorial : 𝕜)⁻¹) • ((L ^ n) N) = (((n.factorial : 𝕜)⁻¹) • A ^ n) * N
          rw [mulLeftCLM_pow_apply, smul_mul_assoc]
      _ = (∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • A ^ n) * N := hmul.symm
      _ = exp A * N := by rw [NormedSpace.exp_eq_tsum 𝕜]
  have hexpR : exp (-R) M = M * exp (-A) := by
    have hsumR : Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • (-R) ^ n) :=
      expSeries_summable' (𝕂 := 𝕜) (-R)
    have hsumA : Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • (-A) ^ n) :=
      expSeries_summable' (𝕂 := 𝕜) (-A)
    have happ := (ContinuousLinearMap.apply 𝕜 E M).map_tsum hsumR
    have hmul := (ContinuousLinearMap.mul 𝕜 E M).map_tsum hsumA
    calc
      exp (-R) M = (∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • (-R) ^ n) M := by
        rw [NormedSpace.exp_eq_tsum 𝕜]
      _ = ∑' n : ℕ, (((n.factorial : 𝕜)⁻¹) • (-R) ^ n) M := happ
      _ = ∑' n : ℕ, ((ContinuousLinearMap.mul 𝕜 E M) (((n.factorial : 𝕜)⁻¹) • (-A) ^ n)) :=
        tsum_congr fun n ↦ by
          change ((n.factorial : 𝕜)⁻¹) • (((-R) ^ n) M) = M * (((n.factorial : 𝕜)⁻¹) • (-A) ^ n)
          rw [neg_mulRightCLM_pow_apply, mul_smul_comm]
      _ = M * (∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • (-A) ^ n) := hmul.symm
      _ = M * exp (-A) := by rw [NormedSpace.exp_eq_tsum 𝕜]
  rw [hexp_ad, had_split, NormedSpace.exp_add_of_commute hcomm]
  change exp L (exp (-R) M) = _
  rw [hexpR, hexpL, mul_assoc]

/-- `HasSum` form of `e^{ad_A}(M) = e^A * M * e^{-A}`. -/
theorem hasSum_expAd (A M : Matrix (Fin d) (Fin d) 𝕜) :
    HasSum (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) (exp A * M * exp (-A)) := by
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) :=
    (summable_expAd_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)
  rw [← expAd_apply_eq_conj, expAd_apply_eq_tsum]
  exact hsum.hasSum

@[simp, grind =]
theorem expAd_zero :
    expAd 𝕜 (0 : Matrix (Fin d) (Fin d) 𝕜) =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  ext M
  rw [expAd_apply_eq_conj]
  simp

/-- Operator-norm bound `‖expAd 𝕜 A‖ ≤ Real.exp (2 * ‖A‖)`. -/
theorem norm_expAd_le (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖expAd 𝕜 A‖ ≤ Real.exp (2 * ‖A‖) := by
  rw [expAd_def, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded (exp_series_hasSum_exp' (𝕂 := ℝ) (2 * ‖A‖)) fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_adPow_le A n) (by positivity)

/-- Pointwise spectral-norm bound `‖expAd 𝕜 A M‖ ≤ Real.exp (2 * ‖A‖) * ‖M‖`. -/
theorem norm_expAd_apply_le (A M : Matrix (Fin d) (Fin d) 𝕜) :
    ‖expAd 𝕜 A M‖ ≤ Real.exp (2 * ‖A‖) * ‖M‖ :=
  ((expAd 𝕜 A).le_opNorm M).trans
    (mul_le_mul_of_nonneg_right (norm_expAd_le A) (norm_nonneg M))

/-- Joint continuity of `x ↦ expAd 𝕜 (f x) (g x)` along continuous matrix-valued maps `f` and
`g`. -/
theorem continuous_expAd_comp {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix (Fin d) (Fin d) 𝕜} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ expAd 𝕜 (f x) (g x)) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) 𝕜) := TauCeti.normedAlgebraRatOfReal
  rw [show (fun x : X ↦ expAd 𝕜 (f x) (g x)) = fun x ↦ exp (f x) * g x * exp (-f x) from
    funext fun x ↦ expAd_apply_eq_conj (f x) (g x)]
  fun_prop

end ExpAdAPI

end ExpAd

/-! ### 4. First Differential Operator (`dExpOp`) -/

section DExpOp

/-- The first differential operator `ℒ_A = ∑' n, ((n + 1)!)⁻¹ • ad_A^n` of the matrix exponential
as a continuous `𝕜`-linear endomorphism on `(d × d)` matrices. -/
@[expose] noncomputable def dExpOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  ∑' n : ℕ, (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n

section DExpOpAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Definitional series expansion of `dExpOp`. -/
theorem dExpOp_def (A : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A = ∑' n : ℕ, (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n := rfl

/-- The operator-valued power series defining `dExpOp` is unconditionally summable. -/
theorem summable_dExpOp_term (A : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * ‖A‖)) fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul ?_ (norm_adPow_le A n) (norm_nonneg _) (by positivity)
  gcongr
  exact Nat.le_succ n

/-- Pointwise summability of the power series defining `dExpOp`. -/
theorem summable_dExpOp_apply (A M : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) :=
  (summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)

/-- Pointwise evaluation of `dExpOp` as a convergent series. -/
theorem dExpOp_apply_eq_tsum (A M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A M = ∑' n : ℕ, (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M :=
  (ContinuousLinearMap.apply 𝕜 _ M).map_tsum (summable_dExpOp_term A)

/-- `HasSum` form of the series defining `dExpOp`. -/
theorem hasSum_dExpOp (A M : Matrix (Fin d) (Fin d) 𝕜) :
    HasSum (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) (dExpOp 𝕜 A M) := by
  rw [dExpOp_apply_eq_tsum]
  exact ((summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)).hasSum

private lemma unit_intervalIntegral_pow (k : ℕ) :
    (∫ τ in (0 : ℝ)..1, τ ^ k) = ((k + 1 : ℝ)⁻¹) := by
  have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1 : ℝ)) (τ ^ k) τ := fun τ _ ↦ by
    refine ((hasDerivAt_pow (k + 1) τ).div_const (k + 1 : ℝ)).congr_deriv ?_
    push_cast
    rw [mul_div_cancel_left₀ _ hk0]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ τ ^ k) volume (0 : ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [one_div]

private lemma hasSum_unit_intervalIntegral_pow_smul {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {c : ι → E}
    (hc : Summable fun i ↦ ‖c i‖) (k : ι → ℕ) :
    HasSum (fun i ↦ ((k i + 1 : ℝ)⁻¹) • c i)
      (∫ τ in (0 : ℝ)..1, ∑' i, (τ ^ k i : ℝ) • c i) := by
  have hterm_int (i : ι) :
      (∫ τ in (0 : ℝ)..1, (τ ^ k i : ℝ) • c i) = ((k i + 1 : ℝ)⁻¹) • c i := by
    rw [intervalIntegral.integral_smul_const, unit_intervalIntegral_pow]
  simp_rw [← hterm_int]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun i _ ↦ ‖c i‖)
    (fun i ↦ Continuous.aestronglyMeasurable (by fun_prop))
    ?_ ?_ intervalIntegrable_const ?_
  · intro i
    refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)
  · exact ae_of_all _ fun _ _ ↦ hc
  · refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    refine (Summable.of_norm_bounded hc fun i ↦ ?_).hasSum
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)

/-- **Integral representation of `dExpOp`**:
`dExpOp 𝕜 A M = ∫ τ in (0 : ℝ)..1, expAd 𝕜 ((τ : 𝕜) • A) M`. -/
theorem dExpOp_apply_eq_integral (A M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A M = ∫ τ in (0 : ℝ)..1, expAd 𝕜 ((τ : 𝕜) • A) M := by
  let c : ℕ → Matrix (Fin d) (Fin d) 𝕜 := fun n ↦ ((n.factorial : 𝕜)⁻¹) • adPow 𝕜 A n M
  have hc : Summable fun n ↦ ‖c n‖ :=
    ((summable_expAd_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)).norm
  have hint := hasSum_unit_intervalIntegral_pow_smul hc id
  have hterm (n : ℕ) :
      ((n + 1 : ℝ)⁻¹) • c n = (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M := by
    dsimp only [c]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
    congr 1
    push_cast [Nat.factorial_succ]
    rw [mul_inv]
  have hfun (τ : ℝ) :
      (∑' n : ℕ, (τ ^ n : ℝ) • c n) = expAd 𝕜 ((τ : 𝕜) • A) M := by
    rw [expAd_apply_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [c]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), adPow_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  simp_rw [id_eq, hterm, hfun] at hint
  exact (hasSum_dExpOp A M).unique hint

@[simp, grind =]
theorem dExpOp_zero :
    dExpOp 𝕜 (0 : Matrix (Fin d) (Fin d) 𝕜) =
      ContinuousLinearMap.id 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := by
  rw [dExpOp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [smul_zero]

/-- Operator-norm bound `‖dExpOp 𝕜 A‖ ≤ Real.exp (2 * ‖A‖)`. -/
theorem norm_dExpOp_le (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖dExpOp 𝕜 A‖ ≤ Real.exp (2 * ‖A‖) := by
  rw [dExpOp_def, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded (exp_series_hasSum_exp' (𝕂 := ℝ) (2 * ‖A‖)) fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  refine mul_le_mul ?_ (norm_adPow_le A n) (norm_nonneg _) (by positivity)
  gcongr
  exact Nat.le_succ n

/-- Pointwise spectral-norm bound `‖dExpOp 𝕜 A M‖ ≤ Real.exp (2 * ‖A‖) * ‖M‖`. -/
theorem norm_dExpOp_apply_le (A M : Matrix (Fin d) (Fin d) 𝕜) :
    ‖dExpOp 𝕜 A M‖ ≤ Real.exp (2 * ‖A‖) * ‖M‖ :=
  ((dExpOp 𝕜 A).le_opNorm M).trans
    (mul_le_mul_of_nonneg_right (norm_dExpOp_le A) (norm_nonneg M))

/-- Joint continuity of `x ↦ dExpOp 𝕜 (f x) (g x)` along continuous matrix-valued maps `f` and
`g`. -/
theorem continuous_dExpOp_comp {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix (Fin d) (Fin d) 𝕜} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ dExpOp 𝕜 (f x) (g x)) := by
  rw [show (fun x : X ↦ dExpOp 𝕜 (f x) (g x)) =
      fun x ↦ ∫ τ in (0 : ℝ)..1, expAd 𝕜 ((τ : 𝕜) • f x) (g x) from
    funext fun x ↦ dExpOp_apply_eq_integral (f x) (g x)]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  refine continuous_expAd_comp ?_ (hg.comp continuous_fst)
  exact Continuous.smul (f := fun q : X × ℝ ↦ (q.2 : 𝕜))
    (RCLike.continuous_ofReal.comp continuous_snd) (hf.comp continuous_fst)

end DExpOpAPI

private noncomputable def mapOfRealCLM {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  { toLinearMap :=
      { toFun := fun A ↦ A.map Complex.ofRealHom
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
    cont := by
      change Continuous (fun (A : Matrix (Fin d) (Fin d) ℝ) i j ↦ (A i j : ℂ))
      fun_prop }

/-- Compatibility of `expAd` with complexification `Complex.ofRealHom`. -/
theorem map_ofReal_expAd {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℝ) :
    (expAd ℝ A M).map Complex.ofRealHom =
      expAd ℂ (A.map Complex.ofRealHom) (M.map Complex.ofRealHom) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • adPow ℝ A n M) :=
    (summable_expAd_term A).mapL (ContinuousLinearMap.apply ℝ _ M)
  rw [expAd_apply_eq_tsum, expAd_apply_eq_tsum]
  change mapOfRealCLM (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • adPow ℝ A n M) = _
  rw [mapOfRealCLM.map_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [_root_.map_smul mapOfRealCLM]
  change ((n.factorial : ℝ)⁻¹ : ℝ) • (adPow ℝ A n M).map Complex.ofRealHom = _
  rw [map_ofReal_adPow, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl

/-- Compatibility of `dExpOp` with complexification `Complex.ofRealHom`. -/
theorem map_ofReal_dExpOp {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℝ) :
    (dExpOp ℝ A M).map Complex.ofRealHom =
      dExpOp ℂ (A.map Complex.ofRealHom) (M.map Complex.ofRealHom) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsum : Summable (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹) • adPow ℝ A n M) :=
    (summable_dExpOp_term A).mapL (ContinuousLinearMap.apply ℝ _ M)
  rw [dExpOp_apply_eq_tsum, dExpOp_apply_eq_tsum]
  change mapOfRealCLM (∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • adPow ℝ A n M) = _
  rw [mapOfRealCLM.map_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [_root_.map_smul mapOfRealCLM]
  change (((n + 1).factorial : ℝ)⁻¹ : ℝ) • (adPow ℝ A n M).map Complex.ofRealHom = _
  rw [map_ofReal_adPow, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl

end DExpOp

end Papers.arxiv_2001_01098
