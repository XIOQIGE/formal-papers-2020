module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Meichen Guo, Claudio De Persis, Pietro
Tesi, "Data-driven stabilization of nonlinear polynomial systems with noisy data",
arXiv:2011.07833v6, https://arxiv.org/abs/2011.07833. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2011_07833.SystemModel

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Data-Driven Stabilization with Noisy Data and Input Matrix Bound (Section III-A)

This module formalizes Section III-A (lines 193–368) of
Meichen Guo, Claudio De Persis, and Pietro Tesi,
*Data-driven stabilization of nonlinear polynomial systems with noisy data* (`arXiv:2011.07833v6`,
`Bx_stabilization_v6.tex`), inside
`namespace Papers.arxiv_2011_07833`:

1. **Block matrix and matrix-valued Young inequalities**: `fromCols_mul_fromCols_transpose`,
   `posSemidef_fromCols_self_mul_transpose` (Eq. (7)),
   `posSemidef_congr_sub`, `matrix_young_ineq`, and `schur_complement_quad_form`.
2. **Closed-loop representation and Lyapunov derivative identity**: `augmentedNoiseMatE`,
   `augmentedInputDataUHat₀`, `noisyClosedLoopFieldI`,
   `polyClosedLoopField_eq_noisyClosedLoopFieldI` (Eq. (6)), and
   `quadLyapunovFDeriv_noisyClosedLoopI` (Eq. (11)).
3. **Theorem 1**: `upsilonE`, `noisyStabilizationI`, and
   `noisyAsymptoticStabilizationI`, proving global stability and global asymptotic stability
   under Assumptions 1 and 2 via SOS relaxation Eq. (9).
4. **Input-independent specialization (Remark 1) and rank condition (Remark 2)**:
   `upsilonD_inputIndep`, `noisyStabilization_inputIndependent`,
   `noisyAsymptoticStabilization_inputIndependent`, `rank_polyEvalMat_H_mul_P`,
   `rank_polyEvalMat_H_le_rank_Z₀`, and `rank_polyEvalMat_H_le_p`.

## Main declarations

- `fromCols_mul_fromCols_transpose`, `posSemidef_fromCols_self_mul_transpose`,
  `posSemidef_congr_sub`, `matrix_young_ineq`, `schur_complement_quad_form`.
- `augmentedNoiseMatE`, `augmentedInputDataUHat₀`, `noisyClosedLoopFieldI`,
  `polyClosedLoopField_eq_noisyClosedLoopFieldI`, `quadLyapunovFDeriv_noisyClosedLoopI`.
- `upsilonE`, `noisyStabilizationI`, `noisyAsymptoticStabilizationI`.
- `upsilonD_inputIndep`, `noisyStabilization_inputIndependent`,
  `noisyAsymptoticStabilization_inputIndependent`.
- `rank_polyEvalMat_H_mul_P`, `rank_polyEvalMat_H_le_rank_Z₀`, `rank_polyEvalMat_H_le_p`.

## Source correspondence

- `Bx_stabilization_v6.tex`, Section III-A (lines 193–368):
  - Assumption 1 (lines 210–212) and Assumption 2 (lines 245–247): represented directly by
    `(R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef` and `(R_B * R_Bᵀ - B * Bᵀ).PosSemidef`.
  - Eq. (6) (lines 220–242): `augmentedNoiseMatE`,
    `augmentedInputDataUHat₀`, `noisyClosedLoopFieldI`,
    `polyClosedLoopField_eq_noisyClosedLoopFieldI`.
  - Eq. (7) (lines 249–256): `posSemidef_fromCols_self_mul_transpose`.
  - Theorem 1 (Eqs. (8)–(10), lines 261–336): `upsilonE`,
    `noisyStabilizationI`, `noisyAsymptoticStabilizationI`.
  - Remark 1 (lines 341–363): `upsilonD_inputIndep`,
    `noisyStabilization_inputIndependent`, `noisyAsymptoticStabilization_inputIndependent`.
  - Remark 2 (lines 365–367): `rank_polyEvalMat_H_mul_P`,
    `rank_polyEvalMat_H_le_rank_Z₀`, `rank_polyEvalMat_H_le_p`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07833

open Filter Matrix ODE Optimization.SumOfSquares Set Topology
open scoped Matrix

/-! ## 1. Block Matrix Identities and Matrix-Valued Young Inequalities -/

section MatrixInequalities

/-- Outer product identity for horizontally concatenated real matrices:
`[A  B] * [A  B]ᵀ = A * Aᵀ + B * Bᵀ`. -/
theorem fromCols_mul_fromCols_transpose {n q T : ℕ}
    (A : Matrix (Fin n) (Fin q) ℝ) (B : Matrix (Fin n) (Fin T) ℝ) :
    Matrix.fromCols A B * (Matrix.fromCols A B)ᵀ = A * Aᵀ + B * Bᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- Combined uncertainty bound Eq. (7): if `B * Bᵀ ⪯ R_B * R_Bᵀ` and
`D₀ * D₀ᵀ ⪯ R_D * R_Dᵀ`, then `E * Eᵀ ⪯ R_E * R_Eᵀ` for `E = [B  D₀]` and `R_E = [R_B  R_D]`. -/
theorem posSemidef_fromCols_self_mul_transpose {n q T : ℕ}
    {B R_B : Matrix (Fin n) (Fin q) ℝ} {D₀ R_D : Matrix (Fin n) (Fin T) ℝ}
    (hB : (R_B * R_Bᵀ - B * Bᵀ).PosSemidef) (hD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef) :
    (Matrix.fromCols R_B R_D * (Matrix.fromCols R_B R_D)ᵀ -
      Matrix.fromCols B D₀ * (Matrix.fromCols B D₀)ᵀ).PosSemidef := by
  rw [fromCols_mul_fromCols_transpose, fromCols_mul_fromCols_transpose, add_sub_add_comm]
  exact hB.add hD

/-- Congruence preserves Loewner order: if `Q₂ - Q₁` is positive semidefinite, then so is
`L * Q₂ * Lᵀ - L * Q₁ * Lᵀ`. -/
theorem posSemidef_congr_sub {p n : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : (Q₂ - Q₁).PosSemidef) :
    (L * Q₂ * Lᵀ - L * Q₁ * Lᵀ).PosSemidef := by
  have heq : L * Q₂ * Lᵀ - L * Q₁ * Lᵀ = L * (Q₂ - Q₁) * Lᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [heq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.mul_mul_conjTranspose_same L

/-- Matrix-valued Young's inequality (line 322): for any `ε₂ > 0` and real matrices `L, M` of
matching dimensions, `ε₂ L Lᵀ + ε₂⁻¹ M Mᵀ + L Mᵀ + M Lᵀ` is positive semidefinite. -/
theorem matrix_young_ineq {ι κ : Type*} [Finite ι] [Fintype κ] {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (L M : Matrix ι κ ℝ) :
    (ε₂ • (L * Lᵀ) + ε₂⁻¹ • (M * Mᵀ) + L * Mᵀ + M * Lᵀ).PosSemidef := by
  let a : ℝ := Real.sqrt ε₂
  let b : ℝ := Real.sqrt ε₂⁻¹
  have ha : a * a = ε₂ := Real.mul_self_sqrt hε₂.le
  have hb : b * b = ε₂⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hε₂.le)
  have hab : a * b = 1 := by
    rw [← Real.sqrt_mul hε₂.le, mul_inv_cancel₀ hε₂.ne', Real.sqrt_one]
  let Z : Matrix ι κ ℝ := a • L + b • M
  have hZ : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  have hExpand : Z * Zᵀ = ε₂ • (L * Lᵀ) + ε₂⁻¹ • (M * Mᵀ) + L * Mᵀ + M * Lᵀ := by
    ext i j
    simp only [Z, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    calc (∑ k : κ, (a * L i k + b * M i k) * (a * L j k + b * M j k))
        = (a * a) * (∑ k : κ, L i k * L j k) +
            (b * b) * (∑ k : κ, M i k * M j k) +
            (a * b) * (∑ k : κ, L i k * M j k) +
            (a * b) * (∑ k : κ, M i k * L j k) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ε₂ * (∑ k : κ, L i k * L j k) +
            ε₂⁻¹ * (∑ k : κ, M i k * M j k) +
            (∑ k : κ, L i k * M j k) +
            (∑ k : κ, M i k * L j k) := by
          rw [ha, hb, hab, one_mul, one_mul]
  rwa [hExpand] at hZ

/-- Vector-form Schur complement inequality: if the symmetric block matrix
`[[A, Bᵀ], [B, ε₂ I]]` is positive semidefinite with `ε₂ > 0`, then
`w ⬝ᵥ ((A - ε₂⁻¹ • (Bᵀ * B)) *ᵥ w) ≥ 0` for all `w`. -/
theorem schur_complement_quad_form {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    (hBlock : (Matrix.fromBlocks A Bᵀ B (ε₂ • (1 : Matrix κ κ ℝ))).PosSemidef)
    (w : ι → ℝ) :
    0 ≤ w ⬝ᵥ ((A - ε₂⁻¹ • (Bᵀ * B)) *ᵥ w) := by
  let z : κ → ℝ := -(ε₂⁻¹) • (B *ᵥ w)
  let ξ : ι ⊕ κ → ℝ := Sum.elim w z
  have hnonneg : 0 ≤ ξ ⬝ᵥ ((Matrix.fromBlocks A Bᵀ B (ε₂ • 1)) *ᵥ ξ) := by
    simpa only [star_trivial] using hBlock.dotProduct_mulVec_nonneg ξ
  have hquad :
      ξ ⬝ᵥ ((Matrix.fromBlocks A Bᵀ B (ε₂ • 1)) *ᵥ ξ) =
        w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (Bᵀ *ᵥ z) + z ⬝ᵥ (B *ᵥ w) + z ⬝ᵥ ((ε₂ • 1) *ᵥ z) := by
    simp only [ξ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    have h1 :
        (∑ i : ι, w i * ((∑ j : ι, A i j * w j) + ∑ j : κ, Bᵀ i j * z j)) =
          (∑ i : ι, w i * ∑ j : ι, A i j * w j) +
            (∑ i : ι, w i * ∑ j : κ, Bᵀ i j * z j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
    have h2 :
        (∑ i : κ,
          z i * ((∑ j : ι, B i j * w j) +
            ∑ j : κ, (ε₂ • (1 : Matrix κ κ ℝ)) i j * z j)) =
          (∑ i : κ, z i * ∑ j : ι, B i j * w j) +
            (∑ i : κ, z i * ∑ j : κ, (ε₂ • (1 : Matrix κ κ ℝ)) i j * z j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
    rw [h1, h2]
    ring
  have hsym : (B *ᵥ w) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ ((Bᵀ * B) *ᵥ w) := by
    calc (B *ᵥ w) ⬝ᵥ (B *ᵥ w)
        = (w ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ w) := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = w ⬝ᵥ ((Bᵀ * B) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
  have hcross1 : w ⬝ᵥ (Bᵀ *ᵥ z) = -(ε₂⁻¹) * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by
    simp only [z, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
  have hcross2 : z ⬝ᵥ (B *ᵥ w) = -(ε₂⁻¹) * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by
    simp only [z, smul_dotProduct, smul_eq_mul, hsym]
  have hdiag : z ⬝ᵥ ((ε₂ • 1) *ᵥ z) = ε₂⁻¹ * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by
    simp only [z, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    have hcancel : -(ε₂⁻¹) * (ε₂ * -(ε₂⁻¹)) = ε₂⁻¹ := by
      calc -(ε₂⁻¹) * (ε₂ * -(ε₂⁻¹))
          = (ε₂⁻¹ * ε₂) * ε₂⁻¹ := by ring
        _ = 1 * ε₂⁻¹ := by rw [inv_mul_cancel₀ hε₂.ne']
        _ = ε₂⁻¹ := one_mul _
    calc -(ε₂⁻¹) * (ε₂ * (-(ε₂⁻¹) * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w))))
        = (-(ε₂⁻¹) * (ε₂ * -(ε₂⁻¹))) * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by ring
      _ = ε₂⁻¹ * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by rw [hcancel]
  rw [hquad, hcross1, hcross2, hdiag] at hnonneg
  have hsub :
      w ⬝ᵥ ((A - ε₂⁻¹ • (Bᵀ * B)) *ᵥ w) =
        w ⬝ᵥ (A *ᵥ w) - ε₂⁻¹ * (w ⬝ᵥ ((Bᵀ * B) *ᵥ w)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

private lemma young_bound_step {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {ε₂ ε₁x : ℝ} (hε₂ : 0 < ε₂)
    (XY : Matrix ι ι ℝ)
    (JE : Matrix ι κ ℝ) (UY : Matrix κ ι ℝ)
    (JRJ_sub_JEJ : Matrix ι ι ℝ)
    (Ups : Matrix ι ι ℝ)
    (hUps : Ups = -XY - XYᵀ - ε₂ • (JRJ_sub_JEJ + JE * JEᵀ))
    (w : ι → ℝ)
    (hSchurW : 0 ≤ w ⬝ᵥ ((Ups - ε₁x • 1 - ε₂⁻¹ • (UYᵀ * UY)) *ᵥ w))
    (hJRJ_nonneg : 0 ≤ w ⬝ᵥ ((ε₂ • JRJ_sub_JEJ) *ᵥ w)) :
    0 ≤ w ⬝ᵥ ((-(XY - JE * UY) - (XY - JE * UY)ᵀ) *ᵥ w) - ε₁x * (w ⬝ᵥ w) := by
  have hYoung :
      0 ≤ w ⬝ᵥ
        ((ε₂ • (JE * JEᵀ) + ε₂⁻¹ • (UYᵀ * (UYᵀ)ᵀ) + JE * (UYᵀ)ᵀ + UYᵀ * JEᵀ) *ᵥ w) := by
    simpa only [star_trivial] using (matrix_young_ineq hε₂ JE UYᵀ).dotProduct_mulVec_nonneg w
  have hId :
      (w ⬝ᵥ ((Ups - ε₁x • 1 - ε₂⁻¹ • (UYᵀ * UY)) *ᵥ w)) +
      (w ⬝ᵥ ((ε₂ • JRJ_sub_JEJ) *ᵥ w)) +
      (w ⬝ᵥ ((ε₂ • (JE * JEᵀ) + ε₂⁻¹ • (UYᵀ * (UYᵀ)ᵀ) + JE * (UYᵀ)ᵀ + UYᵀ * JEᵀ) *ᵥ w)) =
      w ⬝ᵥ ((-(XY - JE * UY) - (XY - JE * UY)ᵀ) *ᵥ w) - ε₁x * (w ⬝ᵥ w) := by
    rw [hUps]
    have hMat :
        (-XY - XYᵀ - ε₂ • (JRJ_sub_JEJ + JE * JEᵀ) - ε₁x • 1 -
          ε₂⁻¹ • (UYᵀ * UY)) +
        ε₂ • JRJ_sub_JEJ +
        (ε₂ • (JE * JEᵀ) + ε₂⁻¹ • (UYᵀ * (UYᵀ)ᵀ) + JE * (UYᵀ)ᵀ + UYᵀ * JEᵀ) =
        (-(XY - JE * UY) - (XY - JE * UY)ᵀ) - ε₁x • 1 := by
      simp only [Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_mul, smul_add]
      abel
    calc (w ⬝ᵥ
          ((-XY - XYᵀ - ε₂ • (JRJ_sub_JEJ + JE * JEᵀ) - ε₁x • 1 -
            ε₂⁻¹ • (UYᵀ * UY)) *ᵥ w)) +
        (w ⬝ᵥ ((ε₂ • JRJ_sub_JEJ) *ᵥ w)) +
        (w ⬝ᵥ ((ε₂ • (JE * JEᵀ) + ε₂⁻¹ • (UYᵀ * (UYᵀ)ᵀ) + JE * (UYᵀ)ᵀ + UYᵀ * JEᵀ) *ᵥ w))
        = w ⬝ᵥ
          (((-XY - XYᵀ - ε₂ • (JRJ_sub_JEJ + JE * JEᵀ) - ε₁x • 1 -
            ε₂⁻¹ • (UYᵀ * UY)) +
            ε₂ • JRJ_sub_JEJ +
            (ε₂ • (JE * JEᵀ) + ε₂⁻¹ • (UYᵀ * (UYᵀ)ᵀ) + JE * (UYᵀ)ᵀ + UYᵀ * JEᵀ)) *ᵥ w) := by
          simp only [Matrix.add_mulVec, dotProduct_add]
      _ = w ⬝ᵥ (((-(XY - JE * UY) - (XY - JE * UY)ᵀ) - ε₁x • 1) *ᵥ w) := by rw [hMat]
      _ = w ⬝ᵥ ((-(XY - JE * UY) - (XY - JE * UY)ᵀ) *ᵥ w) - ε₁x * (w ⬝ᵥ w) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

end MatrixInequalities

/-! ## 2. Closed-Loop Representation (Eq. 6) and Lyapunov Derivative Identity (Eq. 11) -/

section ClosedLoopRepresentationI

/-- Combined unknown input-and-noise matrix `E := [B  D₀]` (line 239). -/
def augmentedNoiseMatE {n q T : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (D₀ : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin n) (Fin q ⊕ Fin T) ℝ :=
  Matrix.fromCols B D₀

/-- Definitional formula for `augmentedNoiseMatE`. -/
theorem augmentedNoiseMatE_def {n q T : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (D₀ : Matrix (Fin n) (Fin T) ℝ) :
    augmentedNoiseMatE B D₀ = Matrix.fromCols B D₀ := rfl

/-- Data-dependent polynomial matrix `\widehat{U}₀(x) := [\overline{U}₀ - W(x) U₀; I_T]`
(line 240). -/
noncomputable def augmentedInputDataUHat₀ {n q m T : ℕ}
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ)) :
    Matrix (Fin q ⊕ Fin T) (Fin T) (MvPolynomial (Fin n) ℝ) :=
  Matrix.fromRows (constPolyMat UBar₀ - W * constPolyMat U₀) 1

/-- Definitional formula for `augmentedInputDataUHat₀`. -/
theorem augmentedInputDataUHat₀_def {n q m T : ℕ}
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ)) :
    augmentedInputDataUHat₀ U₀ UBar₀ W =
      Matrix.fromRows (constPolyMat UBar₀ - W * constPolyMat U₀) 1 := rfl

/-- Data-based closed-loop vector field `(X₁ - E \widehat{U}₀(x)) Y(x) P⁻¹ \hat{Z}(x)`
(line 234). -/
noncomputable def noisyClosedLoopFieldI {n q m T p : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (D₀ : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    ((X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *ᵥ
      (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)))

/-- Definitional formula for `noisyClosedLoopFieldI`. -/
theorem noisyClosedLoopFieldI_def {n q m T p : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (D₀ : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    noisyClosedLoopFieldI B D₀ X₁ U₀ UBar₀ W P Y ZHat x =
      WithLp.toLp 2
        ((X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *ᵥ
          (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))) := rfl

/-- Data-based closed-loop representation Eq. (6) (lines 222–236):
under `Z(x) = H(x) \hat{Z}(x)`, `Z₀ Y(x) = H(x) P`, `P ≻ 0`, and `X₁ = A Z₀ + B \overline{U}₀ + D₀`,
the closed-loop polynomial system with `F(x) = U₀ Y(x) P⁻¹` coincides with
`noisyClosedLoopFieldI`. -/
theorem polyClosedLoopField_eq_noisyClosedLoopFieldI {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ : Matrix (Fin n) (Fin T) ℝ) (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x =
      noisyClosedLoopFieldI B D₀ X₁ U₀ UBar₀ W P Y ZHat x := by
  apply WithLp.ofLp_injective 2
  have hZY_eval : Z₀ * polyEvalMat Y x = polyEvalMat H x * P := by
    have h := polyMat_eq_iff_forall_polyEvalMat.mp hZY x
    simpa only [polyEvalMat_mul, polyEvalMat_constPolyMat] using h
  have hEU :
      augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x =
        B * (UBar₀ - polyEvalMat W x * U₀) + D₀ := by
    simp only [augmentedNoiseMatE_def, augmentedInputDataUHat₀_def, polyEvalMat_def]
    ext i k
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.one_apply]
  have hMat :
      X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x =
        A * Z₀ + B * (polyEvalMat W x * U₀) := by
    rw [hData, hEU, Matrix.mul_sub]
    abel
  simp only [polyClosedLoopField_ofLp, noisyClosedLoopFieldI_def, polyEvalMat_mul,
    polyEvalMat_constPolyMat, hZ, polyEvalVec_mulVec]
  rw [hMat]
  have hterm1 :
      A *ᵥ (polyEvalMat H x *ᵥ polyEvalVec ZHat x) =
        (A * Z₀) *ᵥ (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
    have hHP : polyEvalMat H x * (P * P⁻¹) = polyEvalMat H x := by
      rw [mul_inv_of_posDef hP, Matrix.mul_one]
    calc A *ᵥ (polyEvalMat H x *ᵥ polyEvalVec ZHat x)
        = (A * polyEvalMat H x) *ᵥ polyEvalVec ZHat x := by rw [Matrix.mulVec_mulVec]
      _ = (A * (polyEvalMat H x * (P * P⁻¹))) *ᵥ polyEvalVec ZHat x := by rw [hHP]
      _ = (A * ((polyEvalMat H x * P) * P⁻¹)) *ᵥ polyEvalVec ZHat x := by rw [Matrix.mul_assoc]
      _ = (A * ((Z₀ * polyEvalMat Y x) * P⁻¹)) *ᵥ polyEvalVec ZHat x := by rw [hZY_eval]
      _ = (A * Z₀) *ᵥ (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hterm2 :
      B *ᵥ (polyEvalMat W x *ᵥ ((U₀ * polyEvalMat Y x * P⁻¹) *ᵥ polyEvalVec ZHat x)) =
        (B * (polyEvalMat W x * U₀)) *ᵥ (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [Matrix.add_mulVec, hterm1, hterm2]

/-- Lyapunov derivative identity Eq. (11) (lines 293–296) along the closed-loop
dynamics Eq. (6). -/
theorem quadLyapunovFDeriv_noisyClosedLoopI {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ : Matrix (Fin n) (Fin T) ℝ) (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunovFDeriv P ZHat x
        (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x) =
      -((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        ((-(polyEvalMat (polyJacobian ZHat) x *
            (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *
            polyEvalMat Y x) -
          (polyEvalMat Y x)ᵀ *
            (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x)ᵀ *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x))) := by
  let M : Matrix (Fin n) (Fin p) ℝ :=
    (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *
      polyEvalMat Y x
  have hv :
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp =
        M *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    rw [polyClosedLoopField_eq_noisyClosedLoopFieldI A B D₀ X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData x]
    dsimp only [M, noisyClosedLoopFieldI_def]
    rw [Matrix.mulVec_mulVec]
  rw [quadLyapunovFDeriv_eq_symm P ZHat x _ M hv]
  have hneg :
      -(polyEvalMat (polyJacobian ZHat) x * M +
        Mᵀ * (polyEvalMat (polyJacobian ZHat) x)ᵀ) =
      -(polyEvalMat (polyJacobian ZHat) x *
          (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *
          polyEvalMat Y x) -
        (polyEvalMat Y x)ᵀ *
          (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x)ᵀ *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ := by
    dsimp only [M]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    abel
  rw [← hneg, Matrix.neg_mulVec, dotProduct_neg, neg_neg]

end ClosedLoopRepresentationI

/-! ## 3. Theorem 1 (Data-Driven Stabilization under Noise and Input Bounds) -/

section TheoremI

/-- Polynomial matrix `\Upsilon_E(x)` defined in Theorem 1 (lines 277–281). -/
noncomputable def upsilonE {n q T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (R_E : Matrix (Fin n) (Fin q ⊕ Fin T) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : ℝ) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin n) ℝ) :=
  -(polyJacobian ZHat * constPolyMat X₁ * Y) -
    Yᵀ * constPolyMat X₁ᵀ * (polyJacobian ZHat)ᵀ -
    ε₂ • (polyJacobian ZHat * constPolyMat (R_E * R_Eᵀ) * (polyJacobian ZHat)ᵀ)

/-- Definitional formula for `upsilonE`. -/
theorem upsilonE_def {n q T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (R_E : Matrix (Fin n) (Fin q ⊕ Fin T) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : ℝ) :
    upsilonE ZHat X₁ R_E Y ε₂ =
      -(polyJacobian ZHat * constPolyMat X₁ * Y) -
        Yᵀ * constPolyMat X₁ᵀ * (polyJacobian ZHat)ᵀ -
        ε₂ • (polyJacobian ZHat * constPolyMat (R_E * R_Eᵀ) * (polyJacobian ZHat)ᵀ) := rfl

private lemma upsilonE_diss_ineq {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ) (R_B : Matrix (Fin n) (Fin q) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    (hAssumpB : (R_B * R_Bᵀ - B * Bᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂ - ε₁ • 1)
        (Yᵀ * (augmentedInputDataUHat₀ U₀ UBar₀ W)ᵀ)
        (augmentedInputDataUHat₀ U₀ UBar₀ W * Y)
        (ε₂ • 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
      (polyEvalMat (polyJacobian ZHat) x *ᵥ
        (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp)) ≤
      -(MvPolynomial.eval x.ofLp ε₁) *
        ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
  have hpsd_x := posSemidef_polyEvalMat_of_isSOSMatrix hSOS x
  have hpsd_block :
      (Matrix.fromBlocks
        (polyEvalMat (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂) x -
          MvPolynomial.eval x.ofLp ε₁ • 1)
        (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)ᵀ
        (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)
        (ε₂ • 1)).PosSemidef := by
    have heval :
        polyEvalMat
          (Matrix.fromBlocks
            (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂ - ε₁ • 1)
            (Yᵀ * (augmentedInputDataUHat₀ U₀ UBar₀ W)ᵀ)
            (augmentedInputDataUHat₀ U₀ UBar₀ W * Y)
            (ε₂ • 1)) x =
        Matrix.fromBlocks
          (polyEvalMat (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂) x -
            MvPolynomial.eval x.ofLp ε₁ • 1)
          (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)ᵀ
          (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)
          (ε₂ • 1) := by
      simp only [polyEvalMat_fromBlocks, polyEvalMat_sub, polyEvalMat_smul_poly,
        polyEvalMat_one, polyEvalMat_mul, polyEvalMat_transpose, polyEvalMat_smul,
        Matrix.transpose_mul]
    rwa [← heval]
  have hSchur :=
    schur_complement_quad_form
      (B := polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)
      hε₂ hpsd_block (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hE_bound := posSemidef_fromCols_self_mul_transpose hAssumpB hAssumpD
  have hJE_bound :
      0 ≤ (P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        ((ε₂ • (polyEvalMat (polyJacobian ZHat) x *
            (Matrix.fromCols R_B R_D * (Matrix.fromCols R_B R_D)ᵀ) *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ -
          polyEvalMat (polyJacobian ZHat) x *
            (augmentedNoiseMatE B D₀ * (augmentedNoiseMatE B D₀)ᵀ) *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ)) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
    rw [augmentedNoiseMatE_def]
    have hpsd := (posSemidef_congr_sub (polyEvalMat (polyJacobian ZHat) x) hE_bound).smul hε₂.le
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hUps_eval :
      polyEvalMat (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂) x =
        -(polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x) -
          (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x)ᵀ -
          ε₂ • ((polyEvalMat (polyJacobian ZHat) x *
              (Matrix.fromCols R_B R_D * (Matrix.fromCols R_B R_D)ᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ -
            polyEvalMat (polyJacobian ZHat) x *
              (augmentedNoiseMatE B D₀ * (augmentedNoiseMatE B D₀)ᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ) +
            (polyEvalMat (polyJacobian ZHat) x * augmentedNoiseMatE B D₀) *
              (polyEvalMat (polyJacobian ZHat) x * augmentedNoiseMatE B D₀)ᵀ) := by
    simp only [upsilonE_def, polyEvalMat_sub, polyEvalMat_neg, polyEvalMat_mul,
      polyEvalMat_constPolyMat, polyEvalMat_transpose, polyEvalMat_smul,
      Matrix.transpose_mul, Matrix.mul_assoc, sub_add_cancel]
  have hStep :=
    young_bound_step hε₂
      (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x)
      (polyEvalMat (polyJacobian ZHat) x * augmentedNoiseMatE B D₀)
      (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)
      (polyEvalMat (polyJacobian ZHat) x *
          (Matrix.fromCols R_B R_D * (Matrix.fromCols R_B R_D)ᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ -
        polyEvalMat (polyJacobian ZHat) x *
          (augmentedNoiseMatE B D₀ * (augmentedNoiseMatE B D₀)ᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ)
      (polyEvalMat (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂) x)
      hUps_eval
      (P⁻¹ *ᵥ polyEvalVec ZHat x)
      hSchur
      hJE_bound
  have hLyap :=
    quadLyapunovFDeriv_noisyClosedLoopI A B D₀ X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData x
  rw [quadLyapunovFDeriv_apply] at hLyap
  have hDiff :
      -(polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x -
          polyEvalMat (polyJacobian ZHat) x * augmentedNoiseMatE B D₀ *
            (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x)) -
        (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x -
          polyEvalMat (polyJacobian ZHat) x * augmentedNoiseMatE B D₀ *
            (polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x * polyEvalMat Y x))ᵀ =
      -(polyEvalMat (polyJacobian ZHat) x *
          (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x) *
          polyEvalMat Y x) -
        (polyEvalMat Y x)ᵀ *
          (X₁ - augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x)ᵀ *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_assoc]
  rw [hDiff] at hStep
  linarith

/-- **Theorem 1 (Global Stabilization, lines 261–288)**:
for the polynomial system Eq. (2) with `Z(x) = H(x) \hat{Z}(x)` and noisy
data `X₁ = A Z₀ + B \overline{U}₀ + D₀`, under Assumptions 1 and 2 (`D₀ D₀ᵀ ⪯ R_D R_Dᵀ` and
`B Bᵀ ⪯ R_B R_Bᵀ`), if there exist `P ≻ 0`, polynomial matrix `Y(x)`, SOS polynomial `ε₁(x)`,
and `ε₂ > 0` satisfying `Z₀ Y(x) = H(x) P` and the SOS matrix condition Eq. (9),
then the state-feedback controller `u = U₀ Y(x) P⁻¹ \hat{Z}(x)` globally stabilizes the
closed-loop polynomial system. -/
theorem noisyStabilizationI {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ) (R_B : Matrix (Fin n) (Fin q) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    (hAssumpB : (R_B * R_Bᵀ - B * Bᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂ - ε₁ • 1)
        (Yᵀ * (augmentedInputDataUHat₀ U₀ UBar₀ W)ᵀ)
        (augmentedInputDataUHat₀ U₀ UBar₀ W * Y)
        (ε₂ • 1))) :
    IsGloballyStabilized
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyStabilized_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁
    (upsilonE_diss_ineq A B D₀ R_D R_B X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData hAssumpD hAssumpB hε₂ hSOS)

/-- **Theorem 1 (Global Asymptotic Stabilization, lines 287–288)**:
if in addition `ε₁(x) > 0` for all `x ≠ 0`, the closed-loop system under
`u = U₀ Y(x) P⁻¹ \hat{Z}(x)` is globally asymptotically stable at the origin. -/
theorem noisyAsymptoticStabilizationI {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ) (R_B : Matrix (Fin n) (Fin q) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    (hAssumpB : (R_B * R_Bᵀ - B * Bᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonE ZHat X₁ (Matrix.fromCols R_B R_D) Y ε₂ - ε₁ • 1)
        (Yᵀ * (augmentedInputDataUHat₀ U₀ UBar₀ W)ᵀ)
        (augmentedInputDataUHat₀ U₀ UBar₀ W * Y)
        (ε₂ • 1))) :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyAsymptoticallyStable_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁ hε₁_pos
    (upsilonE_diss_ineq A B D₀ R_D R_B X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData hAssumpD hAssumpB hε₂ hSOS)

end TheoremI

/-! ## 4. Remark 1 (Input Vector Field Independent of `x`) and Remark 2 (Rank Condition on `Z₀`) -/

section RemarksI

/-- Polynomial matrix `\Upsilon(x)` defined in Remark 1 (lines 359–362) when the input vector
field is independent of `x` (`W(x) = I_m`). -/
noncomputable def upsilonD_inputIndep {n T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : MvPolynomial (Fin n) ℝ) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin n) ℝ) :=
  -(polyJacobian ZHat * constPolyMat X₁ * Y) -
    Yᵀ * constPolyMat X₁ᵀ * (polyJacobian ZHat)ᵀ -
    ε₂ • (polyJacobian ZHat * constPolyMat (R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ)

/-- Definitional formula for `upsilonD_inputIndep`. -/
theorem upsilonD_inputIndep_def {n T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : MvPolynomial (Fin n) ℝ) :
    upsilonD_inputIndep ZHat X₁ R_D Y ε₂ =
      -(polyJacobian ZHat * constPolyMat X₁ * Y) -
        Yᵀ * constPolyMat X₁ᵀ * (polyJacobian ZHat)ᵀ -
        ε₂ • (polyJacobian ZHat * constPolyMat (R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ) := rfl

private lemma upsilonD_inputIndep_diss_ineq {n N m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * U₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ}
    (hε₂_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < MvPolynomial.eval x.ofLp ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD_inputIndep ZHat X₁ R_D Y ε₂ - ε₁ • 1)
        Yᵀ
        Y
        (ε₂ • 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
      (polyEvalMat (polyJacobian ZHat) x *ᵥ
        (polyClosedLoopField A B Z (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
          (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp)) ≤
      -(MvPolynomial.eval x.ofLp ε₁) *
        ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
  let IdW : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) := 1
  have hε₂x : 0 < MvPolynomial.eval x.ofLp ε₂ := hε₂_pos x
  have hpsd_x := posSemidef_polyEvalMat_of_isSOSMatrix hSOS x
  have hpsd_block :
      (Matrix.fromBlocks
        (polyEvalMat (upsilonD_inputIndep ZHat X₁ R_D Y ε₂) x - MvPolynomial.eval x.ofLp ε₁ • 1)
        (polyEvalMat Y x)ᵀ
        (polyEvalMat Y x)
        (MvPolynomial.eval x.ofLp ε₂ • 1)).PosSemidef := by
    have heval :
        polyEvalMat
          (Matrix.fromBlocks
            (upsilonD_inputIndep ZHat X₁ R_D Y ε₂ - ε₁ • 1)
            Yᵀ
            Y
            (ε₂ • 1)) x =
        Matrix.fromBlocks
          (polyEvalMat (upsilonD_inputIndep ZHat X₁ R_D Y ε₂) x - MvPolynomial.eval x.ofLp ε₁ • 1)
          (polyEvalMat Y x)ᵀ
          (polyEvalMat Y x)
          (MvPolynomial.eval x.ofLp ε₂ • 1) := by
      simp only [polyEvalMat_fromBlocks, polyEvalMat_sub, polyEvalMat_smul_poly,
        polyEvalMat_one, polyEvalMat_transpose]
    rwa [← heval]
  have hSchur :=
    schur_complement_quad_form (B := polyEvalMat Y x) hε₂x hpsd_block (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hJD_bound :
      0 ≤ (P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        ((MvPolynomial.eval x.ofLp ε₂ •
          (polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ -
            polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ)) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
    have hpsd := (posSemidef_congr_sub (polyEvalMat (polyJacobian ZHat) x) hAssumpD).smul hε₂x.le
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hcl :
      (polyClosedLoopField A B Z IdW (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp =
        ((X₁ - D₀) * polyEvalMat Y x) *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    have h1 := polyClosedLoopField_eq_noisyClosedLoopFieldI
      A B D₀ X₁ U₀ Z₀ U₀ IdW hP hZ hZY hData x
    have hv := congrArg WithLp.ofLp h1
    have hEU :
        augmentedNoiseMatE B D₀ *
          polyEvalMat (augmentedInputDataUHat₀ U₀ U₀ IdW) x = D₀ := by
      simp only [augmentedNoiseMatE_def, augmentedInputDataUHat₀_def, polyEvalMat_def, IdW]
      ext i k
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.one_apply]
    rw [hv, noisyClosedLoopFieldI_def, hEU, Matrix.mulVec_mulVec]
  have hUps_eval :
      polyEvalMat (upsilonD_inputIndep ZHat X₁ R_D Y ε₂) x =
        -(polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x) -
          (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x)ᵀ -
          MvPolynomial.eval x.ofLp ε₂ •
            ((polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
                (polyEvalMat (polyJacobian ZHat) x)ᵀ -
              polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
                (polyEvalMat (polyJacobian ZHat) x)ᵀ) +
              (polyEvalMat (polyJacobian ZHat) x * D₀) *
                (polyEvalMat (polyJacobian ZHat) x * D₀)ᵀ) := by
    simp only [upsilonD_inputIndep_def, polyEvalMat_sub, polyEvalMat_neg, polyEvalMat_mul,
      polyEvalMat_constPolyMat, polyEvalMat_transpose, polyEvalMat_smul_poly,
      Matrix.transpose_mul, Matrix.mul_assoc, sub_add_cancel]
  have hStep :=
    young_bound_step hε₂x
      (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x)
      (polyEvalMat (polyJacobian ZHat) x * D₀)
      (polyEvalMat Y x)
      (polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ -
        polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ)
      (polyEvalMat (upsilonD_inputIndep ZHat X₁ R_D Y ε₂) x)
      hUps_eval
      (P⁻¹ *ᵥ polyEvalVec ZHat x)
      hSchur
      hJD_bound
  have hsym := quadLyapunovFDeriv_eq_symm P ZHat x
    (polyClosedLoopField A B Z IdW (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x)
    ((X₁ - D₀) * polyEvalMat Y x) hcl
  rw [quadLyapunovFDeriv_apply] at hsym
  have hDiff :
      -(polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x -
          polyEvalMat (polyJacobian ZHat) x * D₀ * polyEvalMat Y x) -
        (polyEvalMat (polyJacobian ZHat) x * X₁ * polyEvalMat Y x -
          polyEvalMat (polyJacobian ZHat) x * D₀ * polyEvalMat Y x)ᵀ =
      -(polyEvalMat (polyJacobian ZHat) x * ((X₁ - D₀) * polyEvalMat Y x) +
        ((X₁ - D₀) * polyEvalMat Y x)ᵀ * (polyEvalMat (polyJacobian ZHat) x)ᵀ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_assoc]
    abel
  rw [hDiff, Matrix.neg_mulVec, dotProduct_neg] at hStep
  linarith

/-- **Remark 1 (Global Stabilization when Input Vector Field is Independent of `x`,
lines 341–363)**:
for `\dot{x} = A Z(x) + B u` (`W(x) = I_m`), Theorem 1 holds under Assumption 1 alone (without
Assumption 2 on `B`). -/
theorem noisyStabilization_inputIndependent {n N m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * U₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₂_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < MvPolynomial.eval x.ofLp ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD_inputIndep ZHat X₁ R_D Y ε₂ - ε₁ • 1)
        Yᵀ
        Y
        (ε₂ • 1))) :
    IsGloballyStabilized
      (polyClosedLoopField A B Z (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
        (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyStabilized_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z
      (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
      (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B
      (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
      (constPolyMat U₀ * Y * constPolyMat P⁻¹) hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁
    (upsilonD_inputIndep_diss_ineq A B D₀ R_D X₁ U₀ Z₀ hP hZ hZY hData hAssumpD hε₂_pos hSOS)

/-- **Remark 1 (Global Asymptotic Stabilization when Input Vector Field is Independent of `x`,
lines 341–363)**:
if in addition `ε₁(x) > 0` for all `x ≠ 0`, the closed-loop system is globally asymptotically
stable at the origin. -/
theorem noisyAsymptoticStabilization_inputIndependent {n N m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (hData : X₁ = A * Z₀ + B * U₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    (hε₂_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < MvPolynomial.eval x.ofLp ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD_inputIndep ZHat X₁ R_D Y ε₂ - ε₁ • 1)
        Yᵀ
        Y
        (ε₂ • 1))) :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField A B Z (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
        (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyAsymptoticallyStable_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z
      (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
      (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B
      (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
      (constPolyMat U₀ * Y * constPolyMat P⁻¹) hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁ hε₁_pos
    (upsilonD_inputIndep_diss_ineq A B D₀ R_D X₁ U₀ Z₀ hP hZ hZY hData hAssumpD hε₂_pos hSOS)

/-- **Remark 2 (Rank preservation under `P ≻ 0`, line 366)**:
for any positive-definite `P`, `rank(H(x) P) = rank(H(x))` at every `x`. -/
theorem rank_polyEvalMat_H_mul_P {n N p : ℕ}
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyEvalMat H x * P).rank = (polyEvalMat H x).rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_left (polyEvalMat H x) P
  · calc (polyEvalMat H x).rank
        = (polyEvalMat H x * (P * P⁻¹)).rank := by rw [mul_inv_of_posDef hP, Matrix.mul_one]
      _ = ((polyEvalMat H x * P) * P⁻¹).rank := by rw [Matrix.mul_assoc]
      _ ≤ (polyEvalMat H x * P).rank := Matrix.rank_mul_le_left _ _

/-- **Remark 2 (Rank condition on `Z₀`, lines 365–367)**:
if `P ≻ 0` and `Z₀ Y(x) = H(x) P`, then `rank(Z₀) ≥ rank(H(x))` at every `x`. -/
theorem rank_polyEvalMat_H_le_rank_Z₀ {n N T p : ℕ}
    (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyEvalMat H x).rank ≤ Z₀.rank := by
  have hZY_eval : Z₀ * polyEvalMat Y x = polyEvalMat H x * P := by
    have h := polyMat_eq_iff_forall_polyEvalMat.mp hZY x
    simpa only [polyEvalMat_mul, polyEvalMat_constPolyMat] using h
  rw [← rank_polyEvalMat_H_mul_P H hP x, ← hZY_eval]
  exact Matrix.rank_mul_le_left Z₀ (polyEvalMat Y x)

/-- **Remark 2 (Upper rank bound on `H(x)`, line 366)**:
`rank(H(x)) ≤ p` for every `x`. -/
theorem rank_polyEvalMat_H_le_p {n N p : ℕ}
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyEvalMat H x).rank ≤ p := by
  simpa only [Fintype.card_fin] using Matrix.rank_le_width (polyEvalMat H x)

end RemarksI

end Papers.arxiv_2011_07833
