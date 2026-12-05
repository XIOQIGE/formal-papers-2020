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

public import Papers.arxiv_2011_07833.NoisyStabilizationI

/-!
# Data-Driven Stabilization Without Input Matrix Bounds and T-Independent Design (Sections III-B, C)

This module formalizes Sections III-B (lines 440–638) and III-C (lines 643–811) of
Meichen Guo, Claudio De Persis, and Pietro Tesi,
*Data-driven stabilization of nonlinear polynomial systems with noisy data* (`arXiv:2011.07833v6`,
`Bx_stabilization_v6.tex`), inside
`namespace Papers.arxiv_2011_07833`:

1. **Combined system parameterization and key identity (Section III-B)**:
   `systemMatS` (`S := [B  A]`), `regressorW₀` (`W₀(x)`), `dataRegressorWBar₀`
   (`\overline{W}₀`), `data_equation_compact`, `key_identity_X₁_sub_E_UHat₀`
   (Eq. (13)), and `polyClosedLoopField_eq_S_mul_W₀` (Eq. (14)).
2. **Block quadratic forms for `\dot{V}(x)` and Assumption 1 (Eq. (15), Eq. (18))**:
   `liftStateMatΦ`, `quadLyapunovFDeriv_eq_blockFormII`,
   `noiseQuadMatD`, `noiseQuadMatD_congr_eq`, `assumptionD_blockForm`, and
   `posSemidef_of_assumptionD_blockForm_of_castLE`.
3. **Theorem 2**: `upsilonD`, `noisyStabilizationII`, and
   `noisyAsymptoticStabilizationII`, establishing global stability and global asymptotic
   stability under Assumption 1 alone without requiring Assumption 2 on `B`.
4. **Least-squares design (Remark 3, lines 625–638)**: `rightPseudoInv`, `leastSquaresEstimate`,
   `leastSquares_estimation_error`, `leastSquares_closedLoop_rep`, `upsilonLS`,
   `noisyStabilization_leastSquares`, and `noisyAsymptoticStabilization_leastSquares`.
5. **T-independent design (Corollary 1) and pointwise S-procedure sufficiency (Remark 4,
   lines 756–799)**: `closedLoopGainMat`, `noisyStabilizationIII`,
   `noisyAsymptoticStabilizationIII`, `noisyStabilizationIII_of_II`, and
   `pointwise_sProcedure_sufficiency`.

## Main declarations

- `systemMatS`, `regressorW₀`, `dataRegressorWBar₀`, `dataRegressorWBar₀_def`,
  `data_equation_compact`, `key_identity_X₁_sub_E_UHat₀`, `polyClosedLoopField_eq_S_mul_W₀`.
- `liftStateMatΦ`, `liftStateMatΦ_def`, `quadLyapunovFDeriv_eq_blockFormII`, `noiseQuadMatD`,
  `noiseQuadMatD_congr_eq`, `assumptionD_blockForm`,
  `posSemidef_of_assumptionD_blockForm_of_castLE`.
- `upsilonD`, `noisyStabilizationII`, `noisyAsymptoticStabilizationII`.
- `rightPseudoInv`, `leastSquaresEstimate`, `rightPseudoInv_mul_self_of_posDef`,
  `leastSquares_estimation_error`, `leastSquares_closedLoop_rep`, `upsilonLS`,
  `noisyStabilization_leastSquares`, `noisyAsymptoticStabilization_leastSquares`.
- `closedLoopGainMat`, `noisyStabilizationIII`, `noisyAsymptoticStabilizationIII`,
  `noisyStabilizationIII_of_II`, `pointwise_sProcedure_sufficiency`.

## Source correspondence

- `Bx_stabilization_v6.tex`, Sections III-B and III-C (lines 440–811):
  - Eqs. (13)–(14) (lines 443–455): `systemMatS`,
    `regressorW₀`, `dataRegressorWBar₀`, `key_identity_X₁_sub_E_UHat₀`,
    `polyClosedLoopField_eq_S_mul_W₀`.
  - Eqs. (15) and (18) (lines 463–522): `liftStateMatΦ`,
    `quadLyapunovFDeriv_eq_blockFormII`, `noiseQuadMatD`, `noiseQuadMatD_congr_eq`,
    `assumptionD_blockForm`, `posSemidef_of_assumptionD_blockForm_of_castLE`.
  - Theorem 2 (Eqs. (19)–(21), lines 541–620): `upsilonD`,
    `noisyStabilizationII`, `noisyAsymptoticStabilizationII`.
  - Remark 3 (lines 625–638): `rightPseudoInv`, `leastSquaresEstimate`,
    `leastSquares_estimation_error`, `leastSquares_closedLoop_rep`, `upsilonLS`,
    `noisyStabilization_leastSquares`, `noisyAsymptoticStabilization_leastSquares`.
  - Corollary 1 (Eqs. (23)–(24), lines 664–743): `closedLoopGainMat`,
    `noisyStabilizationIII`, `noisyAsymptoticStabilizationIII`, `noisyStabilizationIII_of_II`.
  - Remark 4 (lines 756–799): `pointwise_sProcedure_sufficiency` (see `README.md`, Formalization
    Note 3).
-/

@[expose] public section

namespace Papers.arxiv_2011_07833

open Filter Matrix ODE Optimization.SumOfSquares Set Topology
open scoped Matrix

/-! ## 1. Combined System Parameterization and Key Identity (Eqs. 13–14) -/

section CombinedParameterization

/-- Combined unknown system matrix `S := [B  A] ∈ ℝ^{n × (q + N)}` (line 443). -/
def systemMatS {n N q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin n) (Fin q ⊕ Fin N) ℝ :=
  Matrix.fromCols B A

/-- Definitional formula for `systemMatS`. -/
theorem systemMatS_def {n N q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin N) ℝ) :
    systemMatS B A = Matrix.fromCols B A := rfl

/-- Polynomial data regressor matrix `W₀(x) := [W(x) U₀; Z₀]` (line 443). -/
noncomputable def regressorW₀ {n N q m T : ℕ}
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ)) :
    Matrix (Fin q ⊕ Fin N) (Fin T) (MvPolynomial (Fin n) ℝ) :=
  Matrix.fromRows (W * constPolyMat U₀) (constPolyMat Z₀)

/-- Definitional formula for `regressorW₀`. -/
theorem regressorW₀_def {n N q m T : ℕ}
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ)) :
    regressorW₀ U₀ Z₀ W = Matrix.fromRows (W * constPolyMat U₀) (constPolyMat Z₀) := rfl

/-- Constant sampled regressor matrix `\overline{W}₀ := [\overline{U}₀; Z₀]` (line 505). -/
def dataRegressorWBar₀ {N q T : ℕ}
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin q ⊕ Fin N) (Fin T) ℝ :=
  Matrix.fromRows UBar₀ Z₀

/-- Definitional formula for `dataRegressorWBar₀`. -/
theorem dataRegressorWBar₀_def {N q T : ℕ}
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ) :
    dataRegressorWBar₀ UBar₀ Z₀ = Matrix.fromRows UBar₀ Z₀ := rfl

/-- Compact data equation `X₁ = S \overline{W}₀ + D₀` (line 502). -/
theorem data_equation_compact {n N q T : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ X₁ : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀) :
    X₁ = systemMatS B A * dataRegressorWBar₀ UBar₀ Z₀ + D₀ := by
  have hSW : systemMatS B A * dataRegressorWBar₀ UBar₀ Z₀ = A * Z₀ + B * UBar₀ := by
    ext i k
    simp only [systemMatS_def, dataRegressorWBar₀_def, Matrix.mul_apply, Matrix.add_apply,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    ring
  rw [hData, hSW]

/-- Key algebraic identity Eq. (13) (line 445):
`X₁ - E \widehat{U}₀(x) = S W₀(x)`. -/
theorem key_identity_X₁_sub_E_UHat₀ {n N q m T : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ X₁ : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀) :
    constPolyMat X₁ -
        constPolyMat (augmentedNoiseMatE B D₀) * augmentedInputDataUHat₀ U₀ UBar₀ W =
      constPolyMat (systemMatS B A) * regressorW₀ U₀ Z₀ W := by
  apply polyMat_eq_iff_forall_polyEvalMat.mpr fun x ↦ ?_
  have hEU :
      augmentedNoiseMatE B D₀ * polyEvalMat (augmentedInputDataUHat₀ U₀ UBar₀ W) x =
        B * (UBar₀ - polyEvalMat W x * U₀) + D₀ := by
    simp only [augmentedNoiseMatE_def, augmentedInputDataUHat₀_def, polyEvalMat_def]
    ext i k
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.one_apply]
  have hSW :
      systemMatS B A * polyEvalMat (regressorW₀ U₀ Z₀ W) x =
        A * Z₀ + B * (polyEvalMat W x * U₀) := by
    simp only [systemMatS_def, regressorW₀_def, polyEvalMat_def]
    ext i k
    simp [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, constPolyMat_apply, add_comm]
  simp only [polyEvalMat_sub, polyEvalMat_mul, polyEvalMat_constPolyMat]
  rw [hData, hEU, hSW, Matrix.mul_sub]
  abel

/-- Closed-loop parameterization Eq. (14) (line 454):
`\dot{x} = S W₀(x) Y(x) P⁻¹ \hat{Z}(x)`. -/
theorem polyClosedLoopField_eq_S_mul_W₀ {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp =
      systemMatS B A *ᵥ
        (polyEvalMat (regressorW₀ U₀ Z₀ W) x *ᵥ
          (polyEvalMat Y x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))) := by
  have hZY_eval : Z₀ * polyEvalMat Y x = polyEvalMat H x * P := by
    have h := polyMat_eq_iff_forall_polyEvalMat.mp hZY x
    simpa only [polyEvalMat_mul, polyEvalMat_constPolyMat] using h
  have hSW :
      systemMatS B A * polyEvalMat (regressorW₀ U₀ Z₀ W) x =
        A * Z₀ + B * (polyEvalMat W x * U₀) := by
    simp only [systemMatS_def, regressorW₀_def, polyEvalMat_def]
    ext i k
    simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.map_apply,
      constPolyMat_apply, MvPolynomial.eval_C, map_sum, map_mul]
    ring
  rw [Matrix.mulVec_mulVec, hSW, Matrix.add_mulVec]
  simp only [polyClosedLoopField_ofLp, polyEvalMat_mul, polyEvalMat_constPolyMat, hZ,
    polyEvalVec_mulVec]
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
  rw [hterm1, hterm2]

end CombinedParameterization

/-! ## 2. Block Quadratic Forms for Lyapunov Derivative (Eq. 15) and Noise Bound (Eq. 18) -/

section BlockQuadraticForms

/-- Lifting matrix `\Phi(x) := [I_p; Sᵀ (\partial \hat{Z}(x)/\partial x)ᵀ]` appearing in
Eq. (15) and Eq. (18) (lines 468–470). -/
def liftStateMatΦ {n p : ℕ} {ι : Type*}
    (S : Matrix (Fin n) ι ℝ) (J : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p ⊕ ι) (Fin p) ℝ :=
  Matrix.fromRows 1 (Sᵀ * Jᵀ)

/-- Definitional formula for `liftStateMatΦ`. -/
theorem liftStateMatΦ_def {n p : ℕ} {ι : Type*}
    (S : Matrix (Fin n) ι ℝ) (J : Matrix (Fin p) (Fin n) ℝ) :
    liftStateMatΦ S J = Matrix.fromRows 1 (Sᵀ * Jᵀ) := rfl

private theorem fromCols_mul_fromBlocks {m n₁ n₂ k₁ k₂ α : Type*}
    [Fintype n₁] [Fintype n₂] [NonUnitalNonAssocSemiring α]
    (A₁ : Matrix m n₁ α) (A₂ : Matrix m n₂ α)
    (B₁₁ : Matrix n₁ k₁ α) (B₁₂ : Matrix n₁ k₂ α)
    (B₂₁ : Matrix n₂ k₁ α) (B₂₂ : Matrix n₂ k₂ α) :
    Matrix.fromCols A₁ A₂ * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromCols (A₁ * B₁₁ + A₂ * B₂₁) (A₁ * B₁₂ + A₂ * B₂₂) := by
  ext i (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

private theorem fromCols_mul_fromRows {m n₁ n₂ k α : Type*}
    [Fintype n₁] [Fintype n₂] [NonUnitalNonAssocSemiring α]
    (A₁ : Matrix m n₁ α) (A₂ : Matrix m n₂ α)
    (B₁ : Matrix n₁ k α) (B₂ : Matrix n₂ k α) :
    Matrix.fromCols A₁ A₂ * Matrix.fromRows B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Symmetric block quadratic form Eq. (15) (lines 464–479) for the derivative of
`quadLyapunov P ZHat` along `v.ofLp = S *ᵥ (G *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))`. -/
theorem quadLyapunovFDeriv_eq_blockFormII {n p : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix (Fin p) (Fin p) ℝ) (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) ι ℝ) (G : Matrix ι (Fin p) ℝ)
    (hv : v.ofLp = S *ᵥ (G *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))) :
    quadLyapunovFDeriv P ZHat x v =
      -((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        (((liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x))ᵀ *
          Matrix.fromBlocks 0 (-Gᵀ) (-G) 0 *
          liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x)) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x))) := by
  have hv' : v.ofLp = (S * G) *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    rw [hv, Matrix.mulVec_mulVec]
  rw [quadLyapunovFDeriv_eq_symm P ZHat x v (S * G) hv']
  let J : Matrix (Fin p) (Fin n) ℝ := polyEvalMat (polyJacobian ZHat) x
  have hBlock :
      -((liftStateMatΦ S J)ᵀ * Matrix.fromBlocks 0 (-Gᵀ) (-G) 0 * liftStateMatΦ S J) =
        J * (S * G) + (S * G)ᵀ * Jᵀ := by
    rw [liftStateMatΦ_def, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul,
      zero_add, add_zero, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      neg_add, neg_neg]
  rw [← hBlock, Matrix.neg_mulVec, dotProduct_neg]

/-- Central `(p + |ι|) × (p + |ι|)` block matrix in Eq. (18)
(lines 515–518). -/
def noiseQuadMatD {n p T : ℕ} {ι : Type*}
    (J : Matrix (Fin p) (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (WBar₀ : Matrix ι (Fin T) ℝ) :
    Matrix (Fin p ⊕ ι) (Fin p ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (J * (X₁ * X₁ᵀ - R_D * R_Dᵀ) * Jᵀ)
    (-(J * X₁ * WBar₀ᵀ))
    (-(WBar₀ * X₁ᵀ * Jᵀ))
    (WBar₀ * WBar₀ᵀ)

/-- Definitional formula for `noiseQuadMatD`. -/
theorem noiseQuadMatD_def {n p T : ℕ} {ι : Type*}
    (J : Matrix (Fin p) (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (WBar₀ : Matrix ι (Fin T) ℝ) :
    noiseQuadMatD J X₁ R_D WBar₀ =
      Matrix.fromBlocks
        (J * (X₁ * X₁ᵀ - R_D * R_Dᵀ) * Jᵀ)
        (-(J * X₁ * WBar₀ᵀ))
        (-(WBar₀ * X₁ᵀ * Jᵀ))
        (WBar₀ * WBar₀ᵀ) := rfl

/-- Exact algebraic congruence identity connecting Eq. (18) (line 511) to
the noise quadratic form `J (D₀ D₀ᵀ - R_D R_Dᵀ) Jᵀ` under `X₁ = S \overline{W}₀ + D₀`. -/
theorem noiseQuadMatD_congr_eq {n p T : ℕ} {ι : Type*} [Fintype ι]
    (J : Matrix (Fin p) (Fin n) ℝ)
    (D₀ X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) ι ℝ)
    (WBar₀ : Matrix ι (Fin T) ℝ)
    (hData : X₁ = S * WBar₀ + D₀) :
    (liftStateMatΦ S J)ᵀ * noiseQuadMatD J X₁ R_D WBar₀ * liftStateMatΦ S J =
      J * (D₀ * D₀ᵀ - R_D * R_Dᵀ) * Jᵀ := by
  have hD₀ : D₀ = X₁ - S * WBar₀ := eq_sub_of_add_eq' hData.symm
  rw [liftStateMatΦ_def, noiseQuadMatD_def, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, hD₀]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  abel

/-- Forward direction of Eq. (18) (lines 511–521): Assumption 1
(`D₀ D₀ᵀ ⪯ R_D R_Dᵀ`) implies the block matrix inequality Eq. (18). -/
theorem assumptionD_blockForm {n p T : ℕ} {ι : Type*} [Fintype ι]
    (J : Matrix (Fin p) (Fin n) ℝ)
    (D₀ X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) ι ℝ)
    (WBar₀ : Matrix ι (Fin T) ℝ)
    (hData : X₁ = S * WBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef) :
    (-((liftStateMatΦ S J)ᵀ * noiseQuadMatD J X₁ R_D WBar₀ * liftStateMatΦ S J)).PosSemidef := by
  rw [noiseQuadMatD_congr_eq J D₀ X₁ R_D S WBar₀ hData]
  have hneg : -(J * (D₀ * D₀ᵀ - R_D * R_Dᵀ) * Jᵀ) = J * R_D * R_Dᵀ * Jᵀ - J * D₀ * D₀ᵀ * Jᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hneg]
  simpa only [Matrix.mul_assoc] using posSemidef_congr_sub J hAssumpD

/-- Converse direction of Eq. (18) (lines 480–522): when `\hat{Z}(x)` has
`x` as its first `n` components, `\partial\hat{Z}(x)/\partial x` has a left inverse, so
Eq. (18) at any `x` implies Assumption 1 (`D₀ D₀ᵀ ⪯ R_D R_Dᵀ`). -/
theorem posSemidef_of_assumptionD_blockForm_of_castLE {n p T : ℕ} {ι : Type*} [Fintype ι]
    (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i)
    (x : EuclideanSpace ℝ (Fin n))
    (D₀ X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (S : Matrix (Fin n) ι ℝ)
    (WBar₀ : Matrix ι (Fin T) ℝ)
    (hData : X₁ = S * WBar₀ + D₀)
    (hBlock :
      (-((liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x))ᵀ *
        noiseQuadMatD (polyEvalMat (polyJacobian ZHat) x) X₁ R_D WBar₀ *
        liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x))).PosSemidef) :
    (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef := by
  classical
  let J := polyEvalMat (polyJacobian ZHat) x
  let Proj : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ if Fin.castLE hnp i = j then 1 else 0
  have hProjJ : Proj * J = 1 := by
    ext i k
    simp only [Proj, J, Matrix.mul_apply, Matrix.of_apply, polyEvalMat_apply, polyJacobian_apply,
      Matrix.one_apply]
    have hterm :
        (∑ j : Fin p,
          (if Fin.castLE hnp i = j then (1 : ℝ) else 0) *
            MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (ZHat j))) =
          MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (ZHat (Fin.castLE hnp i))) := by
      rw [Finset.sum_eq_single (Fin.castLE hnp i)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hterm, hsub i, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hik : k = i <;> simp [hik]
  rw [noiseQuadMatD_congr_eq J D₀ X₁ R_D S WBar₀ hData] at hBlock
  have hneg : -(J * (D₀ * D₀ᵀ - R_D * R_Dᵀ) * Jᵀ) = J * (R_D * R_Dᵀ - D₀ * D₀ᵀ) * Jᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hneg] at hBlock
  have hCongr : (Proj * (J * (R_D * R_Dᵀ - D₀ * D₀ᵀ) * Jᵀ) * Projᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hBlock.mul_mul_conjTranspose_same Proj
  have hSimp : Proj * (J * (R_D * R_Dᵀ - D₀ * D₀ᵀ) * Jᵀ) * Projᵀ = R_D * R_Dᵀ - D₀ * D₀ᵀ := by
    calc Proj * (J * (R_D * R_Dᵀ - D₀ * D₀ᵀ) * Jᵀ) * Projᵀ
        = (Proj * J) * (R_D * R_Dᵀ - D₀ * D₀ᵀ) * (Proj * J)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R_D * R_Dᵀ - D₀ * D₀ᵀ := by
          rw [hProjJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rwa [hSimp] at hCongr

end BlockQuadraticForms

/-! ## 3. Theorem 2 (Data-Driven Stabilization Without Bounds on `B`, Eqs. 19–21) -/

section TheoremII

/-- Polynomial matrix `\Upsilon_D(x)` defined in Eq. (21) (line 558). -/
noncomputable def upsilonD {n T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (ε₂ : MvPolynomial (Fin n) ℝ) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin n) ℝ) :=
  ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * X₁ᵀ - R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ)

/-- Definitional formula for `upsilonD`. -/
theorem upsilonD_def {n T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (ε₂ : MvPolynomial (Fin n) ℝ) :
    upsilonD ZHat X₁ R_D ε₂ =
      ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * X₁ᵀ - R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ) :=
  rfl

private lemma sProcedure_diss_ineq {n N q T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {P : Matrix (Fin p) (Fin p) ℝ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (G : Matrix (Fin q ⊕ Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hv : ∀ x : EuclideanSpace ℝ (Fin n),
      (v x).ofLp = systemMatS B A *ᵥ (polyEvalMat G x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)))
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₂ : IsSumSq ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-Gᵀ - ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))
        (-G - ε₂ • (constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ))))
    (x : EuclideanSpace ℝ (Fin n)) :
    2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
      (polyEvalMat (polyJacobian ZHat) x *ᵥ (v x).ofLp)) ≤
      -(MvPolynomial.eval x.ofLp ε₁) *
        ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
  let S := systemMatS B A
  let WBar₀ := dataRegressorWBar₀ UBar₀ Z₀
  let Jx := polyEvalMat (polyJacobian ZHat) x
  let Gx := polyEvalMat G x
  let w : Fin p → ℝ := P⁻¹ *ᵥ polyEvalVec ZHat x
  let ε₁x : ℝ := MvPolynomial.eval x.ofLp ε₁
  let ε₂x : ℝ := MvPolynomial.eval x.ofLp ε₂
  let Φx := liftStateMatΦ S Jx
  let ξ : Fin p ⊕ (Fin q ⊕ Fin N) → ℝ := Φx *ᵥ w
  have hε₂x_nonneg : 0 ≤ ε₂x := MvPolynomial.isSumSq_eval_nonneg hε₂ x.ofLp
  have hData_comp : X₁ = S * WBar₀ + D₀ := data_equation_compact A B D₀ X₁ Z₀ UBar₀ hData
  have hpsd_x := posSemidef_polyEvalMat_of_isSOSMatrix hSOS x
  have hnonneg : 0 ≤ ξ ⬝ᵥ ((polyEvalMat
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-Gᵀ - ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * WBar₀ᵀ)))
        (-G - ε₂ • (constPolyMat (WBar₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (WBar₀ * WBar₀ᵀ))) x) *ᵥ ξ) := by
    simpa only [star_trivial] using hpsd_x.dotProduct_mulVec_nonneg ξ
  have hDecomp :
      polyEvalMat
        (Matrix.fromBlocks
          (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
          (-Gᵀ - ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * WBar₀ᵀ)))
          (-G - ε₂ • (constPolyMat (WBar₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
          (ε₂ • constPolyMat (WBar₀ * WBar₀ᵀ))) x =
        Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 +
          ε₂x • noiseQuadMatD Jx X₁ R_D WBar₀ -
          Matrix.fromBlocks (ε₁x • 1) 0 0 0 := by
    simp only [upsilonD_def, noiseQuadMatD_def, polyEvalMat_fromBlocks, polyEvalMat_sub,
      polyEvalMat_neg, polyEvalMat_mul, polyEvalMat_constPolyMat, polyEvalMat_transpose,
      polyEvalMat_smul_poly, polyEvalMat_one, Matrix.mul_assoc, Jx, Gx, ε₁x, ε₂x]
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
  rw [hDecomp] at hnonneg
  have hQuadForm :
      ξ ⬝ᵥ
        ((Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 +
          ε₂x • noiseQuadMatD Jx X₁ R_D WBar₀ -
          Matrix.fromBlocks (ε₁x • 1) 0 0 0) *ᵥ ξ) =
      w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w) +
        ε₂x * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) -
        ε₁x * (w ⬝ᵥ w) := by
    have hQuadAssoc :
        ∀ M : Matrix (Fin p ⊕ (Fin q ⊕ Fin N)) (Fin p ⊕ (Fin q ⊕ Fin N)) ℝ,
          (Φx *ᵥ w) ⬝ᵥ (M *ᵥ (Φx *ᵥ w)) = w ⬝ᵥ ((Φxᵀ * M * Φx) *ᵥ w) := fun M ↦ by
      calc (Φx *ᵥ w) ⬝ᵥ (M *ᵥ (Φx *ᵥ w))
          = ((Φx *ᵥ w) ᵥ* M) ⬝ᵥ (Φx *ᵥ w) := Matrix.dotProduct_mulVec _ _ _
        _ = ((w ᵥ* Φxᵀ) ᵥ* M) ⬝ᵥ (Φx *ᵥ w) := by rw [Matrix.vecMul_transpose]
        _ = (w ᵥ* (Φxᵀ * M)) ⬝ᵥ (Φx *ᵥ w) := by rw [Matrix.vecMul_vecMul]
        _ = w ⬝ᵥ ((Φxᵀ * M) *ᵥ (Φx *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = w ⬝ᵥ ((Φxᵀ * M * Φx) *ᵥ w) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h1 :
        ξ ⬝ᵥ ((Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0) *ᵥ ξ) =
          w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w) :=
      hQuadAssoc _
    have h2 :
        ξ ⬝ᵥ ((ε₂x • noiseQuadMatD Jx X₁ R_D WBar₀) *ᵥ ξ) =
          ε₂x * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) := by
      dsimp only [ξ]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hQuadAssoc]
    have h3 :
        ξ ⬝ᵥ ((Matrix.fromBlocks (ε₁x • 1) 0 0 0) *ᵥ ξ) = ε₁x * (w ⬝ᵥ w) := by
      dsimp only [ξ, Φx, liftStateMatΦ_def]
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        add_zero, Finset.sum_const_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h1, h2, h3]
  rw [hQuadForm] at hnonneg
  have hNoiseNonpos :
      ε₂x * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) ≤ 0 := by
    have hneg_psd := assumptionD_blockForm Jx D₀ X₁ R_D S WBar₀ hData_comp hAssumpD
    have hq : 0 ≤ w ⬝ᵥ ((-((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx))) *ᵥ w) := by
      simpa only [star_trivial] using hneg_psd.dotProduct_mulVec_nonneg w
    rw [Matrix.neg_mulVec, dotProduct_neg] at hq
    exact mul_nonpos_of_nonneg_of_nonpos hε₂x_nonneg (neg_nonneg.mp hq)
  have hLyap :
      2 * (w ⬝ᵥ (Jx *ᵥ (v x).ofLp)) =
        -(w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w)) := by
    have hfd := quadLyapunovFDeriv_eq_blockFormII P ZHat x (v x) S Gx (hv x)
    simpa only [quadLyapunovFDeriv_apply, w, Jx, Φx, S, Gx] using hfd
  linarith

/-- **Theorem 2 (Global Stabilization Without Input Matrix Bound, lines 541–566)**:
for the polynomial system Eq. (2) with `Z(x) = H(x) \hat{Z}(x)` and noisy
data `X₁ = A Z₀ + B \overline{U}₀ + D₀`, under Assumption 1 alone (`D₀ D₀ᵀ ⪯ R_D R_Dᵀ`), if there
exist `P ≻ 0`, polynomial matrix `Y(x)`, and SOS polynomials `ε₁(x), ε₂(x) ∈ Σ` satisfying
`Z₀ Y(x) = H(x) P` and the SOS matrix condition Eq. (20), then the state-feedback
controller `u = U₀ Y(x) P⁻¹ \hat{Z}(x)` globally stabilizes the closed-loop polynomial system. -/
theorem noisyStabilizationII {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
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
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁) (hε₂ : IsSumSq ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-(regressorW₀ U₀ Z₀ W * Y)ᵀ -
          ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))
        (-(regressorW₀ U₀ Z₀ W * Y) -
          ε₂ • (constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))) :
    IsGloballyStabilized
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyStabilized_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁
    (sProcedure_diss_ineq A B D₀ R_D X₁ Z₀ UBar₀ ZHat (regressorW₀ U₀ Z₀ W * Y)
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
      (fun x ↦ by
        rw [polyClosedLoopField_eq_S_mul_W₀ A B U₀ Z₀ W hP hZ hZY x, polyEvalMat_mul]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc])
      hData hAssumpD hε₂ hSOS)

/-- **Theorem 2 (Global Asymptotic Stabilization Without Input Matrix Bound, lines 565–566)**:
if in addition `ε₁(x) > 0` for all `x ≠ 0`, the closed-loop system under
`u = U₀ Y(x) P⁻¹ \hat{Z}(x)` is globally asymptotically stable at the origin. -/
theorem noisyAsymptoticStabilizationII {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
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
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    (hε₂ : IsSumSq ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-(regressorW₀ U₀ Z₀ W * Y)ᵀ -
          ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))
        (-(regressorW₀ U₀ Z₀ W * Y) -
          ε₂ • (constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))) :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyAsymptoticallyStable_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁ hε₁_pos
    (sProcedure_diss_ineq A B D₀ R_D X₁ Z₀ UBar₀ ZHat (regressorW₀ U₀ Z₀ W * Y)
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
      (fun x ↦ by
        rw [polyClosedLoopField_eq_S_mul_W₀ A B U₀ Z₀ W hP hZ hZY x, polyEvalMat_mul]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc])
      hData hAssumpD hε₂ hSOS)

end TheoremII

/-! ## 4. Remark 3 (Least-Squares-Based Stabilization Design, Lines 625–638) -/

section LeastSquaresDesign

/-- Right Moore–Penrose pseudoinverse
`\overline{W}₀^\dag := \overline{W}₀ᵀ (\overline{W}₀ \overline{W}₀ᵀ)⁻¹`
for a full-row-rank regressor matrix `\overline{W}₀` (line 630). -/
noncomputable def rightPseudoInv {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (WBar₀ : Matrix ι (Fin T) ℝ) :
    Matrix (Fin T) ι ℝ :=
  WBar₀ᵀ * (WBar₀ * WBar₀ᵀ)⁻¹

/-- Definitional formula for `rightPseudoInv`. -/
theorem rightPseudoInv_def {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (WBar₀ : Matrix ι (Fin T) ℝ) :
    rightPseudoInv WBar₀ = WBar₀ᵀ * (WBar₀ * WBar₀ᵀ)⁻¹ := rfl

/-- Least-squares estimate `S_* := X₁ \overline{W}₀^\dag` minimizing `‖X₁ - S \overline{W}₀‖_F`
(line 630). -/
noncomputable def leastSquaresEstimate {n T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (WBar₀ : Matrix ι (Fin T) ℝ) :
    Matrix (Fin n) ι ℝ :=
  X₁ * rightPseudoInv WBar₀

/-- Definitional formula for `leastSquaresEstimate`. -/
theorem leastSquaresEstimate_def {n T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₁ : Matrix (Fin n) (Fin T) ℝ) (WBar₀ : Matrix ι (Fin T) ℝ) :
    leastSquaresEstimate X₁ WBar₀ = X₁ * rightPseudoInv WBar₀ := rfl

/-- When `\overline{W}₀ \overline{W}₀ᵀ ≻ 0` (full row rank),
`\overline{W}₀ \overline{W}₀^\dag = I`. -/
theorem rightPseudoInv_mul_self_of_posDef {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {WBar₀ : Matrix ι (Fin T) ℝ} (hGram : (WBar₀ * WBar₀ᵀ).PosDef) :
    WBar₀ * rightPseudoInv WBar₀ = 1 := by
  rw [rightPseudoInv_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hGram.det_pos.ne'.isUnit]

/-- Least-squares estimation error identity `S_* - S = D₀ \overline{W}₀^\dag` (line 632). -/
theorem leastSquares_estimation_error {n N q T : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ X₁ : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hGram :
      (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ).PosDef) :
    leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) - systemMatS B A =
      D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) := by
  have hComp := data_equation_compact A B D₀ X₁ Z₀ UBar₀ hData
  rw [leastSquaresEstimate_def, hComp, Matrix.add_mul, Matrix.mul_assoc,
    rightPseudoInv_mul_self_of_posDef hGram, Matrix.mul_one, add_sub_cancel_left]

/-- Closed-loop error decomposition (line 635):
`S W₀(x) = S_* W₀(x) - D₀ \overline{W}₀^\dag W₀(x)`. -/
theorem leastSquares_closedLoop_rep {n N q m T : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ X₁ : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hGram :
      (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    systemMatS B A * polyEvalMat (regressorW₀ U₀ Z₀ W) x =
      leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
          polyEvalMat (regressorW₀ U₀ Z₀ W) x -
        D₀ * (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
          polyEvalMat (regressorW₀ U₀ Z₀ W) x) := by
  have herr := leastSquares_estimation_error A B D₀ X₁ Z₀ UBar₀ hData hGram
  have hS :
      systemMatS B A =
        leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) -
          D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) := by
    rw [← herr]
    abel
  rw [hS, Matrix.sub_mul, Matrix.mul_assoc]

/-- Polynomial matrix `\Upsilon_{LS}(x)` in Remark 3 (line 637),
obtained from Eq. (9) by replacing `X₁` with `S_* W₀(x)` and
`\widehat{U}₀(x)` with `\overline{W}₀^\dag W₀(x)`. -/
noncomputable def upsilonLS {n N q m T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : ℝ) : Matrix (Fin p) (Fin p) (MvPolynomial (Fin n) ℝ) :=
  -(polyJacobian ZHat *
      constPolyMat (leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀)) *
      (regressorW₀ U₀ Z₀ W * Y)) -
    (regressorW₀ U₀ Z₀ W * Y)ᵀ *
      constPolyMat (leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀))ᵀ *
      (polyJacobian ZHat)ᵀ -
    ε₂ • (polyJacobian ZHat * constPolyMat (R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ)

/-- Definitional formula for `upsilonLS`. -/
theorem upsilonLS_def {n N q m T p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ε₂ : ℝ) :
    upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂ =
      -(polyJacobian ZHat *
          constPolyMat (leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀)) *
          (regressorW₀ U₀ Z₀ W * Y)) -
        (regressorW₀ U₀ Z₀ W * Y)ᵀ *
          constPolyMat (leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀))ᵀ *
          (polyJacobian ZHat)ᵀ -
        ε₂ • (polyJacobian ZHat * constPolyMat (R_D * R_Dᵀ) * (polyJacobian ZHat)ᵀ) := rfl

private lemma ls_young_step {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {ε₂ ε₁x : ℝ} (hε₂ : 0 < ε₂)
    (JS_WY : Matrix ι ι ℝ)
    (JD : Matrix ι κ ℝ) (WDagWY : Matrix κ ι ℝ)
    (JRJ_sub_JDJ : Matrix ι ι ℝ)
    (Ups : Matrix ι ι ℝ)
    (hUps : Ups = -JS_WY - JS_WYᵀ - ε₂ • (JRJ_sub_JDJ + JD * JDᵀ))
    (w : ι → ℝ)
    (hSchurW : 0 ≤ w ⬝ᵥ ((Ups - ε₁x • 1 - ε₂⁻¹ • (WDagWYᵀ * WDagWY)) *ᵥ w))
    (hJRJ_nonneg : 0 ≤ w ⬝ᵥ ((ε₂ • JRJ_sub_JDJ) *ᵥ w)) :
    0 ≤ w ⬝ᵥ ((-(JS_WY - JD * WDagWY) - (JS_WY - JD * WDagWY)ᵀ) *ᵥ w) -
      ε₁x * (w ⬝ᵥ w) := by
  have hYoung :
      0 ≤ w ⬝ᵥ
        ((ε₂ • (JD * JDᵀ) + ε₂⁻¹ • (WDagWYᵀ * (WDagWYᵀ)ᵀ) +
          JD * (WDagWYᵀ)ᵀ + WDagWYᵀ * JDᵀ) *ᵥ w) := by
    simpa only [star_trivial] using (matrix_young_ineq hε₂ JD WDagWYᵀ).dotProduct_mulVec_nonneg w
  have hId :
      (w ⬝ᵥ ((Ups - ε₁x • 1 - ε₂⁻¹ • (WDagWYᵀ * WDagWY)) *ᵥ w)) +
      (w ⬝ᵥ ((ε₂ • JRJ_sub_JDJ) *ᵥ w)) +
      (w ⬝ᵥ ((ε₂ • (JD * JDᵀ) + ε₂⁻¹ • (WDagWYᵀ * (WDagWYᵀ)ᵀ) +
        JD * (WDagWYᵀ)ᵀ + WDagWYᵀ * JDᵀ) *ᵥ w)) =
      w ⬝ᵥ ((-(JS_WY - JD * WDagWY) - (JS_WY - JD * WDagWY)ᵀ) *ᵥ w) -
        ε₁x * (w ⬝ᵥ w) := by
    rw [hUps]
    have hMat :
        (-JS_WY - JS_WYᵀ - ε₂ • (JRJ_sub_JDJ + JD * JDᵀ) - ε₁x • 1 -
          ε₂⁻¹ • (WDagWYᵀ * WDagWY)) +
        ε₂ • JRJ_sub_JDJ +
        (ε₂ • (JD * JDᵀ) + ε₂⁻¹ • (WDagWYᵀ * (WDagWYᵀ)ᵀ) +
          JD * (WDagWYᵀ)ᵀ + WDagWYᵀ * JDᵀ) =
        (-(JS_WY - JD * WDagWY) - (JS_WY - JD * WDagWY)ᵀ) - ε₁x • 1 := by
      simp only [Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_mul, smul_add]
      abel
    calc (w ⬝ᵥ
          ((-JS_WY - JS_WYᵀ - ε₂ • (JRJ_sub_JDJ + JD * JDᵀ) - ε₁x • 1 -
            ε₂⁻¹ • (WDagWYᵀ * WDagWY)) *ᵥ w)) +
        (w ⬝ᵥ ((ε₂ • JRJ_sub_JDJ) *ᵥ w)) +
        (w ⬝ᵥ ((ε₂ • (JD * JDᵀ) + ε₂⁻¹ • (WDagWYᵀ * (WDagWYᵀ)ᵀ) +
          JD * (WDagWYᵀ)ᵀ + WDagWYᵀ * JDᵀ) *ᵥ w))
        = w ⬝ᵥ
          (((-JS_WY - JS_WYᵀ - ε₂ • (JRJ_sub_JDJ + JD * JDᵀ) - ε₁x • 1 -
            ε₂⁻¹ • (WDagWYᵀ * WDagWY)) +
            ε₂ • JRJ_sub_JDJ +
            (ε₂ • (JD * JDᵀ) + ε₂⁻¹ • (WDagWYᵀ * (WDagWYᵀ)ᵀ) +
              JD * (WDagWYᵀ)ᵀ + WDagWYᵀ * JDᵀ)) *ᵥ w) := by
          simp only [Matrix.add_mulVec, dotProduct_add]
      _ = w ⬝ᵥ (((-(JS_WY - JD * WDagWY) - (JS_WY - JD * WDagWY)ᵀ) -
            ε₁x • 1) *ᵥ w) := by rw [hMat]
      _ = w ⬝ᵥ ((-(JS_WY - JD * WDagWY) - (JS_WY - JD * WDagWY)ᵀ) *ᵥ w) -
          ε₁x * (w ⬝ᵥ w) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

private lemma upsilonLS_diss_ineq {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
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
    (hGram :
      (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ).PosDef)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂ - ε₁ • 1)
        ((constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)ᵀ)
        (constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)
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
        (polyEvalMat (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂) x -
          MvPolynomial.eval x.ofLp ε₁ • 1)
        (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
          polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)ᵀ
        (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
          polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)
        (ε₂ • 1)).PosSemidef := by
    have heval :
        polyEvalMat
          (Matrix.fromBlocks
            (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂ - ε₁ • 1)
            ((constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
              regressorW₀ U₀ Z₀ W * Y)ᵀ)
            (constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
              regressorW₀ U₀ Z₀ W * Y)
            (ε₂ • 1)) x =
        Matrix.fromBlocks
          (polyEvalMat (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂) x -
            MvPolynomial.eval x.ofLp ε₁ • 1)
          (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
            polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)ᵀ
          (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
            polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)
          (ε₂ • 1) := by
      simp only [polyEvalMat_fromBlocks, polyEvalMat_sub, polyEvalMat_smul_poly,
        polyEvalMat_one, polyEvalMat_mul, polyEvalMat_constPolyMat, polyEvalMat_transpose,
        polyEvalMat_smul, Matrix.transpose_mul]
    rwa [← heval]
  have hSchur :=
    schur_complement_quad_form
      (B := rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
        polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)
      hε₂ hpsd_block (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hJD_bound :
      0 ≤ (P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        ((ε₂ • (polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ -
          polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ)) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
    have hpsd := (posSemidef_congr_sub (polyEvalMat (polyJacobian ZHat) x) hAssumpD).smul hε₂.le
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (P⁻¹ *ᵥ polyEvalVec ZHat x)
  have hUps_eval :
      polyEvalMat (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂) x =
        -(polyEvalMat (polyJacobian ZHat) x *
            leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
            (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)) -
          (polyEvalMat (polyJacobian ZHat) x *
            leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
            (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x))ᵀ -
          ε₂ • ((polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ -
            polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
              (polyEvalMat (polyJacobian ZHat) x)ᵀ) +
            (polyEvalMat (polyJacobian ZHat) x * D₀) *
              (polyEvalMat (polyJacobian ZHat) x * D₀)ᵀ) := by
    simp only [upsilonLS_def, polyEvalMat_sub, polyEvalMat_neg, polyEvalMat_mul,
      polyEvalMat_constPolyMat, polyEvalMat_transpose, polyEvalMat_smul,
      Matrix.transpose_mul, Matrix.mul_assoc, sub_add_cancel]
  have hStep :=
    ls_young_step hε₂
      (polyEvalMat (polyJacobian ZHat) x *
        leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
        (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x))
      (polyEvalMat (polyJacobian ZHat) x * D₀)
      (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
        polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)
      (polyEvalMat (polyJacobian ZHat) x * (R_D * R_Dᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ -
        polyEvalMat (polyJacobian ZHat) x * (D₀ * D₀ᵀ) *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ)
      (polyEvalMat (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂) x)
      hUps_eval
      (P⁻¹ *ᵥ polyEvalVec ZHat x)
      hSchur
      hJD_bound
  have hcl :
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x).ofLp =
        ((leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) -
          D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    rw [polyClosedLoopField_eq_S_mul_W₀ A B U₀ Z₀ W hP hZ hZY x]
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc (systemMatS B A),
      leastSquares_closedLoop_rep A B D₀ X₁ U₀ Z₀ UBar₀ W hData hGram x]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have hsym := quadLyapunovFDeriv_eq_symm P ZHat x
    (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat x)
    ((leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) -
      D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
      (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)) hcl
  rw [quadLyapunovFDeriv_apply] at hsym
  have hDiff :
      -(polyEvalMat (polyJacobian ZHat) x *
          leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
          (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x) -
        polyEvalMat (polyJacobian ZHat) x * D₀ *
          (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
            polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)) -
      (polyEvalMat (polyJacobian ZHat) x *
          leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) *
          (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x) -
        polyEvalMat (polyJacobian ZHat) x * D₀ *
          (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀) *
            polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x))ᵀ =
      -(polyEvalMat (polyJacobian ZHat) x *
          ((leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) -
            D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
            (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x)) +
        ((leastSquaresEstimate X₁ (dataRegressorWBar₀ UBar₀ Z₀) -
            D₀ * rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
            (polyEvalMat (regressorW₀ U₀ Z₀ W) x * polyEvalMat Y x))ᵀ *
          (polyEvalMat (polyJacobian ZHat) x)ᵀ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_assoc]
    abel
  rw [hDiff, Matrix.neg_mulVec, dotProduct_neg] at hStep
  linarith

/-- **Remark 3 (Global Stabilization via Least-Squares Estimate, lines 625–638)**:
when `\overline{W}₀` has full row rank (`\overline{W}₀ \overline{W}₀ᵀ ≻ 0`), under Assumption 1
alone (without Assumption 2 on `B`), replacing `X₁` and `\widehat{U}₀(x)` in Eq. (9)
by `S_* W₀(x)` and `\overline{W}₀^\dag W₀(x)` yields global stabilization. -/
theorem noisyStabilization_leastSquares {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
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
    (hGram :
      (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ).PosDef)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂ - ε₁ • 1)
        ((constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)ᵀ)
        (constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)
        (ε₂ • 1))) :
    IsGloballyStabilized
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyStabilized_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁
    (upsilonLS_diss_ineq A B D₀ R_D X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData hGram hAssumpD hε₂ hSOS)

/-- **Remark 3 (Global Asymptotic Stabilization via Least-Squares Estimate, lines 625–638)**:
if in addition `ε₁(x) > 0` for all `x ≠ 0`, the closed-loop system is globally asymptotically
stable at the origin. -/
theorem noisyAsymptoticStabilization_leastSquares {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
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
    (hGram :
      (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ).PosDef)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonLS ZHat X₁ R_D U₀ Z₀ UBar₀ W Y ε₂ - ε₁ • 1)
        ((constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)ᵀ)
        (constPolyMat (rightPseudoInv (dataRegressorWBar₀ UBar₀ Z₀)) *
          regressorW₀ U₀ Z₀ W * Y)
        (ε₂ • 1))) :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat) :=
  isGloballyAsymptoticallyStable_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (constPolyMat U₀ * Y * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (constPolyMat U₀ * Y * constPolyMat P⁻¹)
      hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁ hε₁_pos
    (upsilonLS_diss_ineq A B D₀ R_D X₁ U₀ Z₀ UBar₀ W hP hZ hZY hData hGram hAssumpD hε₂ hSOS)

end LeastSquaresDesign

/-! ## 5. Corollary 1 (T-Independent Stabilization, Eq. 23) and Remark 4 (Pointwise S-Procedure) -/

section CorollaryIII

/-- Stacked closed-loop polynomial matrix `[W(x) K(x); H(x) P]` introduced in Section III-C
(lines 658–660). -/
noncomputable def closedLoopGainMat {n N q m p : ℕ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ)) :
    Matrix (Fin q ⊕ Fin N) (Fin p) (MvPolynomial (Fin n) ℝ) :=
  Matrix.fromRows (W * K) (H * constPolyMat P)

/-- Definitional formula for `closedLoopGainMat`. -/
theorem closedLoopGainMat_def {n N q m p : ℕ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ)) :
    closedLoopGainMat W H P K = Matrix.fromRows (W * K) (H * constPolyMat P) := rfl

private theorem polyClosedLoopField_eq_S_mul_closedLoopGainMat {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat x).ofLp =
      systemMatS B A *ᵥ
        (polyEvalMat (closedLoopGainMat W H P K) x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
  have hSG :
      systemMatS B A * polyEvalMat (closedLoopGainMat W H P K) x =
        A * (polyEvalMat H x * P) + B * (polyEvalMat W x * polyEvalMat K x) := by
    simp only [systemMatS_def, closedLoopGainMat_def, polyEvalMat_def]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.map_apply,
      constPolyMat_apply, MvPolynomial.eval_C, map_sum, map_mul]
    ring
  rw [Matrix.mulVec_mulVec, hSG, Matrix.add_mulVec]
  simp only [polyClosedLoopField_ofLp, polyEvalMat_mul, polyEvalMat_constPolyMat, hZ,
    polyEvalVec_mulVec]
  have hterm1 :
      A *ᵥ (polyEvalMat H x *ᵥ polyEvalVec ZHat x) =
        (A * (polyEvalMat H x * P)) *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    have hHP : polyEvalMat H x * (P * P⁻¹) = polyEvalMat H x := by
      rw [mul_inv_of_posDef hP, Matrix.mul_one]
    calc A *ᵥ (polyEvalMat H x *ᵥ polyEvalVec ZHat x)
        = (A * polyEvalMat H x) *ᵥ polyEvalVec ZHat x := by rw [Matrix.mulVec_mulVec]
      _ = (A * (polyEvalMat H x * (P * P⁻¹))) *ᵥ polyEvalVec ZHat x := by rw [hHP]
      _ = (A * ((polyEvalMat H x * P) * P⁻¹)) *ᵥ polyEvalVec ZHat x := by rw [Matrix.mul_assoc]
      _ = (A * (polyEvalMat H x * P)) *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hterm2 :
      B *ᵥ (polyEvalMat W x *ᵥ ((polyEvalMat K x * P⁻¹) *ᵥ polyEvalVec ZHat x)) =
        (B * (polyEvalMat W x * polyEvalMat K x)) *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hterm1, hterm2]

/-- **Corollary 1 (Global Stabilization Independent of Sample Size `T`, lines 664–700)**:
under Assumption 1 (`D₀ D₀ᵀ ⪯ R_D R_Dᵀ`), if there exist `P ≻ 0`, polynomial matrix
`K(x) ∈ \mathcal{P}^{m × p}`, and SOS polynomials `ε₁(x), ε₂(x) ∈ Σ` satisfying
Eq. (23), then `u = K(x) P⁻¹ \hat{Z}(x)` globally stabilizes the closed-loop
polynomial system. -/
theorem noisyStabilizationIII {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁) (hε₂ : IsSumSq ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-(closedLoopGainMat W H P K)ᵀ -
          ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))
        (-(closedLoopGainMat W H P K) -
          ε₂ • (constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))) :
    IsGloballyStabilized
      (polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat) :=
  isGloballyStabilized_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (K * constPolyMat P⁻¹) hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁
    (sProcedure_diss_ineq A B D₀ R_D X₁ Z₀ UBar₀ ZHat (closedLoopGainMat W H P K)
      (polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat)
      (polyClosedLoopField_eq_S_mul_closedLoopGainMat A B W hP K hZ)
      hData hAssumpD hε₂ hSOS)

/-- **Corollary 1 (Global Asymptotic Stabilization Independent of Sample Size `T`, lines 699–700)**:
if in addition `ε₁(x) > 0` for all `x ≠ 0`, the closed-loop system under
`u = K(x) P⁻¹ \hat{Z}(x)` is globally asymptotically stable at the origin. -/
theorem noisyAsymptoticStabilizationIII {n N q m T p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (D₀ R_D : Matrix (Fin n) (Fin T) ℝ)
    (X₁ : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (hData : X₁ = A * Z₀ + B * UBar₀ + D₀)
    (hAssumpD : (R_D * R_Dᵀ - D₀ * D₀ᵀ).PosSemidef)
    {ε₁ ε₂ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    (hε₂ : IsSumSq ε₂)
    (hSOS : IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD ZHat X₁ R_D ε₂ - ε₁ • 1)
        (-(closedLoopGainMat W H P K)ᵀ -
          ε₂ • (polyJacobian ZHat * constPolyMat (X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))
        (-(closedLoopGainMat W H P K) -
          ε₂ • (constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ) * (polyJacobian ZHat)ᵀ))
        (ε₂ • constPolyMat (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ)))) :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat) :=
  isGloballyAsymptoticallyStable_of_quadLyapunov_le
    (locallyLipschitzOn_polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat)
    (polyClosedLoopField_zero_of_eq_mulVec A B W (K * constPolyMat P⁻¹) hZ hZHat_zero)
    hP hZHat_zero hZHat_rad hε₁ hε₁_pos
    (sProcedure_diss_ineq A B D₀ R_D X₁ Z₀ UBar₀ ZHat (closedLoopGainMat W H P K)
      (polyClosedLoopField A B Z W (K * constPolyMat P⁻¹) ZHat)
      (polyClosedLoopField_eq_S_mul_closedLoopGainMat A B W hP K hZ)
      hData hAssumpD hε₂ hSOS)

/-- Reduction from Theorem 2 to Corollary 1 via `K(x) := U₀ Y(x)` (lines 648–662):
whenever `Z₀ Y(x) = H(x) P`, `W₀(x) Y(x) = [W(x) (U₀ Y(x)); H(x) P]`. -/
theorem noisyStabilizationIII_of_II {n N q m T p : ℕ}
    (U₀ : Matrix (Fin m) (Fin T) ℝ) (Z₀ : Matrix (Fin N) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    (P : Matrix (Fin p) (Fin p) ℝ)
    (Y : Matrix (Fin T) (Fin p) (MvPolynomial (Fin n) ℝ))
    (hZY : constPolyMat Z₀ * Y = H * constPolyMat P) :
    regressorW₀ U₀ Z₀ W * Y = closedLoopGainMat W H P (constPolyMat U₀ * Y) := by
  simp only [regressorW₀_def, closedLoopGainMat_def, Matrix.fromRows_mul, Matrix.mul_assoc, hZY]

/-- **Remark 4 (Pointwise S-procedure sufficiency, lines 756–799)**:
at any nonzero state `x ≠ 0`, if `P ≻ 0`, `ε₁_val > 0`, `ε₂_val ≥ 0`, and the evaluated block
matrix of Eq. (23) at `x` is positive semidefinite, then for EVERY system matrix `S` satisfying
the noise quadratic constraint Eq. (18) at `x`, the Lyapunov derivative along
`S [W(x) K(x); H(x) P] P⁻¹ \hat{Z}(x)` is strictly negative. Restores the outer congruence
factor `liftStateMatΦ S Jx` from Eq. (15) omitted in lines 764–771 and formalizes the
self-contained sufficiency direction (see `README.md`, Formalization Note 3). -/
theorem pointwise_sProcedure_sufficiency {n N q m T p : ℕ}
    (X₁ R_D : Matrix (Fin n) (Fin T) ℝ)
    (Z₀ : Matrix (Fin N) (Fin T) ℝ) (UBar₀ : Matrix (Fin q) (Fin T) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ))
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (K : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {ε₁_val ε₂_val : ℝ} (hε₁_pos : 0 < ε₁_val) (hε₂_nonneg : 0 ≤ ε₂_val)
    (hMatPSD :
      (Matrix.fromBlocks
        (ε₂_val •
          (polyEvalMat (polyJacobian ZHat) x * (X₁ * X₁ᵀ - R_D * R_Dᵀ) *
            (polyEvalMat (polyJacobian ZHat) x)ᵀ) - ε₁_val • 1)
        (-(polyEvalMat (closedLoopGainMat W H P K) x)ᵀ -
          ε₂_val •
            (polyEvalMat (polyJacobian ZHat) x * X₁ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ))
        (-(polyEvalMat (closedLoopGainMat W H P K) x) -
          ε₂_val •
            (dataRegressorWBar₀ UBar₀ Z₀ * X₁ᵀ * (polyEvalMat (polyJacobian ZHat) x)ᵀ))
        (ε₂_val • (dataRegressorWBar₀ UBar₀ Z₀ * (dataRegressorWBar₀ UBar₀ Z₀)ᵀ))).PosSemidef)
    (S : Matrix (Fin n) (Fin q ⊕ Fin N) ℝ)
    (hS_noise :
      (-((liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x))ᵀ *
        noiseQuadMatD (polyEvalMat (polyJacobian ZHat) x) X₁ R_D (dataRegressorWBar₀ UBar₀ Z₀) *
        liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x))).PosSemidef) :
    quadLyapunovFDeriv P ZHat x
      (WithLp.toLp 2
        (S *ᵥ (polyEvalMat (closedLoopGainMat W H P K) x *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)))) < 0 := by
  let WBar₀ := dataRegressorWBar₀ UBar₀ Z₀
  let Jx := polyEvalMat (polyJacobian ZHat) x
  let Gx := polyEvalMat (closedLoopGainMat W H P K) x
  let w : Fin p → ℝ := P⁻¹ *ᵥ polyEvalVec ZHat x
  let Φx := liftStateMatΦ S Jx
  let ξ : Fin p ⊕ (Fin q ⊕ Fin N) → ℝ := Φx *ᵥ w
  have hw_ne : w ≠ 0 := fun h ↦ by
    have hz : polyEvalVec ZHat x = 0 := hP.inv.mulVec_injective (by simpa [w] using h)
    exact hx ((hZHat_zero x).mp hz)
  have hw_dot_pos : 0 < w ⬝ᵥ w := by
    have hsum : w ⬝ᵥ w = ∑ i : Fin p, w i ^ 2 := by simp [dotProduct, sq]
    rw [hsum]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hnonneg : 0 ≤ ξ ⬝ᵥ ((Matrix.fromBlocks
      (ε₂_val • (Jx * (X₁ * X₁ᵀ - R_D * R_Dᵀ) * Jxᵀ) - ε₁_val • 1)
      (-Gxᵀ - ε₂_val • (Jx * X₁ * WBar₀ᵀ))
      (-Gx - ε₂_val • (WBar₀ * X₁ᵀ * Jxᵀ))
      (ε₂_val • (WBar₀ * WBar₀ᵀ))) *ᵥ ξ) := by
    simpa only [star_trivial] using hMatPSD.dotProduct_mulVec_nonneg ξ
  have hDecomp :
      Matrix.fromBlocks
        (ε₂_val • (Jx * (X₁ * X₁ᵀ - R_D * R_Dᵀ) * Jxᵀ) - ε₁_val • 1)
        (-Gxᵀ - ε₂_val • (Jx * X₁ * WBar₀ᵀ))
        (-Gx - ε₂_val • (WBar₀ * X₁ᵀ * Jxᵀ))
        (ε₂_val • (WBar₀ * WBar₀ᵀ)) =
      Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 +
        ε₂_val • noiseQuadMatD Jx X₁ R_D WBar₀ -
        Matrix.fromBlocks (ε₁_val • 1) 0 0 0 := by
    simp only [noiseQuadMatD_def]
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
  rw [hDecomp] at hnonneg
  have hQuadForm :
      ξ ⬝ᵥ
        ((Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 +
          ε₂_val • noiseQuadMatD Jx X₁ R_D WBar₀ -
          Matrix.fromBlocks (ε₁_val • 1) 0 0 0) *ᵥ ξ) =
      w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w) +
        ε₂_val * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) -
        ε₁_val * (w ⬝ᵥ w) := by
    have hQuadAssoc :
        ∀ M : Matrix (Fin p ⊕ (Fin q ⊕ Fin N)) (Fin p ⊕ (Fin q ⊕ Fin N)) ℝ,
          (Φx *ᵥ w) ⬝ᵥ (M *ᵥ (Φx *ᵥ w)) = w ⬝ᵥ ((Φxᵀ * M * Φx) *ᵥ w) := fun M ↦ by
      calc (Φx *ᵥ w) ⬝ᵥ (M *ᵥ (Φx *ᵥ w))
          = ((Φx *ᵥ w) ᵥ* M) ⬝ᵥ (Φx *ᵥ w) := Matrix.dotProduct_mulVec _ _ _
        _ = ((w ᵥ* Φxᵀ) ᵥ* M) ⬝ᵥ (Φx *ᵥ w) := by rw [Matrix.vecMul_transpose]
        _ = (w ᵥ* (Φxᵀ * M)) ⬝ᵥ (Φx *ᵥ w) := by rw [Matrix.vecMul_vecMul]
        _ = w ⬝ᵥ ((Φxᵀ * M) *ᵥ (Φx *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = w ⬝ᵥ ((Φxᵀ * M * Φx) *ᵥ w) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h1 :
        ξ ⬝ᵥ ((Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0) *ᵥ ξ) =
          w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w) :=
      hQuadAssoc _
    have h2 :
        ξ ⬝ᵥ ((ε₂_val • noiseQuadMatD Jx X₁ R_D WBar₀) *ᵥ ξ) =
          ε₂_val * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) := by
      dsimp only [ξ]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hQuadAssoc]
    have h3 :
        ξ ⬝ᵥ ((Matrix.fromBlocks (ε₁_val • 1) 0 0 0) *ᵥ ξ) = ε₁_val * (w ⬝ᵥ w) := by
      dsimp only [ξ, Φx, liftStateMatΦ_def]
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        add_zero, Finset.sum_const_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, h1, h2, h3]
  rw [hQuadForm] at hnonneg
  have hNoiseNonpos :
      ε₂_val * (w ⬝ᵥ ((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx) *ᵥ w)) ≤ 0 := by
    have hq : 0 ≤ w ⬝ᵥ ((-((Φxᵀ * noiseQuadMatD Jx X₁ R_D WBar₀ * Φx))) *ᵥ w) := by
      simpa only [star_trivial] using hS_noise.dotProduct_mulVec_nonneg w
    rw [Matrix.neg_mulVec, dotProduct_neg] at hq
    exact mul_nonpos_of_nonneg_of_nonpos hε₂_nonneg (neg_nonneg.mp hq)
  have hfd := quadLyapunovFDeriv_eq_blockFormII P ZHat x
    (WithLp.toLp 2 (S *ᵥ (Gx *ᵥ w))) S Gx rfl
  have hLyap :
      quadLyapunovFDeriv P ZHat x (WithLp.toLp 2 (S *ᵥ (Gx *ᵥ w))) =
        -(w ⬝ᵥ ((Φxᵀ * Matrix.fromBlocks 0 (-Gxᵀ) (-Gx) 0 * Φx) *ᵥ w)) := by
    simpa only [w, Jx, Φx] using hfd
  have hstrict : 0 < ε₁_val * (w ⬝ᵥ w) := mul_pos hε₁_pos hw_dot_pos
  linarith

end CorollaryIII

end Papers.arxiv_2011_07833
