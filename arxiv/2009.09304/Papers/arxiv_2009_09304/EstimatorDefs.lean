module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2009_09304.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sample Second Moment, Ridge, VAW Predictors, and Leverage Multiplier Bounds

This module formalizes the regularized sample second-moment matrices, ridge and minimum-norm
empirical risk minimizers, Vovk–Azoury–Warmuth (VAW) and modified VAW predictors, sample
leverage scores, and leverage-weighted noise multiplier bounds from Vaškevičius and Zhivotovskiy,
*Suboptimality of constrained least squares and improvements via non-linear predictors*
(`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.outerProd`, `Papers.arxiv_2009_09304.unnormRegGram`,
  `Papers.arxiv_2009_09304.regSampleMoment`: rank-one outer product and unnormalized/normalized
  regularized sample second-moment matrices.
- `Papers.arxiv_2009_09304.inv_le_inv_of_posDef_le`,
  `Papers.arxiv_2009_09304.trace_inv_regSampleMoment_mul_zero_le`: Loewner order inversion and
  effective-dimension trace bound `Tr(Σ̂_λ⁻¹ Σ̂_0) ≤ d`.
- `Papers.arxiv_2009_09304.ridgeEstimator`, `Papers.arxiv_2009_09304.ridgeObjective`,
  `Papers.arxiv_2009_09304.unconstrainedSampleERM`,
  `Papers.arxiv_2009_09304.minNormSampleERM`: ridge estimator, penalized quadratic objective,
  unconstrained ERM, and minimum-norm Moore–Penrose ERM.
- `Papers.arxiv_2009_09304.vawGram`, `Papers.arxiv_2009_09304.vawWeight`,
  `Papers.arxiv_2009_09304.vawPredictor`, `Papers.arxiv_2009_09304.sampleLeverage`,
  `Papers.arxiv_2009_09304.modifiedVawPredictor`: VAW and Forster–Warmuth modified VAW
  predictors, unique optimality for `λ > 0`, minimum-norm optimality at `λ = 0`, and leverage
  bounds `h_n(x) ∈ [0, 1]`.
- `Papers.arxiv_2009_09304.empiricalLeverage`, `Papers.arxiv_2009_09304.multiplierTerm`,
  `Papers.arxiv_2009_09304.integral_noiseFunc_sq_mul_empiricalLeverage_eq`,
  `Papers.arxiv_2009_09304.iInf_div_add_mul_le_two_mul_sqrt`,
  `Papers.arxiv_2009_09304.iInf_multiplierTerm_add_le_slowRate`: empirical leverage scores,
  i.i.d. exchangeability identity `𝔼[ξ_i^2 X_iᵀ (n Σ̂_λ)⁻¹ X_i]`, and slow-rate upper bound.

## Source correspondence

- Section 1.3 (Notation) & Section 2.1–2.2: `outerProd`, `unnormRegGram`, `regSampleMoment`,
  `ridgeEstimator`, `trace_inv_regSampleMoment_mul_zero_le`, `empiricalLeverage`,
  `multiplierTerm`.
- Section 2.4 (Slow-rate tuning of `λ`): `iInf_div_add_mul_le_two_mul_sqrt`,
  `iInf_multiplierTerm_add_le_slowRate`.
- Section 3.1 (VAW and modified VAW predictors): `vawGram`, `vawWeight`, `vawObjective`,
  `vawWeight_unique_min`, `vawWeight_zero_min_norm`, `vawPredictor`, `sampleLeverage`,
  `sampleLeverage_mem_Icc`, `modifiedVawPredictor`.
- Section 4.2 & Appendix E: `unconstrainedSampleERM`, `minNormSampleERM`,
  `minNormSampleERM_min_norm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-! ### 5. Sample Second Moment, Ridge Estimator, Leverage Scores, and VAW Forecasters -/

/-- Rank-one outer product matrix `x xᵀ` on `EuclideanSpace ℝ (Fin d)`. -/
def outerProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec x.ofLp x.ofLp

/-- Definitional expansion of `outerProd`. -/
theorem outerProd_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    outerProd x = Matrix.vecMulVec x.ofLp x.ofLp := rfl

/-- Entrywise formula `(outerProd x) i j = x i * x j`. -/
@[simp, grind =]
theorem outerProd_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd x i j = x.ofLp i * x.ofLp j := rfl

/-- At `x = 0`, `outerProd 0 = 0`. -/
@[simp, grind =]
theorem outerProd_zero {d : ℕ} : outerProd (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j; simp [outerProd]

/-- Action `(outerProd x).toEuclideanLin v = ⟪x, v⟫_ℝ • x`. -/
@[simp, grind =]
theorem toEuclideanLin_outerProd {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    (outerProd x).toEuclideanLin v = ⟪x, v⟫_ℝ • x := by
  ext i
  simp only [outerProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form `⟪v, (outerProd x).toEuclideanLin v⟫_ℝ = ⟪x, v⟫_ℝ ^ 2`. -/
@[grind =]
theorem inner_toEuclideanLin_outerProd {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (outerProd x).toEuclideanLin v⟫_ℝ = ⟪x, v⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_outerProd, real_inner_smul_right, real_inner_comm v x, sq]

/-- Symmetry of `outerProd x`. -/
theorem isSymm_outerProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (outerProd x).IsSymm := by
  ext i j; simp [outerProd, Matrix.vecMulVec_apply, mul_comm]

/-- Hermitian symmetry of `outerProd x`. -/
theorem isHermitian_outerProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (outerProd x).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_outerProd x)

/-- Positive semidefiniteness of `outerProd x`. -/
theorem posSemidef_outerProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (outerProd x).PosSemidef := by
  simpa [outerProd] using Matrix.posSemidef_vecMulVec_self_star x.ofLp

/-- Trace of `outerProd x` equals `‖x‖ ^ 2`. -/
@[simp, grind =]
theorem trace_outerProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (outerProd x).trace = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, Matrix.diag, outerProd, Matrix.vecMulVec_apply, sq]

/-- Trace of `A * outerProd x` equals `⟪x, A.toEuclideanLin x⟫_ℝ`. -/
theorem trace_mul_outerProd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * outerProd x).trace = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unnormalized regularized empirical second-moment matrix `λ I_d + ∑ i, X_i X_iᵀ`. -/
def unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := lam • 1 + ∑ i : Fin n, outerProd (X i)

/-- Definitional expansion of `unnormRegGram`. -/
theorem unnormRegGram_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    unnormRegGram X lam = lam • 1 + ∑ i : Fin n, outerProd (X i) := rfl

/-- At `lam = 0`, `unnormRegGram X 0 = ∑ i, outerProd (X i)`. -/
@[simp, grind =]
theorem unnormRegGram_zero {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    unnormRegGram X 0 = ∑ i : Fin n, outerProd (X i) := by simp [unnormRegGram]

/-- Action of `(unnormRegGram X lam).toEuclideanLin` on `v`. -/
theorem toEuclideanLin_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (unnormRegGram X lam).toEuclideanLin v = lam • v + ∑ i : Fin n, ⟪X i, v⟫_ℝ • X i := by
  simp [unnormRegGram, map_add, map_smul, map_sum, toEuclideanLin_outerProd]

/-- Quadratic form of `unnormRegGram X lam`. -/
theorem inner_toEuclideanLin_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (unnormRegGram X lam).toEuclideanLin v⟫_ℝ =
      lam * ‖v‖ ^ 2 + ∑ i : Fin n, ⟪X i, v⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_unnormRegGram, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm v (X i), sq]

/-- Normalized regularized sample second-moment matrix `Σ̂_λ = n⁻¹ (λ I_d + ∑ i, X_i X_iᵀ)`. -/
def regSampleMoment {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • unnormRegGram X lam

/-- Definitional expansion of `regSampleMoment`. -/
theorem regSampleMoment_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    regSampleMoment X lam = (n : ℝ)⁻¹ • unnormRegGram X lam := rfl

/-- Scaling `regSampleMoment X lam` by `n` recovers `unnormRegGram X lam` for `0 < n`. -/
theorem nsmul_regSampleMoment {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) : (n : ℝ) • regSampleMoment X lam = unnormRegGram X lam := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [regSampleMoment_def, smul_smul, mul_inv_cancel₀ hn', one_smul]

/-- For `n + 1` samples, `regSampleMoment` splits off `X (Fin.last n)`. -/
theorem regSampleMoment_succ {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    regSampleMoment X lam =
      ((n + 1 : ℕ) : ℝ)⁻¹ •
        (lam • 1 + (∑ k : Fin n, outerProd (X k.castSucc)) + outerProd (X (Fin.last n))) := by
  rw [regSampleMoment_def, unnormRegGram_def, Fin.sum_univ_castSucc, add_assoc]

/-- Symmetry of `unnormRegGram X lam`. -/
theorem isSymm_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (unnormRegGram X lam).IsSymm := by
  ext j k
  simp [unnormRegGram, Matrix.one_apply, eq_comm, Matrix.sum_apply, outerProd_apply, mul_comm]

/-- Hermitian symmetry of `unnormRegGram X lam`. -/
theorem isHermitian_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (unnormRegGram X lam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_unnormRegGram X lam)

/-- Symmetry of `regSampleMoment X lam`. -/
theorem isSymm_regSampleMoment {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (regSampleMoment X lam).IsSymm := (isSymm_unnormRegGram X lam).smul (n : ℝ)⁻¹

/-- Hermitian symmetry of `regSampleMoment X lam`. -/
theorem isHermitian_regSampleMoment {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (regSampleMoment X lam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_regSampleMoment X lam)

/-- Positive semidefiniteness of `unnormRegGram X lam` for `0 ≤ lam`. -/
theorem posSemidef_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) : (unnormRegGram X lam).PosSemidef :=
  (Matrix.PosSemidef.one.smul hlam).add
    (Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_outerProd (X i))

/-- Positive semidefiniteness of `regSampleMoment X lam` for `0 ≤ lam`. -/
theorem posSemidef_regSampleMoment {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) : (regSampleMoment X lam).PosSemidef :=
  (posSemidef_unnormRegGram X hlam).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Strict positive definiteness of `unnormRegGram X lam` for `0 < lam`. -/
theorem posDef_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : (unnormRegGram X lam).PosDef :=
  (Matrix.PosDef.one.smul hlam).add_posSemidef
    (Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_outerProd (X i))

/-- Strict positive definiteness of `regSampleMoment X lam` for `0 < n` and `0 < lam`. -/
theorem posDef_regSampleMoment {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : (regSampleMoment X lam).PosDef :=
  (posDef_unnormRegGram X hlam).smul (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-- Invertibility (`IsUnit`) of `unnormRegGram X lam` for `0 < lam`. -/
theorem isUnit_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (unnormRegGram X lam) :=
  (posDef_unnormRegGram X hlam).isUnit

/-- Invertibility (`IsUnit`) of `regSampleMoment X lam` for `0 < n` and `0 < lam`. -/
theorem isUnit_regSampleMoment {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (regSampleMoment X lam) :=
  (posDef_regSampleMoment hn X hlam).isUnit

/-- Loewner monotonicity of `unnormRegGram X` in `lam`. -/
theorem unnormRegGram_mono {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) : unnormRegGram X lam₁ ≤ unnormRegGram X lam₂ := by
  rw [Matrix.le_iff, unnormRegGram_def, unnormRegGram_def, add_sub_add_right_eq_sub, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h)

/-- Loewner monotonicity of `regSampleMoment X` in `lam`. -/
theorem regSampleMoment_mono {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) : regSampleMoment X lam₁ ≤ regSampleMoment X lam₂ := by
  rw [Matrix.le_iff, regSampleMoment_def, regSampleMoment_def, ← smul_sub]
  exact (Matrix.le_iff.mp (unnormRegGram_mono X h)).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Loewner lower bound `lam • 1 ≤ unnormRegGram X lam`. -/
theorem smul_one_le_unnormRegGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ unnormRegGram X lam := by
  rw [Matrix.le_iff, unnormRegGram_def, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_outerProd (X i)

/-- Inverse scaling `(regSampleMoment X lam)⁻¹ = (n : ℝ) • (unnormRegGram X lam)⁻¹` for `0 < n`. -/
theorem inv_regSampleMoment {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) : (regSampleMoment X lam)⁻¹ = (n : ℝ) • (unnormRegGram X lam)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [regSampleMoment_def]
  by_cases hU : IsUnit (unnormRegGram X lam).det
  · refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hn', one_smul, Matrix.nonsing_inv_mul _ hU]
  · have hcU : ¬ IsUnit (((n : ℝ)⁻¹ • unnormRegGram X lam).det) := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
      exact Or.inr fun h ↦ hU (isUnit_iff_ne_zero.mpr h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcU, Matrix.nonsing_inv_apply_not_isUnit _ hU,
      smul_zero]

private lemma posSemidef_quadForm_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have heq : ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ M.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  simpa [heq] using hM.dotProduct_mulVec_nonneg x.ofLp

private lemma posDef_quadForm_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have heq : ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ M.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  exact heq ▸ hM.dotProduct_mulVec_pos hx'

/-- Loewner order inversion `B⁻¹ ≤ A⁻¹` when `A` is positive definite and `A ≤ B`. -/
theorem inv_le_inv_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosDef := (by abel : B = A + (B - A)) ▸ hA.add_posSemidef hBA
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible A⁻¹ := hA.inv.isUnit.invertible
  have hblock1 := Matrix.PosDef.fromBlocks₁₁ (1 : Matrix (Fin d) (Fin d) ℝ) A⁻¹ hB
  have hblock2 := Matrix.PosDef.fromBlocks₂₂ B (1 : Matrix (Fin d) (Fin d) ℝ) hA.inv
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hblock1 hblock2
  rw [Matrix.inv_inv_of_invertible A] at hblock2
  exact Matrix.le_iff.mpr (hblock1.mp (hblock2.mpr hBA))

/-- Quadratic form monotonicity of matrix inversion: for `A` positive definite and `A ≤ B`,
`⟪x, B⁻¹.toEuclideanLin x⟫_ℝ ≤ ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ`. -/
theorem inner_inv_le_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ ≤ ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ := by
  have hdiff := posSemidef_quadForm_nonneg (Matrix.le_iff.mp (inv_le_inv_of_posDef_le hA hAB)) x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hdiff; linarith

/-- Sum of unnormalized leverage scores equals the trace of `(unnormRegGram X lam)⁻¹ * Σ_0`. -/
theorem sum_inner_inv_unnormRegGram_eq_trace {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (∑ i : Fin n, ⟪X i, (unnormRegGram X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ) =
      ((unnormRegGram X lam)⁻¹ * unnormRegGram X 0).trace := by
  rw [unnormRegGram_zero, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (trace_mul_outerProd _ (X i)).symm

/-- Effective-dimension trace bound `((unnormRegGram X lam)⁻¹ * unnormRegGram X 0).trace ≤ d`
for `0 < lam`. -/
theorem trace_inv_unnormRegGram_mul_zero_le {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ((unnormRegGram X lam)⁻¹ * unnormRegGram X 0).trace ≤ d := by
  have hdet : IsUnit (unnormRegGram X lam).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_unnormRegGram X hlam)
  have hdecomp : (unnormRegGram X lam)⁻¹ * unnormRegGram X 0 =
      1 - lam • (unnormRegGram X lam)⁻¹ := by
    have h0 : unnormRegGram X 0 = unnormRegGram X lam - lam • 1 := by
      rw [unnormRegGram_zero, unnormRegGram_def, add_sub_cancel_left]
    rw [h0, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_smul, Matrix.mul_one]
  have htr_nonneg : 0 ≤ (lam • (unnormRegGram X lam)⁻¹).trace :=
    ((posDef_unnormRegGram X hlam).inv.posSemidef.smul hlam.le).trace_nonneg
  rw [hdecomp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]; linarith

/-- Normalized effective-dimension bound
`((regSampleMoment X lam)⁻¹ * regSampleMoment X 0).trace ≤ d`. -/
theorem trace_inv_regSampleMoment_mul_zero_le {d n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ((regSampleMoment X lam)⁻¹ * regSampleMoment X 0).trace ≤ d := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [inv_regSampleMoment hn, regSampleMoment_def, smul_mul_smul_comm, mul_inv_cancel₀ hn',
    one_smul]
  exact trace_inv_unnormRegGram_mul_zero_le X hlam

/-- Ridge regression estimator `ω̂_λ = (λ I_d + ∑ i, X_i X_iᵀ)⁻¹ (∑ i, Y_i X_i)`. -/
def ridgeEstimator {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (unnormRegGram X lam)⁻¹.toEuclideanLin (∑ i : Fin n, Y i • X i)

/-- Definitional expansion of `ridgeEstimator`. -/
theorem ridgeEstimator_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) :
    ridgeEstimator X Y lam =
      (unnormRegGram X lam)⁻¹.toEuclideanLin (∑ i : Fin n, Y i • X i) := rfl

/-- For `0 < n`, `ridgeEstimator X Y lam` coincides with `((n : ℝ) • regSampleMoment X lam)⁻¹`
applied to `∑ i, Y_i • X_i`. -/
theorem ridgeEstimator_eq_inv_nsmul_regSampleMoment {d n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (lam : ℝ) :
    ridgeEstimator X Y lam =
      ((n : ℝ) • regSampleMoment X lam)⁻¹.toEuclideanLin (∑ i : Fin n, Y i • X i) := by
  rw [nsmul_regSampleMoment hn, ridgeEstimator_def]

/-- Normal equation satisfied by `ridgeEstimator X Y lam` for `0 < lam`. -/
theorem unnormRegGram_ridgeEstimator {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (unnormRegGram X lam).toEuclideanLin (ridgeEstimator X Y lam) = ∑ i : Fin n, Y i • X i := by
  have hdet : IsUnit (unnormRegGram X lam).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_unnormRegGram X hlam)
  rw [ridgeEstimator_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Penalized ridge regression objective `∑ i, (Y i - ⟪ω, X i⟫)^2 + λ ‖ω‖^2`. -/
def ridgeObjective {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalSumSqLoss X Y ω + lam * ‖ω‖ ^ 2

/-- Definitional expansion of `ridgeObjective`. -/
theorem ridgeObjective_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeObjective X Y lam ω = empiricalSumSqLoss X Y ω + lam * ‖ω‖ ^ 2 := rfl

/-- Exact quadratic expansion of `ridgeObjective` around `ridgeEstimator X Y lam` for `0 < lam`. -/
theorem ridgeObjective_sub_eq_quad {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeObjective X Y lam ω - ridgeObjective X Y lam (ridgeEstimator X Y lam) =
      ⟪ω - ridgeEstimator X Y lam,
        (unnormRegGram X lam).toEuclideanLin (ω - ridgeEstimator X Y lam)⟫_ℝ := by
  let ωHat := ridgeEstimator X Y lam
  have hgrad : ⟪ω - ωHat, (unnormRegGram X lam).toEuclideanLin ωHat⟫_ℝ =
      ∑ i : Fin n, Y i * ⟪ω - ωHat, X i⟫_ℝ := by
    rw [unnormRegGram_ridgeEstimator X Y hlam, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hgram_cross : ⟪ω - ωHat, (unnormRegGram X lam).toEuclideanLin ωHat⟫_ℝ =
      lam * ⟪ω - ωHat, ωHat⟫_ℝ + ∑ i : Fin n, ⟪X i, ωHat⟫_ℝ * ⟪ω - ωHat, X i⟫_ℝ := by
    rw [toEuclideanLin_unnormRegGram, inner_add_right, real_inner_smul_right, inner_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hloss_diff : empiricalSumSqLoss X Y ω - empiricalSumSqLoss X Y ωHat =
      (∑ i : Fin n, ⟪X i, ω - ωHat⟫_ℝ ^ 2) +
        2 * ∑ i : Fin n, (⟪X i, ωHat⟫_ℝ - Y i) * ⟪ω - ωHat, X i⟫_ℝ := by
    rw [empiricalSumSqLoss_def, empiricalSumSqLoss_def, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ⟪ω, X i⟫_ℝ = ⟪ωHat, X i⟫_ℝ + ⟪ω - ωHat, X i⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [h1, real_inner_comm (X i) (ω - ωHat), real_inner_comm (X i) ωHat]; ring
  have hlam_norm_diff : lam * ‖ω‖ ^ 2 - lam * ‖ωHat‖ ^ 2 =
      lam * ‖ω - ωHat‖ ^ 2 + 2 * (lam * ⟪ω - ωHat, ωHat⟫_ℝ) := by
    have hn : ‖ω‖ ^ 2 = ‖(ω - ωHat) + ωHat‖ ^ 2 :=
      congrArg (fun u ↦ ‖u‖ ^ 2) (sub_add_cancel ω ωHat).symm
    rw [hn, norm_add_sq_real]; ring
  have hsum_sub : (∑ i : Fin n, (⟪X i, ωHat⟫_ℝ - Y i) * ⟪ω - ωHat, X i⟫_ℝ) =
      (∑ i : Fin n, ⟪X i, ωHat⟫_ℝ * ⟪ω - ωHat, X i⟫_ℝ) -
        ∑ i : Fin n, Y i * ⟪ω - ωHat, X i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  change (empiricalSumSqLoss X Y ω + lam * ‖ω‖ ^ 2) -
      (empiricalSumSqLoss X Y ωHat + lam * ‖ωHat‖ ^ 2) =
    ⟪ω - ωHat, (unnormRegGram X lam).toEuclideanLin (ω - ωHat)⟫_ℝ
  rw [inner_toEuclideanLin_unnormRegGram]; linarith

/-- For `0 < lam`, `ridgeEstimator X Y lam` minimizes `ridgeObjective X Y lam`. -/
theorem ridgeObjective_ridgeEstimator_le {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeObjective X Y lam (ridgeEstimator X Y lam) ≤ ridgeObjective X Y lam ω := by
  linarith [ridgeObjective_sub_eq_quad X Y hlam ω,
    posSemidef_quadForm_nonneg (posDef_unnormRegGram X hlam).posSemidef
      (ω - ridgeEstimator X Y lam)]

/-- For `0 < lam`, `ridgeEstimator X Y lam` is the **unique** global minimizer of
`ridgeObjective X Y lam`. -/
theorem isMin_ridgeObjective_iff {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (ω₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ ω, ridgeObjective X Y lam ω₀ ≤ ridgeObjective X Y lam ω) ↔
      ω₀ = ridgeEstimator X Y lam := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ ridgeObjective_ridgeEstimator_le X Y hlam⟩
  by_contra hne
  linarith [posDef_quadForm_pos (posDef_unnormRegGram X hlam) (sub_ne_zero.mpr hne),
    ridgeObjective_sub_eq_quad X Y hlam ω₀, hmin (ridgeEstimator X Y lam)]

/-- Unconstrained sample ERM `(n Σ̂_0)⁻¹ (∑ i, Y_i X_i)`. -/
def unconstrainedSampleERM {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) := ridgeEstimator X Y 0

/-- Definitional expansion of `unconstrainedSampleERM`. -/
theorem unconstrainedSampleERM_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : unconstrainedSampleERM X Y = ridgeEstimator X Y 0 := rfl

/-- Minimum-norm empirical risk minimizer `ω̂_∞ = (∑ i, X_i X_iᵀ)† (∑ i, Y_i X_i)`. -/
def minNormSampleERM {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (unnormRegGram X 0).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i)

/-- Definitional expansion of `minNormSampleERM`. -/
theorem minNormSampleERM_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    minNormSampleERM X Y =
      (unnormRegGram X 0).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i) := rfl

private lemma conjTranspose_design_mul_self {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ (X i).ofLp j)ᴴ * (Matrix.of fun i j ↦ (X i).ofLp j) =
      unnormRegGram X 0 := by
  ext j k
  simp [unnormRegGram, outerProd, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]

private lemma design_conjTranspose_toEuclideanLin {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    (Matrix.of fun i j ↦ (X i).ofLp j)ᴴ.toEuclideanLin (WithLp.toLp 2 Y) =
      ∑ i : Fin n, Y i • X i := by
  ext j
  change (∑ i : Fin n, (Matrix.of fun i j ↦ (X i).ofLp j)ᴴ j i * Y i) =
    (∑ i : Fin n, Y i • X i).ofLp j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma pinv_conjTranspose_mul_self_mul_conjTranspose {d n : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) : (Aᴴ * A).pinv * Aᴴ = A.pinv := by
  have h1 : A * A.pinv * A = A := Matrix.mul_pinv_mul_self A
  have h2 : A.pinv * A * A.pinv = A.pinv := Matrix.pinv_mul_self_mul_pinv A
  have h3 : (A * A.pinv)ᴴ = A * A.pinv := (Matrix.isHermitian_mul_pinv A).eq
  have h4 : (A.pinv * A)ᴴ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq
  have hGA : A.pinv * Aᴴ.pinv * (Aᴴ * A) = A.pinv * A := by
    calc A.pinv * Aᴴ.pinv * (Aᴴ * A)
        = A.pinv * ((A * A.pinv)ᴴ * A) := by
          rw [Matrix.pinv_conjTranspose, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = A.pinv * (A * A.pinv * A) := by rw [h3, Matrix.mul_assoc]
      _ = A.pinv * A := by rw [h1]
  have hAG : (Aᴴ * A) * (A.pinv * Aᴴ.pinv) = A.pinv * A := by
    calc (Aᴴ * A) * (A.pinv * Aᴴ.pinv)
        = (Aᴴ * A * A.pinv) * A.pinvᴴ := by
          rw [Matrix.pinv_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * A.pinvᴴ := by rw [Matrix.conjTranspose_mul_self_mul_pinv]
      _ = (A.pinv * A)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = A.pinv * A := h4
  have hMP : Matrix.IsMoorePenroseInverse (Aᴴ * A) (A.pinv * Aᴴ.pinv) := by
    refine ⟨?_, ?_, hAG ▸ Matrix.isHermitian_pinv_mul A, hGA ▸ Matrix.isHermitian_pinv_mul A⟩
    · calc (Aᴴ * A) * (A.pinv * Aᴴ.pinv) * (Aᴴ * A)
          = (A.pinv * A) * (Aᴴ * A) := by rw [hAG]
        _ = (A.pinv * A) * Aᴴ * A := by rw [← Matrix.mul_assoc]
        _ = ((A.pinv * A)ᴴ * Aᴴ) * A := by rw [h4]
        _ = (A * (A.pinv * A))ᴴ * A := by rw [← Matrix.conjTranspose_mul]
        _ = Aᴴ * A := by rw [← Matrix.mul_assoc A, h1]
    · calc (A.pinv * Aᴴ.pinv) * (Aᴴ * A) * (A.pinv * Aᴴ.pinv)
          = (A.pinv * A * A.pinv) * Aᴴ.pinv := by rw [hGA]; simp only [Matrix.mul_assoc]
        _ = A.pinv * Aᴴ.pinv := by rw [h2]
  calc (Aᴴ * A).pinv * Aᴴ
      = A.pinv * (A.pinvᴴ * Aᴴ) := by
        rw [← hMP.eq_pinv, Matrix.pinv_conjTranspose, Matrix.mul_assoc]
    _ = A.pinv * A * A.pinv := by rw [← Matrix.conjTranspose_mul, h3, Matrix.mul_assoc]
    _ = A.pinv := h2

/-- `minNormSampleERM X Y` solves the normal equation `(unnormRegGram X 0) ω̂_∞ = ∑ Y_i X_i`. -/
theorem unnormRegGram_zero_minNormSampleERM {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    (unnormRegGram X 0).toEuclideanLin (minNormSampleERM X Y) = ∑ i : Fin n, Y i • X i := by
  let A : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦ (X i).ofLp j
  have hgram : Aᴴ * A = unnormRegGram X 0 := conjTranspose_design_mul_self X
  have hvec : Aᴴ.toEuclideanLin (WithLp.toLp 2 Y) = ∑ i : Fin n, Y i • X i :=
    design_conjTranspose_toEuclideanLin X Y
  have hmat : (Aᴴ * A) * ((Aᴴ * A).pinv * Aᴴ) = Aᴴ := by
    rw [pinv_conjTranspose_mul_self_mul_conjTranspose A, Matrix.conjTranspose_mul_self_mul_pinv]
  rw [minNormSampleERM_def, ← hgram, ← hvec, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc, hmat]

/-- `minNormSampleERM X Y` minimizes `empiricalSumSqLoss X Y` and has minimum norm among all
minimizers. -/
theorem minNormSampleERM_min_norm {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) :
    (∀ ω, empiricalSumSqLoss X Y (minNormSampleERM X Y) ≤ empiricalSumSqLoss X Y ω) ∧
      ∀ ω, (∀ u, empiricalSumSqLoss X Y ω ≤ empiricalSumSqLoss X Y u) →
        ‖minNormSampleERM X Y‖ ≤ ‖ω‖ := by
  let ω₀ := minNormSampleERM X Y
  have hgrad : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin n, (⟪X i, ω₀⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ = 0 := by
    intro v
    have h1 : ⟪v, (unnormRegGram X 0).toEuclideanLin ω₀⟫_ℝ = ∑ i : Fin n, Y i * ⟪v, X i⟫_ℝ := by
      rw [unnormRegGram_zero_minNormSampleERM X Y, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    have h2 : ⟪v, (unnormRegGram X 0).toEuclideanLin ω₀⟫_ℝ =
        ∑ i : Fin n, ⟪X i, ω₀⟫_ℝ * ⟪v, X i⟫_ℝ := by
      rw [toEuclideanLin_unnormRegGram, zero_smul, zero_add, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    have hsub : (∑ i : Fin n, (⟪X i, ω₀⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ) =
        (∑ i : Fin n, ⟪X i, ω₀⟫_ℝ * ⟪v, X i⟫_ℝ) - ∑ i : Fin n, Y i * ⟪v, X i⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
    linarith
  have hpyth : ∀ ω : EuclideanSpace ℝ (Fin d),
      empiricalSumSqLoss X Y ω =
        empiricalSumSqLoss X Y ω₀ + ∑ i : Fin n, ⟪ω - ω₀, X i⟫_ℝ ^ 2 := by
    intro ω
    have hg := hgrad (ω - ω₀)
    have hdiff : empiricalSumSqLoss X Y ω - empiricalSumSqLoss X Y ω₀ =
        (∑ i : Fin n, ⟪ω - ω₀, X i⟫_ℝ ^ 2) +
          2 * ∑ i : Fin n, (⟪X i, ω₀⟫_ℝ - Y i) * ⟪ω - ω₀, X i⟫_ℝ := by
      rw [empiricalSumSqLoss_def, empiricalSumSqLoss_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ⟪ω, X i⟫_ℝ = ⟪ω₀, X i⟫_ℝ + ⟪ω - ω₀, X i⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      rw [h1, real_inner_comm (X i) ω₀]; ring
    linarith
  refine ⟨fun ω ↦ ?_, fun ω hω_min ↦ ?_⟩
  · have hnn : 0 ≤ ∑ i : Fin n, ⟪ω - ω₀, X i⟫_ℝ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hpyth ω]
  · have hsum_zero : ∑ i : Fin n, ⟪ω - ω₀, X i⟫_ℝ ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i : Fin n, ⟪ω - ω₀, X i⟫_ℝ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hω_min ω₀, hpyth ω]
    have hker : (unnormRegGram X 0).toEuclideanLin (ω - ω₀) = 0 := by
      rw [toEuclideanLin_unnormRegGram, zero_smul, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsq0 : ⟪ω - ω₀, X i⟫_ℝ ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ⟪ω - ω₀, X j⟫_ℝ)
          (Finset.mem_univ i)).trans hsum_zero.le) (sq_nonneg _)
      rw [real_inner_comm, sq_eq_zero_iff.mp hsq0, zero_smul]
    have hH : (unnormRegGram X 0).pinv.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, (isHermitian_unnormRegGram X 0).eq]
    have hpinv_ker : (unnormRegGram X 0).pinv.toEuclideanLin (ω - ω₀) = 0 := by
      have hcomm : unnormRegGram X 0 * (unnormRegGram X 0).pinv =
          (unnormRegGram X 0).pinv * unnormRegGram X 0 := by
        calc unnormRegGram X 0 * (unnormRegGram X 0).pinv
            = (unnormRegGram X 0 * (unnormRegGram X 0).pinv)ᴴ :=
              (Matrix.isHermitian_mul_pinv _).eq.symm
          _ = (unnormRegGram X 0).pinv * unnormRegGram X 0 := by
              rw [Matrix.conjTranspose_mul, hH.eq, (isHermitian_unnormRegGram X 0).eq]
      calc (unnormRegGram X 0).pinv.toEuclideanLin (ω - ω₀)
          = ((unnormRegGram X 0).pinv * unnormRegGram X 0 *
              (unnormRegGram X 0).pinv).toEuclideanLin (ω - ω₀) := by
            rw [Matrix.pinv_mul_self_mul_pinv]
        _ = ((unnormRegGram X 0).pinv * (unnormRegGram X 0).pinv).toEuclideanLin
              ((unnormRegGram X 0).toEuclideanLin (ω - ω₀)) := by
            rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.toLpLin_mul_same,
              LinearMap.comp_apply]
        _ = 0 := by rw [hker, map_zero]
    have horth : ⟪ω - ω₀, ω₀⟫_ℝ = 0 := by
      change ⟪ω - ω₀, (unnormRegGram X 0).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i)⟫_ℝ = 0
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hH.eq, hpinv_ker, inner_zero_left]
    have hnorm_sq : ‖ω‖ ^ 2 = ‖ω - ω₀‖ ^ 2 + ‖ω₀‖ ^ 2 := by
      have hn : ‖ω‖ ^ 2 = ‖(ω - ω₀) + ω₀‖ ^ 2 :=
        congrArg (fun u ↦ ‖u‖ ^ 2) (sub_add_cancel ω ω₀).symm
      rw [hn, norm_add_sq_real, horth, mul_zero, add_zero]
    have hle_sq : ‖ω₀‖ ^ 2 ≤ ‖ω‖ ^ 2 := by nlinarith [sq_nonneg ‖ω - ω₀‖]
    nlinarith [norm_nonneg ω₀, norm_nonneg ω]

/-- Regularized VAW Gram matrix `λ I_d + (∑ i, X_i X_iᵀ) + x xᵀ` at query point `x`. -/
def vawGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (∑ i : Fin n, outerProd (X i)) + outerProd x

/-- Definitional expansion of `vawGram`. -/
theorem vawGram_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vawGram X lam x =
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (∑ i : Fin n, outerProd (X i)) + outerProd x := rfl

/-- Connection `vawGram X lam x = unnormRegGram X lam + outerProd x`. -/
theorem vawGram_eq_unnormRegGram_add {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vawGram X lam x = unnormRegGram X lam + outerProd x := by rw [vawGram_def, unnormRegGram_def]

/-- Positive semidefiniteness of `vawGram X lam x` for `0 ≤ lam`. -/
theorem posSemidef_vawGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d)) :
    (vawGram X lam x).PosSemidef :=
  vawGram_eq_unnormRegGram_add X lam x ▸
    (posSemidef_unnormRegGram X hlam).add (posSemidef_outerProd x)

/-- Strict positive definiteness of `vawGram X lam x` for `0 < lam`. -/
theorem posDef_vawGram {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    (vawGram X lam x).PosDef :=
  vawGram_eq_unnormRegGram_add X lam x ▸
    (posDef_unnormRegGram X hlam).add_posSemidef (posSemidef_outerProd x)

/-- Vovk–Azoury–Warmuth (VAW) weight vector `ω̂_{λ, n}(x)` defined via `Matrix.pinv`. -/
def vawWeight {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (∑ i : Fin n, outerProd (X i)) +
    outerProd x).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i)

/-- Definitional expansion of `vawWeight`. -/
theorem vawWeight_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vawWeight X Y lam x =
      (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (∑ i : Fin n, outerProd (X i)) +
        outerProd x).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i) := rfl

/-- `vawWeight` expressed via `vawGram`. -/
theorem vawWeight_eq_vawGram_pinv {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vawWeight X Y lam x = (vawGram X lam x).pinv.toEuclideanLin (∑ i : Fin n, Y i • X i) := rfl

/-- For `0 < lam`, `vawWeight X Y lam x` uses `(vawGram X lam x)⁻¹`. -/
theorem vawWeight_eq_inv_of_pos {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    vawWeight X Y lam x = (vawGram X lam x)⁻¹.toEuclideanLin (∑ i : Fin n, Y i • X i) := by
  rw [vawWeight_eq_vawGram_pinv, (posDef_vawGram X hlam x).isUnit.pinv_eq_inv]

/-- VAW objective `∑ i, (Y i - ⟪ω, X i⟫)^2 + λ ‖ω‖^2 + ⟪ω, x⟫^2`. -/
def vawObjective {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalSumSqLoss X Y ω + lam * ‖ω‖ ^ 2 + ⟪ω, x⟫_ℝ ^ 2

/-- Definitional expansion of `vawObjective`. -/
theorem vawObjective_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x ω : EuclideanSpace ℝ (Fin d)) :
    vawObjective X Y lam x ω = empiricalSumSqLoss X Y ω + lam * ‖ω‖ ^ 2 + ⟪ω, x⟫_ℝ ^ 2 := rfl

private lemma vawObjective_eq_snoc {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (lam : ℝ) (x ω : EuclideanSpace ℝ (Fin d)) :
    vawObjective X Y lam x ω =
      ridgeObjective (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
        (Fin.snoc (α := fun _ ↦ ℝ) Y 0) lam ω := by
  rw [vawObjective_def, ridgeObjective_def, empiricalSumSqLoss_def, empiricalSumSqLoss_def,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

private lemma vawGram_eq_snoc {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vawGram X lam x =
      unnormRegGram (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x) lam := by
  rw [vawGram_def, unnormRegGram_def, Fin.sum_univ_castSucc, add_assoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_smul_eq_snoc {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, Y i • X i) =
      ∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) Y 0 i •
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x i := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]

/-- For `0 < lam`, `vawWeight X Y lam x` **uniquely minimizes** `vawObjective X Y lam x`. -/
theorem vawWeight_unique_min {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x ω₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ ω, vawObjective X Y lam x ω₀ ≤ vawObjective X Y lam x ω) ↔
      ω₀ = vawWeight X Y lam x := by
  have hw : vawWeight X Y lam x =
      ridgeEstimator (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
        (Fin.snoc (α := fun _ ↦ ℝ) Y 0) lam := by
    rw [vawWeight_eq_inv_of_pos X Y hlam x, ridgeEstimator_def, vawGram_eq_snoc, sum_smul_eq_snoc]
  simp_rw [vawObjective_eq_snoc, hw]
  exact isMin_ridgeObjective_iff _ _ hlam ω₀

/-- At `lam = 0`, `vawWeight X Y 0 x` minimizes `vawObjective X Y 0 x` and has minimum Euclidean
norm among all minimizers of `vawObjective X Y 0 x`. -/
theorem vawWeight_zero_min_norm {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ ω, vawObjective X Y 0 x (vawWeight X Y 0 x) ≤ vawObjective X Y 0 x ω) ∧
      ∀ ω, (∀ u, vawObjective X Y 0 x ω ≤ vawObjective X Y 0 x u) →
        ‖vawWeight X Y 0 x‖ ≤ ‖ω‖ := by
  have hw : vawWeight X Y 0 x =
      minNormSampleERM (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
        (Fin.snoc (α := fun _ ↦ ℝ) Y 0) := by
    rw [vawWeight_eq_vawGram_pinv, minNormSampleERM_def, vawGram_eq_snoc, sum_smul_eq_snoc]
  have hvaw : ∀ ω, vawObjective X Y 0 x ω =
      empiricalSumSqLoss (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x)
        (Fin.snoc (α := fun _ ↦ ℝ) Y 0) ω := by
    intro ω; rw [vawObjective_eq_snoc, ridgeObjective_def, zero_mul, add_zero]
  simp_rw [hvaw, hw]
  exact minNormSampleERM_min_norm _ _

/-- Non-linear Vovk–Azoury–Warmuth (VAW) predictor `f̂_{λ, n}(x) = ⟪vawWeight X Y lam x, x⟫_ℝ`. -/
def vawPredictor {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪vawWeight X Y lam x, x⟫_ℝ

/-- Definitional expansion of `vawPredictor`. -/
theorem vawPredictor_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vawPredictor X Y lam x = ⟪vawWeight X Y lam x, x⟫_ℝ := rfl

/-- Sample leverage score `h_n(x) = xᵀ (∑ i, X_i X_iᵀ + x xᵀ)† x` defined via `Matrix.pinv`. -/
def sampleLeverage {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, ((∑ i : Fin n, outerProd (X i)) + outerProd x).pinv.toEuclideanLin x⟫_ℝ

/-- Definitional expansion of `sampleLeverage`. -/
theorem sampleLeverage_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    sampleLeverage X x =
      ⟪x, ((∑ i : Fin n, outerProd (X i)) + outerProd x).pinv.toEuclideanLin x⟫_ℝ := rfl

/-- Sample leverage score lies in `[0, 1]`: `0 ≤ sampleLeverage X x ∧ sampleLeverage X x ≤ 1`. -/
theorem sampleLeverage_mem_Icc {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sampleLeverage X x ∧ sampleLeverage X x ≤ 1 := by
  let X' : Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) X x
  let S : Matrix (Fin d) (Fin d) ℝ := (∑ i : Fin n, outerProd (X i)) + outerProd x
  have hS_eq : S = unnormRegGram X' 0 := by
    rw [unnormRegGram_zero, Fin.sum_univ_castSucc]; simp [S, X']
  let A : Matrix (Fin (n + 1)) (Fin d) ℝ := Matrix.of fun i j ↦ (X' i).ofLp j
  have hgram : Aᴴ * A = S := hS_eq ▸ conjTranspose_design_mul_self X'
  have hrow : A (Fin.last n) = x.ofLp := by ext j; simp [A, X']
  have hproj : A * S.pinv * Aᴴ = A * A.pinv := by
    rw [Matrix.mul_assoc, ← hgram, pinv_conjTranspose_mul_self_mul_conjTranspose A]
  have hidem : (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hH : (A * A.pinv).IsHermitian := Matrix.isHermitian_mul_pinv A
  have hentry : sampleLeverage X x = (A * A.pinv) (Fin.last n) (Fin.last n) := by
    rw [← hproj]
    simp only [sampleLeverage, S, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, ← hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hentry]
  let Q := A * A.pinv
  have hdiag_sq : Q (Fin.last n) (Fin.last n) = ∑ k : Fin (n + 1), (Q (Fin.last n) k) ^ 2 := by
    calc Q (Fin.last n) (Fin.last n)
        = (Q * Q) (Fin.last n) (Fin.last n) := by rw [hidem]
      _ = ∑ k : Fin (n + 1), Q (Fin.last n) k * Q k (Fin.last n) := Matrix.mul_apply
      _ = ∑ k : Fin (n + 1), (Q (Fin.last n) k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsym : Q k (Fin.last n) = Q (Fin.last n) k := by
            simpa using (hH.apply k (Fin.last n)).symm
          rw [hsym, sq]
  have hge_sq : (Q (Fin.last n) (Fin.last n)) ^ 2 ≤ Q (Fin.last n) (Fin.last n) := by
    have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (Q (Fin.last n) k))
      (Finset.mem_univ (Fin.last n))
    simpa [← hdiag_sq] using hle
  have hnn : 0 ≤ Q (Fin.last n) (Fin.last n) := by
    rw [hdiag_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨hnn, by nlinarith⟩

/-- Forster–Warmuth modified VAW predictor `(1 - h_n(x)) f̂_{0, n}(x)`. -/
def modifiedVawPredictor {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - sampleLeverage X x) * vawPredictor X Y 0 x

/-- Definitional expansion of `modifiedVawPredictor`. -/
theorem modifiedVawPredictor_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    modifiedVawPredictor X Y x = (1 - sampleLeverage X x) * vawPredictor X Y 0 x := rfl

/-! ### 6. Empirical Leverage Scores, Noise Multiplier Bound, and Slow-Rate Trade-off -/

/-- Empirical leverage score of `X i` with respect to `regSampleMoment X lam`:
`⟪X i, (unnormRegGram X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ`. -/
def empiricalLeverage {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin n) : ℝ :=
  ⟪X i, (unnormRegGram X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ

/-- Definitional expansion of `empiricalLeverage`. -/
theorem empiricalLeverage_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin n) :
    empiricalLeverage X lam i = ⟪X i, (unnormRegGram X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ := rfl

/-- For `0 < n`, `empiricalLeverage X lam i` equals
`⟪X i, ((n : ℝ) • regSampleMoment X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ`. -/
theorem empiricalLeverage_eq_regSampleMoment {d n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (i : Fin n) :
    empiricalLeverage X lam i =
      ⟪X i, ((n : ℝ) • regSampleMoment X lam)⁻¹.toEuclideanLin (X i)⟫_ℝ := by
  rw [nsmul_regSampleMoment hn, empiricalLeverage_def]

/-- Nonnegativity of `empiricalLeverage X lam i` for `0 ≤ lam`. -/
theorem empiricalLeverage_nonneg {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin n) : 0 ≤ empiricalLeverage X lam i := by
  rw [empiricalLeverage_def]
  exact posSemidef_quadForm_nonneg (posSemidef_unnormRegGram X hlam).inv (X i)

/-- Every empirical leverage score lies in `[0, 1]` for `0 < lam`. -/
theorem empiricalLeverage_le_one {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) : empiricalLeverage X lam i ≤ 1 := by
  let S₀ : Matrix (Fin d) (Fin d) ℝ := lam • 1 + outerProd (X i)
  have hS₀_posDef : S₀.PosDef :=
    (Matrix.PosDef.one.smul hlam).add_posSemidef (posSemidef_outerProd _)
  have hle : S₀ ≤ unnormRegGram X lam := by
    rw [Matrix.le_iff, unnormRegGram_def]
    have hdiff : lam • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ j : Fin n, outerProd (X j) - S₀ =
        ∑ j ∈ Finset.univ.erase i, outerProd (X j) := by
      simp only [S₀, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      abel
    rw [hdiff]
    exact Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_outerProd (X j)
  have hmono : empiricalLeverage X lam i ≤ ⟪X i, S₀⁻¹.toEuclideanLin (X i)⟫_ℝ :=
    inner_inv_le_of_posDef_le hS₀_posDef hle (X i)
  by_cases hx : X i = 0
  · simp [empiricalLeverage_def, hx]
  · have hx_pos : 0 < ‖X i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hdenom : 0 < lam + ‖X i‖ ^ 2 := by linarith
    have heig : S₀.toEuclideanLin (X i) = (lam + ‖X i‖ ^ 2) • X i := by
      change (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + outerProd (X i)).toEuclideanLin (X i) = _
      rw [map_add, map_smul]
      simp [Matrix.toLpLin_one, toEuclideanLin_outerProd, add_smul]
    have hdet : IsUnit S₀.det := (isUnit_iff_isUnit_det _).mp hS₀_posDef.isUnit
    have hinv_eig : S₀⁻¹.toEuclideanLin (X i) = (lam + ‖X i‖ ^ 2)⁻¹ • X i := by
      have h1 : S₀⁻¹.toEuclideanLin (S₀.toEuclideanLin (X i)) = X i := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
          Matrix.toLpLin_one, LinearMap.id_apply]
      rw [heig, map_smul] at h1
      have h2 := congrArg ((lam + ‖X i‖ ^ 2)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hdenom.ne', one_smul] using h2
    have hval : ⟪X i, S₀⁻¹.toEuclideanLin (X i)⟫_ℝ = ‖X i‖ ^ 2 / (lam + ‖X i‖ ^ 2) := by
      rw [hinv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
    have hle1 : ‖X i‖ ^ 2 / (lam + ‖X i‖ ^ 2) ≤ 1 :=
      (div_le_one hdenom).mpr (by linarith)
    exact hmono.trans (hval ▸ hle1)

/-- Sum of `empiricalLeverage X lam i` over `i : Fin n` is bounded by `d` for `0 < lam`. -/
theorem sum_empiricalLeverage_le {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin n, empiricalLeverage X lam i ≤ d := by
  simp_rw [empiricalLeverage_def, sum_inner_inv_unnormRegGram_eq_trace]
  exact trace_inv_unnormRegGram_mul_zero_le X hlam

/-- Monotonicity of `empiricalLeverage X` in `lam`: larger `lam` gives smaller leverage. -/
theorem empiricalLeverage_antitone {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (h : lam₁ ≤ lam₂) (i : Fin n) :
    empiricalLeverage X lam₂ i ≤ empiricalLeverage X lam₁ i :=
  inner_inv_le_of_posDef_le (posDef_unnormRegGram X hlam₁) (unnormRegGram_mono X h) (X i)

/-- Expected leverage-weighted noise multiplier term
`𝔼[(1 / n) * ∑ i, (ξ_i ^ 2) * empiricalLeverage X lam i]` appearing in Section 2.1 of the paper. -/
def multiplierTerm {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ)
    (ωStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun j ↦ (s j).1) lam i
    ∂(Measure.pi fun _ : Fin n ↦ P)

/-- Definitional expansion of `multiplierTerm`. -/
theorem multiplierTerm_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    multiplierTerm (n := n) P lam ωStar =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun j ↦ (s j).1) lam i
        ∂(Measure.pi fun _ : Fin n ↦ P) := rfl

private lemma measurable_unnormRegGram {d n : ℕ} (lam : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ unnormRegGram X lam) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  have hfun : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ unnormRegGram X lam a b) =
      fun X ↦ (if a = b then lam else 0) + ∑ i : Fin n, (X i).ofLp a * (X i).ofLp b := by
    ext X
    simp [unnormRegGram, Matrix.one_apply, Matrix.sum_apply, outerProd_apply]
  rw [hfun]
  refine Measurable.const_add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hof : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (X i).ofLp) :=
    (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_pi_apply i)
  exact ((measurable_pi_apply a).comp hof).mul ((measurable_pi_apply b).comp hof)

private lemma measurable_inv_matrix {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.det) :=
    (continuous_id.matrix_det).measurable
  have hadj : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.adjugate) :=
    (continuous_id.matrix_adjugate).measurable
  have hinv_eq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact hdet.inv.smul hadj

private lemma measurable_empiricalLeverage {d n : ℕ} (lam : ℝ) (i : Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ empiricalLeverage X lam i) := by
  have hM_meas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (unnormRegGram X lam)⁻¹) :=
    measurable_inv_matrix.comp (measurable_unnormRegGram lam)
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ empiricalLeverage X lam i) =
      fun X ↦ ∑ j : Fin d, ∑ k : Fin d,
        (X i).ofLp j * ((unnormRegGram X lam)⁻¹ j k) * (X i).ofLp k := by
    ext X
    simp only [empiricalLeverage, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hcoord : ∀ a : Fin d, Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (X i).ofLp a) := fun a ↦
    (measurable_pi_apply a).comp
      ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_pi_apply i))
  exact ((hcoord j).mul (hM_meas.eval_matrix)).mul (hcoord k)

private lemma empiricalLeverage_perm {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    empiricalLeverage (X ∘ σ) lam i = empiricalLeverage X lam (σ i) := by
  have hgram : unnormRegGram (X ∘ σ) lam = unnormRegGram X lam := by
    simp only [unnormRegGram_def, Function.comp_apply]
    congr 1
    exact Equiv.sum_comp σ fun j ↦ outerProd (X j)
  simp [empiricalLeverage_def, hgram]

/-- Under `Measure.pi (fun _ : Fin n ↦ P)` with `P` square-integrable, the summands
`s ↦ (noiseFunc ωStar (s i))^2 * empiricalLeverage (fun j ↦ (s j).1) lam i` are integrable. -/
theorem integrable_noiseFunc_sq_mul_empiricalLeverage {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun j ↦ (s j).1) lam i)
      (Measure.pi fun _ : Fin n ↦ P) := by
  have hmeas_noise : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i)) ^ 2) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (noiseFunc ωStar z) ^ 2) := by
      simp only [noiseFunc_apply]; fun_prop
    exact hcont.measurable.comp (measurable_pi_apply i)
  have hmeas_lev : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      empiricalLeverage (fun j ↦ (s j).1) lam i) :=
    (measurable_empiricalLeverage lam i).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  have hint_noise : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i)) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
    exact hmp.integrable_comp_of_integrable (integrable_sq_sub_inner_of_memLp hX hY ωStar)
  refine hint_noise.mono' (hmeas_noise.mul hmeas_lev).aestronglyMeasurable ?_
  refine Eventually.of_forall fun s ↦ ?_
  have h0 : 0 ≤ empiricalLeverage (fun j ↦ (s j).1) lam i :=
    empiricalLeverage_nonneg _ hlam.le i
  have h1 : empiricalLeverage (fun j ↦ (s j).1) lam i ≤ 1 :=
    empiricalLeverage_le_one _ hlam i
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (sq_nonneg _) h1

/-- Exchangeability across sample indices `i, j : Fin n`: under `Measure.pi (fun _ ↦ P)`, every
index has the same expected leverage-weighted squared residual. -/
theorem integral_noiseFunc_sq_mul_empiricalLeverage_eq {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P] (lam : ℝ)
    (ωStar : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i
      ∂(Measure.pi fun _ : Fin n ↦ P)) =
    ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (noiseFunc ωStar (s j)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam j
      ∂(Measure.pi fun _ : Fin n ↦ P) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap j i
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) × ℝ) σ
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin n ↦ P) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ P) σ
  let f : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun s ↦ (noiseFunc ωStar (s j)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam j
  have hint : (∫ s, f (e s) ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ s, f s ∂(Measure.pi fun _ : Fin n ↦ P) := he_mp.integral_comp' f
  have hcomp : (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ f (e s)) =
      fun s ↦ (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i := by
    ext s
    have hσ : ∀ k, (e s) k = s (σ.symm k) := fun k ↦ by
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hσj : σ.symm j = i := by simp [σ]
    simp only [f, hσ, hσj]
    congr 1
    exact (empiricalLeverage_perm (fun k ↦ (s k).1) lam σ.symm j).trans (by rw [hσj])
  rw [← hcomp]
  exact hint

/-- Nonnegativity of `multiplierTerm (n := n) P lam ωStar` for `0 ≤ lam`. -/
theorem multiplierTerm_nonneg {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (ωStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multiplierTerm (n := n) P lam ωStar := by
  rw [multiplierTerm_def]
  refine integral_nonneg fun s ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (empiricalLeverage_nonneg _ hlam i))

/-- Single-index simplification of `multiplierTerm` for `0 < n` and `0 < lam`. -/
theorem multiplierTerm_eq_single {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] (hn : 0 < n) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) :
    multiplierTerm (n := n) P lam ωStar =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [multiplierTerm_def, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i]
  have hconst : (∑ i : Fin n, ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i
      ∂(Measure.pi fun _ : Fin n ↦ P)) =
      (n : ℝ) * ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
    calc (∑ i : Fin n, ∫ s, (noiseFunc ωStar (s i)) ^ 2 *
          empiricalLeverage (fun k ↦ (s k).1) lam i ∂(Measure.pi fun _ ↦ P))
        = ∑ _i : Fin n, ∫ s, (noiseFunc ωStar (s i₀)) ^ 2 *
            empiricalLeverage (fun k ↦ (s k).1) lam i₀ ∂(Measure.pi fun _ ↦ P) :=
          Finset.sum_congr rfl fun i _ ↦
            integral_noiseFunc_sq_mul_empiricalLeverage_eq P lam ωStar i i₀
      _ = (n : ℝ) * ∫ s, (noiseFunc ωStar (s i₀)) ^ 2 *
            empiricalLeverage (fun k ↦ (s k).1) lam i₀ ∂(Measure.pi fun _ ↦ P) := by
          simp
  rw [hconst, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- Pointwise upper bound `empiricalLeverage X lam i ≤ ‖X i‖ ^ 2 / lam` for `0 < lam`. -/
theorem empiricalLeverage_le_norm_sq_div {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    empiricalLeverage X lam i ≤ ‖X i‖ ^ 2 / lam := by
  have hpos : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hle := inner_inv_le_of_posDef_le hpos (smul_one_le_unnormRegGram X lam) (X i)
  have hinv_smul : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_one]
  rw [empiricalLeverage_def]
  refine hle.trans ?_
  rw [hinv_smul, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]

/-- Fast-rate noise-bounded upper bound: if `(noiseFunc ωStar z)^2 ≤ C_noise` `P`-a.e. and
`0 < n`, `0 < lam`, then `multiplierTerm (n := n) P lam ωStar ≤ C_noise * (d / n)`. -/
theorem multiplierTerm_le_mul_dim_div {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] (hn : 0 < n) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) {lam C_noise : ℝ} (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hC : ∀ᵐ z ∂P, (noiseFunc ωStar z) ^ 2 ≤ C_noise) :
    multiplierTerm (n := n) P lam ωStar ≤ C_noise * (d / (n : ℝ)) := by
  have hint_sum : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i)
      (Measure.pi fun _ : Fin n ↦ P) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i).const_mul _
  have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
      C_noise * (d / (n : ℝ)) := by
    have hall : ∀ i : Fin n, ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
        (noiseFunc ωStar (s i)) ^ 2 ≤ C_noise := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hC
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    have hsum : ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
        ∑ i : Fin n, C_noise * empiricalLeverage (fun k ↦ (s k).1) lam i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs i)
        (empiricalLeverage_nonneg _ hlam.le i)
    have hsum2 : ∑ i : Fin n, C_noise * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
        C_noise * d := by
      rw [← Finset.mul_sum]
      have hC_nn : 0 ≤ C_noise := (sq_nonneg _).trans (hs ⟨0, hn⟩)
      exact mul_le_mul_of_nonneg_left (sum_empiricalLeverage_le _ hlam) hC_nn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i
        ≤ (n : ℝ)⁻¹ * (C_noise * d) :=
          mul_le_mul_of_nonneg_left (hsum.trans hsum2) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = C_noise * (d / (n : ℝ)) := by ring
  rw [multiplierTerm_def]
  calc ∫ s, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i
          ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ ∫ _, C_noise * (d / (n : ℝ)) ∂(Measure.pi fun _ : Fin n ↦ P) :=
        integral_mono_ae hint_sum (integrable_const _) hae
    _ = C_noise * (d / (n : ℝ)) := by simp

/-- Ridge slow-rate upper bound on `multiplierTerm`: under `IsCovariateBounded P r`, `0 < n`, and
`0 < lam`, `multiplierTerm (n := n) P lam ωStar ≤ (r ^ 2 / lam) * risk P ωStar`. -/
theorem multiplierTerm_le_sq_div_mul_risk {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] (hn : 0 < n) {r lam : ℝ} (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (hlam : 0 < lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    multiplierTerm (n := n) P lam ωStar ≤ (r ^ 2 / lam) * risk P ωStar := by
  have hint_lhs : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i)
      (Measure.pi fun _ : Fin n ↦ P) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage (hr.memLp_fst 2) hY hlam ωStar i).const_mul _
  have hint_rhs_term : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (r ^ 2 / lam) * (noiseFunc ωStar (s i)) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := fun i ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable
      (integrable_sq_sub_inner hr hY ωStar)).const_mul _
  have hint_rhs : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (r ^ 2 / lam) * (noiseFunc ωStar (s i)) ^ 2)
      (Measure.pi fun _ : Fin n ↦ P) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_rhs_term i).const_mul _
  have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (r ^ 2 / lam) * (noiseFunc ωStar (s i)) ^ 2 := by
    have hall : ∀ i : Fin n, ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P), ‖(s i).1‖ ≤ r := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hr.2
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hnorm_sq : ‖(s i).1‖ ^ 2 ≤ r ^ 2 := by
      have h1 : |‖(s i).1‖| ≤ |r| := by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr.1]; exact hs i
      exact sq_le_sq.mpr h1
    have hlev : empiricalLeverage (fun k ↦ (s k).1) lam i ≤ r ^ 2 / lam :=
      (empiricalLeverage_le_norm_sq_div _ hlam i).trans
        (div_le_div_of_nonneg_right hnorm_sq hlam.le)
    rw [mul_comm (r ^ 2 / lam)]
    exact mul_le_mul_of_nonneg_left hlev (sq_nonneg _)
  have hrhs_eq : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (r ^ 2 / lam) * (noiseFunc ωStar (s i)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ P)) = (r ^ 2 / lam) * risk P ωStar := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_rhs_term i]
    have heach : ∀ i : Fin n, (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (r ^ 2 / lam) * (noiseFunc ωStar (s i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P)) =
        (r ^ 2 / lam) * risk P ωStar := by
      intro i
      rw [integral_const_mul]
      have hmap : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          (noiseFunc ωStar (s i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P)) = risk P ωStar := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (noiseFunc ωStar z) ^ 2) := by
          simp only [noiseFunc_apply]; fun_prop
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
        have him : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (noiseFunc ωStar z) ^ 2
            ∂Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ P)) =
            ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
              (noiseFunc ωStar (s i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P) :=
          MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
            hcont.measurable.aestronglyMeasurable
        rw [hmp.map_eq] at him
        exact him.symm
      rw [hmap]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  rw [multiplierTerm_def]
  exact (integral_mono_ae hint_lhs hint_rhs hae).trans_eq hrhs_eq

/-- Elementary optimization inequality `⨅ lam > 0, (A / lam + B * lam) ≤ 2 * √(A * B)`. -/
theorem iInf_div_add_mul_le_two_mul_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (⨅ lam : {lam : ℝ // 0 < lam}, A / lam.1 + B * lam.1) ≤ 2 * Real.sqrt (A * B) := by
  have hbdd : BddBelow (range fun lam : {lam : ℝ // 0 < lam} ↦ A / lam.1 + B * lam.1) :=
    ⟨0, by rintro _ ⟨⟨lam, hlam⟩, rfl⟩; positivity⟩
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp only [zero_div, zero_add, zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam₀ : {lam : ℝ // 0 < lam} := ⟨ε / (B + 1), div_pos hε (by linarith)⟩
    have h1 := ciInf_le hbdd lam₀
    have h2 : B * lam₀.1 ≤ ε := by
      calc B * (ε / (B + 1)) ≤ (B + 1) * (ε / (B + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith)).le
        _ = ε := mul_div_cancel₀ _ (by linarith)
    simp only [zero_div, zero_add] at h1
    linarith
  · rcases eq_or_lt_of_le hB with rfl | hB_pos
    · simp only [zero_mul, add_zero, mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let lam₀ : {lam : ℝ // 0 < lam} := ⟨(A + 1) / ε, div_pos (by linarith) hε⟩
      have h1 := ciInf_le hbdd lam₀
      have h2 : A / lam₀.1 ≤ ε := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      simp only [zero_mul, add_zero] at h1
      linarith
    · let lamStar : ℝ := Real.sqrt (A / B)
      have hlamStar_pos : 0 < lamStar := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
      have h1 := ciInf_le hbdd ⟨lamStar, hlamStar_pos⟩
      have hval : A / lamStar + B * lamStar = 2 * Real.sqrt (A * B) := by
        have hsq : lamStar ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA hB)
        have hsqrt_ab : Real.sqrt (A * B) = B * lamStar := by
          have heq1 : A * B = B ^ 2 * (A / B) := by field_simp
          rw [heq1, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB_pos.le]
        rw [hsqrt_ab]
        have heq : A / lamStar = B * lamStar := by
          rw [div_eq_iff hlamStar_pos.ne']
          calc A = (A / B) * B := (div_mul_cancel₀ _ hB_pos.ne').symm
            _ = lamStar ^ 2 * B := by rw [hsq]
            _ = B * lamStar * lamStar := by ring
        linarith
      exact hval ▸ h1

/-- Slow-rate trade-off inequality for `multiplierTerm` (Section 2.4):
`⨅ lam > 0, (multiplierTerm P lam ωStar + (lam / n) * B_sq) ≤ 2 * r * √(B_sq * risk / n)`. -/
theorem iInf_multiplierTerm_add_le_slowRate {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {r B_sq : ℝ} (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (hB : 0 ≤ B_sq) (ωStar : EuclideanSpace ℝ (Fin d)) :
    (⨅ lam : {lam : ℝ // 0 < lam}, multiplierTerm (n := n) P lam.1 ωStar + (lam.1 / n) * B_sq) ≤
      2 * r * Real.sqrt (B_sq * risk P ωStar / n) := by
  have hbdd1 : BddBelow (range fun lam : {lam : ℝ // 0 < lam} ↦
      multiplierTerm (n := n) P lam.1 ωStar + (lam.1 / n) * B_sq) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨lam, hlam⟩, rfl⟩
    exact add_nonneg (multiplierTerm_nonneg P hlam.le ωStar)
      (mul_nonneg (div_nonneg hlam.le (Nat.cast_nonneg n)) hB)
  have hmono : (⨅ lam : {lam : ℝ // 0 < lam},
      multiplierTerm (n := n) P lam.1 ωStar + (lam.1 / n) * B_sq) ≤
      ⨅ lam : {lam : ℝ // 0 < lam}, (r ^ 2 * risk P ωStar) / lam.1 + (B_sq / n) * lam.1 := by
    refine le_ciInf fun ⟨lam, hlam⟩ ↦ ?_
    have hle := multiplierTerm_le_sq_div_mul_risk hn hr hY hlam ωStar
    have heq1 : (r ^ 2 / lam) * risk P ωStar = (r ^ 2 * risk P ωStar) / lam := by ring
    have heq2 : (lam / (n : ℝ)) * B_sq = (B_sq / (n : ℝ)) * lam := by ring
    exact (ciInf_le hbdd1 ⟨lam, hlam⟩).trans (by linarith)
  have hA : 0 ≤ r ^ 2 * risk P ωStar := mul_nonneg (sq_nonneg r) (risk_nonneg P ωStar)
  have hB' : 0 ≤ B_sq / n := div_nonneg hB (Nat.cast_nonneg n)
  have hopt := iInf_div_add_mul_le_two_mul_sqrt hA hB'
  have hsqrt : Real.sqrt (r ^ 2 * risk P ωStar * (B_sq / n)) =
      r * Real.sqrt (B_sq * risk P ωStar / n) := by
    have hreorder : r ^ 2 * risk P ωStar * (B_sq / n) = r ^ 2 * (B_sq * risk P ωStar / n) := by
      ring
    rw [hreorder, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.1]
  calc (⨅ lam : {lam : ℝ // 0 < lam},
          multiplierTerm (n := n) P lam.1 ωStar + (lam.1 / n) * B_sq)
      ≤ ⨅ lam : {lam : ℝ // 0 < lam}, (r ^ 2 * risk P ωStar) / lam.1 + (B_sq / n) * lam.1 :=
        hmono
    _ ≤ 2 * Real.sqrt (r ^ 2 * risk P ωStar * (B_sq / n)) := hopt
    _ = 2 * r * Real.sqrt (B_sq * risk P ωStar / n) := by rw [hsqrt]; ring

end Papers.arxiv_2009_09304

