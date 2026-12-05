module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2012_00807.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.DualityAndLowerBound
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Trace Regression Definitions, Local Rademacher Bounds, and Subdifferential Bounds

Foundational results for the low-rank trace regression application in Section 3.3, Section 5.6, and
Appendix C of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`), proved under standard Lean
axioms:

- **Section 1**: `nuclearSeminorm`, coercivity `nuclearSeminorm_coercive`, operator-norm duality
  `dualNorm_nuclearSeminorm`, subdifferential identification `normSubdiff_nuclearSeminorm_eq`,
  prediction norm identity `predNorm_stdGaussianMatrix`, and small-ball verification
  `hasSmallBall_stdGaussianMatrix`.
- **Section 2 (Step 3)**: local Rademacher fixed-point upper and positive lower bounds
  `localRadFixedPoint_nuclear_le` and `localRadFixedPoint_nuclear_pos`.
- **Section 3 (Step 5)**: subdifferential lower and upper bounds `nuclear_subdiffLower_ge_half`
  (including a self-contained proof of Lecué–Mendelson Lemma 4.4) and `nuclear_subdiffUpper_le`.

## Main declarations

- `Papers.arxiv_2012_00807.nuclearSeminorm`,
  `Papers.arxiv_2012_00807.nuclearSeminorm_apply`,
  `Papers.arxiv_2012_00807.continuous_nuclearSeminorm`,
  `Papers.arxiv_2012_00807.nuclearSeminorm_coercive`,
  `Papers.arxiv_2012_00807.dualNorm_nuclearSeminorm`,
  `Papers.arxiv_2012_00807.normSubdiff_nuclearSeminorm_eq`,
  `Papers.arxiv_2012_00807.predNormSq_stdGaussianMatrix`,
  `Papers.arxiv_2012_00807.predNorm_stdGaussianMatrix`,
  `Papers.arxiv_2012_00807.hasSmallBall_stdGaussianMatrix`.
- `Papers.arxiv_2012_00807.integrable_rademacher_nuclear`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_nonempty_nuclear`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_nuclear_le`,
  `Papers.arxiv_2012_00807.inv_sqrt_min_le_localRadFixedPoint_nuclear`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_nuclear_pos`.
- `Papers.arxiv_2012_00807.nuclear_subdiffLower_ge_half`,
  `Papers.arxiv_2012_00807.nuclear_subdiffUpper_le`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Section 5.6 (`lines 1059–1098`), Steps 1–3 and Step 5.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Pointwise
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2012_00807

/-! ### 1. Nuclear Seminorm, Duality, Subdifferential, and Small-Ball Condition -/
section NuclearSeminormSection

private lemma frobenius_inner_eq_trace {p₁ p₂ : ℕ} (A B : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_toEuclideanLin {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [Matrix.l2_opNorm_def]; rfl

open scoped Matrix.Norms.L2Operator in
private lemma abs_trace_transpose_mul_le_clmOpNorm_mul_nuclearNorm {p₁ p₂ : ℕ}
    (G X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    |(Gᵀ * X).trace| ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm X := by
  rw [← l2_opNorm_eq_toEuclideanLin]
  exact Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G X

open scoped Matrix.Norms.L2Operator in
lemma clmOpNorm_transpose {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← l2_opNorm_eq_toEuclideanLin, ← l2_opNorm_eq_toEuclideanLin]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

lemma continuous_clmOpNorm {p₁ p₂ : ℕ} :
    Continuous (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  refine continuous_norm.comp ?_
  let L : Matrix (Fin p₁) (Fin p₂) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p₂) →L[ℝ] EuclideanSpace ℝ (Fin p₁)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
  exact L.continuous_of_finiteDimensional

private lemma frobeniusIPS_smul_eq {p₁ p₂ : ℕ} (c : ℝ) (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) (Matrix (Fin p₁) (Fin p₂) ℝ)
      (@instHSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ)
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _ _
          Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul)
      c A = c • A := by
  set B : Matrix (Fin p₁) (Fin p₂) ℝ :=
    @HSMul.hSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) (Matrix (Fin p₁) (Fin p₂) ℝ)
      (@instHSMul ℝ (Matrix (Fin p₁) (Fin p₂) ℝ)
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _ _
          Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul)
      c A
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ).mp
  have h1 : ∀ X : Matrix (Fin p₁) (Fin p₂) ℝ, ⟪B, X⟫_ℝ = c * ⟪A, X⟫_ℝ := fun X ↦ by
    simpa [B] using @real_inner_smul_left (Matrix (Fin p₁) (Fin p₂) ℝ) _
      Matrix.frobeniusInnerProductSpace A X c
  rw [inner_sub_left, h1, Matrix.frobenius_inner_smul_left, conj_trivial, sub_self]

private def mkSeminormOfIPS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (h0 : f 0 = 0) (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hneg : ∀ x, f (-x) = f x) (hsmul : ∀ (c : ℝ) (x : H), f (c • x) = ‖c‖ * f x) :
    Seminorm ℝ H where
  toFun := f
  map_zero' := h0
  add_le' := hadd
  neg' := hneg
  smul' := hsmul

/-- The nuclear (Schatten-1) norm on `Matrix (Fin p₁) (Fin p₂) ℝ` packaged as a `Seminorm ℝ`
compatible with the Frobenius inner product space structure. -/
def nuclearSeminorm (p₁ p₂ : ℕ) :
    @Seminorm ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddGroup
      (@InnerProductSpace.toNormedSpace ℝ (Matrix (Fin p₁) (Fin p₂) ℝ) _ _
        Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul :=
  mkSeminormOfIPS (H := Matrix (Fin p₁) (Fin p₂) ℝ) Matrix.nuclearNorm
    Matrix.nuclearNorm_zero Matrix.nuclearNorm_add_le Matrix.nuclearNorm_neg
    (fun c A ↦ by rw [frobeniusIPS_smul_eq c A, Matrix.nuclearNorm_smul, Real.norm_eq_abs])

@[simp]
lemma nuclearSeminorm_apply (p₁ p₂ : ℕ) (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    nuclearSeminorm p₁ p₂ A = Matrix.nuclearNorm A := by
  rfl

lemma continuous_nuclearSeminorm (p₁ p₂ : ℕ) : Continuous (nuclearSeminorm p₁ p₂) := by
  have heq : (nuclearSeminorm p₁ p₂ : Matrix (Fin p₁) (Fin p₂) ℝ → ℝ) = Matrix.nuclearNorm :=
    funext (nuclearSeminorm_apply p₁ p₂)
  rw [heq]
  exact Matrix.continuous_nuclearNorm (m := Fin p₁) (n := Fin p₂)

/-- Coercivity of `nuclearSeminorm` with respect to the Frobenius norm (`c = 1`). -/
theorem nuclearSeminorm_coercive (p₁ p₂ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix (Fin p₁) (Fin p₂) ℝ, c * ‖A‖ ≤ nuclearSeminorm p₁ p₂ A :=
  ⟨1, one_pos, fun A ↦ by
    rw [one_mul, nuclearSeminorm_apply]; exact Matrix.frobenius_norm_le_nuclearNorm A⟩

/-- The dual norm of the nuclear norm is the Euclidean operator norm. -/
theorem dualNorm_nuclearSeminorm (p₁ p₂ : ℕ) (G : Matrix (Fin p₁) (Fin p₂) ℝ) :
    dualNorm (nuclearSeminorm p₁ p₂) G = ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
  have hle : dualNorm (nuclearSeminorm p₁ p₂) G ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
    refine dualNorm_le_of_forall_le fun X hX ↦ ?_
    rw [frobenius_inner_eq_trace]
    rw [nuclearSeminorm_apply] at hX
    calc (Gᵀ * X).trace ≤ |(Gᵀ * X).trace| := le_abs_self _
      _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm X :=
          abs_trace_transpose_mul_le_clmOpNorm_mul_nuclearNorm G X
      _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * 1 :=
          mul_le_mul_of_nonneg_left hX (norm_nonneg _)
      _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ := mul_one _
  have hbdd : BddAbove {t : ℝ | ∃ X : Matrix (Fin p₁) (Fin p₂) ℝ,
      nuclearSeminorm p₁ p₂ X ≤ 1 ∧ t = ⟪G, X⟫_ℝ} :=
    dualNorm_bddAbove_of_coercive (nuclearSeminorm_coercive p₁ p₂) G
  have hge : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ dualNorm (nuclearSeminorm p₁ p₂) G := by
    refine ContinuousLinearMap.opNorm_le_bound _ (dualNorm_nonneg _ _) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    by_cases hGv : G.toEuclideanLin v = 0
    · rw [LinearMap.coe_toContinuousLinearMap', hGv, norm_zero]
      exact mul_nonneg (dualNorm_nonneg _ _) (norm_nonneg _)
    let u : EuclideanSpace ℝ (Fin p₁) := ‖G.toEuclideanLin v‖⁻¹ • G.toEuclideanLin v
    let v' : EuclideanSpace ℝ (Fin p₂) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hGv)]
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    let X : Matrix (Fin p₁) (Fin p₂) ℝ := Matrix.vecMulVec u.ofLp v'.ofLp
    have hX_nuc : nuclearSeminorm p₁ p₂ X ≤ 1 := by
      rw [nuclearSeminorm_apply, Matrix.nuclearNorm_vecMulVec]
      change ‖u‖ * ‖v'‖ ≤ 1
      rw [hu_norm, hv'_norm, mul_one]
    have hX_inner : ⟪G, X⟫_ℝ = ‖G.toEuclideanLin v‖ / ‖v‖ := by
      rw [frobenius_inner_eq_trace]
      have htr : (Gᵀ * Matrix.vecMulVec u.ofLp v'.ofLp).trace = ⟪u, G.toEuclideanLin v'⟫_ℝ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        have hmul (i : Fin p₁) : (G.toEuclideanLin v') i = ∑ j : Fin p₂, G i j * v' j := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [hmul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [htr, show v' = ‖v‖⁻¹ • v from rfl, map_smul, real_inner_smul_right,
        show u = ‖G.toEuclideanLin v‖⁻¹ • G.toEuclideanLin v from rfl, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hGv, norm_ne_zero_iff.mpr hv]
    have hle_dual := le_dualNorm_of_le_one hbdd hX_nuc
    rw [hX_inner, div_le_iff₀ (norm_pos_iff.mpr hv)] at hle_dual
    exact hle_dual
  exact le_antisymm hle hge

open scoped Matrix.Norms.L2Operator in
private lemma mem_nuclearNormSubdiff_iff_clm {p₁ p₂ : ℕ}
    (A G : Matrix (Fin p₁) (Fin p₂) ℝ) :
    G ∈ Matrix.nuclearNormSubdiff A ↔
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧ (Gᵀ * A).trace = Matrix.nuclearNorm A := by
  rw [Matrix.mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq, l2_opNorm_eq_toEuclideanLin]

/-- Identification of `normSubdiff (nuclearSeminorm p₁ p₂) A` with `Matrix.nuclearNormSubdiff A`. -/
theorem normSubdiff_nuclearSeminorm_eq (p₁ p₂ : ℕ) (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    normSubdiff (nuclearSeminorm p₁ p₂) A = Matrix.nuclearNormSubdiff A := by
  ext G
  rw [mem_normSubdiff_iff, dualNorm_nuclearSeminorm, frobenius_inner_eq_trace,
    nuclearSeminorm_apply, mem_nuclearNormSubdiff_iff_clm]

/-- Squared $L_2$ prediction norm under `stdGaussianMatrix p₁ p₂` equals the squared Frobenius
norm. -/
theorem predNormSq_stdGaussianMatrix {p₁ p₂ : ℕ} (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    predNormSq (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h = ‖h‖ ^ 2 := by
  rw [predNormSq_def]
  simp_rw [frobenius_inner_eq_trace]
  rw [integral_trace_transpose_mul_sq_stdGaussianMatrix, frobenius_norm_sq_eq_trace]

/-- $L_2$ prediction norm under `stdGaussianMatrix p₁ p₂` equals the Frobenius norm. -/
theorem predNorm_stdGaussianMatrix {p₁ p₂ : ℕ} (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    predNorm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h = ‖h‖ := by
  rw [predNorm_def, predNormSq_stdGaussianMatrix, Real.sqrt_sq (norm_nonneg h)]

/-- Standard Gaussian matrices satisfy the small-ball condition with
`δ = (1 - κ ^ 2) ^ 2 / 3` for every `κ ∈ [0, 1]`. -/
theorem hasSmallBall_stdGaussianMatrix (p₁ p₂ : ℕ) {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    HasSmallBall (TauCeti.Probability.stdGaussianMatrix p₁ p₂) κ ((1 - κ ^ 2) ^ 2 / 3) := by
  let B : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by norm_num)
  have hB4 : B ^ 4 = 3 := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hmem : ∀ h : Matrix (Fin p₁) (Fin p₂) ℝ,
      MemLp (fun X ↦ ⟪h, X⟫_ℝ) 4 (TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
    intro h
    simp_rw [frobenius_inner_eq_trace]
    exact memLp_trace_transpose_mul_four_stdGaussianMatrix h
  have hl4 : ∀ h : Matrix (Fin p₁) (Fin p₂) ℝ,
      l4Norm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h ≤
        B * predNorm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h := by
    intro h
    have h4eq : l4Norm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h ^ 4 =
        (B * predNorm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h) ^ 4 := by
      rw [l4Norm_pow_four]
      simp_rw [frobenius_inner_eq_trace]
      rw [integral_trace_transpose_mul_pow_four_stdGaussianMatrix h, mul_pow, hB4,
        show predNorm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h ^ 4 =
          (predNorm (TauCeti.Probability.stdGaussianMatrix p₁ p₂) h ^ 2) ^ 2 by ring,
        predNorm_sq, predNormSq_def]
      simp_rw [frobenius_inner_eq_trace]
    by_contra hlt; push Not at hlt
    have hstrict := pow_lt_pow_left₀ (n := 4) hlt
      (mul_nonneg (zero_le_one.trans hB1) (predNorm_nonneg _ h)) (by norm_num)
    linarith [h4eq, hstrict]
  simpa only [hB4] using hasSmallBall_of_l4_le_l2 hB1 hmem hl4 hκ

end NuclearSeminormSection

/-! ### 2. Step 3: Local Rademacher Fixed-Point Bounds -/
section LocalRademacherNuclear

private lemma norm_matToEuclid_eq {p₁ p₂ : ℕ} (X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖matToEuclid X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_matToEuclid_sq_eq_trace, frobenius_norm_sq_eq_trace]

private lemma continuous_matToEuclid {p₁ p₂ : ℕ} :
    Continuous (matToEuclid (m := p₁) (n := p₂)) := by
  let L : Matrix (Fin p₁) (Fin p₂) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p₁ × Fin p₂) :=
    { toFun := matToEuclid
      map_add' := fun A B ↦ by ext ⟨i, j⟩; simp [matToEuclid_apply]
      map_smul' := fun c A ↦ by ext ⟨i, j⟩; simp [matToEuclid_apply] }
  exact L.continuous_of_finiteDimensional

private lemma integrable_frobenius_norm_stdGaussianMatrix (p₁ p₂ : ℕ) :
    Integrable (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦ ‖G‖)
      (TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  have hmp := measurePreserving_matToEuclid p₁ p₂
  have hstd : Integrable (fun y : EuclideanSpace ℝ (Fin p₁ × Fin p₂) ↦ ‖y‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂))) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂)))).norm
  have hcomp := hmp.integrable_comp_of_integrable hstd
  exact hcomp.congr (.of_forall fun G ↦ norm_matToEuclid_eq G)

private lemma integrable_clmOpNorm_stdGaussianMatrix (p₁ p₂ : ℕ) :
    Integrable (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖)
      (TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  refine (integrable_frobenius_norm_stdGaussianMatrix p₁ p₂).mono'
    continuous_clmOpNorm.aestronglyMeasurable (.of_forall fun G ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun v ↦ ?_
  have h1 : ‖G.toEuclideanLin v‖ ^ 2 ≤ (‖G‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq_eq_trace]
    have htr : (Gᵀ * G).trace = ∑ i : Fin p₁, ∑ j : Fin p₂, G i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [htr, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p₂))
      (fun j ↦ G i j) (fun j ↦ v j)
    have hcs_abs : |∑ j : Fin p₂, G i j * v j| ≤
        Real.sqrt (∑ j : Fin p₂, G i j ^ 2) * Real.sqrt (∑ j : Fin p₂, v j ^ 2) := by
      rw [abs_le]
      refine ⟨?_, hcs⟩
      have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p₂))
        (fun j ↦ -G i j) (fun j ↦ v j)
      simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hcs2
      linarith
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs_abs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hpow
    exact hpow
  exact le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg G) (norm_nonneg v))

private lemma continuous_sSup_inner_mat {p₁ p₂ : ℕ} {S : Set (Matrix (Fin p₁) (Fin p₂) ℝ)}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    Continuous (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦ sSup ((fun h ↦ ⟪G, h⟫_ℝ) '' S)) := by
  let e : Matrix (Fin p₁) (Fin p₂) ℝ → EuclideanSpace ℝ (Fin p₁ × Fin p₂) := matToEuclid
  have hS'_ne : (e '' S).Nonempty := hS_ne.image e
  have hS'_bdd : Bornology.IsBounded (e '' S) := by
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : Matrix (Fin p₁) (Fin p₂) ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p₁ × Fin p₂))]
    refine ⟨R, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hh' : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖matToEuclid h‖ ≤ R
    rwa [norm_matToEuclid_eq]
  have hcomp := (continuous_sSup_inner hS'_ne hS'_bdd).comp
    (continuous_matToEuclid (p₁ := p₁) (p₂ := p₂))
  refine hcomp.congr fun G ↦ ?_
  simp only [Function.comp_apply]
  congr 1; ext t; simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by rw [frobenius_inner_eq_trace, ← inner_matToEuclid_eq_trace]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨e h, ⟨h, hh, rfl⟩, by rw [frobenius_inner_eq_trace, ← inner_matToEuclid_eq_trace]⟩

private lemma localRadSet_nuclear_isBounded {p₁ p₂ : ℕ} (s : ℝ) :
    Bornology.IsBounded
      (localRadSet (nuclearSeminorm p₁ p₂) (TauCeti.Probability.stdGaussianMatrix p₁ p₂) s) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin p₁) (Fin p₂) ℝ)]
  refine ⟨1, fun h hh ↦ ?_⟩
  rw [mem_localRadSet_iff, nuclearSeminorm_apply] at hh
  simpa [Metric.mem_closedBall, dist_zero_right] using
    (Matrix.frobenius_norm_le_nuclearNorm h).trans hh.1

/-- `Matrix (Fin p₁) (Fin p₂) ℝ` is second-countable (finite-dimensional over `ℝ`). -/
lemma secondCountable_matrix_fin (p₁ p₂ : ℕ) :
    SecondCountableTopology (Matrix (Fin p₁) (Fin p₂) ℝ) := by
  change SecondCountableTopology (Fin p₁ → Fin p₂ → ℝ)
  infer_instance

/-- Integrability of the Rademacher supremum for the nuclear norm under i.i.d. standard Gaussian
matrices. -/
theorem integrable_rademacher_nuclear {n p₁ p₂ : ℕ} (s : ℝ) (hs : 0 < s) :
    Integrable (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ) ''
          localRadSet (nuclearSeminorm p₁ p₂) (TauCeti.Probability.stdGaussianMatrix p₁ p₂) s))
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  have : SecondCountableTopology (Matrix (Fin p₁) (Fin p₂) ℝ) := secondCountable_matrix_fin p₁ p₂
  have : BorelSpace (Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) := Pi.borelSpace
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let P := Measure.pi fun _ : Fin n ↦ μ
  let S := localRadSet (nuclearSeminorm p₁ p₂) μ s
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hs.le⟩
  have hS_bdd : Bornology.IsBounded S := localRadSet_nuclear_isBounded s
  have hterm (ε : Fin n → ℤˣ) : Integrable (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ) '' S)) P := by
    have hcont : Continuous (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ) '' S)) := by
      have hsum_cont : Continuous (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) • X i) := by
        fun_prop
      refine ((continuous_sSup_inner_mat hS_ne hS_bdd).comp hsum_cont).congr fun X ↦ ?_
      simp only [Function.comp_apply]; congr 1; ext t; simp only [mem_image]
      have hinner_eq (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
          ⟪∑ i : Fin n, ((ε i : ℤ) : ℝ) • X i, h⟫_ℝ =
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simpa using Matrix.frobenius_inner_smul_left ((ε i : ℤ) : ℝ) (X i) h
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, (hinner_eq h).symm⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, hinner_eq h⟩
    have hdom_int : Integrable (fun X : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ ↦
        ∑ i : Fin n, ‖X i‖) P := by
      refine integrable_finsetSum _ fun i _ ↦ ?_
      exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
        (integrable_frobenius_norm_stdGaussianMatrix p₁ p₂)
    refine hdom_int.mono' hcont.aestronglyMeasurable (.of_forall fun X ↦ ?_)
    have hbdd_X : BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ) '' S) := by
      refine ⟨∑ i : Fin n, ‖X i‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      rw [mem_localRadSet_iff, nuclearSeminorm_apply] at hh
      have hh_norm : ‖h‖ ≤ 1 := (Matrix.frobenius_norm_le_nuclearNorm h).trans hh.1
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |((ε i : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
      calc ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ
          ≤ |((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ| := le_abs_self _
        _ = |⟪X i, h⟫_ℝ| := by rw [abs_mul, habs, one_mul]
        _ ≤ ‖X i‖ * ‖h‖ := abs_real_inner_le_norm (X i) h
        _ ≤ ‖X i‖ * 1 := mul_le_mul_of_nonneg_left hh_norm (norm_nonneg _)
        _ = ‖X i‖ := mul_one _
    have hnn : 0 ≤ sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ) '' S) :=
      le_csSup hbdd_X ⟨0, zero_mem_localRadSet hs.le, by simp⟩
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [mem_localRadSet_iff, nuclearSeminorm_apply] at hh
    have hh_norm : ‖h‖ ≤ 1 := (Matrix.frobenius_norm_le_nuclearNorm h).trans hh.1
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |((ε i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
    calc ((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ
        ≤ |((ε i : ℤ) : ℝ) * ⟪X i, h⟫_ℝ| := le_abs_self _
      _ = |⟪X i, h⟫_ℝ| := by rw [abs_mul, habs, one_mul]
      _ ≤ ‖X i‖ * ‖h‖ := abs_real_inner_le_norm (X i) h
      _ ≤ ‖X i‖ * 1 := mul_le_mul_of_nonneg_left hh_norm (norm_nonneg _)
      _ = ‖X i‖ := mul_one _
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun ε _ ↦ hterm ε).div_const _

private lemma localRadComplexity_nuclear_le {n p₁ p₂ : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    localRadComplexity (nuclearSeminorm p₁ p₂) (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n r ≤
      Real.sqrt n * (Real.sqrt p₁ + Real.sqrt p₂) := by
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  let S := localRadSet N μ r
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hr.le⟩
  have hS_bdd : Bornology.IsBounded S := localRadSet_nuclear_isBounded r
  have hsym := integral_expect_rademacher_sup_stdGaussianMatrix (n := n) (p₁ := p₁) (p₂ := p₂)
    hn hS_ne hS_bdd
  have htr_comm (X h : Matrix (Fin p₁) (Fin p₂) ℝ) : ⟪X, h⟫_ℝ = (hᵀ * X).trace := by
    rw [real_inner_comm, frobenius_inner_eq_trace]
  rw [localRadComplexity_def]
  simp_rw [htr_comm]
  rw [hsym]
  have hpt_h (G h : Matrix (Fin p₁) (Fin p₂) ℝ) (hh : h ∈ S) :
      (hᵀ * G).trace ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [mem_localRadSet_iff, nuclearSeminorm_apply] at hh
    rw [← frobenius_inner_eq_trace, real_inner_comm, frobenius_inner_eq_trace]
    calc (Gᵀ * h).trace ≤ |(Gᵀ * h).trace| := le_abs_self _
      _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm h :=
          abs_trace_transpose_mul_le_clmOpNorm_mul_nuclearNorm G h
      _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * 1 :=
          mul_le_mul_of_nonneg_left hh.1 (norm_nonneg _)
      _ = ‖G.toEuclideanLin.toContinuousLinearMap‖ := mul_one _
  have hpt : ∀ G : Matrix (Fin p₁) (Fin p₂) ℝ,
      sSup ((fun h ↦ (hᵀ * G).trace) '' S) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ :=
    fun G ↦ csSup_le (hS_ne.image _) fun _ ⟨h, hh, ht⟩ ↦ ht ▸ hpt_h G h hh
  have hint_sup : Integrable (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦
      sSup ((fun h ↦ (hᵀ * G).trace) '' S)) μ := by
    have hcont : Continuous (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦
        sSup ((fun h ↦ (hᵀ * G).trace) '' S)) := by
      refine (continuous_sSup_inner_mat hS_ne hS_bdd).congr fun G ↦ ?_
      congr 1; ext t; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, (htr_comm G h).symm⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, htr_comm G h⟩
    refine (integrable_clmOpNorm_stdGaussianMatrix p₁ p₂).mono' hcont.aestronglyMeasurable
      (.of_forall fun G ↦ ?_)
    have hbdd_G : BddAbove ((fun h ↦ (hᵀ * G).trace) '' S) :=
      ⟨‖G.toEuclideanLin.toContinuousLinearMap‖, fun _ ⟨h, hh, ht⟩ ↦ ht ▸ hpt_h G h hh⟩
    have hnn : 0 ≤ sSup ((fun h ↦ (hᵀ * G).trace) '' S) :=
      le_csSup hbdd_G ⟨0, zero_mem_localRadSet hr.le, by simp⟩
    rw [Real.norm_of_nonneg hnn]
    exact hpt G
  have hmono : ∫ G, sSup ((fun h ↦ (hᵀ * G).trace) '' S) ∂μ ≤
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂μ :=
    integral_mono hint_sup (integrable_clmOpNorm_stdGaussianMatrix p₁ p₂) hpt
  exact mul_le_mul_of_nonneg_left (hmono.trans (integral_opNorm_stdGaussianMatrix_le p₁ p₂))
    (Real.sqrt_nonneg n)

/-- Nonemptiness of the feasible set defining `localRadFixedPoint` for the nuclear norm. -/
theorem localRadFixedPoint_nonempty_nuclear {n p₁ p₂ : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    ({r : ℝ | 0 < r ∧
      localRadComplexity (nuclearSeminorm p₁ p₂)
        (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n r ≤ γ * (n : ℝ) * r}).Nonempty := by
  let B : ℝ := Real.sqrt n * (Real.sqrt p₁ + Real.sqrt p₂) + 1
  have hB_pos : 0 < B := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r₀ : ℝ := B / (γ * (n : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos hB_pos (mul_pos hγ hn_pos)
  refine ⟨r₀, hr₀_pos, ?_⟩
  have h1 := localRadComplexity_nuclear_le (p₁ := p₁) (p₂ := p₂) hn hr₀_pos
  have h2 : γ * (n : ℝ) * r₀ = B := by dsimp [r₀]; field_simp [hγ.ne', hn_pos.ne']
  linarith

/-- **Step 3 upper bound** (`L1Interpolation.tex`, line 1071):
`r*(γ) ≤ (2 / γ) * √(max p₁ p₂ / n)`. -/
theorem localRadFixedPoint_nuclear_le {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    {γ : ℝ} (hγ : 0 < γ) :
    localRadFixedPoint (nuclearSeminorm p₁ p₂)
      (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n γ ≤
      (2 / γ) * Real.sqrt ((max p₁ p₂ : ℕ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmax_pos : (0 : ℝ) < ((max p₁ p₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hp₁ (le_max_left p₁ p₂))
  let r₀ : ℝ := (2 / γ) * Real.sqrt (((max p₁ p₂ : ℕ) : ℝ) / (n : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  refine localRadFixedPoint_le_of_le hr₀_pos ?_
  have hcomp := localRadComplexity_nuclear_le (p₁ := p₁) (p₂ := p₂) hn hr₀_pos
  have hsum_le : Real.sqrt p₁ + Real.sqrt p₂ ≤ 2 * Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) := by
    have h1 : Real.sqrt p₁ ≤ Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast le_max_left p₁ p₂)
    have h2 : Real.sqrt p₂ ≤ Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast le_max_right p₁ p₂)
    linarith
  have hrhs : γ * (n : ℝ) * r₀ = Real.sqrt n * (2 * Real.sqrt ((max p₁ p₂ : ℕ) : ℝ)) := by
    dsimp [r₀]
    rw [Real.sqrt_div hmax_pos.le]
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
      rw [div_eq_iff hsn_ne, Real.mul_self_sqrt hn_pos.le]
    calc γ * (n : ℝ) * (2 / γ * (Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) / Real.sqrt n))
        = 2 * ((n : ℝ) / Real.sqrt n) * Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) := by
          field_simp [hγ.ne', hsn_ne]
      _ = 2 * Real.sqrt n * Real.sqrt ((max p₁ p₂ : ℕ) : ℝ) := by rw [hdiv]
      _ = Real.sqrt n * (2 * Real.sqrt ((max p₁ p₂ : ℕ) : ℝ)) := by ring
  exact hcomp.trans ((mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg n)).trans_eq hrhs.symm)

private lemma integral_norm_stdGaussian_ge_of_ge16 {d : ℕ} (hd : 16 ≤ d) :
    Real.sqrt ((d : ℝ) / 2) / 2 ≤
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let A : Set (EuclideanSpace ℝ (Fin d)) := {g | (d : ℝ) / 2 < ‖g‖ ^ 2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
  have hchi := measureReal_chiSquared_le_sub_le (d := d) (by omega)
    (t := (d : ℝ) / 16) (by positivity)
  have hval : (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * ((d : ℝ) / 16)) = (d : ℝ) / 2 := by
    have h1 : (d : ℝ) * ((d : ℝ) / 16) = ((d : ℝ) / 4) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]; ring
  rw [hval, ← neg_div] at hchi
  have hcompl_eq : Aᶜ = {g : EuclideanSpace ℝ (Fin d) | ‖g‖ ^ 2 ≤ (d : ℝ) / 2} := by
    ext g; simp [A]
  have hA_prob : 1 - Real.exp (-(d : ℝ) / 16) ≤ μ.real A := by
    have h1 : μ.real Aᶜ = 1 - μ.real A := by rw [measureReal_compl hA_meas, probReal_univ]
    rw [hcompl_eq] at h1
    linarith
  have hexp_le : Real.exp (-(d : ℝ) / 16) ≤ 1 / 2 := by
    have hd16 : -(d : ℝ) / 16 ≤ -1 := by
      have : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    exact (Real.exp_le_exp.mpr hd16).trans hinv
  have hA_half : 1 / 2 ≤ μ.real A := by linarith
  have hpt : ∀ g : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ ↦ Real.sqrt ((d : ℝ) / 2)) g ≤ ‖g‖ := by
    intro g
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg]
      have hg' : (d : ℝ) / 2 < ‖g‖ ^ 2 := hg
      rw [← Real.sqrt_sq (norm_nonneg g)]
      exact Real.sqrt_le_sqrt hg'.le
    · rw [Set.indicator_of_notMem hg]; exact norm_nonneg g
  have hint_ind : Integrable (A.indicator fun _ : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt ((d : ℝ) / 2)) μ :=
    (integrable_const _).indicator hA_meas
  have hmono := integral_mono hint_ind (IsGaussian.integrable_id (μ := μ)).norm hpt
  rw [integral_indicator_const _ hA_meas, smul_eq_mul] at hmono
  calc Real.sqrt ((d : ℝ) / 2) / 2
      = (1 / 2) * Real.sqrt ((d : ℝ) / 2) := by ring
    _ ≤ μ.real A * Real.sqrt ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hA_half (Real.sqrt_nonneg _)
    _ ≤ ∫ g, ‖g‖ ∂μ := hmono

private lemma integral_frobenius_norm_stdGaussianMatrix_ge {p₁ p₂ : ℕ} (h16 : 16 ≤ p₁ * p₂) :
    Real.sqrt ((p₁ * p₂ : ℕ) / 2) / 2 ≤
      ∫ G : Matrix (Fin p₁) (Fin p₂) ℝ, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) := by
  have hmp1 := measurePreserving_matToEuclid p₁ p₂
  let e : Fin p₁ × Fin p₂ ≃ Fin (p₁ * p₂) := finProdFinEquiv
  let φ : EuclideanSpace ℝ (Fin p₁ × Fin p₂) → EuclideanSpace ℝ (Fin (p₁ * p₂)) :=
    fun y ↦ WithLp.toLp 2 fun k ↦ y (e.symm k)
  have hmp2 : MeasurePreserving φ (stdGaussian (EuclideanSpace ℝ (Fin p₁ × Fin p₂)))
      (stdGaussian (EuclideanSpace ℝ (Fin (p₁ * p₂)))) := by
    have hmeas : Measurable φ := by
      let L : EuclideanSpace ℝ (Fin p₁ × Fin p₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p₁ * p₂)) :=
        { toFun := φ
          map_add' := fun a b ↦ by ext k; rfl
          map_smul' := fun c a ↦ by ext k; rfl }
      exact L.continuous_of_finiteDimensional.measurable
    refine ⟨hmeas, ?_⟩
    rw [← multivariateGaussian_zero_one, ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_comp_multivariateGaussian 0 Matrix.PosSemidef.one e.symm]
    have h0 : WithLp.toLp 2 (fun k : Fin (p₁ * p₂) ↦
        (0 : EuclideanSpace ℝ (Fin p₁ × Fin p₂)) (e.symm k)) = 0 := by ext k; rfl
    have h1 : (1 : Matrix (Fin p₁ × Fin p₂) (Fin p₁ × Fin p₂) ℝ).submatrix e.symm e.symm = 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [h0, h1]
  have hnorm_eq : ∀ G : Matrix (Fin p₁) (Fin p₂) ℝ, ‖φ (matToEuclid G)‖ = ‖G‖ := by
    intro G
    rw [← norm_matToEuclid_eq G]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq (φ (matToEuclid G)), EuclideanSpace.norm_sq_eq (matToEuclid G)]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
  have hmp := hmp2.comp hmp1
  have hint_eq : ∫ G, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) =
      ∫ y : EuclideanSpace ℝ (Fin (p₁ * p₂)), ‖y‖
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (p₁ * p₂)))) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable continuous_norm.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun G ↦ (hnorm_eq G).symm)
  rw [hint_eq]
  exact integral_norm_stdGaussian_ge_of_ge16 h16

/-- Lower bound `1 / √(min p₁ p₂) ≤ r*(γ)` for the nuclear-norm local Rademacher fixed point when
`p₁ * p₂` is large enough relative to `n` and `γ`. -/
theorem inv_sqrt_min_le_localRadFixedPoint_nuclear {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) {γ : ℝ} (hγ : 0 < γ) (h16 : 16 ≤ p₁ * p₂)
    (hγp : γ * Real.sqrt n < Real.sqrt (((p₁ * p₂ : ℕ) : ℝ) / 2) / 2) :
    1 / Real.sqrt ((min p₁ p₂ : ℕ) : ℝ) ≤
      localRadFixedPoint (nuclearSeminorm p₁ p₂)
        (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n γ := by
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  have hne := localRadFixedPoint_nonempty_nuclear (p₁ := p₁) (p₂ := p₂) hn hγ
  refine le_localRadFixedPoint_of_forall_lt hne fun r hr_pos hr_lt ↦ ?_
  let S := localRadSet N μ r
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hr_pos.le⟩
  have hS_bdd : Bornology.IsBounded S := localRadSet_nuclear_isBounded r
  have hsym := integral_expect_rademacher_sup_stdGaussianMatrix (n := n) (p₁ := p₁) (p₂ := p₂)
    hn hS_ne hS_bdd
  have htr_comm (X h : Matrix (Fin p₁) (Fin p₂) ℝ) : ⟪X, h⟫_ℝ = (hᵀ * X).trace := by
    rw [real_inner_comm, frobenius_inner_eq_trace]
  rw [localRadComplexity_def]
  simp_rw [htr_comm]
  rw [hsym]
  have hmin_pos : (0 : ℝ) < ((min p₁ p₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min hp₁ hp₂)
  have hpt_le (G h : Matrix (Fin p₁) (Fin p₂) ℝ) (hh : h ∈ S) : (hᵀ * G).trace ≤ ‖G‖ := by
    rw [mem_localRadSet_iff, nuclearSeminorm_apply] at hh
    rw [← frobenius_inner_eq_trace]
    calc ⟪h, G⟫_ℝ ≤ ‖h‖ * ‖G‖ := real_inner_le_norm h G
      _ ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right
          ((Matrix.frobenius_norm_le_nuclearNorm h).trans hh.1) (norm_nonneg G)
      _ = ‖G‖ := one_mul _
  have hpt : ∀ G : Matrix (Fin p₁) (Fin p₂) ℝ,
      r * ‖G‖ ≤ sSup ((fun h ↦ (hᵀ * G).trace) '' S) := by
    intro G
    have hbdd_G : BddAbove ((fun h ↦ (hᵀ * G).trace) '' S) :=
      ⟨‖G‖, fun _ ⟨h, hh, ht⟩ ↦ ht ▸ hpt_le G h hh⟩
    rcases eq_or_lt_of_le (norm_nonneg G) with hG0 | hG_pos
    · rw [← hG0, mul_zero]
      exact le_csSup hbdd_G ⟨0, zero_mem_localRadSet hr_pos.le, by simp⟩
    · let h : Matrix (Fin p₁) (Fin p₂) ℝ := (r / ‖G‖) • G
      have hh_norm : ‖h‖ = r := by
        simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hG_pos)]
        field_simp [hG_pos.ne']
      have hh_mem : h ∈ S := by
        refine (mem_localRadSet_iff N μ r h).mpr ⟨?_, ?_⟩
        · rw [nuclearSeminorm_apply]
          have hrk : (h.rank : ℝ) ≤ ((min p₁ p₂ : ℕ) : ℝ) := by
            have hle : h.rank ≤ min p₁ p₂ :=
              le_min (by simpa using h.rank_le_card_height) (by simpa using h.rank_le_card_width)
            exact_mod_cast hle
          calc Matrix.nuclearNorm h
              ≤ Real.sqrt (h.rank : ℝ) * ‖h‖ := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius h
            _ ≤ Real.sqrt ((min p₁ p₂ : ℕ) : ℝ) * r := by
                rw [hh_norm]
                exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrk) hr_pos.le
            _ ≤ Real.sqrt ((min p₁ p₂ : ℕ) : ℝ) * (1 / Real.sqrt ((min p₁ p₂ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hr_lt.le (Real.sqrt_nonneg _)
            _ = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr hmin_pos).ne'
        · rw [predNorm_stdGaussianMatrix, hh_norm]
      have hh_val : (hᵀ * G).trace = r * ‖G‖ := by
        rw [← frobenius_inner_eq_trace]
        change ⟪(r / ‖G‖) • G, G⟫_ℝ = r * ‖G‖
        rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq]
        field_simp [hG_pos.ne']
      rw [← hh_val]
      exact le_csSup hbdd_G ⟨h, hh_mem, rfl⟩
  have hint_sup : Integrable (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦
      sSup ((fun h ↦ (hᵀ * G).trace) '' S)) μ := by
    have hcont : Continuous (fun G : Matrix (Fin p₁) (Fin p₂) ℝ ↦
        sSup ((fun h ↦ (hᵀ * G).trace) '' S)) := by
      refine (continuous_sSup_inner_mat hS_ne hS_bdd).congr fun G ↦ ?_
      congr 1; ext t; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, (htr_comm G h).symm⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, htr_comm G h⟩
    refine (integrable_frobenius_norm_stdGaussianMatrix p₁ p₂).mono' hcont.aestronglyMeasurable
      (.of_forall fun G ↦ ?_)
    have hbdd_G : BddAbove ((fun h ↦ (hᵀ * G).trace) '' S) :=
      ⟨‖G‖, fun _ ⟨h, hh, ht⟩ ↦ ht ▸ hpt_le G h hh⟩
    have hnn : 0 ≤ sSup ((fun h ↦ (hᵀ * G).trace) '' S) :=
      le_csSup hbdd_G ⟨0, zero_mem_localRadSet hr_pos.le, by simp⟩
    rw [Real.norm_of_nonneg hnn]
    exact csSup_le (hS_ne.image _) fun _ ⟨h, hh, ht⟩ ↦ ht ▸ hpt_le G h hh
  have hmono := integral_mono ((integrable_frobenius_norm_stdGaussianMatrix p₁ p₂).const_mul r)
    hint_sup hpt
  rw [integral_const_mul] at hmono
  have hE_ge := integral_frobenius_norm_stdGaussianMatrix_ge h16
  have hstrict : γ * (n : ℝ) * r < Real.sqrt n * (r * ∫ G, ‖G‖ ∂μ) := by
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h1 : γ * Real.sqrt n < ∫ G, ‖G‖ ∂μ := lt_of_lt_of_le hγp hE_ge
    have h2 : (γ * Real.sqrt n) * (Real.sqrt n * r) < (∫ G, ‖G‖ ∂μ) * (Real.sqrt n * r) :=
      mul_lt_mul_of_pos_right h1 (mul_pos hsn_pos hr_pos)
    have hlhs : (γ * Real.sqrt n) * (Real.sqrt n * r) = γ * (n : ℝ) * r := by
      rw [mul_assoc, ← mul_assoc (Real.sqrt n), Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
    have hrhs : (∫ G, ‖G‖ ∂μ) * (Real.sqrt n * r) = Real.sqrt n * (r * ∫ G, ‖G‖ ∂μ) := by ring
    linarith
  exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg n))

/-- Positivity of the nuclear-norm local Rademacher fixed point when `p₁ * p₂` is large enough
relative to `n` and `γ`. -/
theorem localRadFixedPoint_nuclear_pos {n p₁ p₂ : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {γ : ℝ} (hγ : 0 < γ) (h16 : 16 ≤ p₁ * p₂)
    (hγp : γ * Real.sqrt n < Real.sqrt (((p₁ * p₂ : ℕ) : ℝ) / 2) / 2) :
    0 < localRadFixedPoint (nuclearSeminorm p₁ p₂)
      (TauCeti.Probability.stdGaussianMatrix p₁ p₂) n γ :=
  lt_of_lt_of_le
    (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_min hp₁ hp₂))))
    (inv_sqrt_min_le_localRadFixedPoint_nuclear hn hp₁ hp₂ hγ h16 hγp)

end LocalRademacherNuclear

/-! ### 3. Step 5: Subdifferential Lower and Upper Bounds -/
section SubdifferentialNuclear

private lemma frobenius_norm_mul_left_le_of_proj {p₁ p₂ r : ℕ} {U : Matrix (Fin p₁) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖U * Uᵀ * h‖ ≤ ‖h‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg h)
  let P : Matrix (Fin p₁) (Fin p₁) ℝ := U * Uᵀ
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP2 : P * P = P := by
    calc P * P = U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
  have horth : ⟪P * h, (1 - P) * h⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace, Matrix.transpose_mul, hPt, Matrix.mul_assoc,
      ← Matrix.mul_assoc P (1 - P), Matrix.mul_sub, Matrix.mul_one, hP2, sub_self,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  have hsum : P * h + (1 - P) * h = h := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hpyth : ‖h‖ ^ 2 = ‖P * h‖ ^ 2 + ‖(1 - P) * h‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [sq_nonneg ‖(1 - P) * h‖]

private lemma frobenius_norm_mul_right_le_of_proj {p₁ p₂ r : ℕ} {V : Matrix (Fin p₂) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖h * (V * Vᵀ)‖ ≤ ‖h‖ := by
  have hnorm_t (A : Matrix (Fin p₁) (Fin p₂) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have h1 := frobenius_norm_mul_left_le_of_proj hV hᵀ
  have h2 : V * Vᵀ * hᵀ = (h * (V * Vᵀ))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h2, hnorm_t, hnorm_t] at h1
  exact h1

private lemma frobenius_norm_one_sub_mul_left_le_of_proj {p₁ p₂ r : ℕ}
    {U : Matrix (Fin p₁) (Fin r) ℝ} (hU : Uᵀ * U = 1) (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ‖(1 - U * Uᵀ) * h‖ ≤ ‖h‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg h)
  let P : Matrix (Fin p₁) (Fin p₁) ℝ := U * Uᵀ
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP2 : P * P = P := by
    calc P * P = U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
  have horth : ⟪P * h, (1 - P) * h⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace, Matrix.transpose_mul, hPt, Matrix.mul_assoc,
      ← Matrix.mul_assoc P (1 - P), Matrix.mul_sub, Matrix.mul_one, hP2, sub_self,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  have hsum : P * h + (1 - P) * h = h := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hpyth : ‖h‖ ^ 2 = ‖P * h‖ ^ 2 + ‖(1 - P) * h‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [sq_nonneg ‖P * h‖]

private lemma clmOpNorm_proj_compl_le_one {p r : ℕ} {U : Matrix (Fin p) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) :
    ‖((1 : Matrix (Fin p) (Fin p) ℝ) - U * Uᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  let P : Matrix (Fin p) (Fin p) ℝ := U * Uᵀ
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP2 : P * P = P := by
    calc P * P = U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
  let x₁ : EuclideanSpace ℝ (Fin p) := P.toEuclideanLin x
  let x₂ : EuclideanSpace ℝ (Fin p) := ((1 : Matrix (Fin p) (Fin p) ℝ) - P).toEuclideanLin x
  have hsum : x₁ + x₂ = x := by
    dsimp [x₁, x₂]
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel,
      show (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
      LinearMap.id_apply]
  have horth : ⟪x₁, x₂⟫_ℝ = 0 := by
    dsimp [x₁, x₂]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hPt, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul (q := 2) (r := 2), Matrix.mul_sub, Matrix.mul_one, hP2, sub_self,
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]; ring
  change ‖x₂‖ ^ 2 ≤ ‖x‖ ^ 2
  nlinarith [sq_nonneg ‖x₁‖]

private lemma clmOpNorm_mul_le {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x ↦ ?_
  have hcomp : (A * B).toEuclideanLin.toContinuousLinearMap x =
      A.toEuclideanLin.toContinuousLinearMap (B.toEuclideanLin.toContinuousLinearMap x) := by
    simp [Matrix.toEuclideanLin]
  rw [hcomp]
  calc ‖A.toEuclideanLin.toContinuousLinearMap (B.toEuclideanLin.toContinuousLinearMap x)‖
      ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖B.toEuclideanLin.toContinuousLinearMap x‖ :=
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (B.toEuclideanLin.toContinuousLinearMap.le_opNorm x)
          (norm_nonneg _)
    _ = (‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖B.toEuclideanLin.toContinuousLinearMap‖) * ‖x‖ := by ring

open scoped Matrix.Norms.L2Operator in
private lemma exists_polar_factor_clm {p₁ p₂ : ℕ} (X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ∃ G : Matrix (Fin p₁) (Fin p₂) ℝ,
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧ (Gᵀ * X).trace = Matrix.nuclearNorm X := by
  obtain ⟨G, hG, htr⟩ := Matrix.exists_polar_factor_trace_eq X
  exact ⟨G, by rwa [← l2_opNorm_eq_toEuclideanLin], htr⟩

open scoped Matrix.Norms.L2Operator in
private lemma clmOpNorm_mul_transpose_le_one {p₁ p₂ r : ℕ}
    {U : Matrix (Fin p₁) (Fin r) ℝ} {V : Matrix (Fin p₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖(U * Vᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [← l2_opNorm_eq_toEuclideanLin]
  exact Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hU hV

open scoped Matrix.Norms.L2Operator in
private lemma mem_nuclearNormSubdiff_of_witness_clm {p₁ p₂ r : ℕ}
    {U : Matrix (Fin p₁) (Fin r) ℝ} {V : Matrix (Fin p₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    {X W : Matrix (Fin p₁) (Fin p₂) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 < σ i) (hX : X = U * Matrix.diagonal σ * Vᵀ)
    (hUW : Uᵀ * W = 0) (hWV : W * V = 0) (hW : ‖W.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    U * Vᵀ + W ∈ Matrix.nuclearNormSubdiff X := by
  refine (Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hX).mpr ⟨W, rfl, hUW, hWV, ?_⟩
  rwa [l2_opNorm_eq_toEuclideanLin]

private lemma exists_subgrad_lecue_mendelson {p₁ p₂ s : ℕ}
    {hStar : Matrix (Fin p₁) (Fin p₂) ℝ} (hrank : hStar.rank ≤ s)
    (h : Matrix (Fin p₁) (Fin p₂) ℝ) :
    ∃ G ∈ Matrix.nuclearNormSubdiff hStar,
      Matrix.nuclearNorm h - 4 * Real.sqrt s * ‖h‖ ≤ (Gᵀ * h).trace := by
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos hStar
  let PU : Matrix (Fin p₁) (Fin p₁) ℝ := U * Uᵀ
  let PV : Matrix (Fin p₂) (Fin p₂) ℝ := V * Vᵀ
  let PUc : Matrix (Fin p₁) (Fin p₁) ℝ := 1 - PU
  let PVc : Matrix (Fin p₂) (Fin p₂) ℝ := 1 - PV
  have hPUt : PUᵀ = PU := by simp [PU, Matrix.transpose_mul]
  have hPVt : PVᵀ = PV := by simp [PV, Matrix.transpose_mul]
  have hPUct : PUcᵀ = PUc := by simp [PUc, Matrix.transpose_sub, hPUt]
  have hPVct : PVcᵀ = PVc := by simp [PVc, Matrix.transpose_sub, hPVt]
  let h₁ : Matrix (Fin p₁) (Fin p₂) ℝ := PU * h
  let h₂ : Matrix (Fin p₁) (Fin p₂) ℝ := PUc * h * PV
  let h₃ : Matrix (Fin p₁) (Fin p₂) ℝ := PUc * h * PVc
  have hdecomp : h = h₁ + h₂ + h₃ := by
    have h23 : h₂ + h₃ = PUc * h := by
      dsimp [h₂, h₃, PVc]
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    rw [add_assoc, h23]
    dsimp [h₁, PUc]
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  obtain ⟨W₀, hW₀_norm, hW₀_tr⟩ := exists_polar_factor_clm h₃
  let W : Matrix (Fin p₁) (Fin p₂) ℝ := PUc * W₀ * PVc
  have hUtPUc : Uᵀ * PUc = 0 := by
    dsimp [PUc, PU]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hUtW : Uᵀ * W = 0 := by
    calc Uᵀ * W = (Uᵀ * PUc) * W₀ * PVc := by simp only [W, Matrix.mul_assoc]
      _ = 0 := by rw [hUtPUc, Matrix.zero_mul, Matrix.zero_mul]
  have hWV : W * V = 0 := by
    have hPVcV : PVc * V = 0 := by
      dsimp [PVc, PV]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    calc W * V = PUc * W₀ * (PVc * V) := by simp only [W, Matrix.mul_assoc]
      _ = 0 := by rw [hPVcV, Matrix.mul_zero]
  have hW_norm : ‖W.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    have hPUc_n : ‖PUc.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := clmOpNorm_proj_compl_le_one hU
    have hPVc_n : ‖PVc.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := clmOpNorm_proj_compl_le_one hV
    calc ‖W.toEuclideanLin.toContinuousLinearMap‖
        ≤ ‖(PUc * W₀).toEuclideanLin.toContinuousLinearMap‖ *
            ‖PVc.toEuclideanLin.toContinuousLinearMap‖ := clmOpNorm_mul_le (PUc * W₀) PVc
      _ ≤ (‖PUc.toEuclideanLin.toContinuousLinearMap‖ *
            ‖W₀.toEuclideanLin.toContinuousLinearMap‖) *
            ‖PVc.toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_right (clmOpNorm_mul_le PUc W₀) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by ring
  let G : Matrix (Fin p₁) (Fin p₂) ℝ := U * Vᵀ + W
  have hG_mem : G ∈ Matrix.nuclearNormSubdiff hStar :=
    mem_nuclearNormSubdiff_of_witness_clm hU hV hσ hSVD hUtW hWV hW_norm
  refine ⟨G, hG_mem, ?_⟩
  have hWh : (Wᵀ * h).trace = Matrix.nuclearNorm h₃ := by
    have htr_eq : (Wᵀ * h).trace = (W₀ᵀ * h₃).trace := by
      calc (Wᵀ * h).trace
          = (PVc * (W₀ᵀ * PUc * h)).trace := by
              simp only [W, Matrix.transpose_mul, hPUct, hPVct, Matrix.mul_assoc]
        _ = (W₀ᵀ * PUc * h * PVc).trace := Matrix.trace_mul_comm PVc (W₀ᵀ * PUc * h)
        _ = (W₀ᵀ * h₃).trace := by simp only [h₃, Matrix.mul_assoc]
    rw [htr_eq, hW₀_tr]
  have hUVh₃ : ((U * Vᵀ)ᵀ * h₃).trace = 0 := by
    calc ((U * Vᵀ)ᵀ * h₃).trace
        = (V * (Uᵀ * PUc) * h * PVc).trace := by
            simp only [h₃, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hUtPUc, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have hUV_norm : ‖(U * Vᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    clmOpNorm_mul_transpose_le_one hU hV
  have hUV_h12 : -((U * Vᵀ)ᵀ * (h₁ + h₂)).trace ≤
      Matrix.nuclearNorm h₁ + Matrix.nuclearNorm h₂ := by
    have h1 := abs_trace_transpose_mul_le_clmOpNorm_mul_nuclearNorm (U * Vᵀ) (h₁ + h₂)
    have h2 : |((U * Vᵀ)ᵀ * (h₁ + h₂)).trace| ≤ Matrix.nuclearNorm (h₁ + h₂) :=
      h1.trans (mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg _) hUV_norm)
    exact ((neg_le_abs _).trans h2).trans (Matrix.nuclearNorm_add_le h₁ h₂)
  have htri_h : Matrix.nuclearNorm h ≤
      Matrix.nuclearNorm h₁ + Matrix.nuclearNorm h₂ + Matrix.nuclearNorm h₃ := by
    have h12 := Matrix.nuclearNorm_add_le h₁ h₂
    have h123 := Matrix.nuclearNorm_add_le (h₁ + h₂) h₃
    rw [← hdecomp] at h123
    linarith
  have hr1 : h₁.rank ≤ s := by
    have h1 : h₁.rank ≤ U.rank := by
      dsimp [h₁, PU]
      rw [Matrix.mul_assoc]
      exact Matrix.rank_mul_le_left U (Uᵀ * h)
    have hU_rk : U.rank ≤ hStar.rank := by simpa using U.rank_le_card_width
    exact h1.trans (hU_rk.trans hrank)
  have hr2 : h₂.rank ≤ s := by
    have h1 : h₂.rank ≤ Vᵀ.rank := by
      dsimp [h₂, PV]
      rw [← Matrix.mul_assoc]
      exact Matrix.rank_mul_le_right (PUc * h * V) Vᵀ
    have hVt_rk : Vᵀ.rank ≤ hStar.rank := by simpa using Vᵀ.rank_le_card_height
    exact h1.trans (hVt_rk.trans hrank)
  have hn1 : Matrix.nuclearNorm h₁ ≤ Real.sqrt s * ‖h‖ := by
    calc Matrix.nuclearNorm h₁
        ≤ Real.sqrt (h₁.rank : ℝ) * ‖h₁‖ := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius h₁
      _ ≤ Real.sqrt s * ‖h‖ :=
          mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hr1))
            (frobenius_norm_mul_left_le_of_proj hU h) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hn2 : Matrix.nuclearNorm h₂ ≤ Real.sqrt s * ‖h‖ := by
    have hf2 : ‖h₂‖ ≤ ‖h‖ :=
      (frobenius_norm_mul_right_le_of_proj hV (PUc * h)).trans
        (frobenius_norm_one_sub_mul_left_le_of_proj hU h)
    calc Matrix.nuclearNorm h₂
        ≤ Real.sqrt (h₂.rank : ℝ) * ‖h₂‖ := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius h₂
      _ ≤ Real.sqrt s * ‖h‖ :=
          mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hr2)) hf2 (norm_nonneg _)
            (Real.sqrt_nonneg _)
  have hGh : (Gᵀ * h).trace = ((U * Vᵀ)ᵀ * (h₁ + h₂)).trace + Matrix.nuclearNorm h₃ := by
    dsimp [G]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, hWh]
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_add, Matrix.trace_add, hUVh₃, add_zero]
  linarith

/-- **Step 5 lower bound** (`L1Interpolation.tex`, line 1085, Lecué–Mendelson Lemma 4.4):
if `rank(hStar) ≤ s`, `0 < p₁`, `0 < p₂`, `r ≥ 1 / √(min p₁ p₂)`, and `4 √s r ≤ 1 / 2`, then
`1 / 2 ≤ subdiffLower (nuclearSeminorm p₁ p₂) (stdGaussianMatrix p₁ p₂) r hStar`. -/
theorem nuclear_subdiffLower_ge_half {p₁ p₂ s : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {r : ℝ}
    (hr_ge : 1 / Real.sqrt ((min p₁ p₂ : ℕ) : ℝ) ≤ r)
    {hStar : Matrix (Fin p₁) (Fin p₂) ℝ} (hrank : hStar.rank ≤ s)
    (hsr : 4 * Real.sqrt s * r ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤
      subdiffLower (nuclearSeminorm p₁ p₂)
        (TauCeti.Probability.stdGaussianMatrix p₁ p₂) r hStar := by
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  have hmin_pos : 0 < min p₁ p₂ := lt_min hp₁ hp₂
  have hne : (subdiffLowerSet N μ r).Nonempty := by
    let k : ℕ := min p₁ p₂
    let H₀ : Matrix (Fin p₁) (Fin p₂) ℝ := Matrix.of fun i j ↦
      if i.1 = j.1 ∧ i.1 < k then (1 / (k : ℝ)) else 0
    have hH₀_nuc : Matrix.nuclearNorm H₀ = 1 := by
      let U : Matrix (Fin p₁) (Fin k) ℝ := Matrix.of fun i l ↦ if i.1 = l.1 then 1 else 0
      let V : Matrix (Fin p₂) (Fin k) ℝ := Matrix.of fun j l ↦ if j.1 = l.1 then 1 else 0
      have hU : Uᵀ * U = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
        have ha : a.1 < p₁ := lt_of_lt_of_le a.2 (min_le_left p₁ p₂)
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · by_cases hab : a = b
          · subst hab; simp
          · have : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
            simp [hab, this]
        · intro i _ hi
          have : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hV : Vᵀ * V = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
        have ha : a.1 < p₂ := lt_of_lt_of_le a.2 (min_le_right p₁ p₂)
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · by_cases hab : a = b
          · subst hab; simp
          · have : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
            simp [hab, this]
        · intro j _ hj
          have : j.1 ≠ a.1 := fun h ↦ hj (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hH₀_eq : H₀ = U * Matrix.diagonal (fun _ : Fin k ↦ (1 / (k : ℝ))) * Vᵀ := by
        ext i j
        have hmul_diag : (U * Matrix.diagonal (fun _ : Fin k ↦ (1 / (k : ℝ))) * Vᵀ) i j =
            ∑ l : Fin k, U i l * (1 / (k : ℝ)) * V j l := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        rw [hmul_diag]
        simp only [H₀, U, V, Matrix.of_apply]
        by_cases hcond : i.1 = j.1 ∧ i.1 < k
        · rw [ite_eq_left hcond, Finset.sum_eq_single ⟨i.1, hcond.2⟩]
          · simp [hcond.1]
          · intro l _ hl
            have hne : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [ite_eq_right hcond]
          symm
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hil : i.1 = l.1
          · have hjl : j.1 ≠ l.1 := fun hj ↦ hcond ⟨hil.trans hj.symm, hil ▸ l.2⟩
            simp [hjl]
          · simp [hil]
      rw [hH₀_eq, Matrix.nuclearNorm_of_svd hU hV (fun _ ↦ by positivity)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_pos.mpr hmin_pos).ne'
    have hH₀_frob : ‖H₀‖ = 1 / Real.sqrt (k : ℝ) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [frobenius_norm_sq_eq_trace, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        H₀, Matrix.of_apply]
      have hsum : ∑ j : Fin p₂, ∑ i : Fin p₁,
          (if i.1 = j.1 ∧ i.1 < k then (1 / (k : ℝ)) else 0) *
            (if i.1 = j.1 ∧ i.1 < k then (1 / (k : ℝ)) else 0) =
          ∑ l : Fin k, (1 / (k : ℝ)) ^ 2 := by
        have hinner (j : Fin p₂) : ∑ i : Fin p₁,
            (if i.1 = j.1 ∧ i.1 < k then (1 / (k : ℝ)) else 0) *
              (if i.1 = j.1 ∧ i.1 < k then (1 / (k : ℝ)) else 0) =
            if j.1 < k then (1 / (k : ℝ)) ^ 2 else 0 := by
          by_cases hjk : j.1 < k
          · rw [ite_eq_left hjk, Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le hjk (min_le_left p₁ p₂)⟩]
            · simp [hjk, sq]
            · intro i _ hi
              have : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hjk]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have : ¬(i.1 = j.1 ∧ i.1 < k) := fun ⟨h1, h2⟩ ↦ hjk (h1 ▸ h2)
            simp [this]
        simp_rw [hinner]
        have hle : k ≤ p₂ := min_le_right p₁ p₂
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)]
          exact Finset.sum_congr rfl fun l _ ↦ by simp [l.2]
        · intro j _ hj
          have hnot : ¬ j.1 < k := fun hlt ↦ hj (Finset.mem_image.mpr
            ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
      rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmin_pos).ne'
      field_simp [hk_ne]
    refine ⟨H₀, (mem_subdiffLowerSet_iff N μ r H₀).mpr ?_⟩
    exact ⟨by rw [predNorm_stdGaussianMatrix, hH₀_frob]; exact hr_ge,
      by rw [nuclearSeminorm_apply]; exact hH₀_nuc⟩
  refine le_subdiffLower_of_forall_exists hne
    (fun g _ ↦ dualNorm_bddAbove_of_coercive (nuclearSeminorm_coercive p₁ p₂) g) ?_
  intro h hh
  rw [mem_subdiffLowerSet_iff, predNorm_stdGaussianMatrix, nuclearSeminorm_apply] at hh
  obtain ⟨G, hG_mem, hG_tr⟩ := exists_subgrad_lecue_mendelson hrank h
  refine ⟨G, by rwa [normSubdiff_nuclearSeminorm_eq], ?_⟩
  rw [frobenius_inner_eq_trace]
  rw [hh.2] at hG_tr
  have h1 : 4 * Real.sqrt s * ‖h‖ ≤ 4 * Real.sqrt s * r :=
    mul_le_mul_of_nonneg_left hh.1 (by positivity)
  linarith

/-- **Step 5 upper bound** (`L1Interpolation.tex`, lines 1089–1097):
if `rank(hStar) ≤ s`, `0 ≤ r`, then
`subdiffUpper (nuclearSeminorm p₁ p₂) (stdGaussianMatrix p₁ p₂) r hStar ≤ √s * r`. -/
theorem nuclear_subdiffUpper_le {p₁ p₂ s : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {hStar : Matrix (Fin p₁) (Fin p₂) ℝ} (hrank : hStar.rank ≤ s) :
    subdiffUpper (nuclearSeminorm p₁ p₂) (TauCeti.Probability.stdGaussianMatrix p₁ p₂) r hStar ≤
      Real.sqrt s * r := by
  let μ := TauCeti.Probability.stdGaussianMatrix p₁ p₂
  let N := nuclearSeminorm p₁ p₂
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos hStar
  let G : Matrix (Fin p₁) (Fin p₂) ℝ := U * Vᵀ
  have hG_mem : G ∈ normSubdiff N hStar := by
    rw [normSubdiff_nuclearSeminorm_eq]
    have h0 : U * Vᵀ + (0 : Matrix (Fin p₁) (Fin p₂) ℝ) ∈ Matrix.nuclearNormSubdiff hStar :=
      mem_nuclearNormSubdiff_of_witness_clm hU hV hσ hSVD
        (Matrix.mul_zero Uᵀ) (Matrix.zero_mul V) (by simp)
    simpa [G] using h0
  refine subdiffUpper_le_of_forall_exists (mul_nonneg (Real.sqrt_nonneg _) hr)
    (fun g _ ↦ dualNorm_bddAbove_of_coercive (nuclearSeminorm_coercive p₁ p₂) g) ?_
  intro h hh
  rw [mem_subdiffUpperSet_iff, predNorm_stdGaussianMatrix] at hh
  refine ⟨G, hG_mem, ?_⟩
  rw [frobenius_inner_eq_trace]
  let PU : Matrix (Fin p₁) (Fin p₁) ℝ := U * Uᵀ
  let PV : Matrix (Fin p₂) (Fin p₂) ℝ := V * Vᵀ
  have hGh_eq : (Gᵀ * h).trace = (Gᵀ * (PU * h * PV)).trace := by
    have h1 : Gᵀ * PU = Gᵀ := by
      dsimp [G, PU]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have h2 : PV * Gᵀ = Gᵀ := by
      dsimp [G, PV]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc V, hV, Matrix.mul_one]
    calc (Gᵀ * h).trace
        = ((Gᵀ * PU) * h).trace := by rw [h1]
      _ = (Gᵀ * (PU * h)).trace := by simp only [Matrix.mul_assoc]
      _ = ((PV * Gᵀ) * (PU * h)).trace := by rw [h2]
      _ = (Gᵀ * (PU * h) * PV).trace := by
          rw [Matrix.mul_assoc PV, Matrix.trace_mul_comm]
      _ = (Gᵀ * (PU * h * PV)).trace := by simp only [Matrix.mul_assoc]
  have hG_op : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [← dualNorm_nuclearSeminorm]
    exact ((mem_normSubdiff_iff N hStar G).mp hG_mem).1
  have hrk : (PU * h * PV).rank ≤ s := by
    have h1 : (PU * h * PV).rank ≤ U.rank := by
      dsimp [PU]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      exact Matrix.rank_mul_le_left U (Uᵀ * (h * PV))
    have hU_rk : U.rank ≤ hStar.rank := by simpa using U.rank_le_card_width
    exact h1.trans (hU_rk.trans hrank)
  have hfrob : ‖PU * h * PV‖ ≤ ‖h‖ :=
    (frobenius_norm_mul_right_le_of_proj hV (PU * h)).trans
      (frobenius_norm_mul_left_le_of_proj hU h)
  calc (Gᵀ * h).trace
      = (Gᵀ * (PU * h * PV)).trace := hGh_eq
    _ ≤ |(Gᵀ * (PU * h * PV)).trace| := le_abs_self _
    _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * Matrix.nuclearNorm (PU * h * PV) :=
        abs_trace_transpose_mul_le_clmOpNorm_mul_nuclearNorm G (PU * h * PV)
    _ ≤ 1 * Matrix.nuclearNorm (PU * h * PV) :=
        mul_le_mul_of_nonneg_right hG_op (Matrix.nuclearNorm_nonneg _)
    _ = Matrix.nuclearNorm (PU * h * PV) := one_mul _
    _ ≤ Real.sqrt ((PU * h * PV).rank : ℝ) * ‖PU * h * PV‖ :=
        Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius (PU * h * PV)
    _ ≤ Real.sqrt s * ‖h‖ :=
        mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hrk)) hfrob (norm_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt s * r := by rw [hh.1]

end SubdifferentialNuclear

end Papers.arxiv_2012_00807
