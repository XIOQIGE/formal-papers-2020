module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_10189.LinearComplexity

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Minimax Codelength Optimality over Bounded-Variance Noise Distributions

This module formalizes the minimax codelength optimality theorem for ridge-LNML codes over the
bounded-variance noise class `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)` from Raaz Dwivedi,
Chandan Singh, Bin Yu, and Martin J. Wainwright, *Revisiting minimum description length complexity
in overparameterized models* (`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.trace_mul_le_of_le_of_posSemidef`,
  `Papers.arxiv_2006_10189.trace_mul_le_of_posSemidef_of_le`: Loewner order monotonicity of the
  trace product against positive semidefinite matrices.
- `Papers.arxiv_2006_10189.log_inv_linearLNMLDensity_eq`,
  `Papers.arxiv_2006_10189.linearLNMLDensity_eq_pdf_covMatrix`,
  `Papers.arxiv_2006_10189.integrable_log_inv_linearLNMLDensity`,
  `Papers.arxiv_2006_10189.expectedLinearCodeLength_eq`: exact codelength identity and
  expectation decomposition under any zero-mean finite-second-moment noise distribution.
- `Papers.arxiv_2006_10189.multivariateGaussian_zero_smul_one_mem_boundedVarNoiseClass`,
  `Papers.arxiv_2006_10189.expectedLinearCodeLength_le_gaussian_of_mem_boundedVarNoiseClass`,
  `Papers.arxiv_2006_10189.expectedLinearCodeLength_gaussian_eq_add_klDiv`,
  `Papers.arxiv_2006_10189.expectedLinearCodeLength_gaussian_diagConj`,
  `Papers.arxiv_2006_10189.isMaxOn_expectedLinearCodeLength_boundedVarNoiseClass`,
  `Papers.arxiv_2006_10189.sSup_expectedLinearCodeLength_boundedVarNoiseClass`: worst-case
  expected codelength attainment by `\mathcal{N}(0, \sigma^2 I_n)` over
  `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)`.
- `Papers.arxiv_2006_10189.sInf_sSup_expectedLinearCodeLength_eq`,
  `Papers.arxiv_2006_10189.isMinOn_worstCaseExpectedLinearCodeLength_opt`,
  `Papers.arxiv_2006_10189.expectedGaussianCodeLength`,
  `Papers.arxiv_2006_10189.isMinOn_worstCaseExpectedGaussianCodeLength_opt`,
  `Papers.arxiv_2006_10189.pracLinearMDLObj_eq_precision_quad`: minimax optimality of
  `\mathbb{Q}_{\Lambda_{\mathrm{opt}}}` over `\mathcal{Q}_{\mathrm{Ridge}}^X(U)` and quadratic
  form identity for the practical `Prac-MDL-COMP` objective.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Appendix A.4 (Eq. `(44)`, Theorem 5 Eq. `(45)`): bounded-variance noise family and minimax
    codelength optimality.
  - Appendix C.5: proof of Theorem 5.
  - Section 5.1 (Eq. `(34)`): practical `Prac-MDL-COMP` objective.

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`). In Appendix C.5
(`main.tex:2716,2755`), the expansion of `\mathbb{E}[\log(1 / q_\Lambda(y))]` omits the constant
normalization term `(n / 2) \log(2 \pi \sigma^2)` arising from the `(2 \pi \sigma^2)^{-n / 2}`
factor in the Gaussian density; because this term depends only on `n` and `\sigma^2` (not on
`\Lambda` or the noise law `P`), the worst-case maximizer `\mathcal{N}(0, \sigma^2 I_n)` and
minimax minimizer `\Lambda_{\mathrm{opt}}` remain unchanged.
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Loewner Order Trace Monotonicity -/

section LoewnerTrace

/-- **Loewner trace monotonicity (left)**: if `B ≤ A` in the Loewner order on real matrices and
`C` is positive semidefinite, then `(B * C).trace ≤ (A * C).trace`. -/
theorem trace_mul_le_of_le_of_posSemidef {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℝ}
    (hBA : B ≤ A) (hC : C.PosSemidef) :
    (B * C).trace ≤ (A * C).trace := by
  have hsub : (A - B).PosSemidef := Matrix.le_iff.mp hBA
  have hnonneg : 0 ≤ ((A - B) * C).trace := hsub.trace_mul_nonneg hC
  rw [Matrix.sub_mul, Matrix.trace_sub] at hnonneg
  linarith

/-- **Loewner trace monotonicity (right)**: if `B ≤ A` in the Loewner order on real matrices and
`C` is positive semidefinite, then `(C * B).trace ≤ (C * A).trace`. -/
theorem trace_mul_le_of_posSemidef_of_le {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.PosSemidef) (hBA : B ≤ A) :
    (C * B).trace ≤ (C * A).trace := by
  rw [Matrix.trace_mul_comm C B, Matrix.trace_mul_comm C A]
  exact trace_mul_le_of_le_of_posSemidef hBA hC

end LoewnerTrace

/-! ### 2. Expected Ridge-LNML Codelength under Arbitrary Finite-Variance Noise -/

section ExpectedCodeLength

variable {n d : ℕ}

private lemma linearLNMLWeight_ridgeEstimator_eq_exp_precision (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ}
    (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) =
      (2 * π * σSq) ^ (-(n : ℝ) / 2) *
        Real.exp (-⟪y, (linearPrecisionMat X Λ).toEuclideanLin y⟫ / (2 * σSq)) := by
  rw [linearLNMLWeight_apply, linearDataFitDensity_apply, linearLuckiness_apply, mul_assoc,
    ← Real.exp_add]
  congr 2
  rw [← add_div, ← neg_add, ridge_residual_add_penalty_eq_inner_precision X hΛ y]

private lemma linearNormConst_pos (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq) :
    0 < linearNormConst X Λ σSq := by
  rw [linearNormConst_eq_sqrt_det X hΛ hσ]
  exact Real.sqrt_pos.mpr (linearCovMat_posDef X hΛ).det_pos

/-- **Pointwise log-inverse density identity** for the ridge-LNML code:
`\log(1 / q_\Lambda(y)) = \frac{n}{2} \log(2\pi\sigma^2) + \log C_\Lambda +
\frac{1}{2\sigma^2} y^\top A_\Lambda y`. -/
theorem log_inv_linearLNMLDensity_eq (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    Real.log (1 / linearLNMLDensity X Λ σSq y) =
      ((n : ℝ) / 2) * Real.log (2 * π * σSq) + Real.log (linearNormConst X Λ σSq) +
        (2 * σSq)⁻¹ * ⟪y, (linearPrecisionMat X Λ).toEuclideanLin y⟫ := by
  have hC_pos : 0 < linearNormConst X Λ σSq := linearNormConst_pos X hΛ hσ
  have hpi_pos : 0 < 2 * π * σSq := by positivity
  have hw_pos : 0 < linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) := by
    rw [linearLNMLWeight_ridgeEstimator_eq_exp_precision X hΛ y]
    exact mul_pos (Real.rpow_pos_of_pos hpi_pos _) (Real.exp_pos _)
  have hq_pos : 0 < linearLNMLDensity X Λ σSq y := by
    rw [linearLNMLDensity_apply]
    exact div_pos hw_pos hC_pos
  rw [one_div, Real.log_inv, linearLNMLDensity_apply, Real.log_div hw_pos.ne' hC_pos.ne',
    linearLNMLWeight_ridgeEstimator_eq_exp_precision X hΛ y,
    Real.log_mul (Real.rpow_pos_of_pos hpi_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hpi_pos, Real.log_exp]
  ring

/-- The ridge-LNML density `linearLNMLDensity X Λ σSq` coincides pointwise with the canonical
multivariate Gaussian density
`multivariateGaussianPDFReal 0 (TauCeti.covMatrix (linearLNMLMeasure X Λ σSq))`. -/
theorem linearLNMLDensity_eq_pdf_covMatrix (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {σSq : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLDensity X Λ σSq y =
      multivariateGaussianPDFReal 0 (TauCeti.covMatrix (linearLNMLMeasure X Λ σSq)) y := by
  have hS : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  rw [linearLNMLMeasure_eq_multivariateGaussian X hΛ hσ,
    covMatrix_multivariateGaussian 0 hS.posSemidef,
    linearLNMLDensity_eq_multivariateGaussianPDFReal X hΛ hσ y]

/-- Under any square-integrable Borel probability measure `P` on `EuclideanSpace ℝ (Fin n)`, the
ridge-LNML codelength `\xi \mapsto \log(1 / q_\Lambda(X \theta_\star + \xi))` is integrable. -/
theorem integrable_log_inv_linearLNMLDensity (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq) {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) :
    Integrable
      (fun ξ ↦ Real.log (1 / linearLNMLDensity X Λ σSq (X.toEuclideanLin θstar + ξ))) P := by
  have hfn :
      (fun ξ ↦ Real.log (1 / linearLNMLDensity X Λ σSq (X.toEuclideanLin θstar + ξ))) =
        fun ξ ↦ ((n : ℝ) / 2) * Real.log (2 * π * σSq) + Real.log (linearNormConst X Λ σSq) +
          (2 * σSq)⁻¹ * ⟪ξ - (-X.toEuclideanLin θstar),
            (linearPrecisionMat X Λ).toEuclideanLin (ξ - (-X.toEuclideanLin θstar))⟫ := by
    ext ξ
    rw [log_inv_linearLNMLDensity_eq X hΛ hσ, sub_neg_eq_add, add_comm ξ]
  rw [hfn]
  exact (integrable_const _).add
    ((integrable_inner_toEuclideanLin_sub_of_memLp_two hP (linearPrecisionMat X Λ)
      (-X.toEuclideanLin θstar)).const_mul _)

/-- **Exact expected ridge-LNML codelength** under any zero-mean, finite-second-moment noise
distribution `P`:
`\mathbb{E}_{\xi \sim P}[\log(1 / q_\Lambda(X \theta_\star + \xi))] =
  \frac{n}{2} \log(2\pi\sigma^2) + \log C_\Lambda +
  \frac{1}{2\sigma^2} (\mathrm{tr}(A_\Lambda \mathrm{Cov}(P)) +
    \theta_\star^\top X^\top A_\Lambda X \theta_\star)`. -/
theorem expectedLinearCodeLength_eq (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq) {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hmean : ∫ ξ, ξ ∂P = 0) :
    expectedLinearCodeLength X Λ θstar σSq P =
      ((n : ℝ) / 2) * Real.log (2 * π * σSq) + Real.log (linearNormConst X Λ σSq) +
        (2 * σSq)⁻¹ * ((linearPrecisionMat X Λ * TauCeti.covMatrix P).trace +
          ⟪X.toEuclideanLin θstar,
            (linearPrecisionMat X Λ).toEuclideanLin (X.toEuclideanLin θstar)⟫) := by
  have hA_herm : (linearPrecisionMat X Λ).IsHermitian :=
    (linearPrecisionMat_posDef X hΛ).isHermitian
  have hquad_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ⟪ξ - (-X.toEuclideanLin θstar),
        (linearPrecisionMat X Λ).toEuclideanLin (ξ - (-X.toEuclideanLin θstar))⟫) P :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hP (linearPrecisionMat X Λ)
      (-X.toEuclideanLin θstar)
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Real.log (1 / linearLNMLDensity X Λ σSq (X.toEuclideanLin θstar + ξ)) =
        ((n : ℝ) / 2) * Real.log (2 * π * σSq) + Real.log (linearNormConst X Λ σSq) +
          (2 * σSq)⁻¹ * ⟪ξ - (-X.toEuclideanLin θstar),
            (linearPrecisionMat X Λ).toEuclideanLin (ξ - (-X.toEuclideanLin θstar))⟫ := by
    intro ξ
    rw [log_inv_linearLNMLDensity_eq X hΛ hσ, sub_neg_eq_add, add_comm ξ]
  rw [expectedLinearCodeLength_def, integral_congr_ae (.of_forall hpt),
    integral_add (integrable_const _) (hquad_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_toEuclideanLin_sub_eq_trace_add hP hA_herm (-X.toEuclideanLin θstar),
    hmean, zero_sub, neg_neg]

end ExpectedCodeLength

/-! ### 3. Worst-Case Noise Attainment over `boundedVarNoiseClass` -/

section WorstCaseNoise

variable {n d : ℕ}

/-- The centered isotropic Gaussian `\mathcal{N}(0, \sigma^2 I_n)` belongs to the bounded-variance
noise class `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)` for every `0 < σSq`. -/
theorem multivariateGaussian_zero_smul_one_mem_boundedVarNoiseClass (n : ℕ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈
      boundedVarNoiseClass n σSq := by
  have hS : (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul hσ).posSemidef
  rw [mem_boundedVarNoiseClass_iff]
  refine ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian, ?_⟩
  rw [covMatrix_multivariateGaussian 0 hS]

/-- For every `P ∈ boundedVarNoiseClass n σSq` and positive-definite `\Lambda`, the expected
ridge-LNML codelength under `P` is bounded above by the expected codelength under the centered
Gaussian `\mathcal{N}(0, \sigma^2 I_n)`. -/
theorem expectedLinearCodeLength_le_gaussian_of_mem_boundedVarNoiseClass
    (X : Matrix (Fin n) (Fin d) ℝ) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ boundedVarNoiseClass n σSq) :
    expectedLinearCodeLength X Λ θstar σSq P ≤
      expectedLinearCodeLength X Λ θstar σSq
        (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rw [mem_boundedVarNoiseClass_iff] at hP
  rcases hP with ⟨hProb, hMem, hmean, hcov⟩
  have hG := multivariateGaussian_zero_smul_one_mem_boundedVarNoiseClass n hσ
  rw [mem_boundedVarNoiseClass_iff] at hG
  rcases hG with ⟨hGProb, hGMem, hGmean, _⟩
  rw [expectedLinearCodeLength_eq X hΛ θstar hσ hMem hmean,
    expectedLinearCodeLength_eq X hΛ θstar hσ hGMem hGmean,
    covMatrix_multivariateGaussian 0 (Matrix.PosDef.one.smul hσ).posSemidef]
  have htr : (linearPrecisionMat X Λ * TauCeti.covMatrix P).trace ≤
      (linearPrecisionMat X Λ * (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))).trace :=
    trace_mul_le_of_posSemidef_of_le (linearPrecisionMat_posDef X hΛ).posSemidef hcov
  gcongr

/-- Under the centered Gaussian noise `\mathcal{N}(0, \sigma^2 I_n)`, the expected ridge-LNML
codelength equals `\frac{n}{2}(1 + \log(2\pi\sigma^2)) +
D_{\mathrm{KL}}(\mathbb{P}_{\theta_\star} \Vert \mathbb{Q}_\Lambda)`. -/
theorem expectedLinearCodeLength_gaussian_eq_add_klDiv (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq) :
    expectedLinearCodeLength X Λ θstar σSq
        (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      ((n : ℝ) / 2) * (1 + Real.log (2 * π * σSq)) +
        (klDiv (linearTrueMeasure X θstar σSq) (linearLNMLMeasure X Λ σSq)).toReal := by
  have hS₁ : (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hS₂ : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  have hS₂_inv : (σSq • linearCovMat X Λ)⁻¹ = σSq⁻¹ • linearPrecisionMat X Λ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
      linearCovMat_mul_linearPrecisionMat X hΛ]
  have hdet_div : (σSq • linearCovMat X Λ).det /
      (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (linearCovMat X Λ).det := by
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero n hσ.ne')
  have htr_kl : ((σSq • linearCovMat X Λ)⁻¹ * (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))).trace =
      (linearPrecisionMat X Λ).trace := by
    rw [hS₂_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul]
  have hquad_neg : ⟪0 - X.toEuclideanLin θstar,
      (σSq • linearCovMat X Λ)⁻¹.toEuclideanLin (0 - X.toEuclideanLin θstar)⟫ =
      σSq⁻¹ * ⟪X.toEuclideanLin θstar,
        (linearPrecisionMat X Λ).toEuclideanLin (X.toEuclideanLin θstar)⟫ := by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hS₂_inv, map_smul,
      LinearMap.smul_apply, inner_smul_right]
  have htr_gauss : (linearPrecisionMat X Λ * (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))).trace =
      σSq * (linearPrecisionMat X Λ).trace := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [expectedLinearCodeLength_eq X hΛ θstar hσ IsGaussian.memLp_two_id
      integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian 0 hS₁.posSemidef, htr_gauss,
    linearNormConst_eq_sqrt_det X hΛ hσ,
    Real.log_sqrt (linearCovMat_posDef X hΛ).det_pos.le,
    linearTrueMeasure_def, linearLNMLMeasure_eq_multivariateGaussian X hΛ hσ,
    toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂, Fintype.card_fin, hdet_div, htr_kl, hquad_neg]
  field_simp [hσ.ne']
  ring

/-- Eigenbasis expansion of the worst-case Gaussian expected codelength for
`\Lambda = U \mathrm{diag}(\lambda) U^\top`. -/
theorem expectedLinearCodeLength_gaussian_diagConj {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    (hlam : ∀ i, 0 < lam i) (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    expectedLinearCodeLength X (diagConjMatrix U lam) θstar σSq
        (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      ((n : ℝ) / 2) * (1 + Real.log (2 * π * σSq)) +
        2⁻¹ * ∑ i : Fin d,
          ((ρ i * (rotatedParam U θstar i) ^ 2 / σSq + 1) * (lam i / (lam i + ρ i)) - 1 +
            Real.log ((ρ i + lam i) / lam i)) := by
  rw [expectedLinearCodeLength_gaussian_eq_add_klDiv X (diagConjMatrix_posDef hU hlam) θstar hσ,
    toReal_klDiv_linearTrue_linearLNML hU hX hlam θstar hσ]

/-- The centered isotropic Gaussian `\mathcal{N}(0, \sigma^2 I_n)` maximizes expected ridge-LNML
codelength over the bounded-variance noise class `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)`. -/
theorem isMaxOn_expectedLinearCodeLength_boundedVarNoiseClass (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq) :
    IsMaxOn (expectedLinearCodeLength X Λ θstar σSq) (boundedVarNoiseClass n σSq)
      (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  fun _ hP ↦ expectedLinearCodeLength_le_gaussian_of_mem_boundedVarNoiseClass X hΛ θstar hσ hP

/-- Exact supremum of the expected ridge-LNML codelength over
`\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)`. -/
theorem sSup_expectedLinearCodeLength_boundedVarNoiseClass (X : Matrix (Fin n) (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    {σSq : ℝ} (hσ : 0 < σSq) :
    sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq) =
      ((n : ℝ) / 2) * (1 + Real.log (2 * π * σSq)) +
        (klDiv (linearTrueMeasure X θstar σSq) (linearLNMLMeasure X Λ σSq)).toReal := by
  have hmax := isMaxOn_expectedLinearCodeLength_boundedVarNoiseClass X hΛ θstar hσ
  have hmem : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ boundedVarNoiseClass n σSq :=
    multivariateGaussian_zero_smul_one_mem_boundedVarNoiseClass n hσ
  have hbdd : BddAbove (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq) := by
    refine ⟨expectedLinearCodeLength X Λ θstar σSq
      (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact hmax hP
  have heq : sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq) =
      expectedLinearCodeLength X Λ θstar σSq
        (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨_, hmem⟩) ?_
      rintro _ ⟨P, hP, rfl⟩
      exact hmax hP
    · exact le_csSup hbdd ⟨_, hmem, rfl⟩
  rw [heq, expectedLinearCodeLength_gaussian_eq_add_klDiv X hΛ θstar hσ]

end WorstCaseNoise

/-! ### 4. Minimax Optimality and Practical `Prac-MDL-COMP` Quadratic Form -/

section MinimaxOptimality

variable {n d : ℕ}

/-- **Unconditional minimax codelength formula**: the infimum over `\Lambda \in \mathcal{M}_+(U)`
of the worst-case expected ridge-LNML codelength over `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)`
equals `\frac{n}{2} (1 + \log(2\pi\sigma^2)) +
\mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star}, \mathcal{Q}_{\mathrm{Ridge}}^X(U))`. -/
theorem sInf_sSup_expectedLinearCodeLength_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    sInf ((fun Λ ↦ sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq)) ''
        simDiagPosDefSet U) =
      ((n : ℝ) / 2) * (1 + Real.log (2 * π * σSq)) +
        optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  set c : ℝ := ((n : ℝ) / 2) * (1 + Real.log (2 * π * σSq))
  set ropt : ℝ := optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq)
  have hne : ((fun Λ ↦
      sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq)) ''
        simDiagPosDefSet U).Nonempty := by
    refine ⟨_, ⟨diagConjMatrix U (fun _ ↦ 1), ?_, rfl⟩⟩
    rw [mem_simDiagPosDefSet_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hlb : ∀ v ∈ (fun Λ ↦
      sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq)) ''
        simDiagPosDefSet U, c + ropt ≤ v := by
    rintro _ ⟨Λ, hΛ, rfl⟩
    dsimp only
    have hΛ_mem := hΛ
    rw [mem_simDiagPosDefSet_iff] at hΛ
    rcases hΛ with ⟨lam, hlam, rfl⟩
    have hPD : (diagConjMatrix U lam).PosDef := diagConjMatrix_posDef hU hlam
    rw [sSup_expectedLinearCodeLength_boundedVarNoiseClass X hPD θstar hσ]
    have hQ : linearLNMLMeasure X (diagConjMatrix U lam) σSq ∈ linearLNMLFamily X U σSq := by
      rw [mem_linearLNMLFamily_iff]
      exact ⟨diagConjMatrix U lam, hΛ_mem, rfl⟩
    have hne_top : klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq) ≠ ∞ :=
      klDiv_linearTrue_linearLNML_ne_top hPD θstar hσ
    have hle : ropt ≤ (klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq)).toReal := by
      dsimp only [ropt]
      rw [optimalRedundancy_def]
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne_top (biInf_le _ hQ)) hne_top).mpr
        (biInf_le _ hQ)
    dsimp only [c]
    linarith
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hropt_nn : 0 ≤ ropt := by
      dsimp only [ropt]
      rw [optimalRedundancy_def]
      exact ENNReal.toReal_nonneg
    have hinf_lt : optimalRedundancyENNReal (linearTrueMeasure X θstar σSq)
        (linearLNMLFamily X U σSq) < ENNReal.ofReal (ropt + ε) := by
      have hne_top : optimalRedundancyENNReal (linearTrueMeasure X θstar σSq)
          (linearLNMLFamily X U σSq) ≠ ∞ := by
        have hΛ1 : diagConjMatrix U (fun _ ↦ 1) ∈ simDiagPosDefSet U := by
          rw [mem_simDiagPosDefSet_iff]
          exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
        have hQ1 : linearLNMLMeasure X (diagConjMatrix U (fun _ ↦ 1)) σSq ∈
            linearLNMLFamily X U σSq := by
          rw [mem_linearLNMLFamily_iff]
          exact ⟨_, hΛ1, rfl⟩
        rw [optimalRedundancyENNReal_def]
        exact ne_top_of_le_ne_top
          (klDiv_linearTrue_linearLNML_ne_top (diagConjMatrix_posDef hU fun _ ↦ zero_lt_one)
            θstar hσ)
          (biInf_le _ hQ1)
      have hropt_eq : ropt =
          (optimalRedundancyENNReal (linearTrueMeasure X θstar σSq)
            (linearLNMLFamily X U σSq)).toReal := by
        dsimp only [ropt]
        rw [optimalRedundancy_def, optimalRedundancyENNReal_def]
      have heq_ofReal : optimalRedundancyENNReal (linearTrueMeasure X θstar σSq)
          (linearLNMLFamily X U σSq) = ENNReal.ofReal ropt := by
        rw [hropt_eq]
        exact (ENNReal.ofReal_toReal hne_top).symm
      rw [heq_ofReal, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    rw [optimalRedundancyENNReal_def, iInf_lt_iff] at hinf_lt
    rcases hinf_lt with ⟨Q, hQ⟩
    rw [iInf_lt_iff] at hQ
    rcases hQ with ⟨hQ_mem, hkl_lt⟩
    rw [mem_linearLNMLFamily_iff] at hQ_mem
    rcases hQ_mem with ⟨Λ, hΛ_mem, rfl⟩
    have hΛ_mem' := hΛ_mem
    rw [mem_simDiagPosDefSet_iff] at hΛ_mem
    rcases hΛ_mem with ⟨lam, hlam, rfl⟩
    have hPD : (diagConjMatrix U lam).PosDef := diagConjMatrix_posDef hU hlam
    have hne_top : klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq) ≠ ∞ :=
      klDiv_linearTrue_linearLNML_ne_top hPD θstar hσ
    have htoReal_lt : (klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq)).toReal < ropt + ε := by
      have h1 := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hkl_lt
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    have hs_mem :
        sSup (expectedLinearCodeLength X (diagConjMatrix U lam) θstar σSq ''
          boundedVarNoiseClass n σSq) ∈
          (fun Λ ↦ sSup (expectedLinearCodeLength X Λ θstar σSq ''
            boundedVarNoiseClass n σSq)) '' simDiagPosDefSet U :=
      ⟨diagConjMatrix U lam, hΛ_mem', rfl⟩
    refine le_trans (csInf_le ⟨c + ropt, hlb⟩ hs_mem) ?_
    rw [sSup_expectedLinearCodeLength_boundedVarNoiseClass X hPD θstar hσ]
    dsimp only [c]
    linarith
  · exact le_csInf hne hlb

/-- **Minimax optimality of `\Lambda_{\mathrm{opt}}`** (Theorem 5, Eq. `(45)`): when every rotated
coordinate `(U^\top \theta_\star)_i` is nonzero, `\Lambda_{\mathrm{opt}}` minimizes the worst-case
expected ridge-LNML codelength over `\mathcal{M}_+(U)`. -/
theorem isMinOn_worstCaseExpectedLinearCodeLength_opt {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    IsMinOn
      (fun Λ ↦ sSup (expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq))
      (simDiagPosDefSet U) (linearOptLambdaMat U θstar σSq) := by
  intro Λ hΛ
  have hΛ_mem := hΛ
  rw [mem_simDiagPosDefSet_iff] at hΛ
  rcases hΛ with ⟨lam, hlam, rfl⟩
  have hPD : (diagConjMatrix U lam).PosDef := diagConjMatrix_posDef hU hlam
  have hopt_PD : (linearOptLambdaMat U θstar σSq).PosDef := by
    rw [linearOptLambdaMat_def]
    exact diagConjMatrix_posDef hU fun i ↦ by
      rw [linearOptLambdaVec_apply]
      exact div_pos hσ (sq_pos_of_ne_zero (hw i))
  change sSup (expectedLinearCodeLength X (linearOptLambdaMat U θstar σSq) θstar σSq ''
      boundedVarNoiseClass n σSq) ≤
    sSup (expectedLinearCodeLength X (diagConjMatrix U lam) θstar σSq ''
      boundedVarNoiseClass n σSq)
  rw [sSup_expectedLinearCodeLength_boundedVarNoiseClass X hopt_PD θstar hσ,
    sSup_expectedLinearCodeLength_boundedVarNoiseClass X hPD θstar hσ,
    toReal_klDiv_linearOptLambdaMat_eq_optimalRedundancy hU hX hσ hw]
  have hQ : linearLNMLMeasure X (diagConjMatrix U lam) σSq ∈ linearLNMLFamily X U σSq := by
    rw [mem_linearLNMLFamily_iff]
    exact ⟨diagConjMatrix U lam, hΛ_mem, rfl⟩
  have hne_top : klDiv (linearTrueMeasure X θstar σSq)
      (linearLNMLMeasure X (diagConjMatrix U lam) σSq) ≠ ∞ :=
    klDiv_linearTrue_linearLNML_ne_top hPD θstar hσ
  have hle : optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) ≤
      (klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq)).toReal := by
    rw [optimalRedundancy_def]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne_top (biInf_le _ hQ)) hne_top).mpr
      (biInf_le _ hQ)
  linarith

/-- Expected codelength `\mathbb{E}_{\xi \sim P}[\log(1 / q(X \theta_\star + \xi))]` of any
measure `Q` using its canonical centered multivariate Gaussian density
`multivariateGaussianPDFReal 0 (TauCeti.covMatrix Q)`. -/
noncomputable def expectedGaussianCodeLength (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (Q P : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ξ, Real.log (1 / multivariateGaussianPDFReal 0 (TauCeti.covMatrix Q)
    (X.toEuclideanLin θstar + ξ)) ∂P

theorem expectedGaussianCodeLength_def (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (Q P : Measure (EuclideanSpace ℝ (Fin n))) :
    expectedGaussianCodeLength X θstar Q P =
      ∫ ξ, Real.log (1 / multivariateGaussianPDFReal 0 (TauCeti.covMatrix Q)
        (X.toEuclideanLin θstar + ξ)) ∂P := by rfl

/-- Measure-family minimax optimality over `Q ∈ linearLNMLFamily X U σSq`
(`\mathcal{Q}_{\mathrm{Ridge}}^X(U)`): `\mathbb{Q}_{\Lambda_{\mathrm{opt}}}` minimizes the
worst-case expected Gaussian codelength over `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)` directly
across `Q ∈ linearLNMLFamily X U σSq`. -/
theorem isMinOn_worstCaseExpectedGaussianCodeLength_opt {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    IsMinOn
      (fun Q ↦ sSup (expectedGaussianCodeLength X θstar Q '' boundedVarNoiseClass n σSq))
      (linearLNMLFamily X U σSq) (linearLNMLMeasure X (linearOptLambdaMat U θstar σSq) σSq) := by
  have hopt_PD : (linearOptLambdaMat U θstar σSq).PosDef := by
    rw [linearOptLambdaMat_def]
    exact diagConjMatrix_posDef hU fun i ↦ by
      rw [linearOptLambdaVec_apply]
      exact div_pos hσ (sq_pos_of_ne_zero (hw i))
  have heq_img : ∀ (Λ : Matrix (Fin d) (Fin d) ℝ), Λ.PosDef →
      expectedGaussianCodeLength X θstar (linearLNMLMeasure X Λ σSq) '' boundedVarNoiseClass n σSq =
        expectedLinearCodeLength X Λ θstar σSq '' boundedVarNoiseClass n σSq := by
    intro Λ hΛ
    congr 1
    ext P
    rw [expectedGaussianCodeLength_def, expectedLinearCodeLength_def]
    congr 1
    ext ξ
    rw [linearLNMLDensity_eq_pdf_covMatrix X hΛ hσ]
  intro Q hQ
  rw [mem_linearLNMLFamily_iff] at hQ
  rcases hQ with ⟨Λ, hΛ_mem, rfl⟩
  have hΛ_mem' := hΛ_mem
  rw [mem_simDiagPosDefSet_iff] at hΛ_mem
  rcases hΛ_mem with ⟨lam, hlam, rfl⟩
  have hPD : (diagConjMatrix U lam).PosDef := diagConjMatrix_posDef hU hlam
  change sSup (expectedGaussianCodeLength X θstar
      (linearLNMLMeasure X (linearOptLambdaMat U θstar σSq) σSq) '' boundedVarNoiseClass n σSq) ≤
    sSup (expectedGaussianCodeLength X θstar
      (linearLNMLMeasure X (diagConjMatrix U lam) σSq) '' boundedVarNoiseClass n σSq)
  rw [heq_img _ hopt_PD, heq_img _ hPD]
  exact isMinOn_worstCaseExpectedLinearCodeLength_opt hU hX hσ hw hΛ_mem'

/-- Connection between `pracLinearMDLObj` and the ridge-LNML precision quadratic form
`y^\top A_{\lambda I_d} y`. -/
theorem pracLinearMDLObj_eq_precision_quad (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {σSq lam : ℝ} (hlam : 0 < lam) :
    let hXX : (Xᵀ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
    pracLinearMDLObj X y σSq lam =
      (n : ℝ)⁻¹ * (⟪y, (linearPrecisionMat X
            (lam • (1 : Matrix (Fin d) (Fin d) ℝ))).toEuclideanLin y⟫ / (2 * σSq) +
        2⁻¹ * ∑ i : Fin d,
          if 0 < hXX.eigenvalues i then Real.log (1 + hXX.eigenvalues i / lam) else 0) := by
  intro hXX
  set Λ := lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hΛ : Λ.PosDef := Matrix.PosDef.one.smul hlam
  have hres : ‖X.toEuclideanLin (ridgeEstimator X Λ y) - y‖ ^ 2 =
      ‖y - X.toEuclideanLin (ridgeEstimator X Λ y)‖ ^ 2 := by
    rw [norm_sub_rev]
  have hpen : ⟪ridgeEstimator X Λ y, Λ.toEuclideanLin (ridgeEstimator X Λ y)⟫ =
      lam * ‖ridgeEstimator X Λ y‖ ^ 2 := by
    dsimp only [Λ]
    rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [pracLinearMDLObj_def]
  dsimp only
  rw [hres, ← hpen, ← add_div, ridge_residual_add_penalty_eq_inner_precision X hΛ y]

end MinimaxOptimality

end Papers.arxiv_2006_10189
