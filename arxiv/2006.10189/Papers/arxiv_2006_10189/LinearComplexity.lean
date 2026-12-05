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

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Papers.arxiv_2006_10189.LinearModel

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Form Linear-Model Optimal Redundancy and MDL Complexity

This module formalizes the closed-form linear-model optimal redundancy and MDL complexity
characterizations (Theorem 1) of Raaz Dwivedi, Chandan Singh, Bin Yu, and Martin J. Wainwright,
*Revisiting minimum description length complexity in overparameterized models*
(`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.det_linearCovMat_eq_prod`,
  `Papers.arxiv_2006_10189.log_linearNormConst_eq_sum`,
  `Papers.arxiv_2006_10189.trace_linearPrecisionMat_eq`,
  `Papers.arxiv_2006_10189.transpose_mul_linearPrecisionMat_mul_eq`,
  `Papers.arxiv_2006_10189.toReal_klDiv_linearTrue_linearLNML`: exact eigenbasis determinant,
  trace, quadratic-form, and Kullback–Leibler divergence formulas.
- `Papers.arxiv_2006_10189.optimalRedundancy_linearLNMLFamily`,
  `Papers.arxiv_2006_10189.linearOptLambdaMat_mem_simDiagPosDefSet`,
  `Papers.arxiv_2006_10189.toReal_klDiv_linearOptLambdaMat_eq_optimalRedundancy`,
  `Papers.arxiv_2006_10189.linearRedundancyPerSample_eq`,
  `Papers.arxiv_2006_10189.linearMDLComp_eq`,
  `Papers.arxiv_2006_10189.transpose_mul_self_eq_diagConjMatrix_sorted`,
  `Papers.arxiv_2006_10189.linearRedundancyPerSample_eq_sum_range_min`,
  `Papers.arxiv_2006_10189.linearMDLComp_eq_sum_range_min`: optimal redundancy and linear-model
  `MDL-COMP` in both eigenbasis and sorted `\min(n, d)` forms.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 4.1 & Appendix C.1 (Theorem 1, Eqs. `(28a)`–`(28b)`, `(50a)`–`(51b)`, `(53)`, `(61)`).

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for statement discrepancies
between Eqs. `(22b)` and `(28b)` (unnormalized vs. `1 / n`-normalized `\mathcal{R}_{\mathrm{opt}}`).
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section LinearMDLComplexity

variable {n d : ℕ}

/-- **Sylvester–Weinstein–Aronszajn determinant formula** for `B_\Lambda` in an eigenbasis
`(U, \rho)` of `X^\top X`. -/
theorem det_linearCovMat_eq_prod {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hlam : ∀ i, 0 < lam i) :
    (linearCovMat X (diagConjMatrix U lam)).det = ∏ i : Fin d, (1 + ρ i / lam i) := by
  rw [linearCovMat_def, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, hX,
    diagConjMatrix_inv hU (fun i ↦ (hlam i).ne'), diagConjMatrix_mul hU,
    ← diagConjMatrix_one hU, diagConjMatrix_add, diagConjMatrix_det hU]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [inv_mul_eq_div]

/-- Exact log normalizing constant
`\log C_\Lambda = \frac{1}{2} \sum_i \log(1 + \rho_i / \lambda_i)`. -/
theorem log_linearNormConst_eq_sum {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hlam : ∀ i, 0 < lam i)
    {σSq : ℝ} (hσ : 0 < σSq) :
    Real.log (linearNormConst X (diagConjMatrix U lam) σSq) =
      2⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i / lam i) := by
  have hΛ : (diagConjMatrix U lam).PosDef := diagConjMatrix_posDef hU hlam
  rw [linearNormConst_eq_sqrt_det X hΛ hσ, Real.log_sqrt (linearCovMat_posDef X hΛ).det_pos.le,
    det_linearCovMat_eq_prod hU hX hlam, Real.log_prod]
  · ring
  · intro i _
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    have : 0 < 1 + ρ i / lam i := by
      have : 0 ≤ ρ i / lam i := div_nonneg hρ (hlam i).le
      linarith
    exact this.ne'

/-- Exact trace of the precision matrix `A_\Lambda` in a simultaneous eigenbasis `(U, \rho)`. -/
theorem trace_linearPrecisionMat_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hlam : ∀ i, 0 < lam i) :
    (linearPrecisionMat X (diagConjMatrix U lam)).trace =
      (n : ℝ) - ∑ i : Fin d, ρ i / (ρ i + lam i) := by
  rw [linearPrecisionMat_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  congr 1
  have htr_comm : (X * (Xᵀ * X + diagConjMatrix U lam)⁻¹ * Xᵀ).trace =
      ((Xᵀ * X) * (Xᵀ * X + diagConjMatrix U lam)⁻¹).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr_comm, hX, diagConjMatrix_add, diagConjMatrix_inv hU]
  · rw [diagConjMatrix_mul hU, diagConjMatrix_trace hU]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
  · intro i
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    linarith [hlam i]

/-- Exact quadratic form `X^\top A_\Lambda X` in a simultaneous eigenbasis `(U, \rho)`. -/
theorem transpose_mul_linearPrecisionMat_mul_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hlam : ∀ i, 0 < lam i) :
    Xᵀ * linearPrecisionMat X (diagConjMatrix U lam) * X =
      diagConjMatrix U (fun i ↦ ρ i * lam i / (ρ i + lam i)) := by
  rw [linearPrecisionMat_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have h1 : Xᵀ * (X * (Xᵀ * X + diagConjMatrix U lam)⁻¹ * Xᵀ) * X =
      (Xᵀ * X) * (Xᵀ * X + diagConjMatrix U lam)⁻¹ * (Xᵀ * X) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hX, diagConjMatrix_add, diagConjMatrix_inv hU]
  · rw [diagConjMatrix_mul hU, diagConjMatrix_mul hU, diagConjMatrix_sub]
    congr 1
    ext i
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    have hpos : ρ i + lam i ≠ 0 := by linarith [hlam i]
    field_simp [hpos]
    ring
  · intro i
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    linarith [hlam i]

/-- Exact Kullback–Leibler divergence
`D_{\mathrm{KL}}(\mathbb{P}_{\theta_\star} \Vert \mathbb{Q}_\Lambda)` in a simultaneous
eigenbasis `(U, \rho)` of `X^\top X`. -/
theorem toReal_klDiv_linearTrue_linearLNML {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ lam : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) (hlam : ∀ i, 0 < lam i)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    (klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (diagConjMatrix U lam) σSq)).toReal =
      2⁻¹ * ∑ i : Fin d,
        ((ρ i * (rotatedParam U θstar i) ^ 2 / σSq + 1) * (lam i / (lam i + ρ i)) - 1 +
          Real.log ((ρ i + lam i) / lam i)) := by
  set Λ := diagConjMatrix U lam
  have hΛ : Λ.PosDef := diagConjMatrix_posDef hU hlam
  have hS₁ : (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hS₂ : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  rw [linearTrueMeasure_def, linearLNMLMeasure_eq_multivariateGaussian X hΛ hσ,
    toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂, Fintype.card_fin]
  have hdet_div : (σSq • linearCovMat X Λ).det /
      (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (linearCovMat X Λ).det := by
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero n hσ.ne')
  have hS₂_inv : (σSq • linearCovMat X Λ)⁻¹ = σSq⁻¹ • linearPrecisionMat X Λ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
      linearCovMat_mul_linearPrecisionMat X hΛ]
  have htr : ((σSq • linearCovMat X Λ)⁻¹ * (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))).trace =
      (linearPrecisionMat X Λ).trace := by
    rw [hS₂_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul]
  have hquad : ⟪0 - X.toEuclideanLin θstar,
      (σSq • linearCovMat X Λ)⁻¹.toEuclideanLin (0 - X.toEuclideanLin θstar)⟫ =
      ∑ i : Fin d, (ρ i * (rotatedParam U θstar i) ^ 2 / σSq) * (lam i / (lam i + ρ i)) := by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hS₂_inv,
      map_smul, LinearMap.smul_apply, inner_smul_right]
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) X
      (linearPrecisionMat X Λ) θstar
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hinner
    rw [hinner, transpose_mul_linearPrecisionMat_mul_eq hU hX hlam, inner_diagConjMatrix,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdet_div, htr, hquad, det_linearCovMat_eq_prod hU hX hlam,
    trace_linearPrecisionMat_eq hU hX hlam, Real.log_prod]
  · congr 1
    have hsum : (∑ i : Fin d, Real.log (1 + ρ i / lam i)) - (n : ℝ) +
        ((n : ℝ) - ∑ i : Fin d, ρ i / (ρ i + lam i)) +
        ∑ i : Fin d, ρ i * rotatedParam U θstar i ^ 2 / σSq * (lam i / (lam i + ρ i)) =
        ∑ i : Fin d, (Real.log (1 + ρ i / lam i) - ρ i / (ρ i + lam i) +
          ρ i * rotatedParam U θstar i ^ 2 / σSq * (lam i / (lam i + ρ i))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    have hsum_pos : ρ i + lam i ≠ 0 := by linarith [hlam i]
    have hsum_pos' : lam i + ρ i ≠ 0 := by linarith [hlam i]
    have hlog_eq : 1 + ρ i / lam i = (ρ i + lam i) / lam i := by
      field_simp [(hlam i).ne']
      ring
    have hfrac : -(ρ i / (ρ i + lam i)) = lam i / (lam i + ρ i) - 1 := by
      rw [add_comm (lam i) (ρ i)]
      field_simp [hsum_pos]
      ring
    rw [hlog_eq]
    linarith
  · intro i _
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    have : 0 < 1 + ρ i / lam i := by
      have : 0 ≤ ρ i / lam i := div_nonneg hρ (hlam i).le
      linarith
    exact this.ne'

/-- The KL divergence between `\mathbb{P}_{\theta_\star}` and `\mathbb{Q}_\Lambda` is finite for
every positive-definite `\Lambda`. -/
theorem klDiv_linearTrue_linearLNML_ne_top {X : Matrix (Fin n) (Fin d) ℝ}
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    klDiv (linearTrueMeasure X θstar σSq) (linearLNMLMeasure X Λ σSq) ≠ ∞ := by
  have hS₁ : (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hS₂ : (σSq • linearCovMat X Λ).PosDef := (linearCovMat_posDef X hΛ).smul hσ
  rw [linearTrueMeasure_def, linearLNMLMeasure_eq_multivariateGaussian X hΛ hσ]
  exact klDiv_multivariateGaussian_ne_top hS₁ hS₂

private lemma univariate_kl_lower_bound {ρ a l : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hl : 0 < l) :
    Real.log (1 + a) ≤ (a + 1) * (l / (l + ρ)) - 1 + Real.log ((ρ + l) / l) := by
  have hlp : 0 < l + ρ := by linarith
  have ha1 : 0 < a + 1 := by linarith
  set u : ℝ := (a + 1) * (l / (l + ρ))
  have hu : 0 < u := by positivity
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have hlog_eq : Real.log u = Real.log (1 + a) - Real.log ((ρ + l) / l) := by
    have hrew : u = (1 + a) / ((ρ + l) / l) := by
      dsimp only [u]
      field_simp [hl.ne', hlp.ne', show ρ + l ≠ 0 by linarith]
      ring
    rw [hrew, Real.log_div (by linarith) (by positivity)]
  linarith

private lemma univariate_kl_eq_at_opt {ρ w σSq : ℝ} (hρ : 0 ≤ ρ) (hw : w ≠ 0) (hσ : 0 < σSq) :
    let l := σSq / w ^ 2
    (ρ * w ^ 2 / σSq + 1) * (l / (l + ρ)) - 1 + Real.log ((ρ + l) / l) =
      Real.log (1 + ρ * w ^ 2 / σSq) := by
  intro l
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hl : 0 < l := div_pos hσ hw2
  have hlp : l + ρ ≠ 0 := by linarith
  have h1 : (ρ * w ^ 2 / σSq + 1) * (l / (l + ρ)) = 1 := by
    dsimp only [l]
    field_simp [hσ.ne', hw2.ne', hlp]
    ring
  have h2 : (ρ + l) / l = 1 + ρ * w ^ 2 / σSq := by
    dsimp only [l]
    field_simp [hσ.ne', hw2.ne']
    ring
  rw [h1, h2]
  ring

/-- **Unconditional optimal redundancy formula**:
`\mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star}, \mathcal{Q}_{\mathrm{Ridge}}^X) =
  \frac{1}{2} \sum_{i=1}^d \log(1 + \rho_i w_i^2 / \sigma^2)`. -/
theorem optimalRedundancy_linearLNMLFamily {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) =
      2⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) := by
  set target : ℝ := 2⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq)
  have htarget_nn : 0 ≤ target := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    exact Real.log_nonneg (by have : 0 ≤ ρ i * (rotatedParam U θstar i) ^ 2 / σSq := by positivity
                              linarith)
  have hinf : (⨅ Q ∈ linearLNMLFamily X U σSq,
      klDiv (linearTrueMeasure X θstar σSq) Q) = ENNReal.ofReal target := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      set R : ℝ := ∑ i : Fin d, ρ i
      have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ eigenval_nonneg_of_diag hU hX i
      set M : ℝ := max 1 (R / (ε : ℝ))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let lam : Fin d → ℝ := fun i ↦
        if rotatedParam U θstar i = 0 then M else σSq / (rotatedParam U θstar i) ^ 2
      have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
        dsimp only [lam]
        split_ifs with h
        · exact hM_pos
        · exact div_pos hσ (sq_pos_of_ne_zero h)
      set Λ := diagConjMatrix U lam
      have hΛ_mem : linearLNMLMeasure X Λ σSq ∈ linearLNMLFamily X U σSq := by
        rw [mem_linearLNMLFamily_iff]
        refine ⟨Λ, ?_, rfl⟩
        rw [mem_simDiagPosDefSet_iff]
        exact ⟨lam, hlam_pos, rfl⟩
      have hne_top : klDiv (linearTrueMeasure X θstar σSq) (linearLNMLMeasure X Λ σSq) ≠ ∞ :=
        klDiv_linearTrue_linearLNML_ne_top (diagConjMatrix_posDef hU hlam_pos) θstar hσ
      refine le_trans (biInf_le _ hΛ_mem) ?_
      rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add htarget_nn (NNReal.coe_nonneg ε)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [toReal_klDiv_linearTrue_linearLNML hU hX hlam_pos θstar hσ]
      have hterm_le : ∀ i : Fin d,
          ((ρ i * (rotatedParam U θstar i) ^ 2 / σSq + 1) * (lam i / (lam i + ρ i)) - 1 +
            Real.log ((ρ i + lam i) / lam i)) ≤
          Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) + ρ i / M := by
        intro i
        have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
        dsimp only [lam]
        split_ifs with hw
        · rw [hw, zero_pow two_ne_zero, mul_zero, zero_div, zero_add, one_mul, add_zero,
            Real.log_one, zero_add]
          have h1 : M / (M + ρ i) - 1 ≤ 0 := by
            have : M / (M + ρ i) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          have h2 : Real.log ((ρ i + M) / M) ≤ ρ i / M := by
            have hle := Real.log_le_sub_one_of_pos (show 0 < (ρ i + M) / M by positivity)
            have hrew : (ρ i + M) / M - 1 = ρ i / M := by field_simp [hM_pos.ne']; ring
            linarith
          linarith
        · rw [univariate_kl_eq_at_opt hρ hw hσ]
          have : 0 ≤ ρ i / M := div_nonneg hρ hM_pos.le
          linarith
      have hsum_le : ∑ i : Fin d,
          ((ρ i * (rotatedParam U θstar i) ^ 2 / σSq + 1) * (lam i / (lam i + ρ i)) - 1 +
            Real.log ((ρ i + lam i) / lam i)) ≤
          (∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq)) + R / M := by
        calc
          _ ≤ ∑ i : Fin d, (Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) + ρ i / M) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq)) + R / M := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div]
      have hRM : 2⁻¹ * (R / M) ≤ (ε : ℝ) := by
        have hR_le : R / M ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hM_pos]
          have h1 : R / (ε : ℝ) ≤ M := le_max_right _ _
          have h2 := (div_le_iff₀ hε_pos).mp h1
          linarith
        linarith
      dsimp only [target]
      linarith
    · refine le_iInf₂ fun Q hQ ↦ ?_
      rw [mem_linearLNMLFamily_iff] at hQ
      rcases hQ with ⟨Λ, hΛ_mem, rfl⟩
      rw [mem_simDiagPosDefSet_iff] at hΛ_mem
      rcases hΛ_mem with ⟨lam, hlam, rfl⟩
      have hne_top : klDiv (linearTrueMeasure X θstar σSq)
          (linearLNMLMeasure X (diagConjMatrix U lam) σSq) ≠ ∞ :=
        klDiv_linearTrue_linearLNML_ne_top (diagConjMatrix_posDef hU hlam) θstar hσ
      rw [← ENNReal.ofReal_toReal hne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [toReal_klDiv_linearTrue_linearLNML hU hX hlam θstar hσ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact univariate_kl_lower_bound (eigenval_nonneg_of_diag hU hX i)
        (by have := eigenval_nonneg_of_diag hU hX i; positivity) (hlam i)
  rw [optimalRedundancy_def, hinf, ENNReal.toReal_ofReal htarget_nn]

/-- When every rotated coordinate `w_i = (U^\top \theta_\star)_i` is nonzero, the optimal
hyperparameter matrix `\Lambda_{\mathrm{opt}}` lies in `\mathcal{M}_+(U)`. -/
theorem linearOptLambdaMat_mem_simDiagPosDefSet {U : Matrix (Fin d) (Fin d) ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    linearOptLambdaMat U θstar σSq ∈ simDiagPosDefSet U := by
  rw [mem_simDiagPosDefSet_iff]
  refine ⟨linearOptLambdaVec U θstar σSq, fun i ↦ ?_, linearOptLambdaMat_def U θstar σSq⟩
  rw [linearOptLambdaVec_apply]
  exact div_pos hσ (sq_pos_of_ne_zero (hw i))

/-- Exact attainment of `optimalRedundancy` by `\Lambda_{\mathrm{opt}}` when all coordinates of
`w = U^\top \theta_\star` are nonzero. -/
theorem toReal_klDiv_linearOptLambdaMat_eq_optimalRedundancy {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, rotatedParam U θstar i ≠ 0) :
    (klDiv (linearTrueMeasure X θstar σSq)
        (linearLNMLMeasure X (linearOptLambdaMat U θstar σSq) σSq)).toReal =
      optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  rw [linearOptLambdaMat_def,
    toReal_klDiv_linearTrue_linearLNML hU hX (fun i ↦ by
      rw [linearOptLambdaVec_apply]; exact div_pos hσ (sq_pos_of_ne_zero (hw i))) θstar hσ,
    optimalRedundancy_linearLNMLFamily hU hX θstar hσ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [linearOptLambdaVec_apply] using
    univariate_kl_eq_at_opt (eigenval_nonneg_of_diag hU hX i) (hw i) hσ

/-- Per-sample optimal redundancy `(1 / n) \mathcal{R}_{\mathrm{opt}} =
\frac{1}{2 n} \sum_{i=1}^d \log(1 + \rho_i w_i^2 / \sigma^2)`. -/
theorem linearRedundancyPerSample_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    linearRedundancyPerSample X U θstar σSq =
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) := by
  rw [linearRedundancyPerSample_def, optimalRedundancy_linearLNMLFamily hU hX θstar hσ]
  ring

/-- **Linear-model `MDL-COMP` formula** over any active coordinate set
`S \subseteq \mathrm{Fin}\, d` containing all nonzero eigenvalues of `X^\top X`. -/
theorem linearMDLComp_eq {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ)
    {S : Finset (Fin d)} (hS : ∀ i : Fin d, ρ i ≠ 0 → i ∈ S)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i ∈ S, rotatedParam U θstar i ≠ 0) :
    linearMDLComp S X U θstar σSq =
      (2 * (n : ℝ))⁻¹ * ∑ i ∈ S, Real.log (ρ i + σSq / (rotatedParam U θstar i) ^ 2) := by
  rw [linearMDLComp_def, optimalRedundancy_linearLNMLFamily hU hX θstar hσ,
    hyperparamCodeLengthOn_def]
  have hsum_restrict :
      ∑ i : Fin d, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) =
        ∑ i ∈ S, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hρ0 : ρ i = 0 := by
      by_contra hne
      exact hi (hS i hne)
    rw [hρ0, zero_mul, zero_div, add_zero, Real.log_one]
  rw [hsum_restrict]
  have hcomb :
      2⁻¹ * (∑ i ∈ S, Real.log (1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq)) +
          2⁻¹ * (∑ i ∈ S, if 0 < linearOptLambdaVec U θstar σSq i
            then Real.log (linearOptLambdaVec U θstar σSq i) else 0) =
        2⁻¹ * ∑ i ∈ S, Real.log (ρ i + σSq / (rotatedParam U θstar i) ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hwi : rotatedParam U θstar i ≠ 0 := hw i hi
    have hwi2 : 0 < (rotatedParam U θstar i) ^ 2 := sq_pos_of_ne_zero hwi
    have hlam_pos : 0 < linearOptLambdaVec U θstar σSq i := by
      rw [linearOptLambdaVec_apply]
      exact div_pos hσ hwi2
    rw [ite_eq_left hlam_pos, linearOptLambdaVec_apply]
    have hρ : 0 ≤ ρ i := eigenval_nonneg_of_diag hU hX i
    have hpos1 : 0 < 1 + ρ i * (rotatedParam U θstar i) ^ 2 / σSq := by
      have : 0 ≤ ρ i * (rotatedParam U θstar i) ^ 2 / σSq := by positivity
      linarith
    rw [← Real.log_mul hpos1.ne' (div_pos hσ hwi2).ne']
    congr 1
    field_simp [hσ.ne', hwi2.ne']
    ring
  rw [hcomb]
  ring

private lemma rank_transpose_mul_self_le_min (X : Matrix (Fin n) (Fin d) ℝ) :
    (Xᵀ * X).rank ≤ min n d := by
  rw [Matrix.rank_transpose_mul_self]
  exact le_min (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height X)
    (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width X)

private lemma nthEigenvalue_eq_zero_of_min_le (X : Matrix (Fin n) (Fin d) ℝ)
    {i : ℕ} (hi_lt : i < d) (hi_ge : min n d ≤ i) :
    (Matrix.isHermitian_conjTranspose_mul_self X).nthEigenvalue i = 0 := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hlt : i < Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hi_lt
  rw [(Matrix.isHermitian_conjTranspose_mul_self X).nthEigenvalue_of_lt hlt]
  exact hpsd.eigenvalues₀_eq_zero_of_rank_le (rank_transpose_mul_self_le_min X) ⟨i, hlt⟩ hi_ge

/-- The number of nonzero eigenvalues of `X^\top X` is at most `\min(n, d)`, so an active index set
`S \subseteq \mathrm{Fin}\, d` of cardinality `\min(n, d)` containing all nonzero eigenvalues
always exists. -/
theorem exists_activeFinset_card_min {X : Matrix (Fin n) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {ρ : Fin d → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hX : Xᵀ * X = diagConjMatrix U ρ) :
    ∃ S : Finset (Fin d), S.card = min n d ∧ ∀ i : Fin d, ρ i ≠ 0 → i ∈ S := by
  classical
  set A : Finset (Fin d) := Finset.univ.filter (fun i ↦ ρ i ≠ 0)
  have hrank_le : (Xᵀ * X).rank ≤ min n d := rank_transpose_mul_self_le_min X
  have hrank_eq : (Xᵀ * X).rank = A.card := by
    have h1 : (Matrix.diagonal ρ).rank = (Xᵀ * X).rank := by
      have hconj : Matrix.diagonal ρ = Uᵀ * (Xᵀ * X) * U := by
        rw [hX, diag_eq_mul_transpose_diag_mul hU]
      have hle1 : (Matrix.diagonal ρ).rank ≤ (Xᵀ * X).rank := by
        rw [hconj]
        exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      have hle2 : (Xᵀ * X).rank ≤ (Matrix.diagonal ρ).rank := by
        rw [hX, diagConjMatrix_def]
        exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      exact le_antisymm hle1 hle2
    rw [← h1, Matrix.rank_diagonal, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hA_le : A.card ≤ min n d := hrank_eq ▸ hrank_le
  have hmin_le : min n d ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_fin] using Nat.min_le_right n d
  obtain ⟨S, hAS, hScard⟩ := Finset.exists_superset_card_eq hA_le hmin_le
  exact ⟨S, hScard, fun i hi ↦ hAS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Orthogonal right eigenbasis `U` of `X^\top X` ordered by decreasing eigenvalues
`Matrix.IsHermitian.nthEigenvalue`. -/
noncomputable def sortedRightEigenbasis (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let hXX := Matrix.isHermitian_conjTranspose_mul_self X
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id
    (fun i : Fin d ↦ e (i.cast (Fintype.card_fin d).symm))

theorem sortedRightEigenbasis_def (X : Matrix (Fin n) (Fin d) ℝ) :
    sortedRightEigenbasis X =
      let hXX := Matrix.isHermitian_conjTranspose_mul_self X
      let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id
        (fun i : Fin d ↦ e (i.cast (Fintype.card_fin d).symm)) := by
  rfl

/-- **Canonical spectral decomposition of `X^\top X`** using `sortedRightEigenbasis`
and decreasingly sorted `Matrix.IsHermitian.nthEigenvalue`. -/
theorem transpose_mul_self_eq_diagConjMatrix_sorted (X : Matrix (Fin n) (Fin d) ℝ) :
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    let U : Matrix (Fin d) (Fin d) ℝ := sortedRightEigenbasis X
    U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      Xᵀ * X = diagConjMatrix U (fun i : Fin d ↦ hXX.nthEigenvalue i.val) := by
  intro hXX U
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let e' : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans e
  have hU_orth : (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) ∈
      Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.coe_star] using Unitary.coe_mul_star_self hXX.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    dsimp only [U, hXX]
    rw [sortedRightEigenbasis_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hsum := Equiv.sum_comp e' (fun k ↦
      (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i k *
        (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k)
    have horth := hU_orth
    rw [Matrix.mem_orthogonalGroup_iff] at horth
    have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) horth
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, e', Equiv.trans_apply,
      finCongr_apply] using hsum.trans hmul
  refine ⟨hU_mem, ?_⟩
  have hspec : Xᵀ * X = diagConjMatrix (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
      hXX.eigenvalues := by
    rw [diagConjMatrix_def]
    have hs := hXX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial
        (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ),
      RCLike.ofReal_real_eq_id, Function.id_comp] at hs
    conv_lhs at hs => rw [Matrix.conjTranspose_eq_transpose_of_trivial X]
    exact hs
  conv_lhs => rw [hspec]
  rw [diagConjMatrix_def, diagConjMatrix_def]
  ext i j
  dsimp only [U]
  rw [sortedRightEigenbasis_def]
  dsimp only
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← Equiv.sum_comp e' (fun k ↦
    (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i k * hXX.eigenvalues k *
      (hXX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heig : hXX.eigenvalues (e' k) = hXX.nthEigenvalue k.val := by
    have h1 := hXX.eigenvalues_apply_equivOfCardEq (i := k.cast (Fintype.card_fin d).symm)
    have h2 : hXX.nthEigenvalue k.val = hXX.eigenvalues₀ (k.cast (Fintype.card_fin d).symm) := by
      rw [hXX.nthEigenvalue_of_lt (by simpa only [Fintype.card_fin] using k.isLt)]
      rfl
    simpa only [e', e, Equiv.trans_apply, finCongr_apply, h2] using h1
  rw [heig]
  simp only [e', e, Equiv.trans_apply, finCongr_apply]

/-- **Sorted `\min(n, d)` form of per-sample optimal redundancy** summing over
`i \in \mathrm{Finset.range}(\min n d)` using `Matrix.IsHermitian.nthEigenvalue`. -/
theorem linearRedundancyPerSample_eq_sum_range_min (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    let U : Matrix (Fin d) (Fin d) ℝ := sortedRightEigenbasis X
    linearRedundancyPerSample X U θstar σSq =
      (2 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (min n d),
        Real.log (1 + hXX.nthEigenvalue i *
          (if h : i < d then rotatedParam U θstar ⟨i, h⟩ else 0) ^ 2 / σSq) := by
  intro hXX U
  obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted X
  rw [linearRedundancyPerSample_eq hU hX θstar hσ]
  congr 1
  have hsum : (∑ i : Fin d,
      Real.log (1 + hXX.nthEigenvalue i.val * (rotatedParam U θstar i) ^ 2 / σSq)) =
      ∑ i ∈ Finset.range d, if h : i < d then
        Real.log (1 + hXX.nthEigenvalue i * (rotatedParam U θstar ⟨i, h⟩) ^ 2 / σSq)
      else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
  rw [hsum]
  symm
  calc
    ∑ i ∈ Finset.range (min n d),
        Real.log (1 + hXX.nthEigenvalue i *
          (if h : i < d then rotatedParam U θstar ⟨i, h⟩ else 0) ^ 2 / σSq)
      = ∑ i ∈ Finset.range (min n d), if h : i < d then
          Real.log (1 + hXX.nthEigenvalue i * (rotatedParam U θstar ⟨i, h⟩) ^ 2 / σSq)
        else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkd : k < d := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.min_le_right n d)
          simp only [hkd, ↓reduceDIte]
    _ = ∑ i ∈ Finset.range d, if h : i < d then
          Real.log (1 + hXX.nthEigenvalue i * (rotatedParam U θstar ⟨i, h⟩) ^ 2 / σSq)
        else 0 := by
          refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right n d)) fun k hk hnot ↦ ?_
          have hkd : k < d := Finset.mem_range.mp hk
          have hge : min n d ≤ k := Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hnot)
          simp only [hkd, ↓reduceDIte]
          rw [nthEigenvalue_eq_zero_of_min_le X hkd hge, zero_mul, zero_div, add_zero,
            Real.log_one]

/-- **Sorted `\min(n, d)` form of linear-model `MDL-COMP`** summing over
`i \in \mathrm{Finset.range}(\min n d)` using `Matrix.IsHermitian.nthEigenvalue`. -/
theorem linearMDLComp_eq_sum_range_min (X : Matrix (Fin n) (Fin d) ℝ)
    {θstar : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hσ : 0 < σSq)
    (hw : ∀ i : Fin d, i.val < min n d → rotatedParam (sortedRightEigenbasis X) θstar i ≠ 0) :
    let hXX := Matrix.isHermitian_conjTranspose_mul_self X
    let U : Matrix (Fin d) (Fin d) ℝ := sortedRightEigenbasis X
    let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.val < min n d)
    linearMDLComp S X U θstar σSq =
      (2 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (min n d),
        Real.log (hXX.nthEigenvalue i +
          σSq / (if h : i < d then rotatedParam U θstar ⟨i, h⟩ else 0) ^ 2) := by
  intro hXX U S
  obtain ⟨hU, hX⟩ := transpose_mul_self_eq_diagConjMatrix_sorted X
  have hS : ∀ i : Fin d, hXX.nthEigenvalue i.val ≠ 0 → i ∈ S := by
    intro i hne
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hge
    exact hne (nthEigenvalue_eq_zero_of_min_le X i.isLt (Nat.le_of_not_lt hge))
  have hhw : ∀ i ∈ S, rotatedParam U θstar i ≠ 0 := fun i hi ↦
    hw i (Finset.mem_filter.mp hi).2
  rw [linearMDLComp_eq hU hX hS hσ hhw]
  congr 1
  refine Finset.sum_nbij (fun i : Fin d ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro k hk
    have hk_lt : k < min n d := Finset.mem_range.mp hk
    have hk_d : k < d := lt_of_lt_of_le hk_lt (Nat.min_le_right n d)
    exact ⟨⟨k, hk_d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  · intro i _
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rfl

end LinearMDLComplexity

end Papers.arxiv_2006_10189
