module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10623.Defs
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF
import PaperLib.InformationTheory.Renyi.Barenblatt
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.MultivariateT.Moments

/-!
# Multivariate Student-$t$ and $q$-Normal Laws, Maximum Entropy, and Block Marginals

Probabilistic and information-theoretic properties of multivariate Student-$t$ and $q$-normal laws
on `EuclideanSpace ℝ ι`, including Gamma-scale Gaussian mixtures, moments and covariances, the
Rényi and Tsallis maximum entropy principle, repaired block marginals, and an unscaled-marginal
counterexample under standard Lean axioms.

## Main declarations

- Student-$t$: `studentTPDFReal_eq_multivariateTPDFReal`, `studentTMeasure_eq_multivariateTMeasure`,
  `studentTMeasure_eq_bind_gammaMeasure`, `isProbabilityDensity_studentTPDFReal`,
  `isProbabilityMeasure_studentTMeasure`, `integral_id_studentTMeasure`,
  `memLp_two_id_studentTMeasure`, `covMatrix_studentTMeasure`, `studentTMeasure_map_fst`,
  `studentTMeasure_map_snd`.
- $q$-normal: `qNormalNormConst_eq_sqrt_det_mul`,
  `qNormalPDFReal_one_add_two_div_eq_studentTPDFReal`,
  `qNormalMeasure_one_add_two_div_eq_studentTMeasure`, `qNormalPDFReal_eq_studentTPDFReal`,
  `qNormalMeasure_eq_studentTMeasure`, `qNormalNormConst_one`, `qNormalPDFReal_one`,
  `qNormalMeasure_one`, `qNormalNormConst_pos`, `integrable_qNormalUnnormPDF`,
  `isProbabilityDensity_qNormalPDFReal`, `isProbabilityMeasure_qNormalMeasure`,
  `memLp_two_id_qNormalMeasure`, `integral_id_qNormalMeasure`, `covMatrix_qNormalMeasure`.
- Maximum entropy & marginals: `integrable_rpow_of_isProbabilityDensity_memLp_two`,
  `renyiDiffEntropy_le_qNormalPDFReal`, `renyiDiffEntropy_eq_qNormalPDFReal_iff`,
  `tsallisDiffEntropy_le_qNormalPDFReal`, `renyiDiffEntropy_le_qNormalPDFReal_zero`,
  `tsallisDiffEntropy_le_qNormalPDFReal_zero`, `qNormalMeasure_map_fst`, `qNormalMeasure_map_snd`,
  `qNormalMeasure_map_fst_ne_unscaled_counterexample`.

## Source correspondence

- `paper_eng.tex`, Section 4, Definition 4.2 (L611--626): $q$-normal normalization, Student-$t$ and
  Gaussian correspondences, and covariance formula.
- `paper_eng.tex`, Lemma 4.4 (L643--650): `renyiDiffEntropy_le_qNormalPDFReal`,
  `tsallisDiffEntropy_le_qNormalPDFReal`, and centered `*_zero` specializations.
- `paper_eng.tex`, Lemma 4.5 (L653--660): `studentTMeasure_map_fst`,
  `studentTMeasure_map_snd`.
- `paper_eng.tex`, Corollary 4.5.1 (L662--665): `qNormalMeasure_map_fst`,
  `qNormalMeasure_map_snd`, `qNormalMeasure_map_fst_ne_unscaled_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for the missing scale factor `qNormalMarginalScaleFactor`
in Corollary 4.5.1, refuted by `qNormalMeasure_map_fst_ne_unscaled_counterexample`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Multivariate Student-$t$ Mixture Representation, Moments, and Marginals -/

section StudentT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `0 < ν` and `S.PosDef`, `studentTPDFReal` agrees with `multivariateTPDFReal`. -/
theorem studentTPDFReal_eq_multivariateTPDFReal {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    studentTPDFReal ν μ S = TauCeti.Probability.multivariateTPDFReal μ S ν := by
  ext x; rw [studentTPDFReal_def, TauCeti.Probability.multivariateTPDFReal_of_posDef μ hν hS x]
  dsimp only; congr 1; congr 1 <;> ring

/-- Strict positivity of `studentTPDFReal ν μ S` for `0 < ν` and positive-definite `S`. -/
theorem studentTPDFReal_pos {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 < studentTPDFReal ν μ S x := by
  rw [studentTPDFReal_eq_multivariateTPDFReal hν μ hS]
  exact TauCeti.Probability.multivariateTPDFReal_pos μ hν hS x

private lemma quadForm_inv_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change 0 ≤ (S⁻¹ *ᵥ v.ofLp) ⬝ᵥ v.ofLp; rw [dotProduct_comm]
  simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- Continuity of `studentTPDFReal ν μ S` for `0 < ν` and positive-definite `S`. -/
theorem continuous_studentTPDFReal {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Continuous (studentTPDFReal ν μ S) := by
  rw [show studentTPDFReal ν μ S = fun x ↦
    Real.Gamma ((ν + Fintype.card ι) / 2) /
      (Real.Gamma (ν / 2) * (ν * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
      (1 + ν⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) ^ (-(ν + Fintype.card ι) / 2)
    from funext (studentTPDFReal_def ν μ S)]
  refine continuous_const.mul (Continuous.rpow_const ?_ fun x ↦ Or.inl ?_)
  · exact continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).inner
      (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))))
  · have := quadForm_inv_nonneg hS (x - μ); positivity

/-- Agreement of `studentTMeasure ν μ S` with `TauCeti.Probability.multivariateTMeasure μ S ν`. -/
theorem studentTMeasure_eq_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    studentTMeasure ν μ S = TauCeti.Probability.multivariateTMeasure μ S ν := by
  rw [studentTMeasure_def, TauCeti.Probability.multivariateTMeasure_eq_withDensity μ hν hS]
  congr 1; ext x
  rw [TauCeti.Probability.multivariateTPDF_eq_ofReal,
    studentTPDFReal_eq_multivariateTPDFReal hν μ hS]

/-- Gamma-scale Gaussian mixture representation of `studentTMeasure ν μ S`: mixing
`multivariateGaussian μ (τ⁻¹ • S)` over `τ ~ Gamma(ν / 2, ν / 2)` yields `studentTMeasure ν μ S`. -/
theorem studentTMeasure_eq_bind_gammaMeasure {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    studentTMeasure ν μ S = (ProbabilityTheory.gammaMeasure (ν / 2) (ν / 2)).bind
      (fun τ ↦ multivariateGaussian μ (τ⁻¹ • S)) := by
  rw [studentTMeasure_eq_multivariateTMeasure hν μ hS]
  have h := TauCeti.Probability.multivariateTMeasure_smul_eq_bind_gammaMeasure μ hS.posSemidef hν hν
  rwa [div_self hν.ne', one_smul] at h

/-- For `0 < ν` and positive-definite `S`, `studentTPDFReal ν μ S` is a probability density. -/
theorem isProbabilityDensity_studentTPDFReal {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.IsProbabilityDensity (studentTPDFReal ν μ S) := by
  rw [InformationTheory.isProbabilityDensity_iff]
  have hprob : IsProbabilityMeasure (studentTMeasure ν μ S) := by
    rw [studentTMeasure_eq_multivariateTMeasure hν μ hS]
    exact TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ hν hS.posSemidef
  refine ⟨studentTPDFReal_nonneg hν μ hS,
    TauCeti.Probability.integrable_of_eq_withDensity (studentTMeasure_def ν μ S)
      (measurable_studentTPDFReal ν μ S).aemeasurable
      (Filter.Eventually.of_forall (studentTPDFReal_nonneg hν μ hS)), ?_⟩
  rw [studentTPDFReal_eq_multivariateTPDFReal hν μ hS]
  exact TauCeti.Probability.integral_multivariateTPDFReal_eq_one μ hν hS

/-- For `0 < ν` and positive-definite `S`, `studentTMeasure ν μ S` is a probability measure. -/
theorem isProbabilityMeasure_studentTMeasure {ν : ℝ} (hν : 0 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsProbabilityMeasure (studentTMeasure ν μ S) := by
  rw [studentTMeasure_def]
  exact (isProbabilityDensity_studentTPDFReal hν μ hS).isProbabilityMeasure_withDensity

/-- Bochner integrability of the identity under `studentTMeasure ν μ S` when `1 < ν`. -/
theorem integrable_id_studentTMeasure {ν : ℝ} (hν : 1 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Integrable id (studentTMeasure ν μ S) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  rw [studentTMeasure_eq_multivariateTMeasure hν0 μ hS]
  exact (TauCeti.Probability.integrable_id_multivariateTMeasure_iff hν0 hS.posSemidef).mpr
    (Or.inr hν)

/-- Exact first moment `∫ x, x ∂studentTMeasure ν μ S = μ` when `1 < ν`. -/
theorem integral_id_studentTMeasure {ν : ℝ} (hν : 1 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : ∫ x, x ∂studentTMeasure ν μ S = μ := by
  rw [studentTMeasure_eq_multivariateTMeasure (zero_lt_one.trans hν) μ hS]
  exact TauCeti.Probability.integral_id_multivariateTMeasure hν hS.posSemidef

/-- Square-integrability of the identity under `studentTMeasure ν μ S` when `2 < ν`. -/
theorem memLp_two_id_studentTMeasure {ν : ℝ} (hν : 2 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : MemLp id 2 (studentTMeasure ν μ S) := by
  rw [studentTMeasure_eq_multivariateTMeasure (by linarith) μ hS]
  exact TauCeti.Probability.memLp_two_id_multivariateTMeasure hν hS.posSemidef

/-- Exact covariance matrix `Cov(studentTMeasure ν μ S) = (ν / (ν - 2)) • S` when `2 < ν`. -/
theorem covMatrix_studentTMeasure {ν : ℝ} (hν : 2 < ν) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    TauCeti.covMatrix (studentTMeasure ν μ S) = (ν / (ν - 2)) • S := by
  rw [studentTMeasure_eq_multivariateTMeasure (by linarith) μ hS]
  exact TauCeti.Probability.covMatrix_multivariateTMeasure hν hS.posSemidef

/-- First-block marginal closure of `studentTMeasure ν μ S`. -/
theorem studentTMeasure_map_fst {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {ν : ℝ} (hν : 0 < ν)
    (μ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef) :
    (studentTMeasure ν μ S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      studentTMeasure ν (EuclideanSpace.sumEquivProd μ).1 S.toBlocks₁₁ := by
  let L : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.of fun i j ↦ if j = Sum.inl i then 1 else 0
  have hL : ∀ x, L.toEuclideanLin x = (EuclideanSpace.sumEquivProd x).1 := fun x ↦ by
    ext i; simp [L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hcov : L * S * Lᵀ = S.toBlocks₁₁ := by ext i j; simp [L, Matrix.mul_apply, Matrix.toBlocks₁₁]
  have hS11 : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  rw [studentTMeasure_eq_multivariateTMeasure hν μ hS,
    studentTMeasure_eq_multivariateTMeasure hν _ hS11,
    show (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ (EuclideanSpace.sumEquivProd x).1) =
      fun x ↦ L.toEuclideanLin x + 0 from funext fun x ↦ by rw [add_zero, hL],
    TauCeti.Probability.map_affine_multivariateTMeasure μ hS.posSemidef ν L 0, add_zero, hL, hcov]

/-- Second-block marginal closure of `studentTMeasure ν μ S`. -/
theorem studentTMeasure_map_snd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {ν : ℝ} (hν : 0 < ν)
    (μ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef) :
    (studentTMeasure ν μ S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      studentTMeasure ν (EuclideanSpace.sumEquivProd μ).2 S.toBlocks₂₂ := by
  let L : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.of fun i j ↦ if j = Sum.inr i then 1 else 0
  have hL : ∀ x, L.toEuclideanLin x = (EuclideanSpace.sumEquivProd x).2 := fun x ↦ by
    ext i; simp [L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hcov : L * S * Lᵀ = S.toBlocks₂₂ := by ext i j; simp [L, Matrix.mul_apply, Matrix.toBlocks₂₂]
  have hS22 : S.toBlocks₂₂.PosDef := hS.submatrix Sum.inr_injective
  rw [studentTMeasure_eq_multivariateTMeasure hν μ hS,
    studentTMeasure_eq_multivariateTMeasure hν _ hS22,
    show (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ (EuclideanSpace.sumEquivProd x).2) =
      fun x ↦ L.toEuclideanLin x + 0 from funext fun x ↦ by rw [add_zero, hL],
    TauCeti.Probability.map_affine_multivariateTMeasure μ hS.posSemidef ν L 0, add_zero, hL, hcov]

end StudentT

/-! ### 2. Multivariate $q$-Normal Normalization, Correspondences, and Moments -/

section QNormal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma inv_smul_posDef {c : ℝ} (hc : c ≠ 0) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (c • S)⁻¹ = c⁻¹ • S⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc,
    S.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), one_smul])

private lemma posDef_sqrt_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef ∧ (CFC.sqrt S).det = Real.sqrt S.det := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det = Real.sqrt S.det :=
    ((Real.sqrt_eq_iff_mul_self_eq hS.det_pos.le hpsd.det_nonneg).mpr
      (by rw [← Matrix.det_mul, hmul])).symm
  exact ⟨hpsd.posDef_iff_det_ne_zero.mpr (by rw [hdet]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'),
    hdet⟩

private lemma integral_and_integrable_qNormalUnnormPDF (q : ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ ι, qNormalUnnormPDF q μ S x) =
        Real.sqrt S.det * qNormalNormConst q (1 : Matrix ι ι ℝ) ∧
      (Integrable (qNormalUnnormPDF q μ S) volume ↔
        Integrable (qNormalUnnormPDF q 0 (1 : Matrix ι ι ℝ)) volume) := by
  obtain ⟨hL, hLdet⟩ := posDef_sqrt_of_posDef hS
  let B := (CFC.sqrt S)⁻¹.toEuclideanCLE hL.inv.det_pos.ne'
  let φ : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι := (Homeomorph.subRight μ).trans B.toHomeomorph
  have hBdet : LinearMap.det (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      (Real.sqrt S.det)⁻¹ := by
    rw [Matrix.det_toEuclideanCLE, Matrix.det_nonsing_inv, hLdet, Ring.inverse_eq_inv]
  have hdet_ne : LinearMap.det (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by
    rw [hBdet]; exact inv_ne_zero (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hmap_φ : (volume : Measure (EuclideanSpace ℝ ι)).map φ =
      ENNReal.ofReal (Real.sqrt S.det) • volume := by
    have hcomp : (φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        (B : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) ∘ (fun x ↦ x - μ) := rfl
    rw [hcomp, ← Measure.map_map (f := fun x ↦ x - μ) B.continuous.measurable (by fun_prop),
      map_sub_right_eq_self]
    change (volume : Measure (EuclideanSpace ℝ ι)).map
      (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = _
    simpa only [hBdet, inv_inv, abs_of_pos (Real.sqrt_pos.mpr hS.det_pos)] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (EuclideanSpace ℝ ι)) hdet_ne
  have hpt : qNormalUnnormPDF q μ S = (qNormalUnnormPDF q 0 (1 : Matrix ι ι ℝ)) ∘ φ := by
    ext x; rw [Function.comp_apply, qNormalUnnormPDF_def, qNormalUnnormPDF_def, sub_zero, inv_one,
      toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    change qExpReal q (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) =
      qExpReal q (-‖B (x - μ)‖ ^ 2)
    rw [Matrix.toEuclideanCLE_apply, ← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S)⁻¹ (1 : Matrix ι ι ℝ) (x - μ)
    rw [toEuclideanLin_one_apply, Matrix.mul_one, hL.inv.isHermitian.eq, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg] at h1
    rw [h1]
  refine ⟨?_, ?_⟩
  · rw [hpt, Function.comp_def, ← φ.measurableEmbedding.integral_map, hmap_φ,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
      qNormalNormConst_def]
  · rw [hpt, ← φ.measurableEmbedding.integrable_map_iff, hmap_φ]
    exact integrable_smul_measure
      ((ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)).ne') ENNReal.ofReal_ne_top

/-- Scale-determinant factorization `qNormalNormConst q S = √(det S) * qNormalNormConst q 1`. -/
theorem qNormalNormConst_eq_sqrt_det_mul (q : ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    qNormalNormConst q S = Real.sqrt S.det * qNormalNormConst q (1 : Matrix ι ι ℝ) := by
  rw [qNormalNormConst_def]; exact (integral_and_integrable_qNormalUnnormPDF q 0 hS).1

/-- Pointwise equivalence between `qNormalPDFReal (1 + 2 / (ν + n)) μ S` and
`studentTPDFReal ν μ (((ν + n) / (2 * ν)) • S)`. -/
theorem qNormalPDFReal_one_add_two_div_eq_studentTPDFReal {ν : ℝ} (hν : 0 < ν)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let n : ℝ := Fintype.card ι
    qNormalPDFReal (1 + 2 / (ν + n)) μ S = studentTPDFReal ν μ (((ν + n) / (2 * ν)) • S) := by
  intro n
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hνn : 0 < ν + n := by positivity
  set q := 1 + 2 / (ν + n); set c := (ν + n) / (2 * ν)
  have hc : 0 < c := by positivity
  have hSc : (c • S).PosDef := hS.smul hc
  have hq1 : q ≠ 1 := (by dsimp only [q]; linarith [div_pos two_pos hνn] : 1 < q).ne'
  have h1q : 1 - q = -2 / (ν + n) := by dsimp only [q]; ring
  have h1q_inv : (1 - q)⁻¹ = -(ν + n) / 2 := by rw [h1q]; field_simp
  let K : ℝ := Real.Gamma ((ν + n) / 2) /
    (Real.Gamma (ν / 2) * (ν * Real.pi) ^ (n / 2) * Real.sqrt (c • S).det)
  have hpt : ∀ (m x : EuclideanSpace ℝ ι),
      studentTPDFReal ν m (c • S) x = K * qNormalUnnormPDF q m S x := fun m x ↦ by
    rw [studentTPDFReal_def, qNormalUnnormPDF_def, qExpReal_of_ne_one hq1]; dsimp only [n]
    have hquad_eq : ν⁻¹ * ⟪x - m, (c • S)⁻¹.toEuclideanLin (x - m)⟫ =
        (1 - q) * (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
      rw [inv_smul_posDef hc.ne' hS, map_smul, LinearMap.smul_apply, real_inner_smul_right, h1q]
      dsimp only [c]; field_simp
    have hbase_pos : 0 < 1 + (1 - q) * (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
      rw [← hquad_eq]; have := quadForm_inv_nonneg hSc (x - m); positivity
    rw [max_eq_left hbase_pos.le, hquad_eq, h1q_inv]
  have hnorm : qNormalNormConst q S = K⁻¹ := by
    have h1 : ∫ x, studentTPDFReal ν 0 (c • S) x = K * qNormalNormConst q S := by
      rw [qNormalNormConst_def, show (fun x ↦ studentTPDFReal ν 0 (c • S) x) =
        fun x ↦ K * qNormalUnnormPDF q 0 S x from funext (hpt 0), integral_const_mul]
    rw [(isProbabilityDensity_studentTPDFReal hν 0 hSc).integral_eq_one] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  ext x; rw [qNormalPDFReal_def, hnorm, inv_inv, hpt μ x]

/-- Measure-level equivalence between `qNormalMeasure (1 + 2 / (ν + n)) μ S` and
`studentTMeasure ν μ (((ν + n) / (2 * ν)) • S)`. -/
theorem qNormalMeasure_one_add_two_div_eq_studentTMeasure {ν : ℝ} (hν : 0 < ν)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let n : ℝ := Fintype.card ι
    qNormalMeasure (1 + 2 / (ν + n)) μ S = studentTMeasure ν μ (((ν + n) / (2 * ν)) • S) := by
  intro n
  rw [qNormalMeasure_def, studentTMeasure_def,
    qNormalPDFReal_one_add_two_div_eq_studentTPDFReal hν μ hS]

/-- Pointwise Student-$t$ representation of `qNormalPDFReal q μ S` across `1 < q` and
`n * (q - 1) < 2`, with `ν = (2 - n * (q - 1)) / (q - 1)`. -/
theorem qNormalPDFReal_eq_studentTPDFReal {q : ℝ} (hq1 : 1 < q)
    (hqn : (Fintype.card ι : ℝ) * (q - 1) < 2) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let n : ℝ := Fintype.card ι
    qNormalPDFReal q μ S =
      studentTPDFReal ((2 - n * (q - 1)) / (q - 1)) μ ((2 - n * (q - 1))⁻¹ • S) := by
  intro n
  set ν := (2 - n * (q - 1)) / (q - 1)
  have hν : 0 < ν := div_pos (sub_pos.mpr hqn) (sub_pos.mpr hq1)
  have hq_eq : 1 + 2 / (ν + n) = q := by dsimp only [ν]; field_simp; ring
  have hc_eq : (ν + n) / (2 * ν) = (2 - n * (q - 1))⁻¹ := by dsimp only [ν]; field_simp; ring
  have hmain := qNormalPDFReal_one_add_two_div_eq_studentTPDFReal hν μ hS; dsimp only at hmain
  change qNormalPDFReal (1 + 2 / (ν + n)) μ S = studentTPDFReal ν μ (((ν + n) / (2 * ν)) • S)
    at hmain
  rwa [hq_eq, hc_eq] at hmain

/-- Measure-level Student-$t$ representation of `qNormalMeasure q μ S` across `1 < q` and
`n * (q - 1) < 2`. -/
theorem qNormalMeasure_eq_studentTMeasure {q : ℝ} (hq1 : 1 < q)
    (hqn : (Fintype.card ι : ℝ) * (q - 1) < 2) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let n : ℝ := Fintype.card ι
    qNormalMeasure q μ S =
      studentTMeasure ((2 - n * (q - 1)) / (q - 1)) μ ((2 - n * (q - 1))⁻¹ • S) := by
  intro n
  rw [qNormalMeasure_def, studentTMeasure_def, qNormalPDFReal_eq_studentTPDFReal hq1 hqn μ hS]

private lemma gaussianPDFReal_half_smul_eq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ ((2⁻¹ : ℝ) • S) x =
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det)⁻¹ * qNormalUnnormPDF 1 μ S x := by
  set n : ℝ := (Fintype.card ι : ℝ)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, qNormalUnnormPDF_def, qExpReal_one]
  dsimp only
  have hexp : -⟪x - μ, ((2⁻¹ : ℝ) • S)⁻¹.toEuclideanLin (x - μ)⟫ / 2 =
      -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    have hinv : ((2⁻¹ : ℝ) • S)⁻¹ = (2 : ℝ) • S⁻¹ := by
      rw [inv_smul_posDef (by norm_num) hS]; norm_num
    rw [hinv, map_smul, LinearMap.smul_apply, real_inner_smul_right]; ring
  rw [hexp, Matrix.det_smul, Real.mul_rpow (by positivity) hS.det_pos.le,
    Real.mul_rpow (by norm_num) Real.pi_pos.le, ← Real.rpow_natCast (2⁻¹ : ℝ),
    ← Real.rpow_mul (by norm_num),
    show (2⁻¹ : ℝ) ^ ((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2)) = (2 : ℝ) ^ (n / 2) by
      rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; dsimp only [n]; ring,
    Real.sqrt_eq_rpow,
    show S.det ^ (-(1 : ℝ) / 2) = (S.det ^ (1 / (2 : ℝ)))⁻¹ by
      rw [← Real.rpow_neg hS.det_pos.le]; congr 1; ring,
    show Real.pi ^ (-(Fintype.card ι : ℝ) / 2) = (Real.pi ^ (n / 2))⁻¹ by
      rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; dsimp only [n]; ring, mul_inv]
  have hcancel : (2 : ℝ) ^ (-n / 2) * (2 : ℝ) ^ (n / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero]
  congr 1
  change (2 : ℝ) ^ (-n / 2) * (Real.pi ^ (n / 2))⁻¹ *
    ((2 : ℝ) ^ (n / 2) * (S.det ^ (1 / (2 : ℝ)))⁻¹) = _
  linear_combination ((Real.pi ^ (n / 2))⁻¹ * (S.det ^ (1 / (2 : ℝ)))⁻¹) * hcancel

/-- At `q = 1`, `qNormalNormConst 1 S = π ^ (n / 2) * √(det S)`. -/
theorem qNormalNormConst_one {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    qNormalNormConst 1 S = Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det := by
  have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (hS.smul (by norm_num : (0 : ℝ) < 2⁻¹)) 0
  rw [TauCeti.Probability.multivariateGaussianPDF_def] at hwd
  have hm := TauCeti.Probability.measureReal_withDensity_ofReal (μ := volume) (s := Set.univ)
    (ρ := TauCeti.Probability.multivariateGaussianPDFReal 0 ((2⁻¹ : ℝ) • S))
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _))
    MeasurableSet.univ
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aemeasurable
  rw [setIntegral_univ, ← hwd, probReal_univ,
    show (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 ((2⁻¹ : ℝ) • S) x) = _
      from funext (gaussianPDFReal_half_smul_eq 0 hS),
    integral_const_mul, ← qNormalNormConst_def] at hm
  have hpos : 0 < Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hS.det_pos)
  linarith [(inv_mul_eq_iff_eq_mul₀ hpos.ne').mp hm.symm]

/-- At `q = 1`, `qNormalPDFReal 1 μ S` equals `multivariateGaussianPDFReal μ ((2⁻¹ : ℝ) • S)`. -/
theorem qNormalPDFReal_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    qNormalPDFReal 1 μ S = TauCeti.Probability.multivariateGaussianPDFReal μ ((2⁻¹ : ℝ) • S) := by
  ext x; rw [qNormalPDFReal_def, qNormalNormConst_one hS, gaussianPDFReal_half_smul_eq μ hS]

/-- At `q = 1`, `qNormalMeasure 1 μ S` equals `multivariateGaussian μ ((2⁻¹ : ℝ) • S)`. -/
theorem qNormalMeasure_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    qNormalMeasure 1 μ S = multivariateGaussian μ ((2⁻¹ : ℝ) • S) := by
  rw [qNormalMeasure_def, qNormalPDFReal_one μ hS,
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (hS.smul (by norm_num : (0 : ℝ) < 2⁻¹)) μ,
    TauCeti.Probability.multivariateGaussianPDF_def]

private lemma continuous_qNormalUnnormPDF_of_posDef (q : ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Continuous (qNormalUnnormPDF q μ S) := by
  have hqc : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) :=
    (continuous_id.sub continuous_const).inner
      (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  rcases lt_trichotomy q 1 with hq | rfl | hq
  · rw [show qNormalUnnormPDF q μ S = fun x ↦
      (max (1 + (1 - q) * (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)) 0) ^ (1 - q)⁻¹
      from funext fun x ↦ by rw [qNormalUnnormPDF_def, qExpReal_of_ne_one hq.ne]]
    exact ((continuous_const.add (continuous_const.mul hqc.neg)).max
      continuous_const).rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr (sub_pos.mpr hq).le)
  · rw [show qNormalUnnormPDF 1 μ S = fun x ↦ Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
      from funext fun x ↦ by rw [qNormalUnnormPDF_def, qExpReal_one]]
    exact Real.continuous_exp.comp hqc.neg
  · rw [show qNormalUnnormPDF q μ S = fun x ↦
      (max (1 + (1 - q) * (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)) 0) ^ (1 - q)⁻¹
      from funext fun x ↦ by rw [qNormalUnnormPDF_def, qExpReal_of_ne_one hq.ne']]
    refine ((continuous_const.add (continuous_const.mul hqc.neg)).max
      continuous_const).rpow_const fun x ↦ Or.inl ?_
    have hpos : 0 < 1 + (1 - q) * (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) := by
      have := quadForm_inv_nonneg hS (x - μ); nlinarith
    exact (lt_max_of_lt_left hpos).ne'

/-- Continuity of `qNormalPDFReal q μ S` on `EuclideanSpace ℝ ι` for positive-definite `S`. -/
theorem continuous_qNormalPDFReal (q : ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Continuous (qNormalPDFReal q μ S) := by
  rw [show qNormalPDFReal q μ S = fun x ↦ (qNormalNormConst q S)⁻¹ * qNormalUnnormPDF q μ S x
    from funext (qNormalPDFReal_def q μ S)]
  exact continuous_const.mul (continuous_qNormalUnnormPDF_of_posDef q μ hS)

private lemma integrable_and_pos_qNormalUnnormPDF_of_lt {q : ℝ}
    (hq : (Fintype.card ι : ℝ) * (q - 1) < 2) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (qNormalUnnormPDF q μ S) volume ∧ 0 < qNormalNormConst q S := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hcs : HasCompactSupport (qNormalUnnormPDF q 0 (1 : Matrix ι ι ℝ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (Real.sqrt (1 - q)⁻¹)) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
      have hsq : (1 - q)⁻¹ < ‖x‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (inv_nonneg.mpr h1q.le), Real.sqrt_nonneg (1 - q)⁻¹]
      have hneg : 1 + (1 - q) * (-⟪x - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - 0)⟫) ≤ 0 := by
        rw [sub_zero, inv_one, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
        have hmul := mul_lt_mul_of_pos_left hsq h1q; rw [mul_inv_cancel₀ h1q.ne'] at hmul; linarith
      exact hx (by rw [qNormalUnnormPDF_def, qExpReal_of_ne_one hq1.ne, max_eq_right hneg,
        Real.zero_rpow (inv_ne_zero h1q.ne')])
    have hint1 : Integrable (qNormalUnnormPDF q 0 (1 : Matrix ι ι ℝ)) volume :=
      (continuous_qNormalUnnormPDF_of_posDef q 0
        Matrix.PosDef.one).integrable_of_hasCompactSupport hcs
    have hpos1 : 0 < qNormalNormConst q (1 : Matrix ι ι ℝ) := by
      rw [qNormalNormConst_def,
        integral_pos_iff_support_of_nonneg (qNormalUnnormPDF_nonneg q 0 1) hint1]
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ ι)
        (Real.sqrt_pos.mpr (inv_pos.mpr h1q))) (measure_mono fun x hx ↦ ?_)
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hsq : ‖x‖ ^ 2 < (1 - q)⁻¹ := by
        nlinarith [Real.sq_sqrt (inv_nonneg.mpr h1q.le), norm_nonneg x]
      have hbase : 0 < 1 + (1 - q) * (-⟪x - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - 0)⟫) := by
        rw [sub_zero, inv_one, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
        have hmul := mul_lt_mul_of_pos_left hsq h1q; rw [mul_inv_cancel₀ h1q.ne'] at hmul; linarith
      rw [Function.mem_support, qNormalUnnormPDF_def]; exact (qExpReal_pos_of_pos hbase).ne'
    exact ⟨(integral_and_integrable_qNormalUnnormPDF q μ hS).2.mpr hint1,
      by rw [qNormalNormConst_eq_sqrt_det_mul q hS];
         exact mul_pos (Real.sqrt_pos.mpr hS.det_pos) hpos1⟩
  · have hpos : ∀ {M : Matrix ι ι ℝ}, M.PosDef → 0 < qNormalNormConst 1 M := fun hM ↦ by
      rw [qNormalNormConst_one hM]
      exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hM.det_pos)
    exact ⟨(integral_and_integrable_qNormalUnnormPDF 1 μ hS).2.mpr (Integrable.of_integral_ne_zero
      (by rw [← qNormalNormConst_def]; exact (hpos Matrix.PosDef.one).ne')), hpos hS⟩
  · set n : ℝ := (Fintype.card ι : ℝ); set ν := (2 - n * (q - 1)) / (q - 1)
    have hν : 0 < ν := div_pos (sub_pos.mpr hq) (sub_pos.mpr hq1)
    have hSt : ((2 - n * (q - 1))⁻¹ • S).PosDef := hS.smul (inv_pos.mpr (sub_pos.mpr hq))
    have heq := qNormalPDFReal_eq_studentTPDFReal hq1 hq μ hS; dsimp only at heq
    have hpos : 0 < qNormalNormConst q S := by
      by_contra hle; push Not at hle
      have hc0 : qNormalNormConst q S = 0 := le_antisymm hle (qNormalNormConst_nonneg q S)
      exact (studentTPDFReal_pos hν μ hSt 0).ne'
        (by rw [← heq, qNormalPDFReal_def, hc0, _root_.inv_zero, zero_mul])
    refine ⟨?_, hpos⟩
    rw [show qNormalUnnormPDF q μ S = fun x ↦ qNormalNormConst q S * qNormalPDFReal q μ S x from
      funext fun x ↦ by rw [qNormalPDFReal_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul],
      heq]
    exact (isProbabilityDensity_studentTPDFReal hν μ hSt).integrable.const_mul _

/-- Strict positivity of `qNormalNormConst q S` across `q < 1` and `1 < q < 1 + 2 / n`. -/
theorem qNormalNormConst_pos {q : ℝ}
    (hq : q < 1 ∨ (1 < q ∧ (Fintype.card ι : ℝ) * (q - 1) < 2))
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < qNormalNormConst q S :=
  (integrable_and_pos_qNormalUnnormPDF_of_lt (hq.elim
    (fun h ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) And.right) 0 hS).2

/-- Integrability of `qNormalUnnormPDF q μ S` across `q < 1` and `1 < q < 1 + 2 / n`. -/
theorem integrable_qNormalUnnormPDF {q : ℝ}
    (hq : q < 1 ∨ (1 < q ∧ (Fintype.card ι : ℝ) * (q - 1) < 2))
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (qNormalUnnormPDF q μ S) volume :=
  (integrable_and_pos_qNormalUnnormPDF_of_lt (hq.elim
    (fun h ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) And.right) μ hS).1

/-- Across `q < 1` and `1 < q < 1 + 2 / n`, `qNormalPDFReal q μ S` is a probability density. -/
theorem isProbabilityDensity_qNormalPDFReal {q : ℝ}
    (hq : q < 1 ∨ (1 < q ∧ (Fintype.card ι : ℝ) * (q - 1) < 2))
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.IsProbabilityDensity (qNormalPDFReal q μ S) := by
  rw [InformationTheory.isProbabilityDensity_iff]
  have hpos := qNormalNormConst_pos hq hS
  have hfn : qNormalPDFReal q μ S = fun x ↦ (qNormalNormConst q S)⁻¹ * qNormalUnnormPDF q μ S x :=
    funext (qNormalPDFReal_def q μ S)
  refine ⟨qNormalPDFReal_nonneg q μ S, hfn ▸ (integrable_qNormalUnnormPDF hq μ hS).const_mul _, ?_⟩
  rw [hfn, integral_const_mul, (integral_and_integrable_qNormalUnnormPDF q μ hS).1,
    ← qNormalNormConst_eq_sqrt_det_mul q hS, inv_mul_cancel₀ hpos.ne']

/-- Across `q < 1` and `1 < q < 1 + 2 / n`, `qNormalMeasure q μ S` is a probability measure. -/
theorem isProbabilityMeasure_qNormalMeasure {q : ℝ}
    (hq : q < 1 ∨ (1 < q ∧ (Fintype.card ι : ℝ) * (q - 1) < 2))
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsProbabilityMeasure (qNormalMeasure q μ S) := by
  rw [qNormalMeasure_def]
  exact (isProbabilityDensity_qNormalPDFReal hq μ hS).isProbabilityMeasure_withDensity

/-- Everywhere strict positivity of `qNormalPDFReal q μ S` for `1 < q` and `n * (q - 1) < 2`. -/
theorem qNormalPDFReal_pos_of_one_lt {q : ℝ} (hq1 : 1 < q)
    (hqn : (Fintype.card ι : ℝ) * (q - 1) < 2) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 < qNormalPDFReal q μ S x := by
  rw [qNormalPDFReal_eq_studentTPDFReal hq1 hqn μ hS]
  exact studentTPDFReal_pos (div_pos (sub_pos.mpr hqn) (sub_pos.mpr hq1)) μ
    (hS.smul (inv_pos.mpr (sub_pos.mpr hqn))) x

private lemma qNormal_studentT_dof_gt_two {n : ℕ} {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 1 + 2 / ((n : ℝ) + 2)) :
    (n : ℝ) * (q - 1) < 2 ∧ 2 < (2 - (n : ℝ) * (q - 1)) / (q - 1) := by
  have hmul : ((n : ℝ) + 2) * (q - 1) < 2 := (lt_div_iff₀' (by positivity)).mp (by linarith)
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n],
    (lt_div_iff₀ (sub_pos.mpr hq1)).mpr (by linarith)⟩

/-- Square-integrability of the identity under `qNormalMeasure q μ S` for
`1 < q < 1 + 2 / (n + 2)`. -/
theorem memLp_two_id_qNormalMeasure {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : MemLp id 2 (qNormalMeasure q μ S) := by
  obtain ⟨hqn, hν2⟩ := qNormal_studentT_dof_gt_two hq1 hq2
  rw [qNormalMeasure_eq_studentTMeasure hq1 hqn μ hS]
  exact memLp_two_id_studentTMeasure hν2 μ (hS.smul (inv_pos.mpr (sub_pos.mpr hqn)))

/-- Exact first moment `∫ x, x ∂qNormalMeasure q μ S = μ` for `1 < q < 1 + 2 / (n + 2)`. -/
theorem integral_id_qNormalMeasure {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : ∫ x, x ∂qNormalMeasure q μ S = μ := by
  obtain ⟨hqn, hν2⟩ := qNormal_studentT_dof_gt_two hq1 hq2
  rw [qNormalMeasure_eq_studentTMeasure hq1 hqn μ hS]
  exact integral_id_studentTMeasure (by linarith) μ (hS.smul (inv_pos.mpr (sub_pos.mpr hqn)))

/-- Exact covariance matrix `Cov(qNormalMeasure q μ S) = (qNormalCovDenom n q)⁻¹ • S` for
`1 < q < 1 + 2 / (n + 2)`. -/
theorem covMatrix_qNormalMeasure {q : ℝ} (hq1 : 1 < q)
    (hq2 : q < 1 + 2 / ((Fintype.card ι : ℝ) + 2)) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    TauCeti.covMatrix (qNormalMeasure q μ S) = (qNormalCovDenom (Fintype.card ι) q)⁻¹ • S := by
  obtain ⟨hqn, hν2⟩ := qNormal_studentT_dof_gt_two hq1 hq2
  set n : ℝ := (Fintype.card ι : ℝ)
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hnum : 0 < 2 - n * (q - 1) := sub_pos.mpr hqn
  have hden : 2 + (n + 2) * (1 - q) ≠ 0 := by
    have h := (qNormalCovDenom_pos hq2).ne'; rwa [qNormalCovDenom_def] at h
  have hmeq := qNormalMeasure_eq_studentTMeasure hq1 hqn μ hS; dsimp only at hmeq
  rw [hmeq, covMatrix_studentTMeasure hν2 μ (hS.smul (inv_pos.mpr hnum)), smul_smul,
    qNormalCovDenom_def]
  congr 1; field_simp [hq_sub.ne', hnum.ne', hden]; ring

end QNormal

/-! ### 3. Rényi and Tsallis Maximum Entropy Principle under Fixed Mean and Covariance -/

section MaxEntropy

/-- Strict equality characterization of the power-concavity tangent bound on `0 < p < 1`. -/
theorem rpow_sub_rpow_eq_tangent_iff_of_lt_one {p u v : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 < v) :
    ((u ^ p - v ^ p) / (p - 1) = (p / (p - 1)) * v ^ (p - 1) * (u - v)) ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  set m := (u + v) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have h1 := InformationTheory.rpow_sub_rpow_ge_tangent hp0 hp1.ne hu
    (fun h ↦ absurd h hp1.not_gt) (fun _ ↦ hm_pos)
  have h2 := InformationTheory.rpow_sub_rpow_ge_tangent hp0 hp1.ne hm_pos.le
    (fun h ↦ absurd h hp1.not_gt) (fun _ ↦ hv)
  have hdiff : (p / (p - 1)) * (m ^ (p - 1) - v ^ (p - 1)) * ((u - v) / 2) ≤ 0 := by
    have hadd := add_le_add h1 h2
    have htel : (u ^ p - m ^ p) / (p - 1) + (m ^ p - v ^ p) / (p - 1) =
        (u ^ p - v ^ p) / (p - 1) := by ring
    rw [htel, heq] at hadd
    have hrew : (p / (p - 1)) * (m ^ (p - 1) - v ^ (p - 1)) * ((u - v) / 2) =
        (p / (p - 1)) * m ^ (p - 1) * (u - m) + (p / (p - 1)) * v ^ (p - 1) * (m - v) -
        (p / (p - 1)) * v ^ (p - 1) * (u - v) := by dsimp only [m]; ring
    linarith
  have hp_neg : p / (p - 1) < 0 := div_neg_of_pos_of_neg hp0 (sub_neg.mpr hp1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr := Real.rpow_lt_rpow_of_neg hm_pos (by dsimp only [m]; linarith : m < v)
      (sub_neg.mpr hp1)
    exact (not_lt_of_ge hdiff)
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hp_neg (sub_pos.mpr hr)) (by linarith))
  · have hr := Real.rpow_lt_rpow_of_neg hv (by dsimp only [m]; linarith : v < m)
      (sub_neg.mpr hp1)
    exact (not_lt_of_ge hdiff)
      (mul_pos (mul_pos_of_neg_of_neg hp_neg (sub_neg.mpr hr)) (by linarith))

/-- Any probability density `f` with finite second moment satisfies
`Integrable (fun x ↦ (f x) ^ α) volume` and `0 < ∫ x, (f x) ^ α` for `n / (n + 2) < α < 1`. -/
theorem integrable_rpow_of_isProbabilityDensity_memLp_two {ι : Type*} [Fintype ι]
    {α : ℝ} (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    Integrable (fun x ↦ (f x) ^ α) volume ∧ 0 < ∫ x, (f x) ^ α := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn2 : 0 < n + 2 := by positivity
  have hα0 : 0 < α := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn2.le) hα_lo
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  set ν := ((n + 2) * α - n) / (1 - α)
  have hν : 0 < ν := div_pos (by linarith [(div_lt_iff₀ hn2).mp hα_lo]) h1α
  have hSν : (ν⁻¹ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hν)
  have hbase_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 + ‖x‖ ^ 2) ^ (-α / (1 - α))) volume := by
    let c₀ : ℝ := Real.Gamma ((ν + n) / 2) / (Real.Gamma (ν / 2) * (ν * Real.pi) ^ (n / 2) *
      Real.sqrt (ν⁻¹ • (1 : Matrix ι ι ℝ)).det)
    have hc₀ : 0 < c₀ := by
      dsimp only [c₀]
      have hg1 : 0 < Real.Gamma ((ν + n) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hg2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hd : 0 < Real.sqrt (ν⁻¹ • (1 : Matrix ι ι ℝ)).det := Real.sqrt_pos.mpr hSν.det_pos
      positivity
    have hexp : -(ν + n) / 2 = -α / (1 - α) := by dsimp only [ν]; field_simp [h1α.ne']; ring
    have hrew : (fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖ ^ 2) ^ (-α / (1 - α))) =
        fun x ↦ c₀⁻¹ * studentTPDFReal ν 0 (ν⁻¹ • (1 : Matrix ι ι ℝ)) x := funext fun x ↦ by
      rw [studentTPDFReal_def]; dsimp only
      rw [sub_zero, inv_smul_posDef (inv_ne_zero hν.ne') Matrix.PosDef.one, inv_inv, inv_one,
        map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inv_mul_cancel_left₀ hν.ne']
      change (1 + ‖x‖ ^ 2) ^ (-α / (1 - α)) = c₀⁻¹ * (c₀ * (1 + ‖x‖ ^ 2) ^ (-(ν + n) / 2))
      rw [hexp, ← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
    rw [hrew]; exact (isProbabilityDensity_studentTPDFReal hν 0 hSν).integrable.const_mul _
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2 * f x) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP2
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hf.integrable.aemeasurable
      (Filter.Eventually.of_forall hf.nonneg)] at hsq
    simpa only [id_eq, smul_eq_mul, mul_comm] using hsq
  have hw_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f x * (1 + ‖x‖ ^ 2)) volume := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ f x * (1 + ‖x‖ ^ 2)) = fun x ↦ f x + ‖x‖ ^ 2 * f x
      from funext fun _ ↦ by ring]
    exact hf.integrable.add hnorm_int
  have hpq : Real.HolderConjugate α⁻¹ (1 - α)⁻¹ := by
    rw [Real.holderConjugate_iff]; refine ⟨(one_lt_inv₀ hα0).mpr hα_hi, ?_⟩
    rw [inv_inv, inv_inv]; ring
  have hfα_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ (f x) ^ α) volume := by
    refine ((hw_int.const_mul α).add (hbase_int.const_mul (1 - α))).mono'
      (hf.integrable.aemeasurable.pow_const α).aestronglyMeasurable ?_
    filter_upwards with x
    have hw_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hfx : 0 ≤ f x := hf.nonneg x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx α)]
    set a : ℝ := (f x * (1 + ‖x‖ ^ 2)) ^ α; set b : ℝ := (1 + ‖x‖ ^ 2) ^ (-α)
    have hab : (f x) ^ α = a * b := by
      dsimp only [a, b]; rw [Real.mul_rpow hfx hw_pos.le, mul_assoc, ← Real.rpow_add hw_pos,
        add_neg_cancel, Real.rpow_zero, mul_one]
    have hy := Real.young_inequality a b hpq
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hfx hw_pos.le) α),
      abs_of_nonneg (Real.rpow_nonneg hw_pos.le (-α)),
      show a ^ α⁻¹ = f x * (1 + ‖x‖ ^ 2) by
        dsimp only [a]
        rw [← Real.rpow_mul (mul_nonneg hfx hw_pos.le), mul_inv_cancel₀ hα0.ne', Real.rpow_one],
      show b ^ (1 - α)⁻¹ = (1 + ‖x‖ ^ 2) ^ (-α / (1 - α)) by
        dsimp only [b]; rw [← Real.rpow_mul hw_pos.le, div_eq_mul_inv],
      div_inv_eq_mul, div_inv_eq_mul, mul_comm _ α, mul_comm _ (1 - α)] at hy
    rwa [hab]
  refine ⟨hfα_int,
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hf.nonneg x) α).lt_of_ne' fun h0 ↦ ?_⟩
  have hf0 : f =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
    ((integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf.nonneg x) α) hfα_int).mp h0).mono
      fun x hx ↦ (Real.rpow_eq_zero (hf.nonneg x) hα0.ne').mp hx
  have h1 := hf.integral_eq_one; rw [integral_congr_ae hf0, integral_zero] at h1; norm_num at h1

section WithDecidableEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma qNormal_mep_params {n : ℕ} {α : ℝ}
    (hα_lo : (n : ℝ) / ((n : ℝ) + 2) < α) (hα_hi : α < 1) :
    0 < α ∧ 1 < 2 - α ∧ 2 - α < 1 + 2 / ((n : ℝ) + 2) ∧ 0 < ((n : ℝ) + 2) * α - (n : ℝ) ∧
      qNormalCovDenom n (2 - α) = ((n : ℝ) + 2) * α - (n : ℝ) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hα0 : 0 < α := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn2.le) hα_lo
  have hmul : (n : ℝ) < ((n : ℝ) + 2) * α := by linarith [(div_lt_iff₀ hn2).mp hα_lo]
  have hhi : 2 - α < 1 + 2 / ((n : ℝ) + 2) := by
    have : 1 + 2 / ((n : ℝ) + 2) - (2 - α) = α - (n : ℝ) / ((n : ℝ) + 2) := by
      field_simp [hn2.ne']; ring
    linarith
  exact ⟨hα0, by linarith, hhi, by linarith, by rw [qNormalCovDenom_def]; ring⟩

private lemma integrable_and_integral_quad_density {B S : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (c a : ℝ) (μ : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : InformationTheory.IsProbabilityDensity g)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)) = μ)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) = S) :
    let ψ := fun x : EuclideanSpace ℝ ι ↦ c * (1 + a * ⟪x - μ, B.toEuclideanLin (x - μ)⟫)
    Integrable (fun x ↦ ψ x * g x) volume ∧
      ∫ x, ψ x * g x = c * (1 + a * (B * S).trace) := by
  intro ψ
  set P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hP_prob : IsProbabilityMeasure P := hg.isProbabilityMeasure_withDensity
  have hq_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP2 B μ
  have hψ_P : Integrable ψ P := ((integrable_const 1).add (hq_int.const_mul a)).const_mul c
  have hψg_int : Integrable (fun x ↦ ψ x * g x) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hg.integrable.aemeasurable
        (Filter.Eventually.of_forall hg.nonneg) (g := ψ)).mp hψ_P
  refine ⟨hψg_int, ?_⟩
  have hi := TauCeti.Probability.integral_withDensity_ofReal hg.integrable.aemeasurable
    (Filter.Eventually.of_forall hg.nonneg) ψ
  simp only [smul_eq_mul, mul_comm _ (ψ _)] at hi
  have hq := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hP2 hB μ
  rw [hmean, hcov, sub_self, map_zero, inner_zero_left, add_zero] at hq
  rw [← hi]; dsimp only [ψ]
  rw [integral_const_mul, integral_add (integrable_const 1) (hq_int.const_mul a),
    integral_const_mul, hq, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma integral_rpow_le_qNormalPDFReal_and_eq_iff {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = μ)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    let f_opt := qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S)
    (∫ x, (f x) ^ α ≤ ∫ x, (f_opt x) ^ α) ∧
      ((∫ x, (f x) ^ α = ∫ x, (f_opt x) ^ α) ↔ f =ᵐ[volume] f_opt) := by
  intro n f_opt
  obtain ⟨hα0, hq1, hq2, hc_pos, hden_eq⟩ := qNormal_mep_params hα_lo hα_hi
  obtain ⟨hqn, _⟩ := qNormal_studentT_dof_gt_two hq1 hq2
  set S_opt := ((n + 2) * α - n) • S
  have hS_opt : S_opt.PosDef := hS.smul hc_pos
  have hf_opt_dens : InformationTheory.IsProbabilityDensity f_opt :=
    isProbabilityDensity_qNormalPDFReal (Or.inr ⟨hq1, hqn⟩) μ hS_opt
  have hP_opt2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f_opt x)) := by
    rw [← qNormalMeasure_def]; exact memLp_two_id_qNormalMeasure hq1 hq2 μ hS_opt
  have hmean_opt : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f_opt x)) = μ := by
    rw [← qNormalMeasure_def]; exact integral_id_qNormalMeasure hq1 hq2 μ hS_opt
  have hcov_opt : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f_opt x)) = S := by
    rw [← qNormalMeasure_def, covMatrix_qNormalMeasure hq1 hq2 μ hS_opt, hden_eq, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  obtain ⟨hfα_int, _⟩ := integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo hα_hi hf hP2
  obtain ⟨hf_optα_int, _⟩ :=
    integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo hα_hi hf_opt_dens hP_opt2
  set C := qNormalNormConst (2 - α) S_opt
  have hC : 0 < C := qNormalNormConst_pos (Or.inr ⟨hq1, hqn⟩) hS_opt
  let ψ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    C ^ (1 - α) * (1 + (1 - α) * ⟪x - μ, S_opt⁻¹.toEuclideanLin (x - μ)⟫)
  have hf_opt_pos : ∀ x, 0 < f_opt x := qNormalPDFReal_pos_of_one_lt hq1 hqn μ hS_opt
  have hf_opt_rpow : ∀ x, (f_opt x) ^ (α - 1) = ψ x := fun x ↦ by
    dsimp only [f_opt, ψ]
    rw [qNormalPDFReal_def, qNormalUnnormPDF_def, qExpReal_of_ne_one hq1.ne',
      Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (le_max_right _ _) _)]
    have hbase : 0 < 1 + (1 - (2 - α)) * (-⟪x - μ, S_opt⁻¹.toEuclideanLin (x - μ)⟫) := by
      have := quadForm_inv_nonneg hS_opt (x - μ); nlinarith
    rw [max_eq_left hbase.le, ← Real.rpow_mul hbase.le, show 1 - (2 - α) = α - 1 by ring,
      inv_mul_cancel₀ (sub_neg.mpr hα_hi).ne, Real.rpow_one, Real.inv_rpow hC.le,
      ← Real.rpow_neg hC.le]
    congr 2 <;> ring
  obtain ⟨hψf_int, hψf_val⟩ := integrable_and_integral_quad_density hS_opt.inv.isHermitian
    (C ^ (1 - α)) (1 - α) μ hf hP2 hmean hcov
  obtain ⟨hψf_opt_int, hψf_opt_val⟩ := integrable_and_integral_quad_density hS_opt.inv.isHermitian
    (C ^ (1 - α)) (1 - α) μ hf_opt_dens hP_opt2 hmean_opt hcov_opt
  have hψ_diff_int : Integrable (fun x ↦ ψ x * (f x - f_opt x)) volume := by
    rw [show (fun x ↦ ψ x * (f x - f_opt x)) = fun x ↦ ψ x * f x - ψ x * f_opt x
      from funext fun _ ↦ by ring]
    exact hψf_int.sub hψf_opt_int
  have hψ_diff_zero : ∫ x, ψ x * (f x - f_opt x) = 0 := by
    rw [show (fun x ↦ ψ x * (f x - f_opt x)) = fun x ↦ ψ x * f x - ψ x * f_opt x
      from funext fun _ ↦ by ring, integral_sub hψf_int hψf_opt_int]
    change (∫ x, ψ x * f x) - ∫ x, ψ x * f_opt x = 0
    rw [hψf_val, hψf_opt_val, sub_self]
  have hrhs_int : Integrable (fun x ↦ ((f x) ^ α - (f_opt x) ^ α) / (α - 1)) volume :=
    (hfα_int.sub hf_optα_int).div_const (α - 1)
  let Δ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    ((f x) ^ α - (f_opt x) ^ α) / (α - 1) - (α / (α - 1)) * (ψ x * (f x - f_opt x))
  have hΔ_nonneg : ∀ x, 0 ≤ Δ x := fun x ↦ by
    dsimp only [Δ]; rw [← mul_assoc, ← hf_opt_rpow x]
    exact sub_nonneg.mpr (InformationTheory.rpow_sub_rpow_ge_tangent hα0 hα_hi.ne (hf.nonneg x)
      (fun h ↦ absurd h hα_hi.not_gt) (fun _ ↦ hf_opt_pos x))
  have hΔ_int : Integrable Δ volume := hrhs_int.sub (hψ_diff_int.const_mul _)
  have hΔ_integral : ∫ x, Δ x = ((∫ x, (f x) ^ α) - ∫ x, (f_opt x) ^ α) / (α - 1) := by
    change (∫ x, (((f x) ^ α - (f_opt x) ^ α) / (α - 1) -
      (α / (α - 1)) * (ψ x * (f x - f_opt x)))) = _
    rw [integral_sub hrhs_int (hψ_diff_int.const_mul _), integral_const_mul, hψ_diff_zero,
      mul_zero, sub_zero, integral_div, integral_sub hfα_int hf_optα_int]
  have hα1_neg : α - 1 < 0 := sub_neg.mpr hα_hi
  have hle : ∫ x, (f x) ^ α ≤ ∫ x, (f_opt x) ^ α := by
    have hge0 : 0 ≤ ∫ x, Δ x := integral_nonneg hΔ_nonneg
    rw [hΔ_integral] at hge0
    have := mul_nonpos_of_nonneg_of_nonpos hge0 hα1_neg.le
    rw [div_mul_cancel₀ _ hα1_neg.ne] at this; linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hae ↦ integral_congr_ae (hae.mono fun x hx ↦ by
    dsimp only; rw [hx])⟩⟩
  have hint0 : ∫ x, Δ x = 0 := by rw [hΔ_integral, heq, sub_self, zero_div]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall hΔ_nonneg) hΔ_int).mp hint0] with x hx
  have hx' : ((f x) ^ α - (f_opt x) ^ α) / (α - 1) =
      (α / (α - 1)) * (f_opt x) ^ (α - 1) * (f x - f_opt x) := by
    dsimp only [Δ] at hx; rw [Pi.zero_apply, ← hf_opt_rpow x] at hx; linarith
  exact (rpow_sub_rpow_eq_tangent_iff_of_lt_one hα0 hα_hi (hf.nonneg x) (hf_opt_pos x)).mp hx'

/-- Maximum Rényi entropy principle under fixed mean `μ` and covariance `S`: for
`n / (n + 2) < α < 1`, `qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S)` maximizes
`InformationTheory.renyiDiffEntropy α`. -/
theorem renyiDiffEntropy_le_qNormalPDFReal {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = μ)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    InformationTheory.renyiDiffEntropy α f ≤
      InformationTheory.renyiDiffEntropy α (qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S)) := by
  intro n
  obtain ⟨_, hfp_pos⟩ := integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo hα_hi hf hP2
  obtain ⟨hle, _⟩ := integral_rpow_le_qNormalPDFReal_and_eq_iff hα_lo hα_hi μ hS hf hP2 hmean hcov
  rw [InformationTheory.renyiDiffEntropy_of_ne_one hα_hi.ne,
    InformationTheory.renyiDiffEntropy_of_ne_one hα_hi.ne]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hfp_pos hle)
    (inv_nonneg.mpr (sub_pos.mpr hα_hi).le)

/-- Equality characterization in the Rényi maximum entropy principle: maximum Rényi `α`-entropy
under mean `μ` and covariance `S` holds iff
`f =ᵐ[volume] qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S)`. -/
theorem renyiDiffEntropy_eq_qNormalPDFReal_iff {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = μ)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    (InformationTheory.renyiDiffEntropy α f =
      InformationTheory.renyiDiffEntropy α (qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S))) ↔
      f =ᵐ[volume] qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S) := by
  intro n
  obtain ⟨_, hfp_pos⟩ := integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo hα_hi hf hP2
  obtain ⟨hle, heq_iff⟩ :=
    integral_rpow_le_qNormalPDFReal_and_eq_iff hα_lo hα_hi μ hS hf hP2 hmean hcov
  rw [InformationTheory.renyiDiffEntropy_of_ne_one hα_hi.ne,
    InformationTheory.renyiDiffEntropy_of_ne_one hα_hi.ne,
    mul_right_inj' (inv_ne_zero (sub_pos.mpr hα_hi).ne'),
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hfp_pos)
      (Set.mem_Ioi.mpr (lt_of_lt_of_le hfp_pos hle))]
  exact heq_iff

/-- Maximum Tsallis entropy principle under fixed mean `μ` and covariance `S` for
`n / (n + 2) < α < 1`. -/
theorem tsallisDiffEntropy_le_qNormalPDFReal {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = μ)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    tsallisDiffEntropy α f ≤
      tsallisDiffEntropy α (qNormalPDFReal (2 - α) μ (((n + 2) * α - n) • S)) := by
  intro n
  obtain ⟨_, hfp_pos⟩ := integrable_rpow_of_isProbabilityDensity_memLp_two hα_lo hα_hi hf hP2
  obtain ⟨hle, _⟩ := integral_rpow_le_qNormalPDFReal_and_eq_iff hα_lo hα_hi μ hS hf hP2 hmean hcov
  rw [tsallisDiffEntropy_le_iff_renyiDiffEntropy_le hα_hi hfp_pos (lt_of_lt_of_le hfp_pos hle)]
  exact renyiDiffEntropy_le_qNormalPDFReal hα_lo hα_hi μ hS hf hP2 hmean hcov

/-- Centered Rényi maximum entropy principle under fixed covariance matrix `S`. -/
theorem renyiDiffEntropy_le_qNormalPDFReal_zero {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = 0)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    InformationTheory.renyiDiffEntropy α f ≤
      InformationTheory.renyiDiffEntropy α (qNormalPDFReal (2 - α) 0 (((n + 2) * α - n) • S)) :=
  renyiDiffEntropy_le_qNormalPDFReal hα_lo hα_hi 0 hS hf hP2 hmean hcov

/-- Centered Tsallis maximum entropy principle under fixed covariance matrix `S`. -/
theorem tsallisDiffEntropy_le_qNormalPDFReal_zero {α : ℝ}
    (hα_lo : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 2) < α) (hα_hi : α < 1)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hP2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hmean : ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = 0)
    (hcov : TauCeti.covMatrix (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = S) :
    let n : ℝ := Fintype.card ι
    tsallisDiffEntropy α f ≤
      tsallisDiffEntropy α (qNormalPDFReal (2 - α) 0 (((n + 2) * α - n) • S)) :=
  tsallisDiffEntropy_le_qNormalPDFReal hα_lo hα_hi 0 hS hf hP2 hmean hcov

end WithDecidableEq

end MaxEntropy

/-! ### 4. Repaired $q$-Normal Block Marginals and Unscaled Counterexample -/

section QNormalMarginals

private lemma qNormal_marginal_identities {n p : ℕ} {q : ℝ} (hq1 : 1 < q)
    (hqn : (n : ℝ) * (q - 1) < 2) (hp_le : p ≤ n) :
    let ν := (2 - (n : ℝ) * (q - 1)) / (q - 1)
    0 < ν ∧ 0 < qNormalMarginalScaleFactor n p q ∧
      qNormalMarginalParam n p q = 1 + 2 / (ν + (p : ℝ)) ∧
      ((ν + (p : ℝ)) / (2 * ν)) * qNormalMarginalScaleFactor n p q =
        (2 - (n : ℝ) * (q - 1))⁻¹ := by
  intro ν
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  have hnum : 0 < 2 - (n : ℝ) * (q - 1) := sub_pos.mpr hqn
  have hp_r : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_le
  have hden : 0 < 2 - ((n : ℝ) - (p : ℝ)) * (q - 1) := by nlinarith
  have hνp : (2 - (n : ℝ) * (q - 1)) / (q - 1) + (p : ℝ) =
      (2 - ((n : ℝ) - (p : ℝ)) * (q - 1)) / (q - 1) := by field_simp [hq_sub.ne']; ring
  refine ⟨div_pos hnum hq_sub, by rw [qNormalMarginalScaleFactor_def]; exact div_pos two_pos hden,
    ?_, ?_⟩
  · rw [qNormalMarginalParam_def]; dsimp only [ν]
    rw [hνp, div_div_eq_mul_div, mul_comm 2 (q - 1)]
  · rw [qNormalMarginalScaleFactor_def]; dsimp only [ν]
    rw [hνp]; field_simp [hq_sub.ne', hnum.ne', hden.ne']

/-- Repaired first-block marginal law of an $n$-variate $q$-normal distribution (`1 < q`,
`n * (q - 1) < 2`, `n = card ι₁ + card ι₂`, `p = card ι₁`). -/
theorem qNormalMeasure_map_fst {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {q : ℝ} (hq1 : 1 < q)
    (hqn : ((Fintype.card ι₁ + Fintype.card ι₂ : ℕ) : ℝ) * (q - 1) < 2)
    (μ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef) :
    let n := Fintype.card ι₁ + Fintype.card ι₂
    let p := Fintype.card ι₁
    (qNormalMeasure q μ S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      qNormalMeasure (qNormalMarginalParam n p q) (EuclideanSpace.sumEquivProd μ).1
        (qNormalMarginalScaleFactor n p q • S.toBlocks₁₁) := by
  intro n p
  have hcard : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) = (n : ℝ) := by
    dsimp only [n]; rw [Fintype.card_sum, Nat.cast_add]
  obtain ⟨hν, hsc_pos, hq_m, hsc_eq⟩ := qNormal_marginal_identities hq1 hqn (Nat.le_add_right _ _)
  have hS11 : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hmeq := qNormalMeasure_eq_studentTMeasure hq1 (hcard ▸ hqn) μ hS; dsimp only at hmeq
  have hm := qNormalMeasure_one_add_two_div_eq_studentTMeasure hν
    (EuclideanSpace.sumEquivProd μ).1 (hS11.smul hsc_pos); dsimp only at hm
  rw [hmeq, hcard, studentTMeasure_map_fst hν μ (hS.smul (inv_pos.mpr (sub_pos.mpr hqn))),
    hq_m, hm, smul_smul, hsc_eq]; rfl

/-- Repaired second-block marginal law of an $n$-variate $q$-normal distribution (`1 < q`,
`n * (q - 1) < 2`, `n = card ι₁ + card ι₂`, `r = card ι₂`). -/
theorem qNormalMeasure_map_snd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {q : ℝ} (hq1 : 1 < q)
    (hqn : ((Fintype.card ι₁ + Fintype.card ι₂ : ℕ) : ℝ) * (q - 1) < 2)
    (μ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hS : S.PosDef) :
    let n := Fintype.card ι₁ + Fintype.card ι₂
    let r := Fintype.card ι₂
    (qNormalMeasure q μ S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      qNormalMeasure (qNormalMarginalParam n r q) (EuclideanSpace.sumEquivProd μ).2
        (qNormalMarginalScaleFactor n r q • S.toBlocks₂₂) := by
  intro n r
  have hcard : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) = (n : ℝ) := by
    dsimp only [n]; rw [Fintype.card_sum, Nat.cast_add]
  obtain ⟨hν, hsc_pos, hq_m, hsc_eq⟩ := qNormal_marginal_identities hq1 hqn (Nat.le_add_left _ _)
  have hS22 : S.toBlocks₂₂.PosDef := hS.submatrix Sum.inr_injective
  have hmeq := qNormalMeasure_eq_studentTMeasure hq1 (hcard ▸ hqn) μ hS; dsimp only at hmeq
  have hm := qNormalMeasure_one_add_two_div_eq_studentTMeasure hν
    (EuclideanSpace.sumEquivProd μ).2 (hS22.smul hsc_pos); dsimp only at hm
  rw [hmeq, hcard, studentTMeasure_map_snd hν μ (hS.smul (inv_pos.mpr (sub_pos.mpr hqn))),
    hq_m, hm, smul_smul, hsc_eq]; rfl

/-- Genuine-carrier counterexample refuting the unscaled $q$-normal marginal formula on
`Fin 1 ⊕ Fin 1` at `q = 5 / 4 ∈ (1, 1 + 2 / (2 + 2))`, `μ = 0`, and `S = 1`. -/
theorem qNormalMeasure_map_fst_ne_unscaled_counterexample :
    (qNormalMeasure (5 / 4 : ℝ) (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) ≠
      qNormalMeasure (qNormalMarginalParam 2 1 (5 / 4 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro heq
  have hmap := qNormalMeasure_map_fst (ι₁ := Fin 1) (ι₂ := Fin 1) (q := 5 / 4)
    (by norm_num) (by norm_num) 0 Matrix.PosDef.one
  simp only [Fintype.card_fin, Nat.reduceAdd] at hmap
  have h0 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).1 = 0 := by simp
  have hb1 : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  rw [h0, hb1] at hmap
  rw [hmap, show qNormalMarginalParam 2 1 (5 / 4 : ℝ) = 9 / 7 by
      rw [qNormalMarginalParam_def]; norm_num,
    show qNormalMarginalScaleFactor 2 1 (5 / 4 : ℝ) = 8 / 7 by
      rw [qNormalMarginalScaleFactor_def]; norm_num] at heq
  have hcov_eq := congr_arg (fun M ↦ TauCeti.covMatrix M 0 0) heq
  rw [covMatrix_qNormalMeasure (ι := Fin 1) (q := 9 / 7) (by norm_num) (by norm_num) 0
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 8 / 7)),
    covMatrix_qNormalMeasure (ι := Fin 1) (q := 9 / 7) (by norm_num) (by norm_num) 0
      Matrix.PosDef.one] at hcov_eq
  simp only [Fintype.card_fin, qNormalCovDenom_def, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul] at hcov_eq
  norm_num at hcov_eq

end QNormalMarginals

end Papers.arxiv_2012_10623
