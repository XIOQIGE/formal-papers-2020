module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Covariance

/-!
# Finite-Dimensional Pathwise Conditioning of Gaussian Random Vectors

This module formalizes Section 2 ("Conditioning Gaussian distributions and random vectors") of
James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter
Deisenroth, *Pathwise Conditioning of Gaussian Processes* (JMLR 22(105):1–47, 2021;
`arXiv:2011.04026v1`).

## Main definitions

* `Papers.arxiv_2011_04026.condGaussianMeanInv`: the conditional Gaussian mean
  `\mu_{a \mid \beta} = \mu_a + \Sigma_{a,b} \Sigma_{b,b}^{-1} (\beta - \mu_b)` formed with the
  matrix inverse of an invertible observed covariance block.
* `Papers.arxiv_2011_04026.condGaussianCovInv`: the conditional Gaussian covariance
  `\Sigma_{a,a \mid \beta} = \Sigma_{a,a} - \Sigma_{a,b} \Sigma_{b,b}^{-1} \Sigma_{b,a}` formed
  with the matrix inverse of an invertible observed covariance block.
* `Papers.arxiv_2011_04026.gaussianRegressionOp`: the linear regression operator
  `\Sigma_{a,b} \Sigma_{b,b}^{-1}`.
* `Papers.arxiv_2011_04026.gaussianResidual`: the regression residual
  `c = a - \mu_a - \Sigma_{a,b} \Sigma_{b,b}^{-1} (b - \mu_b)`.
* `Papers.arxiv_2011_04026.matheronUpdateFinite`: Matheron's pathwise conditioning map
  `(a, b) \mapsto a + \Sigma_{a,b} \Sigma_{b,b}^{-1} (\beta - b)`.

## Main results

* `Papers.arxiv_2011_04026.map_locationScale_stdGaussian`: pushing forward the standard
  Gaussian law under `z \mapsto \mu + L z` yields `multivariateGaussian \mu (L * Lᵀ)`.
* `Papers.arxiv_2011_04026.multivariateGaussian_density_eq`: identification of a nondegenerate
  multivariate Gaussian law with Lebesgue measure weighted by `multivariateGaussianPDFReal`.
* `Papers.arxiv_2011_04026.condGaussianMeanInv_eq_gaussianCondMean` and
  `Papers.arxiv_2011_04026.condGaussianCovInv_eq_gaussianCondCov`: agreement of the
  ordinary-inverse conditional moments with the generalized Schur-complement moments when the
  observed covariance block is positive definite.
* `Papers.arxiv_2011_04026.disintegration_of_add_indepFun_of_map_prod_eq`,
  `Papers.arxiv_2011_04026.condDistrib_eq_of_add_indepFun_of_map_prod_eq`,
  `Papers.arxiv_2011_04026.disintegration_of_add_indepFun`,
  `Papers.arxiv_2011_04026.condDistrib_eq_of_add_indepFun`, and
  `Papers.arxiv_2011_04026.erratum_eq6_lemma2_marginal_law_counterexample`: conditional law of
  `(a, b) \overset{\mathrm{d}}{=} (f(b) + c, b)` given `b` when `b` and `c` are independent
  (repaired Lemma 2 of the source paper, its almost-sure specialization, and a centered Gaussian
  counterexample to marginal equality in law).
* `Papers.arxiv_2011_04026.indepFun_gaussianResidual_obs` and
  `Papers.arxiv_2011_04026.regression_minimizes_sq_error`: independence of the Gaussian
  regression residual from the observed block and `L^2` optimality of the conditional mean.
* `Papers.arxiv_2011_04026.matheron_update_law`,
  `Papers.arxiv_2011_04026.matheron_update_law_centered`, and
  `Papers.arxiv_2011_04026.matheron_update_condDistrib`: Matheron's update rule for finite
  Gaussian random vectors (Theorem 1 of the source paper), established under standard Lean axioms.

## Source correspondence

* Location-scale representation (Section 2, Eq. (1)): `map_locationScale_stdGaussian`.
* Multivariate Gaussian density (Section 2, Eq. (2)):
  `multivariateGaussian_density_eq`, `multivariateGaussian_apply_eq_lintegral_density`.
* Distributional conditioning moments (Section 2.1, Eq. (3)): `condGaussianMeanInv`,
  `condGaussianCovInv`, `condGaussianMeanInv_eq_gaussianCondMean`,
  `condGaussianCovInv_eq_gaussianCondCov`.
* Disintegration of an independent additive decomposition (Section 2.3, Lemma 2, Eqs. (6)–(7)):
  `disintegration_of_add_indepFun_of_map_prod_eq`,
  `condDistrib_eq_of_add_indepFun_of_map_prod_eq`, `disintegration_of_add_indepFun`,
  `condDistrib_eq_of_add_indepFun`, `erratum_eq6_lemma2_marginal_law_counterexample`.
* Minimum mean-square error property of linear conditional expectation (Section 2.3):
  `indepFun_gaussianResidual_obs`, `regression_minimizes_sq_error`.
* Matheron's update rule (Section 2.2 Theorem 1 & Section 2.3 restatement, Eq. (5)):
  `matheronUpdateFinite`, `matheron_update_law`, `matheron_update_law_centered`,
  `matheron_update_condDistrib`.

## Formalization notes

* Section 2.3, Lemma 2, Eq. (6): the display equation writes marginal equality in law
  `\mathbf{a} \overset{\mathrm{d}}{=} f(\mathbf{b}) + \mathbf{c}`, whereas line 271 of the proof
  uses joint equality in law
  `(\mathbf{a}, \mathbf{b}) \overset{\mathrm{d}}{=} (f(\mathbf{b}) + \mathbf{c}, \mathbf{b})`.
  `erratum_eq6_lemma2_marginal_law_counterexample` refutes the marginal-law statement on centered
  jointly Gaussian vectors, while `disintegration_of_add_indepFun_of_map_prod_eq` and
  `condDistrib_eq_of_add_indepFun_of_map_prod_eq` prove the repaired joint-law statement (see
  `README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section LocationScaleAndDensity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Location-scale representation of a multivariate Gaussian distribution: pushing forward the
standard Gaussian on `EuclideanSpace ℝ κ` under `z ↦ μ + L.toEuclideanLin z` produces
`multivariateGaussian μ (L * Lᵀ)`. -/
theorem map_locationScale_stdGaussian (μ : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun z ↦ μ + L.toEuclideanLin z) =
      multivariateGaussian μ (L * Lᵀ) := by
  have hfun : (fun z : EuclideanSpace ℝ κ ↦ μ + L.toEuclideanLin z) =
      fun z ↦ L.toEuclideanLin z + μ := by
    funext z
    exact add_comm μ _
  rw [← multivariateGaussian_zero_one, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L μ]
  simp

/-- For a positive-definite covariance matrix `S`, `multivariateGaussian μ S` equals Lebesgue
measure on `EuclideanSpace ℝ ι` weighted by `TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem multivariateGaussian_density_eq (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    multivariateGaussian μ S =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x)) := by
  simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ

/-- For a positive-definite covariance matrix `S`, the probability assigned by
`multivariateGaussian μ S` to any measurable set `A` is the Lebesgue integral of
`TauCeti.Probability.multivariateGaussianPDFReal` over `A`. -/
theorem multivariateGaussian_apply_eq_lintegral_density (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    multivariateGaussian μ S A =
      ∫⁻ x in A, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x) := by
  rw [multivariateGaussian_density_eq μ hS, withDensity_apply _ hA]

end LocationScaleAndDensity

section DistributionalMoments

variable {ι κ : Type*}

/-- Conditional mean `\mu_{a \mid \beta} = \mu_a + \Sigma_{a,b} \Sigma_{b,b}^{-1} (\beta - \mu_b)`
of the first block given `b = \beta`, formed using the matrix inverse of the observed covariance
block. -/
noncomputable def condGaussianMeanInv [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (β : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.sumEquivProd m).1 +
    (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
      (β - (EuclideanSpace.sumEquivProd m).2)

/-- Defining formula for `condGaussianMeanInv`. -/
theorem condGaussianMeanInv_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (β : EuclideanSpace ℝ κ) :
    condGaussianMeanInv m S β =
      (EuclideanSpace.sumEquivProd m).1 +
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (β - (EuclideanSpace.sumEquivProd m).2) :=
  rfl

/-- Conditional covariance
`\Sigma_{a,a \mid \beta} = \Sigma_{a,a} - \Sigma_{a,b} \Sigma_{b,b}^{-1} \Sigma_{b,a}` of the
first block given the second block, formed using the matrix inverse of the observed covariance
block. -/
noncomputable def condGaussianCovInv [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι ι ℝ :=
  S.submatrix Sum.inl Sum.inl -
    S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
      S.submatrix Sum.inr Sum.inl

/-- Defining formula for `condGaussianCovInv`. -/
theorem condGaussianCovInv_def [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    condGaussianCovInv S =
      S.submatrix Sum.inl Sum.inl -
        S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
          S.submatrix Sum.inr Sum.inl :=
  rfl

/-- When the observed covariance block is positive definite, `condGaussianMeanInv` agrees with
`EuclideanSpace.gaussianCondMean`. -/
theorem condGaussianMeanInv_eq_gaussianCondMean [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (β : EuclideanSpace ℝ κ) :
    condGaussianMeanInv m S β = m.gaussianCondMean S β :=
  (m.gaussianCondMean_of_posDef hS₂₂ β).symm

/-- When the observed covariance block is positive definite, `condGaussianCovInv` agrees with
`Matrix.gaussianCondCov`. -/
theorem condGaussianCovInv_eq_gaussianCondCov [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    condGaussianCovInv S = S.gaussianCondCov :=
  (S.gaussianCondCov_of_posDef hS₂₂).symm

end DistributionalMoments

section AdditiveDisintegration

variable {Ω E_a E_b : Type*} [MeasurableSpace Ω] [MeasurableSpace E_a] [MeasurableSpace E_b]
  [Add E_a] [MeasurableAdd₂ E_a]

private noncomputable def addIndepKernel (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → E_a) {f : E_b → E_a} (hf : Measurable f) : Kernel E_b E_a where
  toFun β := (P.map c).map (fun y ↦ f β + y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hsec : (fun β : E_b ↦ (P.map c).map (fun y ↦ f β + y) s) =
        fun β ↦ (P.map c) (Prod.mk β ⁻¹' {p : E_b × E_a | f p.1 + p.2 ∈ s}) := by
      funext β
      rw [Measure.map_apply (by fun_prop) hs]
      rfl
    rw [hsec]
    exact measurable_measure_prodMk_left (hs.preimage ((hf.comp measurable_fst).add measurable_snd))

private theorem isMarkovKernel_addIndepKernel (P : Measure Ω) [IsProbabilityMeasure P]
    {c : Ω → E_a} (hc : AEMeasurable c P) {f : E_b → E_a} (hf : Measurable f) :
    IsMarkovKernel (addIndepKernel P c hf) where
  isProbabilityMeasure β := ⟨by
    change ((P.map c).map (fun y ↦ f β + y)) Set.univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hc (MeasurableSet.univ.preimage (by fun_prop))]
    simp⟩

private theorem map_pair_eq_compProd_addIndepKernel_of_map_prod_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → E_a} {b : Ω → E_b} {c : Ω → E_a} {f : E_b → E_a}
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) (hc : AEMeasurable c P) (hf : Measurable f)
    (hab_law : P.map (fun ω ↦ (a ω, b ω)) = P.map (fun ω ↦ (f (b ω) + c ω, b ω)))
    (hbc : IndepFun b c P) :
    P.map (fun ω ↦ (b ω, a ω)) = (P.map b) ⊗ₘ addIndepKernel P c hf := by
  have : IsMarkovKernel (addIndepKernel P c hf) := isMarkovKernel_addIndepKernel P hc hf
  have hswap : P.map (fun ω ↦ (b ω, a ω)) = P.map (fun ω ↦ (b ω, f (b ω) + c ω)) := by
    have h1 : P.map (fun ω ↦ (b ω, a ω)) = (P.map (fun ω ↦ (a ω, b ω))).map Prod.swap :=
      (AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (ha.prodMk hb)).symm
    have h2 : P.map (fun ω ↦ (b ω, f (b ω) + c ω)) =
        (P.map (fun ω ↦ (f (b ω) + c ω, b ω))).map Prod.swap :=
      (AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (((hf.comp_aemeasurable hb).add hc).prodMk hb)).symm
    rw [h1, hab_law, h2]
  rw [hswap]
  ext S hS
  have hbc_meas : AEMeasurable (fun ω ↦ (b ω, f (b ω) + c ω)) P :=
    hb.prodMk ((hf.comp_aemeasurable hb).add hc)
  rw [Measure.map_apply_of_aemeasurable hbc_meas hS, Measure.compProd_apply hS]
  let S' : Set (E_b × E_a) := {p : E_b × E_a | (p.1, f p.1 + p.2) ∈ S}
  have hS' : MeasurableSet S' :=
    hS.preimage (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
  have hpre : ((fun ω ↦ (b ω, f (b ω) + c ω)) ⁻¹' S : Set Ω) =
      (fun ω ↦ (b ω, c ω)) ⁻¹' S' := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hb.prodMk hc) hS',
    hbc.map_prod_eq_prod_map_map hb hc, Measure.prod_apply hS']
  refine lintegral_congr fun β ↦ ?_
  change (P.map c) (Prod.mk β ⁻¹' S') = ((P.map c).map (fun y ↦ f β + y)) (Prod.mk β ⁻¹' S)
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
  rfl

/-- Disintegration identity for a joint distributional additive decomposition
`(a, b) \overset{\mathrm{d}}{=} (f(b) + c, b)` with `b` and `c` independent: integrating the law of
`f \beta + c` over `\beta \in B` against `P.map b` equals `P (a ⁻¹' A ∩ b ⁻¹' B)`. -/
theorem disintegration_of_add_indepFun_of_map_prod_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → E_a} {b : Ω → E_b} {c : Ω → E_a} {f : E_b → E_a}
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) (hc : AEMeasurable c P) (hf : Measurable f)
    (hab_law : P.map (fun ω ↦ (a ω, b ω)) = P.map (fun ω ↦ (f (b ω) + c ω, b ω)))
    (hbc : IndepFun b c P)
    {A : Set E_a} (hA : MeasurableSet A) {B : Set E_b} (hB : MeasurableSet B) :
    ∫⁻ β in B, (P.map c).map (fun y ↦ f β + y) A ∂(P.map b) = P (a ⁻¹' A ∩ b ⁻¹' B) := by
  have : IsMarkovKernel (addIndepKernel P c hf) := isMarkovKernel_addIndepKernel P hc hf
  have hprod := map_pair_eq_compProd_addIndepKernel_of_map_prod_eq ha hb hc hf hab_law hbc
  have hBA : MeasurableSet (B ×ˢ A) := hB.prod hA
  have hmap := congrArg (fun μ : Measure (E_b × E_a) ↦ μ (B ×ˢ A)) hprod
  rw [Measure.map_apply_of_aemeasurable (hb.prodMk ha) hBA, Measure.compProd_apply hBA] at hmap
  have hpre : (fun ω ↦ (b ω, a ω)) ⁻¹' (B ×ˢ A) = a ⁻¹' A ∩ b ⁻¹' B := by
    ext ω; simp [and_comm]
  rw [hpre] at hmap
  simp only [addIndepKernel, Kernel.coe_mk] at hmap
  rw [hmap, ← lintegral_indicator hB]
  refine lintegral_congr fun β ↦ ?_
  by_cases hβ : β ∈ B <;> simp [hβ]

/-- Regular conditional distribution of `a` given `b` under joint distributional equality
`(a, b) \overset{\mathrm{d}}{=} (f(b) + c, b)` when `b` and `c` are independent: for
`P.map b`-almost every `\beta`, `condDistrib a b P \beta` equals the pushforward of `P.map c` under
`y \mapsto f \beta + y`. -/
theorem condDistrib_eq_of_add_indepFun_of_map_prod_eq [StandardBorelSpace E_a] [Nonempty E_a]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → E_a} {b : Ω → E_b} {c : Ω → E_a} {f : E_b → E_a}
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) (hc : AEMeasurable c P) (hf : Measurable f)
    (hab_law : P.map (fun ω ↦ (a ω, b ω)) = P.map (fun ω ↦ (f (b ω) + c ω, b ω)))
    (hbc : IndepFun b c P) :
    condDistrib a b P =ᵐ[P.map b] fun β ↦ (P.map c).map (fun y ↦ f β + y) := by
  have : IsMarkovKernel (addIndepKernel P c hf) := isMarkovKernel_addIndepKernel P hc hf
  exact condDistrib_ae_eq_of_measure_eq_compProd hb ha
    (map_pair_eq_compProd_addIndepKernel_of_map_prod_eq ha hb hc hf hab_law hbc)

/-- Disintegration identity for an almost-sure additive decomposition `a =ᵐ[P] f ∘ b + c` with `b`
and `c` independent: integrating the law of `f β + c` over `β ∈ B` against `P.map b` equals
`P (a ⁻¹' A ∩ b ⁻¹' B)`. -/
theorem disintegration_of_add_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → E_a} {b : Ω → E_b} {c : Ω → E_a} {f : E_b → E_a}
    (hb : AEMeasurable b P) (hc : AEMeasurable c P) (hf : Measurable f)
    (ha_eq : a =ᵐ[P] fun ω ↦ f (b ω) + c ω) (hbc : IndepFun b c P)
    {A : Set E_a} (hA : MeasurableSet A) {B : Set E_b} (hB : MeasurableSet B) :
    ∫⁻ β in B, (P.map c).map (fun y ↦ f β + y) A ∂(P.map b) = P (a ⁻¹' A ∩ b ⁻¹' B) :=
  disintegration_of_add_indepFun_of_map_prod_eq
    (((hf.comp_aemeasurable hb).add hc).congr ha_eq.symm) hb hc hf
    (Measure.map_congr (ha_eq.prodMk Filter.EventuallyEq.rfl)) hbc hA hB

/-- Regular conditional distribution of `a =ᵐ[P] f ∘ b + c` given `b` when `b` and `c` are
independent: for `P.map b`-almost every `β`, `condDistrib a b P β` equals the pushforward of
`P.map c` under `y ↦ f β + y`. -/
theorem condDistrib_eq_of_add_indepFun [StandardBorelSpace E_a] [Nonempty E_a]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → E_a} {b : Ω → E_b} {c : Ω → E_a} {f : E_b → E_a}
    (hb : AEMeasurable b P) (hc : AEMeasurable c P) (hf : Measurable f)
    (ha_eq : a =ᵐ[P] fun ω ↦ f (b ω) + c ω) (hbc : IndepFun b c P) :
    condDistrib a b P =ᵐ[P.map b] fun β ↦ (P.map c).map (fun y ↦ f β + y) :=
  condDistrib_eq_of_add_indepFun_of_map_prod_eq
    (((hf.comp_aemeasurable hb).add hc).congr ha_eq.symm) hb hc hf
    (Measure.map_congr (ha_eq.prodMk Filter.EventuallyEq.rfl)) hbc

end AdditiveDisintegration

section LinearConditionalExpectation

variable {ι κ : Type*}

/-- Linear regression operator `\Sigma_{a,b} \Sigma_{b,b}^{-1}` mapping observed vectors in
`EuclideanSpace ℝ κ` to `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianRegressionOp [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin

/-- Defining formula for `gaussianRegressionOp`. -/
theorem gaussianRegressionOp_def [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    gaussianRegressionOp S =
      (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin :=
  rfl

/-- Centered regression residual `c = a - \mu_a - \Sigma_{a,b} \Sigma_{b,b}^{-1} (b - \mu_b)`
for a jointly Gaussian random vector `X = (a, b)` with mean `m` and covariance `S`. -/
noncomputable def gaussianResidual {Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.sumEquivProd (X ω)).1 - (EuclideanSpace.sumEquivProd m).1 -
    gaussianRegressionOp S
      ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2)

/-- Defining formula for `gaussianResidual`. -/
theorem gaussianResidual_def {Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ω : Ω) :
    gaussianResidual X m S ω =
      (EuclideanSpace.sumEquivProd (X ω)).1 - (EuclideanSpace.sumEquivProd m).1 -
        gaussianRegressionOp S
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2) :=
  rfl

/-- When the observed covariance block is positive definite, the Gaussian regression residual
is independent of the observed coordinate block. -/
theorem indepFun_gaussianResidual_obs {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    IndepFun (gaussianResidual X m S) (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P := by
  have hind := hX.indepFun_gaussianResidual
  have hpinv := Matrix.covariancePseudoInverse_of_posDef hS₂₂
  convert hind using 2
  simp only [gaussianResidual_def, gaussianRegressionOp_def, hpinv]

private noncomputable def affineResidualCLM [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι :=
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).toContinuousLinearMap) -
    (gaussianRegressionOp S).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).toContinuousLinearMap)

private theorem affineResidualCLM_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    affineResidualCLM S x =
      (EuclideanSpace.sumEquivProd x).1 -
        gaussianRegressionOp S (EuclideanSpace.sumEquivProd x).2 :=
  rfl

private theorem gaussianResidual_eq_affineCLM {Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ω : Ω) :
    gaussianResidual X m S ω = affineResidualCLM S (X ω) - affineResidualCLM S m := by
  simp only [gaussianResidual_def, affineResidualCLM_apply, map_sub]
  abel

private theorem integrable_gaussianResidual {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) :
    Integrable (gaussianResidual X m S) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L := affineResidualCLM S
  have hL_int : Integrable (fun ω ↦ L (X ω)) P := by
    have h1 : Integrable L (P.map X) := by
      rw [hX.map_eq]
      exact L.integrable_comp IsGaussian.integrable_id
    exact (integrable_map_measure h1.1 hX.aemeasurable).mp h1
  have heq : gaussianResidual X m S = fun ω ↦ L (X ω) - L m :=
    funext (gaussianResidual_eq_affineCLM X m S)
  rw [heq]
  exact hL_int.sub (integrable_const (L m))

private theorem integrable_norm_sq_gaussianResidual {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hX : HasLaw X (multivariateGaussian m S) P) :
    Integrable (fun ω ↦ ‖gaussianResidual X m S ω‖ ^ 2) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L := affineResidualCLM S
  have hmem : MemLp (fun ω ↦ L (X ω)) 2 P := by
    have hmap : MemLp L 2 (P.map X) := by
      rw [hX.map_eq]
      exact IsGaussian.memLp_two_id.of_le_mul (c := ‖L‖)
        (L.continuous.comp_aestronglyMeasurable IsGaussian.memLp_two_id.aestronglyMeasurable)
        (.of_forall fun x ↦ by simpa [mul_comm] using L.le_opNorm x)
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hX.aemeasurable).mp hmap
  have hmem_res : MemLp (gaussianResidual X m S) 2 P := by
    have heq : gaussianResidual X m S = fun ω ↦ L (X ω) - L m :=
      funext (gaussianResidual_eq_affineCLM X m S)
    rw [heq]
    exact hmem.sub (memLp_const (L m))
  exact (memLp_two_iff_integrable_sq_norm hmem_res.aestronglyMeasurable).mp hmem_res

private theorem integral_gaussianResidual_eq_zero {Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hX : HasLaw X (multivariateGaussian m S) P) :
    ∫ ω, gaussianResidual X m S ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L := affineResidualCLM S
  have hX_int : Integrable X P := by
    have h1 : Integrable id (P.map X) := by
      rw [hX.map_eq]
      exact IsGaussian.integrable_id
    exact (integrable_map_measure h1.1 hX.aemeasurable).mp h1
  have heq : gaussianResidual X m S = fun ω ↦ L (X ω) - L m :=
    funext (gaussianResidual_eq_affineCLM X m S)
  rw [heq, integral_sub (L.integrable_comp hX_int) (integrable_const (L m)),
    L.integral_comp_comm hX_int,
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hX, integral_const]
  simp

/-- Minimum mean-square error optimality of the Gaussian conditional mean: among all measurable
predictors `g(b)` with finite second-moment prediction error, the linear predictor
`\mu_a + \Sigma_{a,b} \Sigma_{b,b}^{-1} (b - \mu_b)` minimizes `E ‖a - g(b)‖²`. -/
theorem regression_minimizes_sq_error {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef)
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι} (hg : Measurable g)
    (hg_int : Integrable
      (fun ω ↦ ‖(EuclideanSpace.sumEquivProd (X ω)).1 -
        g ((EuclideanSpace.sumEquivProd (X ω)).2)‖ ^ 2) P) :
    ∫ ω, ‖(EuclideanSpace.sumEquivProd (X ω)).1 -
      ((EuclideanSpace.sumEquivProd m).1 +
        gaussianRegressionOp S
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2))‖ ^ 2 ∂P ≤
      ∫ ω, ‖(EuclideanSpace.sumEquivProd (X ω)).1 -
        g ((EuclideanSpace.sumEquivProd (X ω)).2)‖ ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a : Ω → EuclideanSpace ℝ ι := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
  let b : Ω → EuclideanSpace ℝ κ := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2
  let f₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι := condGaussianMeanInv m S
  let h : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι := fun β ↦ f₀ β - g β
  let r : Ω → EuclideanSpace ℝ ι := gaussianResidual X m S
  have hf₀_meas : Measurable f₀ := by
    unfold f₀ condGaussianMeanInv
    fun_prop
  have hh_meas : Measurable h := hf₀_meas.sub hg
  have hb_aemeas : AEMeasurable b P :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι)
      (κ := κ)).continuous.snd.measurable.comp_aemeasurable hX.aemeasurable
  have hr_eq : ∀ ω, a ω - f₀ (b ω) = r ω := fun ω ↦ by
    simp only [a, b, f₀, r, condGaussianMeanInv_def, gaussianResidual_def]
    abel
  have hdecomp : ∀ ω, a ω - g (b ω) = r ω + h (b ω) := fun ω ↦ by
    calc
      a ω - g (b ω) = (a ω - f₀ (b ω)) + (f₀ (b ω) - g (b ω)) := by abel
      _ = r ω + h (b ω) := by rw [hr_eq ω]
  have hr_sq_int : Integrable (fun ω ↦ ‖r ω‖ ^ 2) P := integrable_norm_sq_gaussianResidual hX
  have hr_int : Integrable r P := integrable_gaussianResidual hX
  have hhb_sq_int : Integrable (fun ω ↦ ‖h (b ω)‖ ^ 2) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖h (b ω)‖ ^ 2) P :=
      (hh_meas.comp_aemeasurable hb_aemeas).aestronglyMeasurable.norm.pow 2
    refine Integrable.mono' ((hg_int.const_mul 2).add (hr_sq_int.const_mul 2)) haesm
      (.of_forall fun ω ↦ ?_)
    have heq : h (b ω) = (a ω - g (b ω)) - r ω := by
      rw [hdecomp ω]
      abel
    rw [heq, Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖(a ω - g (b ω)) - r ω‖ ≤ ‖a ω - g (b ω)‖ + ‖r ω‖ := norm_sub_le _ _
    have hsq : (‖a ω - g (b ω)‖ + ‖r ω‖) ^ 2 ≤
        2 * ‖a ω - g (b ω)‖ ^ 2 + 2 * ‖r ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a ω - g (b ω)‖ - ‖r ω‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hhb_memLp : MemLp (fun ω ↦ h (b ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (hh_meas.comp_aemeasurable hb_aemeas).aestronglyMeasurable).mpr hhb_sq_int
  have hhb_int : Integrable (fun ω ↦ h (b ω)) P := hhb_memLp.integrable one_le_two
  have hind_rh : IndepFun r (fun ω ↦ h (b ω)) P :=
    (indepFun_gaussianResidual_obs hX hS₂₂).comp measurable_id hh_meas
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪r ω, h (b ω)⟫) P :=
    (hind_rh.integrable_bilin hr_int hhb_int (innerSL ℝ)).const_mul 2
  have hcross_zero : ∫ ω, 2 * ⟪r ω, h (b ω)⟫ ∂P = 0 := by
    rw [integral_const_mul]
    simp_rw [← innerSL_apply_apply ℝ]
    rw [hind_rh.integral_bilin hr_int hhb_int (innerSL ℝ),
      integral_gaussianResidual_eq_zero hX]
    simp
  have hexpand : (fun ω ↦ ‖a ω - g (b ω)‖ ^ 2) =
      fun ω ↦ (‖r ω‖ ^ 2 + 2 * ⟪r ω, h (b ω)⟫) + ‖h (b ω)‖ ^ 2 := by
    funext ω
    rw [hdecomp ω, norm_add_sq_real]
  have hr_goal : (fun ω ↦ ‖(EuclideanSpace.sumEquivProd (X ω)).1 -
      ((EuclideanSpace.sumEquivProd m).1 +
        gaussianRegressionOp S
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2))‖ ^ 2) =
      fun ω ↦ ‖r ω‖ ^ 2 := by
    funext ω
    exact congrArg (· ^ 2) (congrArg norm (hr_eq ω))
  change ∫ ω, ‖(EuclideanSpace.sumEquivProd (X ω)).1 -
      ((EuclideanSpace.sumEquivProd m).1 +
        gaussianRegressionOp S
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2))‖ ^ 2 ∂P ≤
    ∫ ω, ‖a ω - g (b ω)‖ ^ 2 ∂P
  rw [hr_goal, hexpand,
    integral_add (f := fun ω ↦ ‖r ω‖ ^ 2 + 2 * ⟪r ω, h (b ω)⟫) (g := fun ω ↦ ‖h (b ω)‖ ^ 2)
      (hr_sq_int.add hcross_int) hhb_sq_int,
    integral_add (f := fun ω ↦ ‖r ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪r ω, h (b ω)⟫)
      hr_sq_int hcross_int,
    hcross_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)

end LinearConditionalExpectation

section MatheronUpdateRule

variable {ι κ : Type*}

/-- Matheron's pathwise conditioning update rule for finite-dimensional Gaussian vectors:
`(a, b) ↦ a + \Sigma_{a,b} \Sigma_{b,b}^{-1} (\beta - b)`. -/
noncomputable def matheronUpdateFinite [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (β : EuclideanSpace ℝ κ)
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  a + (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin (β - b)

/-- Defining formula for `matheronUpdateFinite`. -/
theorem matheronUpdateFinite_def [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (β : EuclideanSpace ℝ κ)
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    matheronUpdateFinite S β a b =
      a + (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin (β - b) :=
  rfl

private theorem matheronUpdateFinite_eq_condMean_add_residual {Ω : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Ω → EuclideanSpace ℝ (ι ⊕ κ)) (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (β : EuclideanSpace ℝ κ) (ω : Ω) :
    matheronUpdateFinite S β
      (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2 =
      condGaussianMeanInv m S β + gaussianResidual X m S ω := by
  simp only [matheronUpdateFinite_def, condGaussianMeanInv_def, gaussianResidual_def,
    gaussianRegressionOp_def]
  have hsub :
      (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (β - (EuclideanSpace.sumEquivProd m).2) -
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2) =
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (β - (EuclideanSpace.sumEquivProd (X ω)).2) := by
    rw [← map_sub]
    congr 1
    abel
  calc
    (EuclideanSpace.sumEquivProd (X ω)).1 +
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (β - (EuclideanSpace.sumEquivProd (X ω)).2) =
      (EuclideanSpace.sumEquivProd (X ω)).1 +
        ((S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (β - (EuclideanSpace.sumEquivProd m).2) -
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2)) := by
      rw [hsub]
    _ = (EuclideanSpace.sumEquivProd m).1 +
          (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (β - (EuclideanSpace.sumEquivProd m).2) +
          ((EuclideanSpace.sumEquivProd (X ω)).1 - (EuclideanSpace.sumEquivProd m).1 -
            (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
              ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2)) := by
      abel

private theorem map_gaussianResidual_eq {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    P.map (gaussianResidual X m S) = multivariateGaussian 0 S.gaussianCondCov := by
  let A : Matrix ι κ ℝ :=
    S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹
  let R : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 (-A)
  have hR_vec (x : EuclideanSpace ℝ (ι ⊕ κ)) :
      R.toEuclideanLin x =
        (EuclideanSpace.sumEquivProd x).1 - A.toEuclideanLin (EuclideanSpace.sumEquivProd x).2 := by
    ext i
    have hleft : (R.toEuclideanLin x).ofLp = Matrix.mulVec R x.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) R x
    have hright : (A.toEuclideanLin (EuclideanSpace.sumEquivProd x).2).ofLp =
        Matrix.mulVec A ((EuclideanSpace.sumEquivProd x).2).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) A (EuclideanSpace.sumEquivProd x).2
    change (R.toEuclideanLin x).ofLp i = _
    rw [hleft, WithLp.ofLp_sub, hright]
    dsimp only [R]
    rw [Matrix.fromCols_mulVec]
    simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Pi.sub_apply]
    rfl
  have hres_fun : gaussianResidual X m S =
      (fun x ↦ R.toEuclideanLin x + (-R.toEuclideanLin m)) ∘ X := by
    funext ω
    simp only [Function.comp_apply, gaussianResidual_def, gaussianRegressionOp_def, hR_vec,
      map_sub, A]
    abel
  have hR_cov : R * S * R.transpose = S.gaussianCondCov := by
    let S₁₁ := S.submatrix Sum.inl Sum.inl
    let S₁₂ := S.submatrix Sum.inl Sum.inr
    let S₂₁ := S.submatrix Sum.inr Sum.inl
    let S₂₂ := S.submatrix Sum.inr Sum.inr
    have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
      ext (i | i) (j | j) <;> rfl
    have hAS₂₂ : A * S₂₂ = S₁₂ := by
      dsimp only [A, S₁₂, S₂₂]
      rw [Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂₂.isUnit),
        Matrix.mul_one]
    change Matrix.fromCols 1 (-A) * S * (Matrix.fromCols 1 (-A)).transpose = S.gaussianCondCov
    calc
      _ = Matrix.fromCols 1 (-A) * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
          (Matrix.fromCols 1 (-A)).transpose := by rw [← hblocks]
      _ = (S₁₁ - A * S₂₁) * 1 + (S₁₂ - A * S₂₂) * (-A).transpose := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
      _ = S₁₁ - A * S₂₁ := by
        rw [hAS₂₂, sub_self]
        simp only [Matrix.mul_one, Matrix.zero_mul, add_zero]
      _ = S.gaussianCondCov := by
        rw [← condGaussianCovInv_eq_gaussianCondCov hS₂₂, condGaussianCovInv_def]
  rw [hres_fun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable,
    hX.map_eq, TauCeti.Probability.map_affine_multivariateGaussian m hS R (-R.toEuclideanLin m),
    add_neg_cancel, hR_cov]

/-- **Matheron's Update Rule**: for a jointly Gaussian vector `X = (a, b)` with
mean `m` and positive-semidefinite covariance `S` whose observed block is positive definite,
pushing forward `(a, b)` under `matheronUpdateFinite S β` produces the conditional Gaussian law
`m.gaussianCondKernel S β`. -/
theorem matheron_update_law {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (β : EuclideanSpace ℝ κ) :
    P.map (fun ω ↦ matheronUpdateFinite S β
      (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2) =
      m.gaussianCondKernel S β := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hdecomp :
      (fun ω ↦ matheronUpdateFinite S β
        (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2) =
      (fun r ↦ (1 : Matrix ι ι ℝ).toEuclideanLin r + m.gaussianCondMean S β) ∘
        gaussianResidual X m S := by
    funext ω
    simp only [Function.comp_apply, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
      ← condGaussianMeanInv_eq_gaussianCondMean m hS₂₂]
    rw [matheronUpdateFinite_eq_condMean_add_residual X m S β ω, add_comm]
  have hres_meas : AEMeasurable (gaussianResidual X m S) P :=
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).continuous.fst.measurable.sub
      measurable_const |>.sub
      ((gaussianRegressionOp S).toContinuousLinearMap.continuous.measurable.comp
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).continuous.snd.measurable.sub
          measurable_const))).comp_aemeasurable hX.aemeasurable
  rw [hdecomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hres_meas,
    map_gaussianResidual_eq hX hS hS₂₂,
    TauCeti.Probability.map_affine_multivariateGaussian 0
      (Matrix.PosSemidef.gaussianCondCov hS) 1 (m.gaussianCondMean S β),
    EuclideanSpace.gaussianCondKernel_apply]
  simp

/-- Centered specialization (`m = 0`) of Matheron's update rule (`matheron_update_law`). -/
theorem matheron_update_law_centered {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (β : EuclideanSpace ℝ κ) :
    P.map (fun ω ↦ matheronUpdateFinite S β
      (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2) =
      (0 : EuclideanSpace ℝ (ι ⊕ κ)).gaussianCondKernel S β :=
  matheron_update_law hX hS hS₂₂ β

/-- Regular conditional distribution form of Matheron's update rule: for a jointly Gaussian vector
`X = (a, b)` with positive-definite observed covariance block, `condDistrib a b P` agrees
`P.map b`-almost everywhere with the law of `matheronUpdateFinite S β a b`. -/
theorem matheron_update_condDistrib {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      fun β ↦ P.map (fun ω ↦ matheronUpdateFinite S β
        (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a : Ω → EuclideanSpace ℝ ι := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
  let b : Ω → EuclideanSpace ℝ κ := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2
  let f : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι := condGaussianMeanInv m S
  let c : Ω → EuclideanSpace ℝ ι := gaussianResidual X m S
  have hb : AEMeasurable b P :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι)
      (κ := κ)).continuous.snd.measurable.comp_aemeasurable hX.aemeasurable
  have hc : AEMeasurable c P :=
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).continuous.fst.measurable.sub
      measurable_const |>.sub
      ((gaussianRegressionOp S).toContinuousLinearMap.continuous.measurable.comp
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).continuous.snd.measurable.sub
          measurable_const))).comp_aemeasurable hX.aemeasurable
  have hf : Measurable f := by
    unfold f condGaussianMeanInv
    fun_prop
  have ha_eq : a =ᵐ[P] fun ω ↦ f (b ω) + c ω := .of_forall fun ω ↦ by
    simp only [a, b, f, c, condGaussianMeanInv_def, gaussianResidual_def, gaussianRegressionOp_def]
    abel
  have hbc : IndepFun b c P := (indepFun_gaussianResidual_obs hX hS₂₂).symm
  filter_upwards [condDistrib_eq_of_add_indepFun hb hc hf ha_eq hbc] with β hβ
  rw [hβ, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hc]
  congr 1
  funext ω
  exact (matheronUpdateFinite_eq_condMean_add_residual X m S β ω).symm

/-- Centered-Gaussian counterexample showing that marginal equality in law
`P.map a = P.map (fun ω ↦ f (b ω) + c ω)` is insufficient for conditional disintegration even when
`(a, b)` is centered jointly Gaussian and `b` is independent of `c`: on
`Ω = EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` under `P = stdGaussian Ω`, taking `c` and `b` to be the
first and second coordinate blocks, `f = id`, and `a = -b + c` yields centered jointly Gaussian
`(a, b)` with positive-definite covariance `[[2, -1], [-1, 1]]`, `IndepFun b c P`, and
`P.map a = P.map (fun ω ↦ f (b ω) + c ω)`, yet `condDistrib a b P` does not agree `P.map b`-almost
everywhere with `β ↦ (P.map c).map (fun y ↦ f β + y)`. -/
theorem erratum_eq6_lemma2_marginal_law_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
    let P : Measure Ω := stdGaussian Ω
    let c : Ω → E := fun ω ↦ (EuclideanSpace.sumEquivProd ω).1
    let b : Ω → E := fun ω ↦ (EuclideanSpace.sumEquivProd ω).2
    let f : E → E := id
    let a : Ω → E := fun ω ↦ -b ω + c ω
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (2 : ℝ)) (Matrix.of fun _ _ ↦ (-1 : ℝ))
        (Matrix.of fun _ _ ↦ (-1 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ))
    IsProbabilityMeasure P ∧
      S.PosSemidef ∧
      HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)).symm
        (a ω, b ω)) (multivariateGaussian 0 S) P ∧
      IndepFun b c P ∧
      Measurable f ∧
      P.map a = P.map (fun ω ↦ f (b ω) + c ω) ∧
      ¬ (condDistrib a b P =ᵐ[P.map b] fun β ↦ (P.map c).map (fun y ↦ f β + y)) := by
  intro E Ω P c b f a S
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hId : HasLaw (id : Ω → Ω) (multivariateGaussian 0 1) P := by
    rw [multivariateGaussian_zero_one]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have h1_sub :
      ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).submatrix Sum.inr Sum.inr).PosDef := by
    have heq : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).submatrix Sum.inr Sum.inr = 1 := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [heq]; exact Matrix.PosDef.one
  have hc_eq_res : c = gaussianResidual (id : Ω → Ω) 0 1 := by
    funext ω; ext i; fin_cases i
    simp [c, gaussianResidual_def, gaussianRegressionOp_def, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
  have hind : IndepFun b c P := by
    rw [hc_eq_res]
    exact (indepFun_gaussianResidual_obs hId h1_sub).symm
  let M_a : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun _ r ↦ match r with | Sum.inl _ => 1 | Sum.inr _ => -1
  let M_s : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have ha_lin : a = fun z ↦ 0 + M_a.toEuclideanLin z := by
    funext z; ext i; fin_cases i
    simp only [a, b, c, M_a, EuclideanSpace.sumEquivProd, zero_add, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one]
    change -z.ofLp (Sum.inr 0) + z.ofLp (Sum.inl 0) =
      1 * z.ofLp (Sum.inl 0) + -1 * z.ofLp (Sum.inr 0)
    ring
  have hs_lin : (fun ω : Ω ↦ f (b ω) + c ω) = fun z ↦ 0 + M_s.toEuclideanLin z := by
    funext z; ext i; fin_cases i
    simp only [f, id_eq, b, c, M_s, EuclideanSpace.sumEquivProd, zero_add, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one]
    change z.ofLp (Sum.inr 0) + z.ofLp (Sum.inl 0) =
      1 * z.ofLp (Sum.inl 0) + 1 * z.ofLp (Sum.inr 0)
    ring
  have hmarg_law : P.map a = P.map (fun ω ↦ f (b ω) + c ω) := by
    change (stdGaussian Ω).map a = (stdGaussian Ω).map (fun ω ↦ f (b ω) + c ω)
    rw [ha_lin, hs_lin, map_locationScale_stdGaussian, map_locationScale_stdGaussian]
    congr 1
    ext i j; fin_cases i; fin_cases j
    simp [M_a, M_s, Matrix.mul_apply]; norm_num
  let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun r s ↦
      match r, s with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl _, Sum.inr _ => -1
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr _ => 1
  have hS_eq : S = L * Lᵀ := by
    ext r s
    rcases r with i | i <;> rcases s with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [S, L, Matrix.mul_apply]
    norm_num
  have hS_psd : S.PosSemidef := by
    rw [hS_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hjoint_law :
      HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)).symm
        (a ω, b ω)) (multivariateGaussian 0 S) P := by
    have hfn :
        (fun ω : Ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)).symm
          (a ω, b ω)) = fun z ↦ 0 + L.toEuclideanLin z := by
      funext z; ext r
      rcases r with i | i <;> fin_cases i
      · simp only [a, b, c, L, EuclideanSpace.sumEquivProd, zero_add, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Fin.sum_univ_one]
        change -z.ofLp (Sum.inr 0) + z.ofLp (Sum.inl 0) =
          1 * z.ofLp (Sum.inl 0) + -1 * z.ofLp (Sum.inr 0)
        ring
      · simp [b, L, EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine ⟨(by rw [hfn]; fun_prop), ?_⟩
    change (stdGaussian Ω).map _ = _
    rw [hfn, map_locationScale_stdGaussian, hS_eq]
  refine ⟨hP_prob, hS_psd, hjoint_law, hind, measurable_id, hmarg_law, ?_⟩
  intro hbad
  have hb_meas : Measurable b :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)).continuous.snd.measurable
  have hc_meas : Measurable c :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)).continuous.fst.measurable
  have htrue : condDistrib a b P =ᵐ[P.map b] fun β ↦ (P.map c).map (fun y ↦ -β + y) :=
    condDistrib_eq_of_add_indepFun hb_meas.aemeasurable hc_meas.aemeasurable
      measurable_neg (.of_forall fun _ ↦ rfl) hind
  let M_b : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun _ r ↦ match r with | Sum.inl _ => 0 | Sum.inr _ => 1
  let M_c : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun _ r ↦ match r with | Sum.inl _ => 1 | Sum.inr _ => 0
  have hmap_b : P.map b = multivariateGaussian 0 1 := by
    have hfb : b = fun z ↦ 0 + M_b.toEuclideanLin z := by
      funext z; ext i; fin_cases i
      simp [b, M_b, EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    change (stdGaussian Ω).map b = _
    rw [hfb, map_locationScale_stdGaussian]
    congr 1; ext i j; fin_cases i; fin_cases j; simp [M_b, Matrix.mul_apply]
  have hmap_c : P.map c = stdGaussian E := by
    have hfc : c = fun z ↦ 0 + M_c.toEuclideanLin z := by
      funext z; ext i; fin_cases i
      simp [c, M_c, EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    change (stdGaussian Ω).map c = _
    rw [hfc, map_locationScale_stdGaussian, ← multivariateGaussian_zero_one]
    congr 1; ext i j; fin_cases i; fin_cases j; simp [M_c, Matrix.mul_apply]
  have hshift_law (m : E) : (P.map c).map (fun y ↦ m + y) = multivariateGaussian m 1 := by
    have hfn :
        (fun y : E ↦ m + y) = fun y ↦ m + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y := by
      funext y; simp
    rw [hmap_c, hfn, map_locationScale_stdGaussian]
    simp
  have hae_zero : ∀ᵐ β ∂(multivariateGaussian (0 : E) 1), β 0 = 0 := by
    rw [← hmap_b]
    filter_upwards [htrue.symm.trans hbad] with β hβ
    have hβ' : (P.map c).map (fun y ↦ -β + y) = (P.map c).map (fun y ↦ β + y) := hβ
    rw [hshift_law (-β), hshift_law β] at hβ'
    have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦
      ∫ x : EuclideanSpace ℝ (Fin 1), x 0 ∂μ) hβ'
    dsimp only at hint
    rw [TauCeti.Probability.integral_eval_multivariateGaussian (-β) 1 0,
      TauCeti.Probability.integral_eval_multivariateGaussian β 1 0] at hint
    have hneg : (-β) 0 = -(β 0) := rfl
    linarith
  have hcov0 :
      cov[fun β : E ↦ β 0, fun β : E ↦ β 0; multivariateGaussian 0 1] = 0 := by
    have hae_fn : (fun β : E ↦ β 0) =ᵐ[multivariateGaussian 0 1] fun _ : E ↦ (0 : ℝ) := hae_zero
    rw [TauCeti.covariance_congr_ae hae_fn hae_fn, ProbabilityTheory.covariance_const_left]
  have hcov1 :
      cov[fun β : E ↦ β 0, fun β : E ↦ β 0; multivariateGaussian 0 1] = 1 := by
    simpa using covariance_eval_multivariateGaussian (μ := (0 : E))
      (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)) (0 : Fin 1) (0 : Fin 1)
  linarith

end MatheronUpdateRule

end Papers.arxiv_2011_04026
