module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Sparsity, Information, and the Discrete Cosine Transform

This module formalizes Appendix A of Alfredo Nava-Tudela,
*Predictive refinement methodology for compressed sensing imaging* (`arXiv:2002.09765v1`), under
standard Lean axioms: mutual information in bits (`mutualInfoBits`) and Shannon's finite-discrete
formula (`mutualInfoBits_eq_sum`), covariance (`covariance_eq_integral_mul_sub`,
`covariance_comp_eq_sum`) and Pearson correlation (`ProbabilityTheory.pearsonCorr`) with an
uncorrelated non-independent witness, the Gel'fand–Yaglom bivariate Gaussian formula
(`mutualInfoBits_hasLaw_bivariateGaussian`), linear-transform data processing and non-singular
invariance, and covariance decorrelation on `ProbabilityTheory.crossCovMatrix` /
`TauCeti.covMatrix` via orthogonal and DCT-II transforms.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2002_09765

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}

/-! ### Mutual information in bits and Shannon's finite discrete formula -/

/-- Mutual information in bits between two random variables `X` and `Y` under `P`. -/
def mutualInfoBits (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoBits`. -/
theorem mutualInfoBits_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoBits X Y P = (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2 := rfl

/-- Mutual information in bits between two random variables is nonnegative. -/
theorem mutualInfoBits_nonneg (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBits X Y P := div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Mutual information in bits is symmetric for almost-everywhere measurable random variables. -/
theorem mutualInfoBits_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBits X Y P = mutualInfoBits Y X P := by
  rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_comm hX hY]

/-- Independent random variables have zero mutual information in bits. -/
theorem mutualInfoBits_eq_zero_of_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) :
    mutualInfoBits X Y P = 0 := by
  rw [mutualInfoBits_def, (mutualInfoRV_eq_zero_iff_indepFun hX hY).mpr hXY]; simp

/-- Under finite mutual information, vanishing of `mutualInfoBits` characterizes independence. -/
theorem mutualInfoBits_eq_zero_iff_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞) :
    mutualInfoBits X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [mutualInfoBits_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin, mutualInfoRV_eq_zero_iff_indepFun hX hY]

private lemma ac_joint_prod_marginals [Finite α] [MeasurableSingletonClass α] [Finite β]
    [MeasurableSingletonClass β] (ρ : Measure (α × β)) : ρ ≪ ρ.fst.prod ρ.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← Set.Finite.coe_toFinset s.toFinite, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hprod : (ρ.fst.prod ρ.snd) {q} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (s.toFinite.mem_toFinset.mp hq)) hs
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hprod
  rcases hprod with h1 | h2
  · exact measure_mono_null (fun z hz ↦ congrArg Prod.fst hz)
      (by rwa [Measure.fst_apply (.singleton q.1)] at h1)
  · exact measure_mono_null (fun z hz ↦ congrArg Prod.snd hz)
      (by rwa [Measure.snd_apply (.singleton q.2)] at h2)

/-- **Shannon's discrete mutual information formula**: on finite alphabets, `mutualInfoBits X Y P`
equals the double sum of joint atom probabilities weighted by base-`2` log-likelihood ratios. -/
theorem mutualInfoBits_eq_sum [Fintype α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBits X Y P = ∑ a : α, ∑ b : β, (P.map fun ω ↦ (X ω, Y ω)).real {(a, b)} *
      Real.logb 2 ((P.map fun ω ↦ (X ω, Y ω)).real {(a, b)} /
        ((P.map X).real {a} * (P.map Y).real {b})) := by
  set ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).2 ‹_›
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  have hsnd : ρ.snd = P.map Y := Measure.snd_map_prodMk₀ hX hY
  have hac : ρ ≪ ρ.fst.prod ρ.snd := ac_joint_prod_marginals ρ
  rw [mutualInfoBits_def, mutualInfoRV_def, mutualInfo_def,
    toReal_klDiv hac Integrable.of_finite, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpr : (ρ.fst.prod ρ.snd).real {(a, b)} = (P.map X).real {a} * (P.map Y).real {b} := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      hfst, hsnd]; rfl
  by_cases hν : (ρ.fst.prod ρ.snd) {(a, b)} = 0
  · simp [Measure.real, hac hν]
  · simp only [smul_eq_mul, llr]
    rw [Measure.rnDeriv_eq_measure_singleton_div hν (measure_ne_top _ _), ENNReal.toReal_div]
    change ρ.real {(a, b)} * Real.log (ρ.real {(a, b)} / (ρ.fst.prod ρ.snd).real {(a, b)}) /
      Real.log 2 = _
    rw [hpr, mul_div_assoc, Real.log_div_log]

/-! ### Covariance, Pearson correlation, and non-equivalence with independence -/

/-- Second-moment expansion of covariance: $\mathrm{cov}(X, Y) = E[XY] - E[X]E[Y]$. -/
theorem covariance_eq_integral_mul_sub {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
  ProbabilityTheory.covariance_eq_sub hX hY

/-- Finite-discrete covariance expansion in terms of joint and marginal singleton probabilities. -/
theorem covariance_comp_eq_sum [Fintype α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSingletonClass β] {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (x : α → ℝ) (y : β → ℝ) :
    cov[x ∘ U, y ∘ V; P] =
      (∑ i : α, ∑ j : β, x i * y j * (P.map fun ω ↦ (U ω, V ω)).real {(i, j)}) -
        (∑ i : α, x i * (P.map U).real {i}) * (∑ j : β, y j * (P.map V).real {j}) := by
  have _ : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).2 ‹_›
  have _ : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 ‹_›
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).2 ‹_›
  have hx_lp : MemLp (x ∘ U) 2 P := (MemLp.of_discrete (f := x) (μ := P.map U)).comp_of_map hU
  have hy_lp : MemLp (y ∘ V) 2 P := (MemLp.of_discrete (f := y) (μ := P.map V)).comp_of_map hV
  have hU_int : ∫ ω, x (U ω) ∂P = ∑ i : α, x i * (P.map U).real {i} := by
    rw [← integral_map hU Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hV_int : ∫ ω, y (V ω) ∂P = ∑ j : β, y j * (P.map V).real {j} := by
    rw [← integral_map hV Measurable.of_discrete.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hUV_int : ∫ ω, x (U ω) * y (V ω) ∂P =
      ∑ i : α, ∑ j : β, x i * y j * (P.map fun ω ↦ (U ω, V ω)).real {(i, j)} := by
    have hmap := integral_map (φ := fun ω ↦ (U ω, V ω)) (f := fun q : α × β ↦ x q.1 * y q.2)
      (hU.prodMk hV) Measurable.of_discrete.aestronglyMeasurable
    rw [← hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [covariance_eq_integral_mul_sub hx_lp hy_lp]
  simp only [Function.comp_apply, hU_int, hV_int, hUV_int]

/-- Uniform three-point probability measure on `Fin 3` supporting the witness `(X, X²)`. -/
def uncorrWitnessMeasure : Measure (Fin 3) :=
  (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

/-- First coordinate `X = ![-1, 0, 1]` of the uncorrelated non-independent witness on `Fin 3`. -/
def uncorrWitnessX : Fin 3 → ℝ := ![-1, 0, 1]

/-- Second coordinate `Y = ![1, 0, 1] = X²` of the uncorrelated non-independent witness. -/
def uncorrWitnessY : Fin 3 → ℝ := ![1, 0, 1]

/-- `uncorrWitnessMeasure` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureUncorrWitness : IsProbabilityMeasure uncorrWitnessMeasure where
  measure_univ := by
    simp only [uncorrWitnessMeasure, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Zero correlation does not imply independence: `uncorrWitnessX` and `uncorrWitnessY` have
positive variances and zero `ProbabilityTheory.pearsonCorr`, yet are not independent. -/
theorem uncorrWitness_pearsonCorr_zero_and_not_indepFun :
    0 < Var[uncorrWitnessX; uncorrWitnessMeasure] ∧ 0 < Var[uncorrWitnessY; uncorrWitnessMeasure] ∧
      ProbabilityTheory.pearsonCorr uncorrWitnessX uncorrWitnessY uncorrWitnessMeasure = 0 ∧
      ¬ (uncorrWitnessX ⟂ᵢ[uncorrWitnessMeasure] uncorrWitnessY) := by
  have hreal : ∀ i : Fin 3, uncorrWitnessMeasure.real {i} = 1 / 3 := fun i ↦ by
    fin_cases i <;> simp [Measure.real, uncorrWitnessMeasure, Set.mem_singleton_iff, Fin.ext_iff]
  have hint : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂uncorrWitnessMeasure = (f 0 + f 1 + f 2) / 3 :=
    fun f ↦ by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
      simp only [hreal, smul_eq_mul]; ring
  have hVX : Var[uncorrWitnessX; uncorrWitnessMeasure] = 2 / 3 := by
    rw [variance_eq_sub MemLp.of_discrete, hint, hint]; simp [uncorrWitnessX]; norm_num
  have hVY : Var[uncorrWitnessY; uncorrWitnessMeasure] = 2 / 9 := by
    rw [variance_eq_sub MemLp.of_discrete, hint, hint]; simp [uncorrWitnessY]; norm_num
  have hcov : cov[uncorrWitnessX, uncorrWitnessY; uncorrWitnessMeasure] = 0 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hint, hint, hint]
    simp [uncorrWitnessX, uncorrWitnessY]
  refine ⟨by linarith, by linarith, by simp [ProbabilityTheory.pearsonCorr_def, hcov],
    fun hind ↦ ?_⟩
  have hpreX : uncorrWitnessX ⁻¹' ({0} : Set ℝ) = {1} := by
    ext i; fin_cases i <;> simp [uncorrWitnessX]
  have hpreY : uncorrWitnessY ⁻¹' ({0} : Set ℝ) = {1} := by
    ext i; fin_cases i <;> simp [uncorrWitnessY]
  have hmul := hind.measure_inter_preimage_eq_mul {0} {0} (.singleton (0 : ℝ)) (.singleton (0 : ℝ))
  have hm1 : uncorrWitnessMeasure {1} = (3 : ℝ≥0∞)⁻¹ := by
    simp [uncorrWitnessMeasure, Set.mem_singleton_iff, Fin.ext_iff]
  rw [hpreX, hpreY, Set.inter_self, hm1] at hmul
  have hreal_eq := congrArg ENNReal.toReal hmul
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal_eq
  norm_num at hreal_eq

/-! ### Gel'fand–Yaglom formula for bivariate Gaussian random variables -/

/-- Conditional Gaussian Markov kernel of $Y \mid X = x$ with conditional mean
$\mu_Y + \rho (\sigma_Y / \sigma_X) (x - \mu_X)$ and variance $(1 - \rho^2) \sigma_Y^2$. -/
def bivariateGaussianKernel (μX μY σX σY ρ : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ gaussianReal (μY + ρ * (σY / σX) * (x - μX))
      (Real.toNNReal ((1 - ρ ^ 2) * σY ^ 2)))
    (measurable_gaussianReal.comp
      ((by fun_prop : Measurable fun x : ℝ ↦ μY + ρ * (σY / σX) * (x - μX)).prodMk
        measurable_const))

@[simp] private lemma bivariateGaussianKernel_apply (μX μY σX σY ρ x : ℝ) :
    bivariateGaussianKernel μX μY σX σY ρ x =
      gaussianReal (μY + ρ * (σY / σX) * (x - μX)) (Real.toNNReal ((1 - ρ ^ 2) * σY ^ 2)) := rfl

/-- `bivariateGaussianKernel` is a Markov kernel for all real parameters. -/
instance instIsMarkovKernelBivariateGaussian (μX μY σX σY ρ : ℝ) :
    IsMarkovKernel (bivariateGaussianKernel μX μY σX σY ρ) :=
  ⟨fun _ ↦ by rw [bivariateGaussianKernel_apply]; infer_instance⟩

/-- Bivariate Gaussian distribution on `ℝ × ℝ` with means `μX, μY`, standard deviations
`σX, σY`, and correlation parameter `ρ`. -/
def bivariateGaussian (μX μY σX σY ρ : ℝ) : Measure (ℝ × ℝ) :=
  gaussianReal μX (Real.toNNReal (σX ^ 2)) ⊗ₘ bivariateGaussianKernel μX μY σX σY ρ

/-- Definitional unfolding of `bivariateGaussian`. -/
theorem bivariateGaussian_def (μX μY σX σY ρ : ℝ) :
    bivariateGaussian μX μY σX σY ρ =
      gaussianReal μX (Real.toNNReal (σX ^ 2)) ⊗ₘ bivariateGaussianKernel μX μY σX σY ρ := rfl

/-- `bivariateGaussian` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureBivariateGaussian (μX μY σX σY ρ : ℝ) :
    IsProbabilityMeasure (bivariateGaussian μX μY σX σY ρ) := by
  rw [bivariateGaussian_def]; infer_instance

/-- First marginal of `bivariateGaussian` is `gaussianReal μX (σX²)`. -/
@[simp, grind =] theorem fst_bivariateGaussian (μX μY σX σY ρ : ℝ) :
    (bivariateGaussian μX μY σX σY ρ).fst = gaussianReal μX (Real.toNNReal (σX ^ 2)) :=
  Measure.fst_compProd _ _

private def bivariateGaussianMap (μX μY σX σY ρ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (μX + σX * z.1, μY + σY * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2))

@[fun_prop] private lemma measurable_bivariateGaussianMap (μX μY σX σY ρ : ℝ) :
    Measurable (bivariateGaussianMap μX μY σX σY ρ) := by unfold bivariateGaussianMap; fun_prop

private lemma bivariateGaussian_eq_map_prod {μX μY σX σY ρ : ℝ} (hσX : 0 < σX) (hρ : |ρ| ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (bivariateGaussianMap μX μY σX σY ρ) =
      bivariateGaussian μX μY σX σY ρ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  let f : ℝ → ℝ := fun z₁ ↦ μX + σX * z₁
  let g : ℝ → ℝ := fun z₂ ↦ (σY * Real.sqrt (1 - ρ ^ 2)) * z₂
  let m : ℝ → ℝ := fun x ↦ μY + ρ * (σY / σX) * (x - μX)
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, m p.1 + p.2)
  have hcomp : bivariateGaussianMap μX μY σX σY ρ = S ∘ Prod.map f g := by
    ext ⟨z₁, z₂⟩ <;>
      simp only [bivariateGaussianMap, Function.comp_apply, Prod.map_apply, S, f, g, m]
    have hne : σX ≠ 0 := hσX.ne'
    field_simp [hne]; ring
  have hf_map : (gaussianReal 0 1).map f = gaussianReal μX (Real.toNNReal (σX ^ 2)) := by
    have hf_eq : f = (μX + ·) ∘ (σX * ·) := rfl
    rw [hf_eq, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]; congr 1; · ring
    apply NNReal.eq; simp [Real.coe_toNNReal _ (sq_nonneg σX)]
  have hg_map : (gaussianReal 0 1).map g =
      gaussianReal 0 (Real.toNNReal ((1 - ρ ^ 2) * σY ^ 2)) := by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk,
      Real.coe_toNNReal _ (mul_nonneg h1ρ (sq_nonneg σY)), mul_pow, Real.sq_sqrt h1ρ, mul_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hf_map, hg_map, bivariateGaussian]
  ext E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.prod_apply (hE.preimage (by fun_prop)),
    Measure.compProd_apply hE]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (S ⁻¹' E) = (m x + ·) ⁻¹' (Prod.mk x ⁻¹' E) := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurable_prodMk_left hE),
    gaussianReal_map_const_add, zero_add, bivariateGaussianKernel_apply]

/-- Bridge identifying the standardized `bivariateGaussian 0 0 1 1 ρ` (`|ρ| ≤ 1`) with the
canonical `ProbabilityTheory.bivariateStdNormal ρ`. -/
theorem bivariateGaussian_std_eq_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateGaussian 0 0 1 1 ρ = bivariateStdNormal ρ := by
  rw [← bivariateGaussian_eq_map_prod one_pos hρ,
    bivariateStdGaussian_eq_map_prod_gaussianReal hρ]
  congr 1; ext p <;> simp [bivariateGaussianMap]

/-- Second marginal of `bivariateGaussian` is `gaussianReal μY (σY²)` for `0 < σX`, `|ρ| ≤ 1`. -/
theorem snd_bivariateGaussian {μX μY σX σY ρ : ℝ} (hσX : 0 < σX) (hρ : |ρ| ≤ 1) :
    (bivariateGaussian μX μY σX σY ρ).snd = gaussianReal μY (Real.toNNReal (σY ^ 2)) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  set P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  rw [← bivariateGaussian_eq_map_prod hσX hρ, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  let U : ℝ × ℝ → ℝ := fun z ↦ μY + (σY * ρ) * z.1
  let V : ℝ × ℝ → ℝ := fun z ↦ (σY * Real.sqrt (1 - ρ ^ 2)) * z.2
  have hsum : Prod.snd ∘ bivariateGaussianMap μX μY σX σY ρ = U + V := by
    ext z; simp [bivariateGaussianMap, U, V]; ring
  have hZ₁ : HasLaw Prod.fst (gaussianReal 0 1) P₀ := measurePreserving_fst.hasLaw
  have hZ₂ : HasLaw Prod.snd (gaussianReal 0 1) P₀ := measurePreserving_snd.hasLaw
  have hU := gaussianReal_const_add (gaussianReal_const_mul hZ₁ (σY * ρ)) μY
  have hV := gaussianReal_const_mul hZ₂ (σY * Real.sqrt (1 - ρ ^ 2))
  have hind : U ⟂ᵢ[P₀] V := indepFun_prod₀ (X := fun x : ℝ ↦ μY + (σY * ρ) * x)
    (Y := fun y : ℝ ↦ (σY * Real.sqrt (1 - ρ ^ 2)) * y) (by fun_prop) (by fun_prop)
  rw [hsum, gaussianReal_add_gaussianReal_of_indepFun hind hU hV]; congr 1; · ring
  apply NNReal.eq; rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one, mul_one,
    mul_one, NNReal.coe_mk, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg σY), mul_pow, mul_pow,
    Real.sq_sqrt h1ρ]; ring

/-- Marginal laws, variances, covariance, and Pearson correlation of any random pair `(X, Y)`
with joint law `bivariateGaussian μX μY σX σY ρ` (`0 < σX`, `0 < σY`, `|ρ| ≤ 1`). -/
theorem moments_of_hasLaw_bivariateGaussian {X Y : Ω → ℝ} {P : Measure Ω} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateGaussian μX μY σX σY ρ) P) :
    HasLaw X (gaussianReal μX (Real.toNNReal (σX ^ 2))) P ∧
      HasLaw Y (gaussianReal μY (Real.toNNReal (σY ^ 2))) P ∧
      Var[X; P] = σX ^ 2 ∧ Var[Y; P] = σY ^ 2 ∧
      cov[X, Y; P] = ρ * σX * σY ∧ ProbabilityTheory.pearsonCorr X Y P = ρ := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hX : HasLaw X (gaussianReal μX (Real.toNNReal (σX ^ 2))) P :=
    { aemeasurable := measurable_fst.comp_aemeasurable hXY.aemeasurable
      map_eq := by rw [← fst_bivariateGaussian μX μY σX σY ρ, ← hXY.map_eq, Measure.fst,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable]; rfl }
  have hY : HasLaw Y (gaussianReal μY (Real.toNNReal (σY ^ 2))) P :=
    { aemeasurable := measurable_snd.comp_aemeasurable hXY.aemeasurable
      map_eq := by rw [← snd_bivariateGaussian hσX hρ, ← hXY.map_eq, Measure.snd,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY.aemeasurable]; rfl }
  have hVX : Var[X; P] = σX ^ 2 := by
    rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg σX)]
  have hVY : Var[Y; P] = σY ^ 2 := by
    rw [← variance_id_map hY.aemeasurable, hY.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg σY)]
  have hcov : cov[X, Y; P] = ρ * σX * σY := by
    set P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hcov_B : cov[Prod.fst, Prod.snd; bivariateGaussian μX μY σX σY ρ] = ρ * σX * σY := by
      rw [← bivariateGaussian_eq_map_prod hσX hρ,
        covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
          (by fun_prop)]
      have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P₀ :=
        (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
      have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P₀ :=
        (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)
      let W₁ : ℝ × ℝ → ℝ := fun z ↦ (σY * ρ) * z.1
      let W₂ : ℝ × ℝ → ℝ := fun z ↦ (σY * Real.sqrt (1 - ρ ^ 2)) * z.2
      have hW₁ : MemLp W₁ 2 P₀ := hfst_lp.const_mul (σY * ρ)
      have hW₂ : MemLp W₂ 2 P₀ := hsnd_lp.const_mul (σY * Real.sqrt (1 - ρ ^ 2))
      have heq : cov[Prod.fst ∘ bivariateGaussianMap μX μY σX σY ρ,
          Prod.snd ∘ bivariateGaussianMap μX μY σX σY ρ; P₀] =
          cov[fun z : ℝ × ℝ ↦ μX + σX * z.1, fun z : ℝ × ℝ ↦ μY + (W₁ + W₂) z; P₀] := by
        congr 1; ext z; simp [bivariateGaussianMap, W₁, W₂]; ring
      have hz1 : HasLaw Prod.fst (gaussianReal 0 1) P₀ := measurePreserving_fst.hasLaw
      have hvar_z1 : Var[Prod.fst; P₀] = 1 := by
        rw [← variance_id_map hz1.aemeasurable, hz1.map_eq, variance_id_gaussianReal]; simp
      have hcov_z12 : cov[Prod.fst, Prod.snd; P₀] = 0 :=
        covariance_fst_snd_prod (X := id) (Y := id) (memLp_id_gaussianReal 2)
          (memLp_id_gaussianReal 2)
      rw [heq, covariance_const_add_left ((hfst_lp.const_mul σX).integrable one_le_two),
        covariance_const_add_right ((hW₁.add hW₂).integrable one_le_two),
        covariance_add_right (hfst_lp.const_mul σX) hW₁ hW₂]
      simp only [W₁, W₂]; rw [covariance_const_mul_left, covariance_const_mul_left,
        covariance_const_mul_right, covariance_const_mul_right, hcov_z12,
        covariance_self measurable_fst.aemeasurable, hvar_z1]; ring
    rw [← hcov_B, ← hXY.map_eq,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hXY.aemeasurable]; rfl
  have hcorr : ProbabilityTheory.pearsonCorr X Y P = ρ := by
    rw [ProbabilityTheory.pearsonCorr_def, hcov, hVX, hVY, Real.sqrt_sq hσX.le,
      Real.sqrt_sq hσY.le]
    have hne : σX * σY ≠ 0 := mul_ne_zero hσX.ne' hσY.ne'
    field_simp [hne]
  exact ⟨hX, hY, hVX, hVY, hcov, hcorr⟩

/-- Extended-real mutual information of `bivariateGaussian` in nats:
$I = -\frac{1}{2} \log(1 - \rho^2)$ for $0 < \sigma_X$, $0 < \sigma_Y$, $|\rho| < 1$. -/
theorem mutualInfo_bivariateGaussian {μX μY σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hρ : |ρ| < 1) : InformationTheory.mutualInfo (bivariateGaussian μX μY σX σY ρ) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  set vX : ℝ≥0 := Real.toNNReal (σX ^ 2)
  set vY : ℝ≥0 := Real.toNNReal (σY ^ 2)
  set vCond : ℝ≥0 := Real.toNNReal ((1 - ρ ^ 2) * σY ^ 2)
  have hvY_coe : (vY : ℝ) = σY ^ 2 := Real.coe_toNNReal _ (sq_nonneg σY)
  have hvX_coe : (vX : ℝ) = σX ^ 2 := Real.coe_toNNReal _ (sq_nonneg σX)
  have hvC_coe : (vCond : ℝ) = (1 - ρ ^ 2) * σY ^ 2 :=
    Real.coe_toNNReal _ (mul_nonneg h1ρ.le (sq_nonneg σY))
  have hvY : vY ≠ 0 := by exact_mod_cast hvY_coe.trans_ne (pow_ne_zero 2 hσY.ne')
  have hvCond : vCond ≠ 0 := by
    exact_mod_cast hvC_coe.trans_ne (mul_ne_zero h1ρ.ne' (pow_ne_zero 2 hσY.ne'))
  rw [mutualInfo_def, fst_bivariateGaussian, snd_bivariateGaussian hσX hρ.le,
    bivariateGaussian, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  set κ := bivariateGaussianKernel μX μY σX σY ρ
  let g : ℝ → ℝ := fun x ↦ (klDiv (κ x) (gaussianReal μY vY)).toReal
  have hlin : (∫⁻ x, klDiv (κ x) (Kernel.const ℝ (gaussianReal μY vY) x) ∂gaussianReal μX vX) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂gaussianReal μX vX := lintegral_congr fun x ↦ by
    simp only [Kernel.const_apply, g, κ, bivariateGaussianKernel_apply]
    exact (ENNReal.ofReal_toReal (klDiv_gaussianReal_ne_top hvCond hvY)).symm
  rw [hlin]
  have hg_eq : ∀ x, g x =
      (-(1 / 2) * Real.log (1 - ρ ^ 2) - ρ ^ 2 / 2) + (ρ ^ 2 / (2 * σX ^ 2)) * (x - μX) ^ 2 := by
    intro x; simp only [g, κ, bivariateGaussianKernel_apply]
    rw [toReal_klDiv_gaussianReal _ _ hvCond hvY, hvY_coe, hvC_coe]
    have hσY2 : σY ^ 2 ≠ 0 := pow_ne_zero 2 hσY.ne'
    have hdiv : σY ^ 2 / ((1 - ρ ^ 2) * σY ^ 2) = (1 - ρ ^ 2)⁻¹ := by field_simp [hσY2, h1ρ.ne']
    rw [hdiv, Real.log_inv]
    have hσX0 : σX ≠ 0 := hσX.ne'
    have hσY0 : σY ≠ 0 := hσY.ne'
    field_simp [hσX0, hσY0]; ring
  have hsq_int : Integrable (fun x : ℝ ↦ (x - μX) ^ 2) (gaussianReal μX vX) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const μX)).integrable_sq
  have hg_int : Integrable g (gaussianReal μX vX) := by
    rw [funext hg_eq]; exact (integrable_const _).add (hsq_int.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  congr 1; rw [funext hg_eq, integral_add (integrable_const _) (hsq_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hv := variance_eq_integral (X := id) (μ := gaussianReal μX vX) measurable_id'.aemeasurable
  simp only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal, hvX_coe] at hv
  rw [← hv]
  have hσX2 : σX ^ 2 ≠ 0 := pow_ne_zero 2 hσX.ne'
  field_simp [hσX2]; ring

/-- Extended-real mutual information of a bivariate Gaussian random pair `(X, Y)`. -/
theorem mutualInfoRV_hasLaw_bivariateGaussian {X Y : Ω → ℝ} {P : Measure Ω} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateGaussian μX μY σX σY ρ) P) :
    InformationTheory.mutualInfoRV X Y P = ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  rw [mutualInfoRV_def, hXY.map_eq, mutualInfo_bivariateGaussian hσX hσY hρ]

/-- **Gel'fand–Yaglom formula in bits**: for any bivariate Gaussian random pair `(X, Y)` with
positive standard deviations and `|ρ| < 1`, $I(X, Y) = -\frac{1}{2} \log_2(1 - \rho_{XY}^2)$. -/
theorem mutualInfoBits_hasLaw_bivariateGaussian {X Y : Ω → ℝ} {P : Measure Ω} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateGaussian μX μY σX σY ρ) P) :
    mutualInfoBits X Y P =
      -(1 / 2) * Real.logb 2 (1 - ProbabilityTheory.pearsonCorr X Y P ^ 2) := by
  have hmom := moments_of_hasLaw_bivariateGaussian hσX hσY hρ.le hXY
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hnonneg : 0 ≤ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by
    have hlog : Real.log (1 - ρ ^ 2) ≤ 0 := Real.log_nonpos h1ρ.le (by linarith [sq_nonneg ρ])
    linarith
  rw [mutualInfoBits_def, mutualInfoRV_hasLaw_bivariateGaussian hσX hσY hρ hXY,
    ENNReal.toReal_ofReal hnonneg, hmom.2.2.2.2.2, mul_div_assoc, Real.log_div_log]

/-- Coordinate-projection specialization of the Gel'fand–Yaglom formula on `ℝ × ℝ`. -/
theorem mutualInfoBits_bivariateGaussian {μX μY σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hρ : |ρ| < 1) : mutualInfoBits Prod.fst Prod.snd (bivariateGaussian μX μY σX σY ρ) =
      -(1 / 2) * Real.logb 2
        (1 - ProbabilityTheory.pearsonCorr Prod.fst Prod.snd
          (bivariateGaussian μX μY σX σY ρ) ^ 2) :=
  mutualInfoBits_hasLaw_bivariateGaussian hσX hσY hρ HasLaw.id

/-- For bivariate Gaussian random variables, zero correlation, zero mutual information, and
statistical independence are all equivalent. -/
theorem pearsonCorr_eq_zero_iff_mutualInfoBits_eq_zero_and_indepFun {X Y : Ω → ℝ} {P : Measure Ω}
    {μX μY σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateGaussian μX μY σX σY ρ) P) :
    (ProbabilityTheory.pearsonCorr X Y P = 0 ↔ mutualInfoBits X Y P = 0) ∧
      (mutualInfoBits X Y P = 0 ↔ X ⟂ᵢ[P] Y) := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hmom := moments_of_hasLaw_bivariateGaussian hσX hσY hρ.le hXY
  have hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞ := by
    rw [mutualInfoRV_hasLaw_bivariateGaussian hσX hσY hρ hXY]; exact ENNReal.ofReal_ne_top
  have hind_iff := mutualInfoBits_eq_zero_iff_indepFun hmom.1.aemeasurable hmom.2.1.aemeasurable
    hfin
  refine ⟨⟨fun h0 ↦ ?_, fun hI ↦ ?_⟩, hind_iff⟩
  · rw [mutualInfoBits_hasLaw_bivariateGaussian hσX hσY hρ hXY, h0]; simp
  · exact (hind_iff.mp hI).pearsonCorr_eq_zero
      (hmom.1.memLp (memLp_id_gaussianReal 2)) (hmom.2.1.memLp (memLp_id_gaussianReal 2))

/-! ### Mutual information under linear transformations -/

/-- Applying any square matrix `A` on `EuclideanSpace ℝ (Fin k)` cannot increase mutual
information with any random variable `Y`. -/
theorem mutualInfoRV_toEuclideanLin_le (A : Matrix (Fin k) (Fin k) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (fun ω ↦ A.toEuclideanLin (X ω)) Y P ≤
      InformationTheory.mutualInfoRV X Y P :=
  mutualInfoRV_comp_le (f := A.toEuclideanLin) (g := id) hX hY
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable measurable_id

/-- Real-bits form of the linear-transform data-processing bound on `EuclideanSpace ℝ (Fin k)`. -/
theorem mutualInfoBits_toEuclideanLin_le (A : Matrix (Fin k) (Fin k) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞) :
    mutualInfoBits (fun ω ↦ A.toEuclideanLin (X ω)) Y P ≤ mutualInfoBits X Y P :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (mutualInfoRV_toEuclideanLin_le A hX hY))
    (Real.log_pos one_lt_two).le

/-- Non-singular linear transformations on `EuclideanSpace ℝ (Fin k)` preserve mutual
information. -/
theorem mutualInfoRV_toEuclideanLin_eq_of_isUnit {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (fun ω ↦ A.toEuclideanLin (X ω)) Y P =
      InformationTheory.mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_toEuclideanLin_le A hX hY) ?_
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAX : AEMeasurable (fun ω ↦ A.toEuclideanLin (X ω)) P :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp_aemeasurable hX
  have hinv := mutualInfoRV_toEuclideanLin_le A⁻¹ hAX hY
  have hcomp : (fun ω ↦ A⁻¹.toEuclideanLin (A.toEuclideanLin (X ω))) = X := by
    ext ω i; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  rwa [hcomp] at hinv

/-- Non-singular linear transformations on `EuclideanSpace ℝ (Fin k)` preserve mutual information
in bits. -/
theorem mutualInfoBits_toEuclideanLin_eq_of_isUnit {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBits (fun ω ↦ A.toEuclideanLin (X ω)) Y P = mutualInfoBits X Y P := by
  rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_toEuclideanLin_eq_of_isUnit hA hX hY]

/-- Matrix-vector multiplication `A *ᵥ ·` on `Fin k → ℝ` cannot increase mutual information. -/
theorem mutualInfoRV_mulVec_le (A : Matrix (Fin k) (Fin k) ℝ) {X : Ω → Fin k → ℝ} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (fun ω ↦ A *ᵥ X ω) Y P ≤
      InformationTheory.mutualInfoRV X Y P :=
  mutualInfoRV_comp_le (f := fun v ↦ A *ᵥ v) (g := id) hX hY
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable measurable_id

/-- Non-singular matrix-vector multiplication `A *ᵥ ·` on `Fin k → ℝ` preserves mutual
information. -/
theorem mutualInfoRV_mulVec_eq_of_isUnit {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A)
    {X : Ω → Fin k → ℝ} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (fun ω ↦ A *ᵥ X ω) Y P =
      InformationTheory.mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_mulVec_le A hX hY) ?_
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAX : AEMeasurable (fun ω ↦ A *ᵥ X ω) P :=
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable.comp_aemeasurable hX
  have hinv := mutualInfoRV_mulVec_le A⁻¹ hAX hY
  have hcomp : (fun ω ↦ A⁻¹ *ᵥ (A *ᵥ X ω)) = X := by
    ext ω i; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet]
  rwa [hcomp] at hinv

/-! ### Covariance matrices and orthogonal / DCT-II decorrelation -/

/-- Centered and expanded outer-product expectation formulas for the entries of the canonical
covariance matrix `ProbabilityTheory.crossCovMatrix P X X`. -/
theorem crossCovMatrix_eq_outer_sub {X : Ω → EuclideanSpace ℝ (Fin k)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i j : Fin k) :
    ProbabilityTheory.crossCovMatrix P X X i j =
        (∫ ω, (X ω i - ∫ ω', X ω' i ∂P) * (X ω j - ∫ ω', X ω' j ∂P) ∂P) ∧
      ProbabilityTheory.crossCovMatrix P X X i j =
        (∫ ω, X ω i * X ω j ∂P) - (∫ ω, X ω i ∂P) * (∫ ω, X ω j ∂P) :=
  ⟨rfl, ProbabilityTheory.covariance_eq_sub (hX i) (hX j)⟩

/-- Every random-vector covariance matrix `ProbabilityTheory.crossCovMatrix P X X` is symmetric. -/
theorem isSymm_crossCovMatrix (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω) :
    (ProbabilityTheory.crossCovMatrix P X X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp [ProbabilityTheory.crossCovMatrix_apply, ProbabilityTheory.covariance_comm]

/-- Linear congruence rule
$C_{\mathbf{T}\mathbf{x}} = \mathbf{T} C_{\mathbf{x}} \mathbf{T}^{\mathrm{T}}$ on
`ProbabilityTheory.crossCovMatrix`. -/
theorem crossCovMatrix_toEuclideanLin (T : Matrix (Fin k) (Fin k) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    ProbabilityTheory.crossCovMatrix P (fun ω ↦ T.toEuclideanLin (X ω))
        (fun ω ↦ T.toEuclideanLin (X ω)) =
      T * ProbabilityTheory.crossCovMatrix P X X * Tᵀ := by
  ext i j
  have hcoord : ∀ r : Fin k, (fun ω ↦ T.toEuclideanLin (X ω) r) =
      fun ω ↦ ∑ m : Fin k, T r m * X ω m := fun r ↦ by
    ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.mul_assoc, ProbabilityTheory.crossCovMatrix_apply, hcoord i, hcoord j,
    covariance_fun_sum_fun_sum (fun m ↦ (hX m).const_mul (T i m))
      (fun n ↦ (hX n).const_mul (T j n))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ProbabilityTheory.crossCovMatrix_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- **Karhunen–Loève / orthogonal decorrelation and mutual-information preservation**: an
orthogonal transform diagonalizing `ProbabilityTheory.crossCovMatrix P X X` yields pairwise
uncorrelated coordinates while preserving mutual information with any random variable `Y`. -/
theorem orthogonal_decorrelation_and_mutualInfo {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin k) ℝ) {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : AEMeasurable Y P) {d : Fin k → ℝ}
    (hdiag : T * ProbabilityTheory.crossCovMatrix P X X * Tᵀ = Matrix.diagonal d) :
    (∀ ⦃i j : Fin k⦄, i ≠ j →
        ProbabilityTheory.pearsonCorr (fun ω ↦ T.toEuclideanLin (X ω) i)
          (fun ω ↦ T.toEuclideanLin (X ω) j) P = 0) ∧
      InformationTheory.mutualInfoRV (fun ω ↦ T.toEuclideanLin (X ω)) Y P =
        InformationTheory.mutualInfoRV X Y P ∧
      mutualInfoBits (fun ω ↦ T.toEuclideanLin (X ω)) Y P = mutualInfoBits X Y P := by
  have hT_unit : IsUnit T := (Unitary.toUnits ⟨T, hT⟩).isUnit
  have hX_meas : AEMeasurable X P := (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  refine ⟨fun i j hij ↦ ?_,
    mutualInfoRV_toEuclideanLin_eq_of_isUnit hT_unit hX_meas hY,
    mutualInfoBits_toEuclideanLin_eq_of_isUnit hT_unit hX_meas hY⟩
  have hcov : cov[fun ω ↦ T.toEuclideanLin (X ω) i, fun ω ↦ T.toEuclideanLin (X ω) j; P] = 0 := by
    rw [← ProbabilityTheory.crossCovMatrix_apply, crossCovMatrix_toEuclideanLin T hX, hdiag,
      Matrix.diagonal_apply_ne _ hij]
  rw [ProbabilityTheory.pearsonCorr_def, hcov, zero_div]

/-- **DCT-II decorrelation and mutual-information preservation**: `(Matrix.dctTwoMatrix k)ᵀ`
preserves mutual information with any random variable `Y` and yields pairwise uncorrelated DCT-II
coefficients whenever it diagonalizes `ProbabilityTheory.crossCovMatrix P X X` (equivalently
`TauCeti.covMatrix (P.map X)`). -/
theorem dctTwo_decorrelation_and_mutualInfo {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : AEMeasurable Y P) {d : Fin k → ℝ}
    (hdiag : (Matrix.dctTwoMatrix k)ᵀ * ProbabilityTheory.crossCovMatrix P X X *
        Matrix.dctTwoMatrix k = Matrix.diagonal d) :
    (∀ ⦃i j : Fin k⦄, i ≠ j →
        ProbabilityTheory.pearsonCorr (fun ω ↦ (Matrix.dctTwoMatrix k)ᵀ.toEuclideanLin (X ω) i)
          (fun ω ↦ (Matrix.dctTwoMatrix k)ᵀ.toEuclideanLin (X ω) j) P = 0) ∧
      InformationTheory.mutualInfoRV
          (fun ω ↦ (Matrix.dctTwoMatrix k)ᵀ.toEuclideanLin (X ω)) Y P =
        InformationTheory.mutualInfoRV X Y P ∧
      mutualInfoBits (fun ω ↦ (Matrix.dctTwoMatrix k)ᵀ.toEuclideanLin (X ω)) Y P =
        mutualInfoBits X Y P := by
  have horth : (Matrix.dctTwoMatrix k)ᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr (Matrix.dctTwoMatrix_mem_orthogonalGroup k)
  rw [← Matrix.transpose_transpose (Matrix.dctTwoMatrix k)] at hdiag
  exact orthogonal_decorrelation_and_mutualInfo horth hX hY hdiag

end Papers.arxiv_2002_09765
