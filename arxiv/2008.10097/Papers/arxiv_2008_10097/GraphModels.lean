module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2008_10097.Models

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Correlated Gaussian Wigner and Erdős–Rényi Graph Models

This module formalizes the two random graph correlation models, their likelihood ratios, the
intersection-graph law, and equivalence of the generalized likelihood ratio test (GLRT) with the
quadratic assignment problem (QAP) from *Testing Correlation of Unlabeled Random Graphs* (Wu, Xu,
Yu, `arXiv:2008.10097`):

1. **Correlated Gaussian Wigner model**: `bivariateGaussian`, `gaussianEdgeLR`, marginals,
   covariance, density formula, convolution and diagonal trace identities, and graph measures
   `gaussianNullMeasure`, `gaussianPlantedCondMeasure`, `gaussianPlantedJointMeasure`,
   `gaussianPlantedMeasure`.
2. **Correlated Erdős–Rényi model**: `correlatedBernoulli`, subsampling equivalence, marginals,
   `erEdgeLR`, `erCorr`, density formula, graph measures `erNullMeasure`, `erPlantedCondMeasure`,
   `erPlantedJointMeasure`, `erPlantedMeasure`, measurable equivalence with `SimpleGraph V`,
   exact `SimpleGraph.binomialRandom` law of `A ∧ B^π`, and GLRT/QAP equivalence
   (`gaussian_glrt_iff_qapStat`, `er_glrt_iff_qapStat`).

## Main declarations

- `bivariateGaussian`, `gaussianEdgeLR`,
  `bivariateGaussian_eq_withDensity`,
  `integral_gaussianEdgeLR_mul`,
  `integral_gaussianEdgeLR_diag`,
  `gaussianNullMeasure`, `gaussianPlantedCondMeasure`,
  `gaussianPlantedJointMeasure`, `gaussianPlantedMeasure`,
  `gaussianPlantedCondMeasure_eq_withDensity`,
  `gaussianPlantedMeasure_eq_withDensity`.
- `correlatedBernoulli`, `erEdgeLR`,
  `erCorr`, `correlatedBernoulli_eq_subsampling`,
  `correlatedBernoulli_eq_withDensity`,
  `erNullMeasure`,
  `erPlantedCondMeasure`, `erPlantedJointMeasure`,
  `erPlantedMeasure`, `erPlantedCondMeasure_eq_withDensity`,
  `erPlantedMeasure_eq_withDensity`,
  `map_intersection_erPlantedCondMeasure`,
  `gaussian_glrt_iff_qapStat`, `er_glrt_iff_qapStat`.

## Source correspondence

Source file: `main.tex`:
- , , ,
  : `bivariateGaussian`, `gaussianEdgeLR`,
  `bivariateGaussian_eq_withDensity`, `gaussianNullMeasure`,
  `gaussianPlantedCondMeasure`, `gaussianPlantedJointMeasure`,
  `gaussianPlantedMeasure`,
  `gaussianPlantedMeasure_eq_withDensity`.
- , , , ,
  , : `correlatedBernoulli`,
  `erEdgeLR`, `erCorr`,
  `correlatedBernoulli_eq_subsampling`,
  `correlatedBernoulli_eq_withDensity`, `erNullMeasure`,
  `erPlantedCondMeasure`, `erPlantedJointMeasure`,
  `erPlantedMeasure`,
  `map_intersection_erPlantedCondMeasure`,
  `gaussian_glrt_iff_qapStat`, `er_glrt_iff_qapStat`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Correlated Gaussian Wigner Model -/

section GaussianWigner

/-- Single-edge correlated bivariate standard Gaussian measure on `ℝ × ℝ` with correlation `ρ`. -/
noncomputable def bivariateGaussian (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2))

theorem bivariateGaussian_def (ρ : ℝ) :
    bivariateGaussian ρ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) := rfl

instance instIsProbabilityMeasureBivariateGaussian (ρ : ℝ) :
    IsProbabilityMeasure (bivariateGaussian ρ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

@[simp, grind =]
theorem bivariateGaussian_zero :
    bivariateGaussian 0 = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [bivariateGaussian_def, show (fun p : ℝ × ℝ ↦ (p.1, 0 * p.1 + √(1 - 0 ^ 2) * p.2)) = id by
    ext p <;> simp, Measure.map_id]

@[simp, grind =]
theorem bivariateGaussian_map_fst (ρ : ℝ) :
    (bivariateGaussian ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [bivariateGaussian_def, Measure.map_map measurable_fst (by fun_prop)]
  change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst) = _; simp

/-- Second marginal of `bivariateGaussian ρ` is `N(0, 1)` for `|ρ| ≤ 1`. -/
theorem bivariateGaussian_map_snd {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateGaussian ρ).map Prod.snd = gaussianReal 0 1 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [bivariateGaussian_def, Measure.map_map measurable_snd (by fun_prop)]
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hbase : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change μ.map id = (μ.map Prod.fst).prod (μ.map Prod.snd); simp [μ]
  have hX : HasLaw (fun p : ℝ × ℝ ↦ ρ * p.1) (gaussianReal 0 (NNReal.mk (ρ ^ 2) (sq_nonneg _))) μ :=
    ⟨by fun_prop, by
      have hmap : μ.map (fun p : ℝ × ℝ ↦ ρ * p.1) = (μ.map Prod.fst).map (ρ * ·) := by
        rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
      rw [hmap, Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul,
        mul_zero, mul_one]⟩
  have hY : HasLaw (fun p : ℝ × ℝ ↦ √(1 - ρ ^ 2) * p.2) (gaussianReal 0 (NNReal.mk (1 - ρ ^ 2) h1))
      μ := ⟨by fun_prop, by
    have hmap : μ.map (fun p : ℝ × ℝ ↦ √(1 - ρ ^ 2) * p.2) =
        (μ.map Prod.snd).map (√(1 - ρ ^ 2) * ·) := by
      rw [Measure.map_map (by fun_prop) measurable_snd]; rfl
    rw [hmap, Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul,
      mul_zero, mul_one]
    congr 1; exact Subtype.ext (by simp [Real.sq_sqrt h1])⟩
  have hfun : (Prod.snd ∘ fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) =
      (fun p : ℝ × ℝ ↦ ρ * p.1) + (fun p : ℝ × ℝ ↦ √(1 - ρ ^ 2) * p.2) := rfl
  have hadd' : μ.map ((fun p : ℝ × ℝ ↦ ρ * p.1) + (fun p : ℝ × ℝ ↦ √(1 - ρ ^ 2) * p.2)) =
      gaussianReal (0 + 0) (NNReal.mk (ρ ^ 2) (sq_nonneg _) + NNReal.mk (1 - ρ ^ 2) h1) :=
    gaussianReal_add_gaussianReal_of_indepFun
      (hbase.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)) hX hY
  have hv : NNReal.mk (ρ ^ 2) (sq_nonneg _) + NNReal.mk (1 - ρ ^ 2) h1 = 1 :=
    Subtype.ext (by simp)
  rw [hfun, hadd', add_zero, hv]

/-- Covariance `E[X Y]` under `bivariateGaussian ρ` equals `ρ`. -/
theorem bivariateGaussian_integral_mul (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂bivariateGaussian ρ = ρ := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hsq1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv; simpa using hv
  rw [bivariateGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun p : ℝ × ℝ ↦ p.1 * (ρ * p.1 + √(1 - ρ ^ 2) * p.2)) =
      fun p : ℝ × ℝ ↦ ρ * p.1 ^ 2 + √(1 - ρ ^ 2) * (p.1 * p.2) := by ext p; ring
  rw [hexp, integral_add ((hint_sq.comp_fst _).const_mul ρ)
      ((hint_id.mul_prod hint_id).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
    integral_id_gaussianReal, mul_zero, mul_zero, add_zero,
    integral_prod _ (hint_sq.comp_fst _)]
  simp [integral_const, hsq1]

/-- Single-edge Gaussian likelihood ratio `L_ρ(a, b)` (eq. (2242)). -/
noncomputable def gaussianEdgeLR (ρ a b : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ *
    Real.exp ((-ρ ^ 2 * (a ^ 2 + b ^ 2) + 2 * ρ * a * b) / (2 * (1 - ρ ^ 2)))

theorem gaussianEdgeLR_def (ρ a b : ℝ) :
    gaussianEdgeLR ρ a b = (√(1 - ρ ^ 2))⁻¹ *
      Real.exp ((-ρ ^ 2 * (a ^ 2 + b ^ 2) + 2 * ρ * a * b) / (2 * (1 - ρ ^ 2))) := rfl

@[simp, grind =]
theorem gaussianEdgeLR_zero (a b : ℝ) : gaussianEdgeLR 0 a b = 1 := by simp [gaussianEdgeLR_def]

theorem gaussianEdgeLR_symm (ρ a b : ℝ) : gaussianEdgeLR ρ a b = gaussianEdgeLR ρ b a := by
  simp only [gaussianEdgeLR_def]; ring_nf

theorem gaussianEdgeLR_pos {ρ : ℝ} (hρ : |ρ| < 1) (a b : ℝ) : 0 < gaussianEdgeLR ρ a b := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [gaussianEdgeLR_def]; positivity

@[fun_prop]
theorem measurable_gaussianEdgeLR (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianEdgeLR ρ p.1 p.2) := by unfold gaussianEdgeLR; fun_prop

private lemma integral_exp_quadratic_real {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x + c) =
      √(Real.pi / a) * Real.exp (b ^ 2 / (4 * a) + c) := by
  have hcomp : ∀ x : ℝ, -a * x ^ 2 + b * x + c =
      -a * (x - b / (2 * a)) ^ 2 + (b ^ 2 / (4 * a) + c) := fun x ↦ by
    field_simp [ha.ne']; ring
  simp_rw [hcomp, Real.exp_add, integral_mul_const]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (b / (2 * a)),
    integral_gaussian a]

/-- **Gaussian edge density theorem**: for `|ρ| < 1`, `bivariateGaussian ρ` has density
`gaussianEdgeLR ρ` with respect to `N(0, 1) ⊗ N(0, 1)`. -/
theorem bivariateGaussian_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateGaussian ρ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
      (fun p ↦ ENNReal.ofReal (gaussianEdgeLR ρ p.1 p.2)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  set σ : ℝ := √(1 - ρ ^ 2)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  refine Measure.ext fun s hs ↦ ?_
  have hmeas_aff : Measurable fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2) := by fun_prop
  rw [bivariateGaussian_def, Measure.map_apply hmeas_aff hs, withDensity_apply _ hs,
    Measure.prod_apply (hmeas_aff hs), ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_gaussianEdgeLR ρ).ennreal_ofReal.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hxs : MeasurableSet {y : ℝ | (x, y) ∈ s} :=
    hs.preimage (measurable_const.prodMk measurable_id)
  set v : ℝ≥0 := NNReal.mk (1 - ρ ^ 2) h1.le
  have hmap_aff : (gaussianReal 0 1).map (fun y : ℝ ↦ ρ * x + σ * y) = gaussianReal (ρ * x) v := by
    have hcomp : (fun y : ℝ ↦ ρ * x + σ * y) = (fun z ↦ ρ * x + z) ∘ (fun y ↦ σ * y) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1; exact Subtype.ext (by simp [v, hσ2])
  have hne0 : v ≠ 0 := fun h0 ↦ h1.ne' (congrArg NNReal.toReal h0)
  let g_slice : ℝ → ℝ≥0∞ := fun y ↦ s.indicator
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianEdgeLR ρ p.1 p.2)) (x, y)
  have hg_slice : Measurable g_slice :=
    ((measurable_gaussianEdgeLR ρ).ennreal_ofReal.indicator hs).comp
      (measurable_const.prodMk measurable_id)
  change gaussianReal 0 1 ((fun y : ℝ ↦ ρ * x + σ * y) ⁻¹' {y : ℝ | (x, y) ∈ s}) =
    ∫⁻ y, g_slice y ∂gaussianReal 0 1
  rw [← Measure.map_apply (by fun_prop) hxs, hmap_aff, gaussianReal_apply _ hne0,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg_slice,
    ← lintegral_indicator hxs]
  refine lintegral_congr fun y ↦ ?_
  change Set.indicator {y : ℝ | (x, y) ∈ s} (gaussianPDF (ρ * x) v) y =
    gaussianPDF 0 1 y *
      s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianEdgeLR ρ p.1 p.2)) (x, y)
  by_cases hy : (x, y) ∈ s
  · have hy' : y ∈ {y : ℝ | (x, y) ∈ s} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianEdgeLR_def]
    simp only [v, NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv]
    have hmul : (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        ((√(1 - ρ ^ 2))⁻¹ * Real.exp ((-ρ ^ 2 * (x ^ 2 + y ^ 2) + 2 * ρ * x * y) /
          (2 * (1 - ρ ^ 2)))) =
        (√(2 * Real.pi))⁻¹ * (√(1 - ρ ^ 2))⁻¹ * (Real.exp (-y ^ 2 / 2) *
          Real.exp ((-ρ ^ 2 * (x ^ 2 + y ^ 2) + 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))) := by ring
    rw [hmul, ← Real.exp_add]; congr 2; field_simp [h1.ne']; ring
  · have hy' : y ∉ {y : ℝ | (x, y) ∈ s} := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, mul_zero]

/-- **Gaussian edge convolution identity**: for `|ρ₁|, |ρ₂| < 1`,
`∫ z, gaussianEdgeLR ρ₁ x z * gaussianEdgeLR ρ₂ z y ∂N(0,1) = gaussianEdgeLR (ρ₁ * ρ₂) x y`. -/
theorem integral_gaussianEdgeLR_mul {ρ₁ ρ₂ : ℝ} (hρ₁ : |ρ₁| < 1) (hρ₂ : |ρ₂| < 1) (x y : ℝ) :
    ∫ z : ℝ, gaussianEdgeLR ρ₁ x z * gaussianEdgeLR ρ₂ z y ∂gaussianReal 0 1 =
      gaussianEdgeLR (ρ₁ * ρ₂) x y := by
  have h1 : 0 < 1 - ρ₁ ^ 2 := by nlinarith [sq_abs ρ₁, abs_nonneg ρ₁]
  have h2 : 0 < 1 - ρ₂ ^ 2 := by nlinarith [sq_abs ρ₂, abs_nonneg ρ₂]
  have h12 : 0 < 1 - (ρ₁ * ρ₂) ^ 2 := by
    have : (ρ₁ * ρ₂) ^ 2 = ρ₁ ^ 2 * ρ₂ ^ 2 := mul_pow _ _ _
    nlinarith [sq_nonneg ρ₁, sq_nonneg ρ₂]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, gaussianEdgeLR_def, NNReal.coe_one, mul_one,
    sub_zero]
  have hcoef : ∀ z : ℝ,
      (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        ((√(1 - ρ₁ ^ 2))⁻¹ * Real.exp ((-ρ₁ ^ 2 * (x ^ 2 + z ^ 2) + 2 * ρ₁ * x * z) /
          (2 * (1 - ρ₁ ^ 2))) *
        ((√(1 - ρ₂ ^ 2))⁻¹ * Real.exp ((-ρ₂ ^ 2 * (z ^ 2 + y ^ 2) + 2 * ρ₂ * z * y) /
          (2 * (1 - ρ₂ ^ 2))))) =
      ((√(2 * Real.pi))⁻¹ * (√(1 - ρ₁ ^ 2))⁻¹ * (√(1 - ρ₂ ^ 2))⁻¹) *
        Real.exp (-((1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2))) * z ^ 2 +
          ((ρ₁ * x / (1 - ρ₁ ^ 2) + ρ₂ * y / (1 - ρ₂ ^ 2))) * z +
          (-ρ₁ ^ 2 * x ^ 2 / (2 * (1 - ρ₁ ^ 2)) - ρ₂ ^ 2 * y ^ 2 / (2 * (1 - ρ₂ ^ 2)))) := by
    intro z
    have hmul : (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        ((√(1 - ρ₁ ^ 2))⁻¹ * Real.exp ((-ρ₁ ^ 2 * (x ^ 2 + z ^ 2) + 2 * ρ₁ * x * z) /
          (2 * (1 - ρ₁ ^ 2))) *
        ((√(1 - ρ₂ ^ 2))⁻¹ * Real.exp ((-ρ₂ ^ 2 * (z ^ 2 + y ^ 2) + 2 * ρ₂ * z * y) /
          (2 * (1 - ρ₂ ^ 2))))) =
        ((√(2 * Real.pi))⁻¹ * (√(1 - ρ₁ ^ 2))⁻¹ * (√(1 - ρ₂ ^ 2))⁻¹) *
        (Real.exp (-z ^ 2 / 2) *
          Real.exp ((-ρ₁ ^ 2 * (x ^ 2 + z ^ 2) + 2 * ρ₁ * x * z) / (2 * (1 - ρ₁ ^ 2))) *
          Real.exp ((-ρ₂ ^ 2 * (z ^ 2 + y ^ 2) + 2 * ρ₂ * z * y) / (2 * (1 - ρ₂ ^ 2)))) := by ring
    rw [hmul, ← Real.exp_add, ← Real.exp_add]; congr 2; field_simp [h1.ne', h2.ne']; ring
  simp_rw [hcoef]
  rw [integral_const_mul,
    integral_exp_quadratic_real
      (by positivity : 0 < (1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)))]
  have hsqrt_eq :
      (√(2 * Real.pi))⁻¹ * (√(1 - ρ₁ ^ 2))⁻¹ * (√(1 - ρ₂ ^ 2))⁻¹ *
        √(Real.pi / ((1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)))) =
      (√(1 - (ρ₁ * ρ₂) ^ 2))⁻¹ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hrad : Real.pi / ((1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2))) =
        (2 * Real.pi) * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2) / (1 - (ρ₁ * ρ₂) ^ 2) := by
      field_simp [h1.ne', h2.ne', h12.ne']
    rw [hrad, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) * (1 - ρ₁ ^ 2)),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hs1 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : √(1 - ρ₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hs3 : √(1 - ρ₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    have hs4 : √(1 - (ρ₁ * ρ₂) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
    field_simp [hs1, hs2, hs3, hs4]
  have hexp_eq :
      (ρ₁ * x / (1 - ρ₁ ^ 2) + ρ₂ * y / (1 - ρ₂ ^ 2)) ^ 2 /
          (4 * ((1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)))) +
        (-ρ₁ ^ 2 * x ^ 2 / (2 * (1 - ρ₁ ^ 2)) - ρ₂ ^ 2 * y ^ 2 / (2 * (1 - ρ₂ ^ 2))) =
      (-(ρ₁ * ρ₂) ^ 2 * (x ^ 2 + y ^ 2) + 2 * (ρ₁ * ρ₂) * x * y) /
        (2 * (1 - (ρ₁ * ρ₂) ^ 2)) := by
    have hne12 : 1 - (ρ₁ * ρ₂) ^ 2 ≠ 0 := h12.ne'
    have hne12' : 1 - ρ₁ ^ 2 * ρ₂ ^ 2 ≠ 0 := by rwa [← mul_pow]
    have hden : 4 * ((1 - (ρ₁ * ρ₂) ^ 2) / (2 * (1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2))) =
        2 * (1 - ρ₁ ^ 2 * ρ₂ ^ 2) / ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hden]; field_simp [h1.ne', h2.ne', hne12, hne12']; ring
  rw [← mul_assoc, hsqrt_eq, hexp_eq]

/-- **Diagonal trace of the Gaussian edge kernel**: for `|r| < 1`,
`∫ b, gaussianEdgeLR r b b ∂N(0,1) = (1 - r)⁻¹`. -/
theorem integral_gaussianEdgeLR_diag {r : ℝ} (hr : |r| < 1) :
    ∫ b : ℝ, gaussianEdgeLR r b b ∂gaussianReal 0 1 = (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
  have h2 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have h12 : 0 < 1 - r ^ 2 := by nlinarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, gaussianEdgeLR_def, NNReal.coe_one, mul_one,
    sub_zero]
  have hrew : ∀ b : ℝ,
      (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) *
        ((√(1 - r ^ 2))⁻¹ * Real.exp ((-r ^ 2 * (b ^ 2 + b ^ 2) + 2 * r * b * b) /
          (2 * (1 - r ^ 2)))) =
      ((√(2 * Real.pi))⁻¹ * (√(1 - r ^ 2))⁻¹) *
        Real.exp (-((1 - r) / (2 * (1 + r))) * b ^ 2) := by
    intro b
    have hmul : (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) *
        ((√(1 - r ^ 2))⁻¹ * Real.exp ((-r ^ 2 * (b ^ 2 + b ^ 2) + 2 * r * b * b) /
          (2 * (1 - r ^ 2)))) =
        ((√(2 * Real.pi))⁻¹ * (√(1 - r ^ 2))⁻¹) *
        (Real.exp (-b ^ 2 / 2) * Real.exp ((-r ^ 2 * (b ^ 2 + b ^ 2) + 2 * r * b * b) /
          (2 * (1 - r ^ 2)))) := by ring
    rw [hmul, ← Real.exp_add]; congr 2; field_simp [h12.ne', h2.ne']; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_gaussian ((1 - r) / (2 * (1 + r)))]
  have hrad : Real.pi / ((1 - r) / (2 * (1 + r))) = (2 * Real.pi) * (1 + r) / (1 - r) := by
    field_simp [h1.ne', h2.ne']
  rw [hrad, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.sqrt_mul h1.le,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hs0 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs1 : √(1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : √(1 + r) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  field_simp [hs0, hs1, hs2]; rw [Real.sq_sqrt h1.le]

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Null Gaussian Wigner measure `Q` on `(A, B)`: i.i.d. `N(0, 1)` edge weights. -/
noncomputable def gaussianNullMeasure :
    Measure ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1)

theorem gaussianNullMeasure_def :
    gaussianNullMeasure V = (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1) := rfl

instance instIsProbabilityMeasureGaussianNull : IsProbabilityMeasure (gaussianNullMeasure V) := by
  rw [gaussianNullMeasure_def]; infer_instance

/-- Conditional planted Gaussian Wigner measure `P(· | π)`. -/
noncomputable def gaussianPlantedCondMeasure (ρ : ℝ) (π : Equiv.Perm V) :
    Measure ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  (Measure.pi fun _ : OffDiagSym2 V ↦ bivariateGaussian ρ).map
    (fun f : OffDiagSym2 V → ℝ × ℝ ↦ (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))

theorem gaussianPlantedCondMeasure_def (ρ : ℝ) (π : Equiv.Perm V) :
    gaussianPlantedCondMeasure V ρ π =
      (Measure.pi fun _ : OffDiagSym2 V ↦ bivariateGaussian ρ).map
        (fun f : OffDiagSym2 V → ℝ × ℝ ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) := rfl

instance instIsProbabilityMeasureGaussianPlantedCond (ρ : ℝ) (π : Equiv.Perm V) :
    IsProbabilityMeasure (gaussianPlantedCondMeasure V ρ π) := by
  rw [gaussianPlantedCondMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Exact conditional likelihood-ratio density formula for the Gaussian Wigner model. -/
theorem gaussianPlantedCondMeasure_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) (π : Equiv.Perm V) :
    gaussianPlantedCondMeasure V ρ π = (gaussianNullMeasure V).withDensity
      (fun p ↦ ENNReal.ofReal (∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (p.1 e)
        (p.2 (graphEdgePerm π e)))) :=
  pi_pair_map_withDensity (measurable_gaussianEdgeLR ρ)
    (fun _ _ ↦ (gaussianEdgeLR_pos hρ _ _).le) (bivariateGaussian_eq_withDensity hρ) π

/-- Joint planted Gaussian Wigner measure on `((A, B), π)`. -/
noncomputable def gaussianPlantedJointMeasure [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    Measure (((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × Equiv.Perm V) :=
  (Equiv.Perm.uniformMeasure V).bind
    (fun π ↦ (gaussianPlantedCondMeasure V ρ π).map (fun p ↦ (p, π)))

theorem gaussianPlantedJointMeasure_def [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    gaussianPlantedJointMeasure V ρ = (Equiv.Perm.uniformMeasure V).bind
      (fun π ↦ (gaussianPlantedCondMeasure V ρ π).map (fun p ↦ (p, π))) := rfl

/-- Marginal planted Gaussian Wigner measure `P` on `(A, B)`. -/
noncomputable def gaussianPlantedMeasure [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    Measure ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  (Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V ρ)

theorem gaussianPlantedMeasure_def [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    gaussianPlantedMeasure V ρ =
      (Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V ρ) := rfl

theorem gaussianPlantedMeasure_eq_map_fst [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    gaussianPlantedMeasure V ρ = (gaussianPlantedJointMeasure V ρ).map Prod.fst := by
  rw [gaussianPlantedJointMeasure_def,
    Measure.map_bind (measurable_of_finite _).aemeasurable measurable_fst.aemeasurable,
    gaussianPlantedMeasure_def]
  congr 1; funext π
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact (Measure.map_id (μ := gaussianPlantedCondMeasure V ρ π)).symm

instance instIsProbabilityMeasureGaussianPlantedJoint [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    IsProbabilityMeasure (gaussianPlantedJointMeasure V ρ) := ⟨by
  rw [gaussianPlantedJointMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_of_finite _).aemeasurable]
  have h1 : ∀ π : Equiv.Perm V,
      ((gaussianPlantedCondMeasure V ρ π).map (fun p ↦ (p, π))) Set.univ = 1 := fun π ↦ by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp [h1]⟩

instance instIsProbabilityMeasureGaussianPlanted [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    IsProbabilityMeasure (gaussianPlantedMeasure V ρ) := by
  rw [gaussianPlantedMeasure_eq_map_fst]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

private lemma measurable_gaussianProdReal (ρ : ℝ) (π : Equiv.Perm V) :
    Measurable (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (p.1 e) (p.2 (graphEdgePerm π e))) := by
  have hcont : Continuous (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (p.1 e) (p.2 (graphEdgePerm π e))) := by
    unfold gaussianEdgeLR; fun_prop
  exact hcont.measurable

/-- Exact likelihood-ratio density formula for the Gaussian Wigner planted model (eq. (2228)). -/
theorem gaussianPlantedMeasure_eq_withDensity [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianPlantedMeasure V ρ = (gaussianNullMeasure V).withDensity
      (fun p ↦ ENNReal.ofReal
        (∫ π, ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (p.1 e) (p.2 (graphEdgePerm π e))
          ∂Equiv.Perm.uniformMeasure V)) := by
  have hbind : gaussianPlantedMeasure V ρ = (Equiv.Perm.uniformMeasure V).bind
      (fun π ↦ (gaussianNullMeasure V).withDensity (fun p ↦ ENNReal.ofReal
        (∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (p.1 e) (p.2 (graphEdgePerm π e))))) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [gaussianPlantedMeasure, Measure.bind_apply hs (measurable_of_finite _).aemeasurable,
      Measure.bind_apply hs (measurable_of_finite _).aemeasurable]
    refine lintegral_congr fun π ↦ ?_
    rw [gaussianPlantedCondMeasure_eq_withDensity V hρ π]
  rw [hbind]
  exact bind_uniformMeasure_withDensity V (gaussianNullMeasure V)
    (fun π ↦ measurable_gaussianProdReal V ρ π)
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (gaussianEdgeLR_pos hρ _ _).le)

end GaussianWigner

/-! ### 2. Correlated Erdős–Rényi Model, Intersection Graph Law, and GLRT/QAP Equivalence -/

section CorrelatedER

/-- Product of two parameters in `unitInterval`. -/
def unitIntervalMul (p s : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * (s : ℝ), mul_nonneg p.2.1 s.2.1,
    (mul_le_mul_of_nonneg_right p.2.2 s.2.1).trans (by simpa using s.2.2)⟩

@[simp, grind =]
theorem coe_unitIntervalMul (p s : unitInterval) :
    (unitIntervalMul p s : ℝ) = (p : ℝ) * (s : ℝ) := rfl

private lemma er_p00_nonneg (p s : unitInterval) :
    0 ≤ 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2 := by
  have h : 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2 =
      (1 - (p : ℝ)) + (p : ℝ) * (1 - (s : ℝ)) ^ 2 := by ring
  rw [h]; nlinarith [p.2.1, p.2.2, sq_nonneg (1 - (s : ℝ))]

/-- Single-edge correlated Bernoulli measure on `Bool × Bool` (eq. (2208)–(2213)). -/
noncomputable def correlatedBernoulli (p s : unitInterval) : Measure (Bool × Bool) :=
  ENNReal.ofReal ((p : ℝ) * (s : ℝ) ^ 2) • Measure.dirac (true, true) +
    ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) • Measure.dirac (true, false) +
    ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) • Measure.dirac (false, true) +
    ENNReal.ofReal (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) •
      Measure.dirac (false, false)

theorem correlatedBernoulli_def (p s : unitInterval) :
    correlatedBernoulli p s =
      ENNReal.ofReal ((p : ℝ) * (s : ℝ) ^ 2) • Measure.dirac (true, true) +
        ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) • Measure.dirac (true, false) +
        ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) • Measure.dirac (false, true) +
        ENNReal.ofReal (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) •
          Measure.dirac (false, false) := rfl

instance instIsProbabilityMeasureCorrelatedBernoulli (p s : unitInterval) :
    IsProbabilityMeasure (correlatedBernoulli p s) := ⟨by
  have h1 : 0 ≤ (p : ℝ) * (s : ℝ) ^ 2 := mul_nonneg p.2.1 (sq_nonneg _)
  have h2 : 0 ≤ (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
    mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)
  have h3 := er_p00_nonneg p s
  rw [correlatedBernoulli_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h2,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h2) h3,
    show (p : ℝ) * (s : ℝ) ^ 2 + (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) +
      (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) +
      (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) = 1 by ring, ENNReal.ofReal_one]⟩

@[simp, grind =]
theorem correlatedBernoulli_singleton (p s : unitInterval) (a b : Bool) :
    correlatedBernoulli p s {(a, b)} = match a, b with
      | true, true => ENNReal.ofReal ((p : ℝ) * (s : ℝ) ^ 2)
      | true, false => ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ)))
      | false, true => ENNReal.ofReal ((p : ℝ) * (s : ℝ) * (1 - (s : ℝ)))
      | false, false => ENNReal.ofReal (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) := by
  cases a <;> cases b <;> simp [correlatedBernoulli_def]

private lemma bernoulliMeasure_bool_singleton (q : unitInterval) (x : Bool) :
    bernoulliMeasure true false q {x} =
      if x then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)) := by
  cases x
  · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
    exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)).symm
  · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
    exact (ENNReal.ofReal_eq_coe_nnreal q.2.1).symm

/-- Equivalence with independent subsampling: `correlatedBernoulli p s` equals the law of
`(g && u₁, g && u₂)` where `g ~ Bern(p)` and `u₁, u₂ ~ Bern(s)` are independent. -/
theorem correlatedBernoulli_eq_subsampling (p s : unitInterval) :
    correlatedBernoulli p s =
      ((bernoulliMeasure true false p).prod
        ((bernoulliMeasure true false s).prod (bernoulliMeasure true false s))).map
          (fun x : Bool × (Bool × Bool) ↦ (x.1 && x.2.1, x.1 && x.2.2)) := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  set μ := (bernoulliMeasure true false p).prod
    ((bernoulliMeasure true false s).prod (bernoulliMeasure true false s))
  have hreal : ∀ ν : Measure (Bool × Bool), [IsProbabilityMeasure ν] → ∀ z,
      ν z = ENNReal.ofReal (ν.real z) := fun ν _ z ↦
    (ENNReal.ofReal_toReal (measure_ne_top ν z)).symm
  rw [hreal, hreal]
  congr 1
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : (fun x : Bool × (Bool × Bool) ↦ (x.1 && x.2.1, x.1 && x.2.2)) ⁻¹' {(a, b)} =
      ⋃ x ∈ (Finset.univ.filter fun x : Bool × (Bool × Bool) ↦
        (x.1 && x.2.1, x.1 && x.2.2) = (a, b)), ({x} : Set _) := by ext x; simp
  rw [hpre, measureReal_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
    (fun _ _ ↦ measurableSet_singleton _)]
  have hμ_sing : ∀ x : Bool × (Bool × Bool), μ.real {x} =
      (if x.1 then (p : ℝ) else 1 - (p : ℝ)) *
        ((if x.2.1 then (s : ℝ) else 1 - (s : ℝ)) * (if x.2.2 then (s : ℝ) else 1 - (s : ℝ))) := by
    rintro ⟨x1, x2, x3⟩
    have hm : μ { (x1, (x2, x3)) } =
        bernoulliMeasure true false p {x1} *
          (bernoulliMeasure true false s {x2} * bernoulliMeasure true false s {x3}) := by
      rw [show ({(x1, (x2, x3))} : Set _) = {x1} ×ˢ ({x2} ×ˢ {x3}) by ext ⟨u, v, w⟩; simp,
        Measure.prod_prod, Measure.prod_prod]
    rw [measureReal_def, hm, bernoulliMeasure_bool_singleton, bernoulliMeasure_bool_singleton,
      bernoulliMeasure_bool_singleton]
    cases x1 <;> cases x2 <;> cases x3 <;>
      simp [ENNReal.toReal_ofReal, p.2.1, s.2.1, sub_nonneg.mpr p.2.2, sub_nonneg.mpr s.2.2]
  simp_rw [hμ_sing]
  rw [measureReal_def, correlatedBernoulli_singleton]
  have hnn1 : 0 ≤ (p : ℝ) * (s : ℝ) ^ 2 := mul_nonneg p.2.1 (sq_nonneg _)
  have hnn2 : 0 ≤ (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
    mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)
  cases a <;> cases b <;>
    simp only [Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_bool,
      Bool.and_true, Bool.and_false, Prod.mk.injEq, and_self, and_true, true_and,
      and_false, false_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      add_zero, zero_add]
  · rw [ENNReal.toReal_ofReal (er_p00_nonneg p s)]; ring
  · rw [ENNReal.toReal_ofReal hnn2]; ring
  · rw [ENNReal.toReal_ofReal hnn2]; ring
  · rw [ENNReal.toReal_ofReal hnn1]; ring

/-- First marginal of `correlatedBernoulli p s` is `Bern(p * s)`. -/
@[simp, grind =]
theorem correlatedBernoulli_map_fst (p s : unitInterval) :
    (correlatedBernoulli p s).map Prod.fst = bernoulliMeasure true false (unitIntervalMul p s) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a),
    show Prod.fst ⁻¹' {a} = ({(a, true)} : Set (Bool × Bool)) ∪ {(a, false)} by
      ext ⟨x, y⟩; cases y <;> simp,
    measure_union (by simp) (measurableSet_singleton _), bernoulliMeasure_bool_singleton]
  have h1 : 0 ≤ (p : ℝ) * (s : ℝ) ^ 2 := mul_nonneg p.2.1 (sq_nonneg _)
  have h2 : 0 ≤ (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
    mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)
  cases a
  · rw [correlatedBernoulli_singleton, correlatedBernoulli_singleton,
      ← ENNReal.ofReal_add h2 (er_p00_nonneg p s)]
    simp only [Bool.false_eq_true, ↓reduceIte, coe_unitIntervalMul]; congr 1; ring
  · rw [correlatedBernoulli_singleton, correlatedBernoulli_singleton, ← ENNReal.ofReal_add h1 h2]
    simp only [↓reduceIte, coe_unitIntervalMul]; congr 1; ring

/-- Second marginal of `correlatedBernoulli p s` is `Bern(p * s)`. -/
@[simp, grind =]
theorem correlatedBernoulli_map_snd (p s : unitInterval) :
    (correlatedBernoulli p s).map Prod.snd = bernoulliMeasure true false (unitIntervalMul p s) := by
  have hswap : (correlatedBernoulli p s).map Prod.swap = correlatedBernoulli p s := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' {(a, b)} = {(b, a)} by ext ⟨x, y⟩; simp [and_comm]]
    cases a <;> cases b <;> simp
  change (correlatedBernoulli p s).map (Prod.fst ∘ Prod.swap) = _
  rw [← Measure.map_map measurable_fst measurable_swap, hswap, correlatedBernoulli_map_fst]

/-- Edge intersection `a && b` under `correlatedBernoulli p s` has law `Bern(p * s^2)`. -/
@[simp, grind =]
theorem correlatedBernoulli_map_and (p s : unitInterval) :
    (correlatedBernoulli p s).map (fun q : Bool × Bool ↦ q.1 && q.2) =
      bernoulliMeasure true false (unitIntervalMul (unitIntervalMul p s) s) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a),
    bernoulliMeasure_bool_singleton]
  have hps2 : ((unitIntervalMul (unitIntervalMul p s) s : unitInterval) : ℝ) =
      (p : ℝ) * (s : ℝ) ^ 2 := by simp [sq, mul_assoc]
  cases a
  · rw [show (fun q : Bool × Bool ↦ q.1 && q.2) ⁻¹' {false} = ({(true, true)} : Set _)ᶜ by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp,
      prob_compl_eq_one_sub (measurableSet_singleton _), correlatedBernoulli_singleton,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg p.2.1 (sq_nonneg _)), ← hps2]
    simp
  · rw [show (fun q : Bool × Bool ↦ q.1 && q.2) ⁻¹' {true} = {(true, true)} by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp, correlatedBernoulli_singleton, ← hps2]
    simp

/-- Single-edge Erdős–Rényi likelihood ratio `L(a, b)` (eq. (2251)–(2260)). -/
noncomputable def erEdgeLR (p s : unitInterval) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => 1 / (p : ℝ)
  | true, false => (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
  | false, true => (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
  | false, false => (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) /
      (1 - (p : ℝ) * (s : ℝ)) ^ 2

theorem erEdgeLR_def (p s : unitInterval) (a b : Bool) :
    erEdgeLR p s a b = match a, b with
      | true, true => 1 / (p : ℝ)
      | true, false => (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
      | false, true => (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
      | false, false => (1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) /
          (1 - (p : ℝ) * (s : ℝ)) ^ 2 := rfl

theorem erEdgeLR_symm (p s : unitInterval) (a b : Bool) :
    erEdgeLR p s a b = erEdgeLR p s b a := by cases a <;> cases b <;> rfl

theorem erEdgeLR_nonneg (p s : unitInterval) (a b : Bool) : 0 ≤ erEdgeLR p s a b := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1ps : 0 ≤ 1 - (p : ℝ) * (s : ℝ) := sub_nonneg.mpr (unitIntervalMul p s).2.2
  have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have h00 := er_p00_nonneg p s
  cases a <;> cases b <;> simp only [erEdgeLR_def] <;> positivity

/-- Edge correlation parameter `ρ = s(1 - p) / (1 - ps)` (eq. (3286)). -/
noncomputable def erCorr (p s : unitInterval) : ℝ :=
  (s : ℝ) * (1 - (p : ℝ)) / (1 - (p : ℝ) * (s : ℝ))

theorem erCorr_def (p s : unitInterval) :
    erCorr p s = (s : ℝ) * (1 - (p : ℝ)) / (1 - (p : ℝ) * (s : ℝ)) := rfl

theorem erCorr_nonneg (p s : unitInterval) : 0 ≤ erCorr p s :=
  div_nonneg (mul_nonneg s.2.1 (sub_nonneg.mpr p.2.2)) (sub_nonneg.mpr (unitIntervalMul p s).2.2)

theorem erCorr_le_one (p s : unitInterval) : erCorr p s ≤ 1 := by
  rw [erCorr_def]
  have hnn : 0 ≤ 1 - (p : ℝ) * (s : ℝ) := sub_nonneg.mpr (unitIntervalMul p s).2.2
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; linarith [s.2.2,
      show 1 - (p : ℝ) * (s : ℝ) - (s : ℝ) * (1 - (p : ℝ)) = 1 - (s : ℝ) by ring]

/-- **Erdős–Rényi single-edge density theorem**: for `0 < p` and `p * s < 1`,
`correlatedBernoulli p s` has density `erEdgeLR p s` w.r.t. `Bern(ps) ⊗ Bern(ps)`. -/
theorem correlatedBernoulli_eq_withDensity {p s : unitInterval}
    (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    correlatedBernoulli p s =
      ((bernoulliMeasure true false (unitIntervalMul p s)).prod
        (bernoulliMeasure true false (unitIntervalMul p s))).withDensity
          (fun q ↦ ENNReal.ofReal (erEdgeLR p s q.1 q.2)) := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  have h1ps : 0 < 1 - (p : ℝ) * (s : ℝ) := sub_pos.mpr hps
  have hps0 : 0 ≤ (p : ℝ) * (s : ℝ) := mul_nonneg hp.le s.2.1
  have hprod_eq : ∀ x y : Bool, ({(x, y)} : Set (Bool × Bool)) = {x} ×ˢ {y} :=
    fun x y ↦ by ext ⟨u, v⟩; simp
  rw [hprod_eq a b, Measure.prod_prod, bernoulliMeasure_bool_singleton,
    bernoulliMeasure_bool_singleton, ← hprod_eq a b]
  have h1ps' : 0 ≤ 1 - (p : ℝ) * (s : ℝ) := h1ps.le
  cases a <;> cases b <;>
    simp only [erEdgeLR_def, Bool.false_eq_true, ↓reduceIte, coe_unitIntervalMul,
      correlatedBernoulli_singleton]
  · rw [← ENNReal.ofReal_mul h1ps',
      ← ENNReal.ofReal_mul (div_nonneg (er_p00_nonneg p s) (sq_nonneg _))]
    congr 1; field_simp [hp.ne', h1ps.ne']
  · rw [← ENNReal.ofReal_mul h1ps',
      ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr s.2.2) h1ps')]
    congr 1; field_simp [hp.ne', h1ps.ne']
  · rw [← ENNReal.ofReal_mul hps0,
      ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr s.2.2) h1ps')]
    congr 1; field_simp [hp.ne', h1ps.ne']
  · rw [← ENNReal.ofReal_mul hps0,
      ← ENNReal.ofReal_mul (div_nonneg one_pos.le hp.le)]
    congr 1; field_simp [hp.ne', h1ps.ne']

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Null Erdős–Rényi measure `Q` on `(OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)`. -/
noncomputable def erNullMeasure (p s : unitInterval) :
    Measure ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
  (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s)).prod
    (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s))

theorem erNullMeasure_def (p s : unitInterval) :
    erNullMeasure V p s =
      (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s)).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s)) :=
  rfl

instance instIsProbabilityMeasureERNull (p s : unitInterval) :
    IsProbabilityMeasure (erNullMeasure V p s) := by rw [erNullMeasure_def]; infer_instance

/-- Conditional planted Erdős–Rényi measure `P(· | π)`. -/
noncomputable def erPlantedCondMeasure (p s : unitInterval) (π : Equiv.Perm V) :
    Measure ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
  (Measure.pi fun _ : OffDiagSym2 V ↦ correlatedBernoulli p s).map
    (fun f : OffDiagSym2 V → Bool × Bool ↦
      (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))

theorem erPlantedCondMeasure_def (p s : unitInterval) (π : Equiv.Perm V) :
    erPlantedCondMeasure V p s π =
      (Measure.pi fun _ : OffDiagSym2 V ↦ correlatedBernoulli p s).map
        (fun f : OffDiagSym2 V → Bool × Bool ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) := rfl

instance instIsProbabilityMeasureERPlantedCond (p s : unitInterval) (π : Equiv.Perm V) :
    IsProbabilityMeasure (erPlantedCondMeasure V p s π) := by
  rw [erPlantedCondMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Joint planted Erdős–Rényi measure on `((A, B), π)`. -/
noncomputable def erPlantedJointMeasure [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    Measure (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :=
  (Equiv.Perm.uniformMeasure V).bind
    (fun π ↦ (erPlantedCondMeasure V p s π).map (fun q ↦ (q, π)))

theorem erPlantedJointMeasure_def [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    erPlantedJointMeasure V p s = (Equiv.Perm.uniformMeasure V).bind
      (fun π ↦ (erPlantedCondMeasure V p s π).map (fun q ↦ (q, π))) := rfl

/-- Marginal planted Erdős–Rényi measure `P` on `(A, B)`. -/
noncomputable def erPlantedMeasure [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    Measure ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
  (Equiv.Perm.uniformMeasure V).bind (erPlantedCondMeasure V p s)

theorem erPlantedMeasure_def [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    erPlantedMeasure V p s =
      (Equiv.Perm.uniformMeasure V).bind (erPlantedCondMeasure V p s) := rfl

theorem erPlantedMeasure_eq_map_fst [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    erPlantedMeasure V p s = (erPlantedJointMeasure V p s).map Prod.fst := by
  rw [erPlantedJointMeasure_def,
    Measure.map_bind (measurable_of_finite _).aemeasurable measurable_fst.aemeasurable,
    erPlantedMeasure_def]
  congr 1; funext π
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact (Measure.map_id (μ := erPlantedCondMeasure V p s π)).symm

instance instIsProbabilityMeasureERPlantedJoint [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    IsProbabilityMeasure (erPlantedJointMeasure V p s) := ⟨by
  rw [erPlantedJointMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_of_finite _).aemeasurable]
  have h1 : ∀ π : Equiv.Perm V,
      ((erPlantedCondMeasure V p s π).map (fun q ↦ (q, π))) Set.univ = 1 := fun π ↦ by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp [h1]⟩

instance instIsProbabilityMeasureERPlanted [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    IsProbabilityMeasure (erPlantedMeasure V p s) := by
  rw [erPlantedMeasure_eq_map_fst]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- Exact conditional likelihood-ratio density formula for the Erdős–Rényi model. -/
theorem erPlantedCondMeasure_eq_withDensity {p s : unitInterval}
    (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) (π : Equiv.Perm V) :
    erPlantedCondMeasure V p s π = (erNullMeasure V p s).withDensity
      (fun q ↦ ENNReal.ofReal (∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e)
        (q.2 (graphEdgePerm π e)))) :=
  pi_pair_map_withDensity (measurable_of_finite _) (erEdgeLR_nonneg p s)
    (correlatedBernoulli_eq_withDensity hp hps) π

/-- Exact likelihood-ratio density formula for the Erdős–Rényi planted model. -/
theorem erPlantedMeasure_eq_withDensity [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] {p s : unitInterval}
    (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    erPlantedMeasure V p s = (erNullMeasure V p s).withDensity
      (fun q ↦ ENNReal.ofReal
        (∫ π, ∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))
          ∂Equiv.Perm.uniformMeasure V)) := by
  have hcond : erPlantedCondMeasure V p s = fun π ↦ (erNullMeasure V p s).withDensity
      (fun q ↦ ENNReal.ofReal
        (∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e)))) :=
    funext fun π ↦ erPlantedCondMeasure_eq_withDensity V hp hps π
  have hbind : erPlantedMeasure V p s = (Equiv.Perm.uniformMeasure V).bind
      (fun π ↦ (erNullMeasure V p s).withDensity (fun q ↦ ENNReal.ofReal
        (∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))))) := by
    rw [erPlantedMeasure, hcond]
  rw [hbind]
  exact bind_uniformMeasure_withDensity V (erNullMeasure V p s)
    (fun _ ↦ measurable_of_finite _)
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ erEdgeLR_nonneg p s _ _)

/-- **Exact law of the intersection graph `A ∧ B^π`**: under `erPlantedCondMeasure V p s π`,
`A ∧ B^π` has exact law `SimpleGraph.binomialRandom V (p * s^2)`. -/
theorem map_intersection_erPlantedCondMeasure (p s : unitInterval) (π : Equiv.Perm V) :
    (erPlantedCondMeasure V p s π).map
        (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
          edgeIndicatorEquivSimpleGraph V (fun e ↦ q.1 e && q.2 (graphEdgePerm π e))) =
      SimpleGraph.binomialRandom V (unitIntervalMul (unitIntervalMul p s) s) := by
  set q_param : unitInterval := unitIntervalMul (unitIntervalMul p s) s
  rw [erPlantedCondMeasure_def, Measure.map_map (measurable_of_finite _) (by fun_prop)]
  have hcomp : ((fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        edgeIndicatorEquivSimpleGraph V (fun e ↦ q.1 e && q.2 (graphEdgePerm π e))) ∘
      (fun f : OffDiagSym2 V → Bool × Bool ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))) =
      (edgeIndicatorEquivSimpleGraph V) ∘
        (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2) := by
    funext f; simp only [Function.comp_apply]
    congr 1; funext e
    have hinv : (graphEdgePerm π)⁻¹ (graphEdgePerm π e) = e :=
      Equiv.symm_apply_apply (graphEdgePerm π) e
    rw [hinv]
  rw [hcomp, ← Measure.map_map (edgeIndicatorEquivSimpleGraph V).measurable (by fun_prop)]
  have hpi : (Measure.pi fun _ : OffDiagSym2 V ↦ correlatedBernoulli p s).map
      (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2) =
      Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false q_param := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ht),
      show (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e ↦ (f e).1 && (f e).2) ⁻¹'
          Set.univ.pi t = Set.univ.pi (fun e ↦ (fun q : Bool × Bool ↦ q.1 && q.2) ⁻¹' t e) by
        ext f; simp, Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← Measure.map_apply (measurable_of_finite _) (ht e), correlatedBernoulli_map_and p s]
  rw [hpi]
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.map_apply (edgeIndicatorEquivSimpleGraph V).measurable (measurableSet_singleton G),
    show (edgeIndicatorEquivSimpleGraph V) ⁻¹' {G} = {(edgeIndicatorEquivSimpleGraph V).symm G} by
      ext x; exact (Equiv.eq_symm_apply _).symm,
    show ({(edgeIndicatorEquivSimpleGraph V).symm G} : Set (OffDiagSym2 V → Bool)) =
      Set.univ.pi (fun e ↦ {(edgeIndicatorEquivSimpleGraph V).symm G e}) by
        ext x; simp [funext_iff],
    Measure.pi_pi, SimpleGraph.binomialRandom_singleton]
  let S_on : Finset (OffDiagSym2 V) :=
    Finset.univ.filter fun e ↦ (edgeIndicatorEquivSimpleGraph V).symm G e = true
  have hcard_on : #S_on = G.edgeSet.ncard := by
    have hbij : #S_on = #(G.edgeSet.toFinite.toFinset) := Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by
        rw [Set.Finite.mem_toFinset]
        exact (edgeIndicatorEquivSimpleGraph_symm_apply_eq_true G e).mp
          (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ by
        rw [Set.Finite.mem_toFinset] at he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (edgeIndicatorEquivSimpleGraph_symm_apply_eq_true G _).mpr he⟩, rfl⟩)
    rw [hbij, ← Set.ncard_eq_toFinset_card G.edgeSet G.edgeSet.toFinite]
  have hcard_off : #(S_onᶜ) = (Nat.card V).choose 2 - G.edgeSet.ncard := by
    have hdiag : Fintype.card (OffDiagSym2 V) = (Fintype.card V).choose 2 :=
      Sym2.card_subtype_not_diag
    rw [Finset.card_compl, Fintype.card_eq_nat_card.symm, hdiag, hcard_on]
  rw [← Finset.prod_mul_prod_compl S_on]
  have hp1 : ∏ e ∈ S_on, bernoulliMeasure true false q_param
      {(edgeIndicatorEquivSimpleGraph V).symm G e} =
      (unitInterval.toNNReal q_param : ℝ≥0∞) ^ G.edgeSet.ncard := by
    have hcongr : ∀ e ∈ S_on, bernoulliMeasure true false q_param
        {(edgeIndicatorEquivSimpleGraph V).symm G e} =
        (unitInterval.toNNReal q_param : ℝ≥0∞) := fun e he ↦ by
      rw [(Finset.mem_filter.mp he).2]
      exact bernoulliMeasure_apply_of_mem_of_notMem q_param (measurableSet_singleton true) rfl
        (by simp)
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_on]
  have hp2 : ∏ e ∈ S_onᶜ, bernoulliMeasure true false q_param
      {(edgeIndicatorEquivSimpleGraph V).symm G e} =
      (unitInterval.toNNReal (unitInterval.symm q_param) : ℝ≥0∞) ^
        ((Nat.card V).choose 2 - G.edgeSet.ncard) := by
    have hcongr : ∀ e ∈ S_onᶜ, bernoulliMeasure true false q_param
        {(edgeIndicatorEquivSimpleGraph V).symm G e} =
        (unitInterval.toNNReal (unitInterval.symm q_param) : ℝ≥0∞) := fun e he ↦ by
      have hne : (edgeIndicatorEquivSimpleGraph V).symm G e ≠ true := by simpa [S_on] using he
      rw [Bool.eq_false_iff.mpr hne]
      exact bernoulliMeasure_apply_of_notMem_of_mem q_param (measurableSet_singleton false)
        (by simp) rfl
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_off]
  rw [hp1, hp2]

/-- **Equivalence of GLRT and QAP for Gaussian Wigner** (eq. (2273)–(2275)). -/
theorem gaussian_glrt_iff_qapStat {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (A B : OffDiagSym2 V → ℝ) (π₁ π₂ : Equiv.Perm V) :
    (∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (A e) (B (graphEdgePerm π₁ e))) ≤
      (∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (A e) (B (graphEdgePerm π₂ e))) ↔
    (∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π₁ e)) ≤
      (∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π₂ e)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hprod_eq (π : Equiv.Perm V) :
      ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (A e) (B (graphEdgePerm π e)) =
        (√(1 - ρ ^ 2))⁻¹ ^ Fintype.card (OffDiagSym2 V) *
          Real.exp ((-ρ ^ 2 * ((∑ e, A e ^ 2) + ∑ e, B e ^ 2)) / (2 * (1 - ρ ^ 2))) *
          Real.exp ((ρ / (1 - ρ ^ 2)) * ∑ e, A e * B (graphEdgePerm π e)) := by
    simp only [gaussianEdgeLR_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_sum]
    rw [mul_assoc, ← Real.exp_add]; congr 2
    have hB : ∑ e : OffDiagSym2 V, B (graphEdgePerm π e) ^ 2 = ∑ e : OffDiagSym2 V, B e ^ 2 :=
      Equiv.sum_comp (graphEdgePerm π) (fun e ↦ B e ^ 2)
    have hdiv : ∀ e : OffDiagSym2 V,
        (-ρ ^ 2 * (A e ^ 2 + B (graphEdgePerm π e) ^ 2) + 2 * ρ * A e * B (graphEdgePerm π e)) /
          (2 * (1 - ρ ^ 2)) =
        (-ρ ^ 2 * (A e ^ 2 + B (graphEdgePerm π e) ^ 2)) / (2 * (1 - ρ ^ 2)) +
          ρ / (1 - ρ ^ 2) * (A e * B (graphEdgePerm π e)) := fun e ↦ by
      field_simp [h1.ne']
    rw [Finset.sum_congr rfl fun e _ ↦ hdiv e, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_add_distrib, hB]
    congr 1
    rw [← Finset.mul_sum]
  rw [hprod_eq π₁, hprod_eq π₂]
  have hpref : 0 < (√(1 - ρ ^ 2))⁻¹ ^ Fintype.card (OffDiagSym2 V) *
      Real.exp ((-ρ ^ 2 * ((∑ e, A e ^ 2) + ∑ e, B e ^ 2)) / (2 * (1 - ρ ^ 2))) := by positivity
  rw [mul_le_mul_iff_right₀ hpref, Real.exp_le_exp, mul_le_mul_iff_right₀ (div_pos hρ0 h1)]

/-- **Equivalence of GLRT and QAP for Erdős–Rényi graphs** (eq. (2273)–(2275)). -/
theorem er_glrt_iff_qapStat {p s : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hs1 : (s : ℝ) < 1)
    (A B : OffDiagSym2 V → Bool) (π₁ π₂ : Equiv.Perm V) :
    (∏ e : OffDiagSym2 V, erEdgeLR p s (A e) (B (graphEdgePerm π₁ e))) ≤
      (∏ e : OffDiagSym2 V, erEdgeLR p s (A e) (B (graphEdgePerm π₂ e))) ↔
    (∑ e : OffDiagSym2 V, (if A e then (1 : ℝ) else 0) *
        (if B (graphEdgePerm π₁ e) then 1 else 0)) ≤
      (∑ e : OffDiagSym2 V, (if A e then (1 : ℝ) else 0) *
        (if B (graphEdgePerm π₂ e) then 1 else 0)) := by
  have h1ps : 0 < 1 - (p : ℝ) * (s : ℝ) := sub_pos.mpr (by nlinarith [s.2.1])
  have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  have h00_pos : 0 < 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2 := by
    rw [show 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2 =
        (1 - (p : ℝ)) + (p : ℝ) * (1 - (s : ℝ)) ^ 2 by ring]
    have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1; positivity
  set L00 := erEdgeLR p s false false
  set L01 := erEdgeLR p s false true
  set L11 := erEdgeLR p s true true
  have hL00 : 0 < L00 := div_pos h00_pos (sq_pos_of_pos h1ps)
  have hL01 : 0 < L01 := div_pos h1s h1ps
  have hL11 : 0 < L11 := div_pos one_pos hp0
  have hpos_edge : ∀ a b : Bool, 0 < erEdgeLR p s a b := by
    rintro (_ | _) (_ | _) <;> assumption
  set r := L11 * L00 / L01 ^ 2
  have hlog_pos : 0 < Real.log r := Real.log_pos <| by
    rw [show r = L11 * L00 / L01 ^ 2 from rfl, one_lt_div (sq_pos_of_pos hL01)]
    have hdiff : L11 * L00 - L01 ^ 2 =
        (1 - (p : ℝ)) / ((p : ℝ) * (1 - (p : ℝ) * (s : ℝ)) ^ 2) := by
      simp only [L11, L00, L01, erEdgeLR_def]; field_simp [hp0.ne', h1ps.ne']; ring
    have : 0 < (1 - (p : ℝ)) / ((p : ℝ) * (1 - (p : ℝ) * (s : ℝ)) ^ 2) := by
      have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1; positivity
    linarith
  have hpt : ∀ a b : Bool, Real.log (erEdgeLR p s a b) = Real.log L00 +
      Real.log (L01 / L00) * ((if a then (1 : ℝ) else 0) + (if b then 1 else 0)) +
      Real.log r * ((if a then (1 : ℝ) else 0) * (if b then 1 else 0)) := by
    rintro (_ | _) (_ | _)
    · simp [L00]
    · simp only [↓reduceIte, Bool.false_eq_true, zero_add, mul_one, Real.log_div hL01.ne' hL00.ne']
      change Real.log L01 = _; ring
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero, mul_zero, mul_one,
        Real.log_div hL01.ne' hL00.ne']; change Real.log L01 = _; ring
    · simp only [↓reduceIte, mul_one, r, Real.log_div (mul_pos hL11 hL00).ne'
        (sq_pos_of_pos hL01).ne', Real.log_mul hL11.ne' hL00.ne', Real.log_pow,
        Real.log_div hL01.ne' hL00.ne', Nat.cast_ofNat]; change Real.log L11 = _; ring
  have hpos_prod (π : Equiv.Perm V) :
      0 < ∏ e : OffDiagSym2 V, erEdgeLR p s (A e) (B (graphEdgePerm π e)) :=
    Finset.prod_pos fun _ _ ↦ hpos_edge _ _
  rw [← Real.log_le_log_iff (hpos_prod π₁) (hpos_prod π₂),
    Real.log_prod fun _ _ ↦ (hpos_edge _ _).ne', Real.log_prod fun _ _ ↦ (hpos_edge _ _).ne']
  have hsum_eq (π : Equiv.Perm V) :
      ∑ e : OffDiagSym2 V, Real.log (erEdgeLR p s (A e) (B (graphEdgePerm π e))) =
        (Fintype.card (OffDiagSym2 V) : ℝ) * Real.log L00 +
          Real.log (L01 / L00) * ((∑ e, if A e then (1 : ℝ) else 0) +
            ∑ e, if B e then (1 : ℝ) else 0) +
          Real.log r * ∑ e : OffDiagSym2 V, (if A e then (1 : ℝ) else 0) *
            (if B (graphEdgePerm π e) then 1 else 0) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [← Equiv.sum_comp (graphEdgePerm π) (fun e ↦ if B e then (1 : ℝ) else 0)]
    congr 1; congr 1; congr 1; exact Finset.sum_add_distrib
  rw [hsum_eq π₁, hsum_eq π₂, add_le_add_iff_left, mul_le_mul_iff_right₀ hlog_pos]

end CorrelatedER

end Papers.arxiv_2008_10097
