module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruida Zhou, Chao Tian, Tie Liu,
   "Individually Conditional Individual Mutual Information Bound on Generalization Error",
   arXiv:2012.09922 (v2), https://arxiv.org/abs/2012.09922v2, DOI:
   https://doi.org/10.1109/tit.2022.3144615. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalDecoupling
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_09922.GeneralizationSetup

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Mean Estimation Example and Bu et al. IMI Bound

This module formalizes the motivating Gaussian mean-estimation example (
and ) from Ruida Zhou, Chao Tian, and Tie Liu,
*Individually Conditional Individual Mutual Information Bound on Generalization Error*
(`arXiv:2012.09922v2`, lines 182–200). Exact CMI and CIMI evaluations and the hyperbolic
log-cosh lower bound are in `GaussianMeanCmi`.

We model the deterministic sample-mean estimator `meanAlg n` and squared loss `sqLoss` directly
on `gaussianReal μ v` and prove:
1. Exact pushforward laws for linear combinations of independent Gaussians, `meanAlg n`, and
   `W - Z_i` under both the joint and decoupled sample laws, together with the exact expected
   generalization error `2 * v / n`.
2. Exact individual mutual information `I(W; Z_i) = 2⁻¹ * log (n / (n - 1))` and its asymptotic
   `2⁻¹ / (n - 1) + o(1 / n)`, together with the quadratic centered-CGF bound under
   `decoupledSampleLaw`, Bu et al.'s IMI generalization bound, and its `O(1 / √n)` asymptotic.

## Main declarations

* **Algorithm and loss**: `Papers.arxiv_2012_09922.meanAlg`,
  `Papers.arxiv_2012_09922.meanAlg_def`, `Papers.arxiv_2012_09922.meanAlg_apply`,
  `Papers.arxiv_2012_09922.instIsMarkovKernelMeanAlg`,
  `Papers.arxiv_2012_09922.sqLoss`, `Papers.arxiv_2012_09922.sqLoss_def`,
  `Papers.arxiv_2012_09922.measurable_sqLoss`.
* **Gaussian linear combinations and exact generalization error**:
  `Papers.arxiv_2012_09922.map_linearCombo_pi_gaussianReal`,
  `Papers.arxiv_2012_09922.map_meanAlg_pi_gaussianReal`,
  `Papers.arxiv_2012_09922.map_sub_eval_pi_gaussianReal`,
  `Papers.arxiv_2012_09922.map_sub_eval_jointSampleLaw`,
  `Papers.arxiv_2012_09922.map_sub_eval_decoupledSampleLaw`,
  `Papers.arxiv_2012_09922.integrable_sqLoss_jointSampleLaw`,
  `Papers.arxiv_2012_09922.integrable_sqLoss_decoupledSampleLaw`,
  `Papers.arxiv_2012_09922.expectedGenError_gaussianMean`.
* **IMI mutual information and Bu et al. bound**:
  `Papers.arxiv_2012_09922.mutualInfoRV_gaussianMean`,
  `Papers.arxiv_2012_09922.toReal_mutualInfoRV_gaussianMean`,
  `Papers.arxiv_2012_09922.imi_gaussianMean_isLittleO`,
  `Papers.arxiv_2012_09922.centeredCGF_neg_sqLoss_gaussianMean_le`,
  `Papers.arxiv_2012_09922.bu_imi_bound_gaussianMean`,
  `Papers.arxiv_2012_09922.bu_imi_bound_gaussianMean_asymptotics`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 184) & line 199:
    `Papers.arxiv_2012_09922.meanAlg`, `Papers.arxiv_2012_09922.sqLoss`,
    `Papers.arxiv_2012_09922.expectedGenError_gaussianMean`.
  *  (line 193):
    `Papers.arxiv_2012_09922.mutualInfoRV_gaussianMean`,
    `Papers.arxiv_2012_09922.toReal_mutualInfoRV_gaussianMean`,
    `Papers.arxiv_2012_09922.imi_gaussianMean_isLittleO`.
  *  (line 197):
    `Papers.arxiv_2012_09922.centeredCGF_neg_sqLoss_gaussianMean_le`,
    `Papers.arxiv_2012_09922.bu_imi_bound_gaussianMean`,
    `Papers.arxiv_2012_09922.bu_imi_bound_gaussianMean_asymptotics`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_09922

section AlgorithmAndLoss

/-- Deterministic sample-mean estimator `z_{[n]} ↦ n⁻¹ * ∑ i, z_i` as a Markov kernel. -/
noncomputable def meanAlg (n : ℕ) : Kernel (Fin n → ℝ) ℝ :=
  Kernel.deterministic (fun zVec : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, zVec i) (by fun_prop)

/-- Definitional unfolding of `meanAlg`. -/
theorem meanAlg_def (n : ℕ) :
    meanAlg n =
      Kernel.deterministic (fun zVec : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, zVec i)
        (by fun_prop) :=
  (rfl)

/-- Evaluating `meanAlg n` at a sample vector gives a Dirac mass at its sample mean. -/
@[simp]
theorem meanAlg_apply (n : ℕ) (zVec : Fin n → ℝ) :
    meanAlg n zVec = Measure.dirac ((n : ℝ)⁻¹ * ∑ i : Fin n, zVec i) := by
  rw [meanAlg_def, Kernel.deterministic_apply]

/-- `meanAlg n` is a Markov kernel for every sample size `n`. -/
instance instIsMarkovKernelMeanAlg (n : ℕ) : IsMarkovKernel (meanAlg n) := by
  rw [meanAlg_def]
  infer_instance

/-- Squared error loss `(w, z) ↦ (w - z) ^ 2` on `ℝ × ℝ`. -/
def sqLoss (w z : ℝ) : ℝ :=
  (w - z) ^ 2

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def (w z : ℝ) : sqLoss w z = (w - z) ^ 2 :=
  (rfl)

/-- Joint measurability of `sqLoss`. -/
@[fun_prop]
theorem measurable_sqLoss : Measurable (Function.uncurry sqLoss) := by
  change Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
  fun_prop

end AlgorithmAndLoss

section LinearCombosAndGenError

private lemma map_linearCombo_pi_gaussianReal_fintype {ι : Type*} [Fintype ι]
    (μ : ℝ) (v : ℝ≥0) (c : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal μ v).map (fun zVec ↦ ∑ i, c i * zVec i) =
      gaussianReal (∑ i, c i * μ) ((∑ i, c i ^ 2).toNNReal * v) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hmeas : Measurable (fun zVec : ι → ℝ ↦ ∑ i, c i * zVec i) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp_eq : (fun zVec : ι → ℝ ↦ Complex.exp (↑t * ↑(∑ i, c i * zVec i) * Complex.I)) =
      fun zVec ↦ ∏ i : ι, Complex.exp (↑(t * c i) * ↑(zVec i) * Complex.I) := by
    ext zVec
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp_eq, integral_fintype_prod_eq_prod (fun i (x : ℝ) ↦
    Complex.exp (↑(t * c i) * ↑x * Complex.I))]
  have hchar : ∀ i : ι, (∫ x : ℝ, Complex.exp (↑(t * c i) * ↑x * Complex.I) ∂gaussianReal μ v) =
      Complex.exp (↑(t * c i) * ↑μ * Complex.I - ↑v * ↑(t * c i) ^ 2 / 2) := fun i ↦ by
    simpa [charFun_apply_real] using charFun_gaussianReal (μ := μ) (v := v) (t * c i)
  simp_rw [hchar, ← Complex.exp_sum, charFun_gaussianReal]
  congr 1
  have hnn : 0 ≤ ∑ i : ι, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, NNReal.coe_mul,
    Real.coe_toNNReal _ hnn, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- A linear combination of i.i.d. `gaussianReal μ v` random variables is Gaussian with mean
`∑ i, c i * μ` and variance `(∑ i, c i ^ 2).toNNReal * v`. -/
theorem map_linearCombo_pi_gaussianReal {n : ℕ} (μ : ℝ) (v : ℝ≥0) (c : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ v).map (fun zVec ↦ ∑ i, c i * zVec i) =
      gaussianReal (∑ i, c i * μ) ((∑ i, c i ^ 2).toNNReal * v) :=
  map_linearCombo_pi_gaussianReal_fintype μ v c

private lemma jointSampleLaw_meanAlg_eq_map {n : ℕ} (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
    jointSampleLaw ξ (meanAlg n) =
      (Measure.pi fun _ : Fin n ↦ ξ).map
        (fun zVec ↦ (zVec, (n : ℝ)⁻¹ * ∑ j : Fin n, zVec j)) := by
  rw [jointSampleLaw_def, meanAlg_def, Measure.compProd_deterministic (by fun_prop)]

/-- Under i.i.d. `gaussianReal μ v` training samples, the sample mean `meanAlg n` has law
`gaussianReal μ (v / n)`. -/
theorem map_meanAlg_pi_gaussianReal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    meanAlg n ∘ₘ (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) = gaussianReal μ (v / n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [meanAlg_def, Measure.deterministic_comp_eq_map (by fun_prop)]
  have hfun : (fun zVec : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, zVec i) =
      fun zVec ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * zVec i := funext fun zVec ↦ Finset.mul_sum ..
  rw [hfun, map_linearCombo_pi_gaussianReal]
  congr 1
  · simp [hn]
  · apply NNReal.coe_injective
    have hsum : ∑ _i : Fin n, ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn]
    rw [hsum, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg n)), div_eq_inv_mul]

/-- Under i.i.d. `gaussianReal μ v` training samples, `W - Z_i` has law
`gaussianReal 0 (((n - 1 : ℝ) / n).toNNReal * v)`. -/
theorem map_sub_eval_pi_gaussianReal {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ v).map
        (fun zVec ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, zVec j - zVec i) =
      gaussianReal 0 (((n - 1 : ℝ) / n).toNNReal * v) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt i.pos)
  let c : Fin n → ℝ := fun j ↦ if j = i then (n : ℝ)⁻¹ - 1 else (n : ℝ)⁻¹
  have hfun : (fun zVec : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, zVec j - zVec i) =
      fun zVec ↦ ∑ j : Fin n, c j * zVec j := by
    ext zVec
    have hc : (fun j : Fin n ↦ c j * zVec j) =
        fun j ↦ (n : ℝ)⁻¹ * zVec j - (if j = i then zVec i else 0) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [c, hj, sub_mul]
    rw [hc, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mul_sum]
    simp
  have hmean : ∑ j : Fin n, c j * μ = 0 := by
    have hc : (fun j : Fin n ↦ c j) = fun j ↦ (n : ℝ)⁻¹ - (if j = i then 1 else 0) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [c, hj]
    have hsum_c : ∑ j : Fin n, c j = 0 := by
      rw [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hn, Finset.sum_ite_eq']
      simp
    rw [← Finset.sum_mul, hsum_c, zero_mul]
  have hvar : ∑ j : Fin n, c j ^ 2 = ((n : ℝ) - 1) / n := by
    have hc2 : (fun j : Fin n ↦ c j ^ 2) =
        fun j ↦ ((n : ℝ)⁻¹) ^ 2 +
          (if j = i then (((n : ℝ)⁻¹ - 1) ^ 2 - ((n : ℝ)⁻¹) ^ 2) else 0) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [c, hj]
    rw [hc2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hn]
    ring
  rw [hfun, map_linearCombo_pi_gaussianReal, hmean, hvar]

/-- Under `jointSampleLaw (gaussianReal μ v) (meanAlg n)`, `p.2 - p.1 i` has law
`gaussianReal 0 (((n - 1 : ℝ) / n).toNNReal * v)`. -/
theorem map_sub_eval_jointSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    (jointSampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) =
      gaussianReal 0 (((n - 1 : ℝ) / n).toNNReal * v) := by
  rw [jointSampleLaw_meanAlg_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  exact map_sub_eval_pi_gaussianReal μ v i

/-- Under `decoupledSampleLaw (gaussianReal μ v) (meanAlg n)`, `p.2 - p.1 i` has law
`gaussianReal 0 (((n + 1 : ℝ) / n).toNNReal * v)`. -/
theorem map_sub_eval_decoupledSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    (decoupledSampleLaw (gaussianReal μ v) (meanAlg n)).map
        (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) =
      gaussianReal 0 (((n + 1 : ℝ) / n).toNNReal * v) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt i.pos
  have : NeZero n := ⟨hn0⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let D := decoupledSampleLaw (gaussianReal μ v) (meanAlg n)
  have hW_law : D.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2) = gaussianReal μ (v / n) := by
    rw [← Measure.snd, snd_decoupledSampleLaw, map_meanAlg_pi_gaussianReal]
  have hZi_law : D.map (fun p : (Fin n → ℝ) × ℝ ↦ p.1 i) = gaussianReal μ v := by
    have hcomp : (fun p : (Fin n → ℝ) × ℝ ↦ p.1 i) = Function.eval i ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, ← Measure.fst,
      fst_decoupledSampleLaw, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal μ v) i).map_eq]
  have hind : (fun p : (Fin n → ℝ) × ℝ ↦ p.2) ⟂ᵢ[D] (fun p ↦ -p.1 i) := by
    have hind0 : (fun p : (Fin n → ℝ) × ℝ ↦ p.2) ⟂ᵢ[D] (fun p ↦ p.1) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
        measurable_fst.aemeasurable]
      have hswap : D.map (fun p : (Fin n → ℝ) × ℝ ↦ (p.2, p.1)) = D.map Prod.swap := rfl
      rw [hswap]
      dsimp only [D]
      rw [decoupledSampleLaw_def, Measure.prod_swap, ← Measure.fst, ← Measure.snd,
        Measure.fst_prod, Measure.snd_prod]
    exact hind0.comp measurable_id (measurable_neg.comp (measurable_pi_apply i))
  have hneg_law : D.map (fun p : (Fin n → ℝ) × ℝ ↦ -p.1 i) = gaussianReal (-μ) v := by
    change (D.map (Neg.neg ∘ fun p : (Fin n → ℝ) × ℝ ↦ p.1 i)) = _
    rw [← Measure.map_map measurable_neg (by fun_prop), hZi_law, gaussianReal_map_neg]
  have hadd : D.map ((fun p : (Fin n → ℝ) × ℝ ↦ p.2) + fun p ↦ -p.1 i) =
      gaussianReal (μ + -μ) (v / n + v) :=
    gaussianReal_add_gaussianReal_of_indepFun hind
      ⟨measurable_snd.aemeasurable, hW_law⟩
      ⟨(measurable_neg.comp ((measurable_pi_apply i).comp measurable_fst)).aemeasurable, hneg_law⟩
  have hfun : ((fun p : (Fin n → ℝ) × ℝ ↦ p.2) + fun p ↦ -p.1 i) =
      fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i := funext fun p ↦ (sub_eq_add_neg ..).symm
  rw [hfun] at hadd
  rw [hadd, add_neg_cancel]
  congr 1
  apply NNReal.coe_injective
  have hpos : 0 ≤ ((n : ℝ) + 1) / n := by positivity
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul,
    Real.coe_toNNReal _ hpos]
  field_simp [hn]
  ring

/-- Each coordinate squared loss `(p.2 - p.1 i) ^ 2` is integrable under
`jointSampleLaw (gaussianReal μ v) (meanAlg n)`. -/
theorem integrable_sqLoss_jointSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun p : (Fin n → ℝ) × ℝ ↦ sqLoss p.2 (p.1 i))
      (jointSampleLaw (gaussianReal μ v) (meanAlg n)) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2)
      (gaussianReal 0 (((n - 1 : ℝ) / n).toNNReal * v)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← map_sub_eval_jointSampleLaw μ v i] at hsq
  have hcomp := (integrable_map_measure hsq.aestronglyMeasurable
    (by fun_prop : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i)).aemeasurable).mp hsq
  simpa [Function.comp_def, sqLoss_def] using hcomp

/-- Each coordinate squared loss `(p.2 - p.1 i) ^ 2` is integrable under
`decoupledSampleLaw (gaussianReal μ v) (meanAlg n)`. -/
theorem integrable_sqLoss_decoupledSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun p : (Fin n → ℝ) × ℝ ↦ sqLoss p.2 (p.1 i))
      (decoupledSampleLaw (gaussianReal μ v) (meanAlg n)) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2)
      (gaussianReal 0 (((n + 1 : ℝ) / n).toNNReal * v)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← map_sub_eval_decoupledSampleLaw μ v i] at hsq
  have hcomp := (integrable_map_measure hsq.aestronglyMeasurable
    (by fun_prop : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i)).aemeasurable).mp hsq
  simpa [Function.comp_def, sqLoss_def] using hcomp

private lemma integral_sqLoss_jointSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    ∫ p, sqLoss p.2 (p.1 i) ∂jointSampleLaw (gaussianReal μ v) (meanAlg n) =
      ((n - 1 : ℝ) / n) * v := by
  have h1le : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have hnn : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (sub_nonneg.mpr h1le) (Nat.cast_nonneg n)
  have hcomp : (fun p : (Fin n → ℝ) × ℝ ↦ sqLoss p.2 (p.1 i)) =
      fun p : (Fin n → ℝ) × ℝ ↦ (p.2 - p.1 i) ^ 2 := funext fun p ↦ sqLoss_def ..
  rw [hcomp, ← integral_map (f := fun x : ℝ ↦ x ^ 2)
      (φ := fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) (by fun_prop) (by fun_prop),
    map_sub_eval_jointSampleLaw μ v i, TauCeti.Probability.integral_sq_gaussianReal]
  simp [Real.coe_toNNReal _ hnn]

private lemma integral_sqLoss_decoupledSampleLaw {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    ∫ p, sqLoss p.2 (p.1 i) ∂decoupledSampleLaw (gaussianReal μ v) (meanAlg n) =
      ((n + 1 : ℝ) / n) * v := by
  have hnn : 0 ≤ ((n : ℝ) + 1) / n := by positivity
  have hcomp : (fun p : (Fin n → ℝ) × ℝ ↦ sqLoss p.2 (p.1 i)) =
      fun p : (Fin n → ℝ) × ℝ ↦ (p.2 - p.1 i) ^ 2 := funext fun p ↦ sqLoss_def ..
  rw [hcomp, ← integral_map (f := fun x : ℝ ↦ x ^ 2)
      (φ := fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) (by fun_prop) (by fun_prop),
    map_sub_eval_decoupledSampleLaw μ v i, TauCeti.Probability.integral_sq_gaussianReal]
  simp [Real.coe_toNNReal _ hnn]

/-- Exact expected generalization error for Gaussian mean estimation under squared loss:
`expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss = 2 * v / n`. -/
theorem expectedGenError_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss = 2 * (v : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [expectedGenError_eq_avg_ind (gaussianReal μ v) (meanAlg n) sqLoss
    measurable_sqLoss.aestronglyMeasurable
    (integrable_sqLoss_jointSampleLaw μ v)
    (integrable_sqLoss_decoupledSampleLaw μ v)]
  simp_rw [integral_sqLoss_decoupledSampleLaw, integral_sqLoss_jointSampleLaw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

end LinearCombosAndGenError

section IMIAndBuBound

private noncomputable def condMeanKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun z :=
    gaussianReal ((n : ℝ)⁻¹ * z + ((n : ℝ) - 1) / n * μ)
      ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)
  measurable' := by
    have hpar : Measurable (fun z : ℝ ↦
        ((n : ℝ)⁻¹ * z + ((n : ℝ) - 1) / n * μ,
          (((n : ℝ) - 1) / n ^ 2).toNNReal * v)) := by fun_prop
    exact measurable_gaussianReal.comp hpar

private lemma condMeanKernel_apply (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    condMeanKernel n μ v z =
      gaussianReal ((n : ℝ)⁻¹ * z + ((n : ℝ) - 1) / n * μ)
        ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) :=
  (rfl)

private instance instIsMarkovKernelCondMeanKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (condMeanKernel n μ v) where
  isProbabilityMeasure z := by
    rw [condMeanKernel_apply]
    infer_instance

private lemma map_eval_meanAlg_eq_compProd {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    (jointSampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2)) =
      (gaussianReal μ v) ⊗ₘ condMeanKernel n μ v := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let μPi := Measure.pi fun _ : Fin n ↦ gaussianReal μ v
  let cRest : Fin n → ℝ := fun j ↦ if j = i then 0 else (n : ℝ)⁻¹
  let Z : (Fin n → ℝ) → ℝ := fun zVec ↦ zVec i
  let R : (Fin n → ℝ) → ℝ := fun zVec ↦ ∑ j : Fin n, cRest j * zVec j
  have hZ_law : μPi.map Z = gaussianReal μ v :=
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal μ v) i).map_eq
  have hR_mean : ∑ j : Fin n, cRest j * μ = ((n : ℝ) - 1) / n * μ := by
    have hc : (fun j : Fin n ↦ cRest j) = fun j ↦ (n : ℝ)⁻¹ - (if j = i then (n : ℝ)⁻¹ else 0) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [cRest, hj]
    have hsum_c : ∑ j : Fin n, cRest j = ((n : ℝ) - 1) / n := by
      rw [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hnR]
    rw [← Finset.sum_mul, hsum_c]
  have hR_var : ∑ j : Fin n, cRest j ^ 2 = ((n : ℝ) - 1) / n ^ 2 := by
    have hc2 : (fun j : Fin n ↦ cRest j ^ 2) =
        fun j ↦ ((n : ℝ)⁻¹) ^ 2 - (if j = i then ((n : ℝ)⁻¹) ^ 2 else 0) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [cRest, hj]
    rw [hc2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hnR]
  have hR_law : μPi.map R =
      gaussianReal (((n : ℝ) - 1) / n * μ) ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) := by
    dsimp only [R]
    rw [map_linearCombo_pi_gaussianReal, hR_mean, hR_var]
  have hind_ZR : Z ⟂ᵢ[μPi] R := by
    have hindPi : iIndepFun (fun (j : Fin n) (zVec : Fin n → ℝ) ↦ zVec j) μPi :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have hdisj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
    have hfin := hindPi.indepFun_finset {i} (Finset.univ.erase i) hdisj
      (fun j ↦ measurable_pi_apply j)
    let fZ : (({i} : Finset (Fin n)) → ℝ) → ℝ := fun g ↦ g ⟨i, Finset.mem_singleton_self i⟩
    let fR : (Finset.univ.erase i → ℝ) → ℝ :=
      fun g ↦ ∑ j : Finset.univ.erase i, (n : ℝ)⁻¹ * g j
    have hcompZ : Z = fZ ∘ (fun zVec j ↦ zVec j.1) := rfl
    have hcompR : R = fR ∘ (fun zVec j ↦ zVec j.1) := by
      ext zVec
      simp only [Function.comp_apply, fR, R]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [cRest, ↓reduceIte, zero_mul, add_zero, ← Finset.sum_coe_sort (Finset.univ.erase i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [(Finset.mem_erase.mp j.2).1]
    rw [hcompZ, hcompR]
    exact hfin.comp (by fun_prop) (by fun_prop)
  have hpair_ZR : μPi.map (fun zVec ↦ (Z zVec, R zVec)) =
      (gaussianReal μ v).prod
        (gaussianReal (((n : ℝ) - 1) / n * μ) ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)) := by
    rw [← hZ_law, ← hR_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_ZR
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, (n : ℝ)⁻¹ * q.1 + q.2)
  have hg_meas : Measurable g := by fun_prop
  have hjoint_map :
      (jointSampleLaw (gaussianReal μ v) (meanAlg n)).map
          (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2)) =
        μPi.map (fun zVec ↦ (zVec i, (n : ℝ)⁻¹ * ∑ j : Fin n, zVec j)) := by
    rw [jointSampleLaw_meanAlg_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hsum_eq : (fun zVec : Fin n → ℝ ↦ (zVec i, (n : ℝ)⁻¹ * ∑ j : Fin n, zVec j)) =
      g ∘ (fun zVec ↦ (Z zVec, R zVec)) := by
    ext zVec
    · rfl
    · simp only [Function.comp_apply, g, Z, R]
      have hpt : ∀ j : Fin n, (n : ℝ)⁻¹ * zVec j =
          (if j = i then (n : ℝ)⁻¹ * zVec i else 0) + cRest j * zVec j := fun j ↦ by
        by_cases hj : j = i <;> simp [cRest, hj]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp
  rw [hjoint_map, hsum_eq, ← Measure.map_map hg_meas (by fun_prop), hpair_ZR]
  ext s hs
  rw [Measure.map_apply hg_meas hs, Measure.prod_apply (hs.preimage hg_meas),
    Measure.compProd_apply hs]
  refine lintegral_congr fun z ↦ ?_
  have hκz : condMeanKernel n μ v z = (gaussianReal (((n : ℝ) - 1) / n * μ)
      ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).map (fun r ↦ (n : ℝ)⁻¹ * z + r) := by
    rw [condMeanKernel_apply, gaussianReal_map_const_add, add_comm]
  rw [hκz, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- Exact individual mutual information in Gaussian mean estimation:
`I(W; Z_i) = 2⁻¹ * log (n / (n - 1))` for `2 ≤ n` and `v ≠ 0`. -/
theorem mutualInfoRV_gaussianMean {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) :
    mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw (gaussianReal μ v) (meanAlg n)) =
      ENNReal.ofReal (2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let P := jointSampleLaw (gaussianReal μ v) (meanAlg n)
  rw [mutualInfoRV_comm (by fun_prop) (by fun_prop), mutualInfoRV_def, mutualInfo_def]
  have hjoint : P.map (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2)) =
      (gaussianReal μ v) ⊗ₘ condMeanKernel n μ v :=
    map_eval_meanAlg_eq_compProd hn μ v i
  have hfst : (P.map (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2))).fst = gaussianReal μ v := by
    rw [hjoint, Measure.fst_compProd]
  have hsnd : (P.map (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2))).snd = gaussianReal μ (v / n) := by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    change P.map Prod.snd = _
    rw [← Measure.snd, snd_jointSampleLaw, map_meanAlg_pi_gaussianReal]
  rw [hfst, hsnd, hjoint, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  let v₁ : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  let v₂ : ℝ≥0 := v / n
  have hv₁_coe : (v₁ : ℝ) = ((n : ℝ) - 1) / n ^ 2 * v := by
    have hnn : 0 ≤ ((n : ℝ) - 1) / n ^ 2 := by positivity
    simp [v₁, hnn]
  have hv₂_coe : (v₂ : ℝ) = (v : ℝ) / n := by simp [v₂]
  have hv₁_ne : v₁ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv₁_coe]
    positivity
  have hv₂_ne : v₂ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv₂_coe]
    positivity
  have hkl : ∀ z : ℝ, klDiv (condMeanKernel n μ v z) (gaussianReal μ (v / n)) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 1 / n +
        (z - μ) ^ 2 / (n * v))) := fun z ↦ by
    rw [condMeanKernel_apply, show v / n = v₂ from rfl, klDiv_gaussianReal _ μ hv₁_ne hv₂_ne]
    congr 2
    rw [hv₁_coe, hv₂_coe]
    have hvr : ((v : ℝ) / n) / (((n : ℝ) - 1) / n ^ 2 * v) = (n : ℝ) / ((n : ℝ) - 1) := by
      field_simp [hn0, hn1_pos.ne', hv_pos.ne']
    rw [hvr]
    field_simp [hn0, hn1_pos.ne', hv_pos.ne']
    ring
  have hnn : ∀ z : ℝ, 0 ≤ 2⁻¹ * (Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 1 / n +
      (z - μ) ^ 2 / (n * v)) := fun z ↦ by
    have hlog : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hn1_pos)
      have heq : 1 - ((n : ℝ) / ((n : ℝ) - 1))⁻¹ = 1 / n := by
        field_simp [hn0, hn1_pos.ne']
        ring
      rwa [heq] at h1
    have hsq : 0 ≤ (z - μ) ^ 2 / (n * v) := by positivity
    linarith
  have hint : Integrable (fun z : ℝ ↦
      2⁻¹ * (Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 1 / n + (z - μ) ^ 2 / (n * v)))
      (gaussianReal μ v) := by
    have hsq : Integrable (fun z : ℝ ↦ (z - μ) ^ 2) (gaussianReal μ v) :=
      ((memLp_id_gaussianReal 2).sub (memLp_const μ)).integrable_sq
    exact ((integrable_const _).add (hsq.div_const _)).const_mul _
  simp only [Kernel.const_apply]
  simp_rw [hkl]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  congr 1
  have hsq_int : ∫ z : ℝ, (z - μ) ^ 2 ∂gaussianReal μ v = v := by
    have hsub := integral_map (μ := gaussianReal μ v) (φ := fun z : ℝ ↦ z - μ)
      (by fun_prop) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [gaussianReal_map_sub_const, sub_self, TauCeti.Probability.integral_sq_gaussianReal,
      zero_pow two_ne_zero, add_zero] at hsub
    exact hsub.symm
  have hsq_div : Integrable (fun z : ℝ ↦ (z - μ) ^ 2 / ((n : ℝ) * v)) (gaussianReal μ v) :=
    (((memLp_id_gaussianReal 2).sub (memLp_const μ)).integrable_sq).div_const _
  rw [integral_const_mul, integral_add (integrable_const _) hsq_div, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_div, hsq_int]
  field_simp [hn0, hv_pos.ne']
  ring

/-- Real-valued closed form of the individual mutual information in Gaussian mean estimation:
`(I(W; Z_i)).toReal = 2⁻¹ * log (n / (n - 1))` for `2 ≤ n` and `v ≠ 0`. -/
theorem toReal_mutualInfoRV_gaussianMean {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) :
    (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i)
        (jointSampleLaw (gaussianReal μ v) (meanAlg n))).toReal =
      2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hge1 : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := (one_le_div hn1).mpr (by linarith)
  rw [mutualInfoRV_gaussianMean hn μ hv i,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg hge1))]

private lemma log_one_add_sub_abs_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
  have h_upper : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  have h_lower : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt g ((1 + t)⁻¹ - (1 - t)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 * (1 + t)⁻¹) t :=
        h1.log (by linarith)
      have h3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - 2 * t / 2) t := by
        simpa using (hasDerivAt_id t).fun_sub (((hasDerivAt_id t).fun_pow 2).div_const 2)
      convert h2.fun_sub h3 using 1
      ring
    have hcont : ContinuousOn g (Set.Ici 0) :=
      (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        fun t ht ↦ by change 1 + t ≠ 0; have : 0 ≤ t := Set.mem_Ici.mp ht; linarith).sub
        (by fun_prop)
    have hint_eq : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ (hd t (Set.mem_Ioi.mp (hint_eq ▸ ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp (hint_eq ▸ ht)
        rw [(hd t ht0).deriv]
        have heq : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
          field_simp [(by linarith : 0 < 1 + t).ne']
          ring
        rw [heq]
        positivity)
    have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hg0
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma inv_sub_one_le_two_div {n : ℝ} (hn : 2 ≤ n) : (n - 1)⁻¹ ≤ 2 / n := by
  have hn1 : 0 < n - 1 := by linarith
  have hn0 : 0 < n := by linarith
  rw [inv_le_iff_one_le_mul₀' hn1]
  have heq : (n - 1) * (2 / n) = 2 * ((n - 1) / n) := by ring
  rw [heq, ← div_le_iff₀' (by positivity : (0 : ℝ) < 2), le_div_iff₀ hn0]
  linarith

/-- Asymptotic expansion of the individual mutual information in Gaussian mean estimation:
`2⁻¹ * log (n / (n - 1)) = 2⁻¹ / (n - 1) + o(1 / n)` as `n → ∞`. -/
theorem imi_gaussianMean_isLittleO :
    (fun n : ℕ ↦ 2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 2⁻¹ / ((n : ℝ) - 1)) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
  refine eventually_atTop.mpr ⟨max 2 (N + 1), fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left 2 (N + 1)) hn
  have hnN : (N + 1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right 2 (N + 1)) hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_eq : (n : ℝ) / ((n : ℝ) - 1) = 1 + ((n : ℝ) - 1)⁻¹ := by
    field_simp [hn1_pos.ne']
    ring
  have hdiff : 2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 2⁻¹ / ((n : ℝ) - 1) =
      2⁻¹ * (Real.log (1 + ((n : ℝ) - 1)⁻¹) - ((n : ℝ) - 1)⁻¹) := by
    rw [hlog_eq]
    ring
  have hbound1 : ‖2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 2⁻¹ / ((n : ℝ) - 1)‖ ≤
      2⁻¹ * ((((n : ℝ) - 1)⁻¹) ^ 2 / 2) := by
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (log_one_add_sub_abs_le (by positivity)) (by positivity)
  have hbound2 : 2⁻¹ * ((((n : ℝ) - 1)⁻¹) ^ 2 / 2) ≤ (1 / n) ^ 2 := by
    have hsq : (((n : ℝ) - 1)⁻¹) ^ 2 ≤ (2 / n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_sub_one_le_two_div hn2) 2
    calc 2⁻¹ * ((((n : ℝ) - 1)⁻¹) ^ 2 / 2)
        ≤ 2⁻¹ * ((2 / (n : ℝ)) ^ 2 / 2) := by gcongr
      _ = (1 / (n : ℝ)) ^ 2 := by ring
  have hinv_c : (1 : ℝ) / n ≤ c := by
    have hN' : (1 : ℝ) / (N + 1 : ℕ) < c := by simpa [one_div] using hN
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnN)).trans hN'.le
  calc ‖2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)) - 2⁻¹ / ((n : ℝ) - 1)‖
      ≤ (1 / n) ^ 2 := hbound1.trans hbound2
    _ = (1 / n) * (1 / n) := sq _
    _ ≤ c * (1 / n) := mul_le_mul_of_nonneg_right hinv_c (by positivity)
    _ = c * ‖(1 : ℝ) / n‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma sub_half_log_one_add_two_mul_le_sq {t : ℝ} (ht : 0 ≤ t) :
    t - 2⁻¹ * Real.log (1 + 2 * t) ≤ t ^ 2 := by
  let h : ℝ → ℝ := fun u ↦ u ^ 2 - u + 2⁻¹ * Real.log (1 + 2 * u)
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt h (2 * u - 1 + (1 + 2 * u)⁻¹) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * u - 1) u := by
      simpa using ((hasDerivAt_id u).fun_pow 2).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * Real.log (1 + 2 * s))
        (2⁻¹ * (2 * (1 + 2 * u)⁻¹)) u := by
      refine HasDerivAt.const_mul 2⁻¹ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
      exact hlin.log (by linarith)
    convert h1.fun_add h2 using 1
    ring
  have hcont : ContinuousOn h (Set.Ici 0) :=
    (continuous_pow 2 |>.sub continuous_id |>.continuousOn).add
      (continuousOn_const.mul (ContinuousOn.log
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun u hu ↦ by have : 0 ≤ u := Set.mem_Ici.mp hu; linarith))
  have hint_eq : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    (fun u hu ↦ (hd u (Set.mem_Ioi.mp (hint_eq ▸ hu))).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have hu0 : 0 < u := Set.mem_Ioi.mp (hint_eq ▸ hu)
      rw [(hd u hu0).deriv]
      have heq : 2 * u - 1 + (1 + 2 * u)⁻¹ = 4 * u ^ 2 / (1 + 2 * u) := by
        field_simp [(by linarith : 0 < 1 + 2 * u).ne']
        ring
      rw [heq]
      positivity)
  have hh0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, mul_zero,
    add_zero, Real.log_one] at hh0
  linarith

/-- Quadratic upper bound on the centered cumulant generating function of `-sqLoss` under
`decoupledSampleLaw (gaussianReal μ v) (meanAlg n)` for `lam ≥ 0`. -/
theorem centeredCGF_neg_sqLoss_gaussianMean_le {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i))
        (decoupledSampleLaw (gaussianReal μ v) (meanAlg n)) lam ≤
      ENNReal.ofReal (lam ^ 2 * (((n : ℝ) + 1) / n * v) ^ 2) := by
  let D := decoupledSampleLaw (gaussianReal μ v) (meanAlg n)
  let s2 : ℝ := ((n : ℝ) + 1) / n * v
  have hs2_nn : 0 ≤ s2 := by positivity
  let vdec : ℝ≥0 := ((n + 1 : ℝ) / n).toNNReal * v
  have hvdec_coe : (vdec : ℝ) = s2 := by
    have hnn : 0 ≤ ((n : ℝ) + 1) / n := by positivity
    simp [vdec, s2, hnn]
  have hD_sub : D.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) = gaussianReal 0 vdec :=
    map_sub_eval_decoupledSampleLaw μ v i
  rcases eq_or_ne v 0 with rfl | hv
  · have hvdec0 : vdec = 0 := by simp [vdec]
    rw [hvdec0, gaussianReal_zero_var] at hD_sub
    have hae0 : ∀ᵐ p ∂D, p.2 - p.1 i = 0 := by
      rw [ae_iff]
      have hpre : {p : (Fin n → ℝ) × ℝ | ¬ p.2 - p.1 i = 0} =
          (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
      rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0).compl, hD_sub]
      simp
    have hae : (fun p : (Fin n → ℝ) × ℝ ↦ -sqLoss p.2 (p.1 i)) =ᵐ[D] fun _ ↦ 0 :=
      hae0.mono fun p hp ↦ by simp [sqLoss_def, hp]
    rw [centeredCGF_congr_ae hae, centeredCGF_const]
    exact bot_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs2_pos : 0 < s2 := by positivity
  let X : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ (p.2 - p.1 i) / Real.sqrt s2
  have hX_meas : Measurable X := by fun_prop
  have hX_law : D.map X = gaussianReal 0 1 := by
    have hcomp : X = (· / Real.sqrt s2) ∘ (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hD_sub, gaussianReal_map_div_const,
      zero_div]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_div, hvdec_coe, NNReal.coe_mk, Real.sq_sqrt hs2_nn, div_self hs2_pos.ne']
    rfl
  have hf_comp : (fun p : (Fin n → ℝ) × ℝ ↦ -sqLoss p.2 (p.1 i)) =
      (fun x : ℝ ↦ -(s2 * x ^ 2)) ∘ X := by
    ext p
    simp only [Function.comp_apply, sqLoss_def, X, div_pow, Real.sq_sqrt hs2_nn]
    field_simp [hs2_pos.ne']
  rw [hf_comp, centeredCGF_map hX_meas.aemeasurable (by fun_prop), hX_law]
  have hmean : ∫ x : ℝ, -(s2 * x ^ 2) ∂gaussianReal 0 1 = -s2 := by
    rw [integral_neg, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hexp_int : Integrable (fun x : ℝ ↦
      Real.exp (lam * (-(s2 * x ^ 2) - ∫ y, -(s2 * y ^ 2) ∂gaussianReal 0 1)))
      (gaussianReal 0 1) := by
    rw [hmean]
    refine Integrable.mono' (integrable_const (Real.exp (lam * s2))) (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h0 : 0 ≤ lam * s2 * x ^ 2 := by positivity
    linarith
  rw [centeredCGF_eq_ofReal_log hexp_int, hmean]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_eq : ∫ x : ℝ, Real.exp (lam * (-(s2 * x ^ 2) - -s2)) ∂gaussianReal 0 1 =
      Real.exp (lam * s2) * mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) (-(lam * s2)) := by
    have hfun : (fun x : ℝ ↦ Real.exp (lam * (-(s2 * x ^ 2) - -s2))) =
        fun x ↦ Real.exp (lam * s2) * Real.exp (-(lam * s2) * x ^ 2) :=
      funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [hfun, integral_const_mul]; rfl
  have hls : 0 ≤ lam * s2 := by positivity
  rw [hint_eq, TauCeti.Probability.mgf_sq_gaussianReal_one 0 (by linarith : -(lam * s2) < 2⁻¹)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    Real.exp_zero, mul_one]
  have hpos1 : 0 < 1 + 2 * (lam * s2) := by positivity
  rw [show 1 - 2 * -(lam * s2) = 1 + 2 * (lam * s2) by ring,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hpos1 _).ne',
    Real.log_exp, Real.log_rpow hpos1]
  have hle := sub_half_log_one_add_two_mul_le_sq hls
  calc lam * s2 + (-1 / 2 : ℝ) * Real.log (1 + 2 * (lam * s2))
      = lam * s2 - 2⁻¹ * Real.log (1 + 2 * (lam * s2)) := by ring
    _ ≤ (lam * s2) ^ 2 := hle
    _ = lam ^ 2 * s2 ^ 2 := by ring

/-- Individual mutual information generalization bound in Gaussian mean estimation via
`unconditionedDecoupling_neg` and `invFenchelConj_le_of_le_mul_sq`. -/
theorem bu_imi_bound_gaussianMean {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) :
    expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss ≤
        (invFenchelConj
          (centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i))
            (decoupledSampleLaw (gaussianReal μ v) (meanAlg n)))
          (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i)
            (jointSampleLaw (gaussianReal μ v) (meanAlg n)))).toReal ∧
      (invFenchelConj
        (centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i))
          (decoupledSampleLaw (gaussianReal μ v) (meanAlg n)))
        (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i)
          (jointSampleLaw (gaussianReal μ v) (meanAlg n)))).toReal ≤
        (v : ℝ) * Real.sqrt
          (2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
  let P := jointSampleLaw (gaussianReal μ v) (meanAlg n)
  let D := decoupledSampleLaw (gaussianReal μ v) (meanAlg n)
  let s2 : ℝ := ((n : ℝ) + 1) / n * v
  have h_inv_le : invFenchelConj (centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i)) D)
      (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i) P) ≤
      ENNReal.ofReal (Real.sqrt (2 * (2 * s2 ^ 2) *
        (2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1))))) := by
    refine invFenchelConj_le_of_le_mul_sq (by positivity) ?_
      (le_of_eq (mutualInfoRV_gaussianMean hn μ hv i)) fun lam hlam ↦ ?_
    · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hn1).mpr (by linarith)))
    · have hring : (2 * s2 ^ 2) * lam ^ 2 / 2 = lam ^ 2 * s2 ^ 2 := by ring
      rw [hring]
      exact centeredCGF_neg_sqLoss_gaussianMean_le μ v i hlam.le
  have hsqrt_eq : Real.sqrt (2 * (2 * s2 ^ 2) * (2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1)))) =
      (v : ℝ) * Real.sqrt
        (2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
    have hprod : 2 * (2 * s2 ^ 2) * (2⁻¹ * Real.log ((n : ℝ) / ((n : ℝ) - 1))) =
        (v : ℝ) ^ 2 * (2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 *
          Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
      dsimp only [s2]
      ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq v.coe_nonneg]
  have hfin : invFenchelConj (centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i)) D)
      (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i) P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_inv_le
  have h2 : (invFenchelConj (centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i)) D)
      (mutualInfoRV (fun p : (Fin n → ℝ) × ℝ ↦ p.2) (fun p ↦ p.1 i) P)).toReal ≤
      (v : ℝ) * Real.sqrt
        (2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
    rw [← hsqrt_eq]
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h_inv_le
  let fPair : (Fin n → ℝ) × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.1 i)
  have hfPair : Measurable fPair := by fun_prop
  have h_prod_eq : (P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2)).prod (P.map (fun p ↦ p.1 i)) =
      D.map fPair := by
    have hX : P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2) =
        meanAlg n ∘ₘ Measure.pi fun _ : Fin n ↦ gaussianReal μ v := by
      rw [← Measure.snd, snd_jointSampleLaw]
    have hY : P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.1 i) = gaussianReal μ v := by
      change P.map (Function.eval i ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, ← Measure.fst,
        fst_jointSampleLaw, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal μ v) i).map_eq]
    have hmp : MeasurePreserving fPair D
        ((meanAlg n ∘ₘ Measure.pi fun _ : Fin n ↦ gaussianReal μ v).prod (gaussianReal μ v)) := by
      dsimp only [D, fPair]
      rw [decoupledSampleLaw_def]
      exact Measure.measurePreserving_swap.comp
        ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal μ v) i).prod
          (MeasurePreserving.id _))
    rw [hX, hY]
    exact hmp.map_eq.symm
  have h_dec_int : Integrable (fun q : ℝ × ℝ ↦ sqLoss q.1 q.2)
      ((P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2)).prod (P.map (fun p ↦ p.1 i))) := by
    rw [h_prod_eq]
    exact (integrable_map_measure measurable_sqLoss.aestronglyMeasurable hfPair.aemeasurable).mpr
      (integrable_sqLoss_decoupledSampleLaw μ v i)
  have h_dec_val : ∫ q : ℝ × ℝ, sqLoss q.1 q.2 ∂
      ((P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2)).prod (P.map (fun p ↦ p.1 i))) =
      ∫ p, sqLoss p.2 (p.1 i) ∂D := by
    rw [h_prod_eq, integral_map (f := fun q : ℝ × ℝ ↦ sqLoss q.1 q.2)
      hfPair.aemeasurable measurable_sqLoss.aestronglyMeasurable]
  have h_cgf_eq : centeredCGF (Function.uncurry (fun w z ↦ -sqLoss w z))
      ((P.map (fun p : (Fin n → ℝ) × ℝ ↦ p.2)).prod (P.map (fun p ↦ p.1 i))) =
      centeredCGF (fun p ↦ -sqLoss p.2 (p.1 i)) D := by
    funext lam
    rw [h_prod_eq]
    exact (centeredCGF_map (X := fPair) (f := fun q : ℝ × ℝ ↦ -sqLoss q.1 q.2)
      hfPair.aemeasurable measurable_sqLoss.neg.aestronglyMeasurable lam).symm
  have h_ud := unconditionedDecoupling_neg (X := fun p : (Fin n → ℝ) × ℝ ↦ p.2)
    (Y := fun p ↦ p.1 i) (P := P) (f := sqLoss) (by fun_prop) (by fun_prop)
    measurable_sqLoss (integrable_sqLoss_jointSampleLaw μ v i) h_dec_int
  rw [h_dec_val, h_cgf_eq] at h_ud
  have : NeZero n := ⟨by omega⟩
  have hgen_eq : expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss =
      ∫ p, sqLoss p.2 (p.1 i) ∂D - ∫ p, sqLoss p.2 (p.1 i) ∂P := by
    rw [expectedGenError_gaussianMean, integral_sqLoss_decoupledSampleLaw,
      integral_sqLoss_jointSampleLaw]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
    ring
  rw [← hgen_eq] at h_ud
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).mp h_ud, h2⟩

/-- Asymptotic expansion of the individual mutual information generalization bound in Gaussian
mean estimation:
`v * √(2 * (n + 1)^2 / n^2 * log (n / (n - 1))) = v * √(2 / (n - 1)) + o(1 / √n)` as `n → ∞`. -/
theorem bu_imi_bound_gaussianMean_asymptotics (v : ℝ≥0) :
    (fun n : ℕ ↦ (v : ℝ) * Real.sqrt
        (2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))) -
      (v : ℝ) * Real.sqrt (2 / ((n : ℝ) - 1))) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hv : (v : ℝ) = 0
  · refine eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    simpa [hv] using mul_nonneg hc.le (norm_nonneg (1 / Real.sqrt n))
  have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.coe_nonneg (Ne.symm hv)
  have hcv_pos : 0 < c / (16 * (v : ℝ)) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hcv_pos
  refine eventually_atTop.mpr ⟨max 2 (N + 1), fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left 2 (N + 1)) hn
  have hnN : (N + 1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right 2 (N + 1)) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let a : ℝ := 2 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))
  let b : ℝ := 2 / ((n : ℝ) - 1)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ((n : ℝ) - 1)) :=
    Real.log_nonneg ((one_le_div hn1_pos).mpr (by linarith))
  have ha_nn : 0 ≤ a := by positivity
  have hb_pos : 0 < b := by positivity
  have hsqrt_b_ge : 1 / Real.sqrt n ≤ Real.sqrt b := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt ((div_le_div_iff₀ hn_pos hn1_pos).mpr (by linarith))
  have hden_pos : 0 < Real.sqrt a + Real.sqrt b := by positivity
  have hsqrt_diff : |Real.sqrt a - Real.sqrt b| = |a - b| / (Real.sqrt a + Real.sqrt b) := by
    have hmul : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      have : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_nn
      have : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb_pos.le
      linarith
    rw [eq_div_iff hden_pos.ne', ← abs_of_pos hden_pos, ← abs_mul, hmul]
  have hinv_le : ((n : ℝ) - 1)⁻¹ ≤ 2 / n := inv_sub_one_le_two_div hn2
  have hlog_eq : (n : ℝ) / ((n : ℝ) - 1) = 1 + ((n : ℝ) - 1)⁻¹ := by
    field_simp [hn1_pos.ne']; ring
  have hlog_sub : |Real.log ((n : ℝ) / ((n : ℝ) - 1)) - ((n : ℝ) - 1)⁻¹| ≤ 2 / n ^ 2 := by
    rw [hlog_eq]
    have h1 := log_one_add_sub_abs_le (show 0 ≤ ((n : ℝ) - 1)⁻¹ by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hinv_le 2
    have heq : (2 / (n : ℝ)) ^ 2 / 2 = 2 / (n : ℝ) ^ 2 := by ring
    linarith
  have hlog_le : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 2 / n := by
    rw [hlog_eq]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((n : ℝ) - 1)⁻¹), hinv_le]
  have hab_eq : a - b =
      2 * ((Real.log ((n : ℝ) / ((n : ℝ) - 1)) - ((n : ℝ) - 1)⁻¹) +
        ((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) * Real.log ((n : ℝ) / ((n : ℝ) - 1))) := by
    dsimp only [a, b]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hterm2 : ((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤
      6 / (n : ℝ) ^ 2 := by
    have h1 : (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 3 / (n : ℝ) :=
      (div_le_div_iff₀ (by positivity) hn_pos).mpr (by nlinarith)
    calc ((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) * Real.log ((n : ℝ) / ((n : ℝ) - 1))
        ≤ (3 / (n : ℝ)) * (2 / (n : ℝ)) := mul_le_mul h1 hlog_le hlog_nn (by positivity)
      _ = 6 / (n : ℝ) ^ 2 := by ring
  have hab_le : |a - b| ≤ 16 / (n : ℝ) ^ 2 := by
    rw [hab_eq, abs_mul, abs_of_pos two_pos]
    have htri := abs_add_le (Real.log ((n : ℝ) / ((n : ℝ) - 1)) - ((n : ℝ) - 1)⁻¹)
      (((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) * Real.log ((n : ℝ) / ((n : ℝ) - 1)))
    rw [abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 *
      Real.log ((n : ℝ) / ((n : ℝ) - 1)))] at htri
    calc 2 * |Real.log ((n : ℝ) / ((n : ℝ) - 1)) - ((n : ℝ) - 1)⁻¹ +
          (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 * Real.log ((n : ℝ) / ((n : ℝ) - 1))|
        ≤ 2 * (2 / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2) := by linarith
      _ = 16 / (n : ℝ) ^ 2 := by ring
  have hdiff_le : |Real.sqrt a - Real.sqrt b| ≤ (16 / (n : ℝ) ^ 2) / (1 / Real.sqrt n) := by
    rw [hsqrt_diff]
    exact div_le_div₀ (by positivity) hab_le (by positivity) (by linarith [Real.sqrt_nonneg a])
  have h16_eq : (v : ℝ) * ((16 / (n : ℝ) ^ 2) / (1 / Real.sqrt n)) =
      (16 * (v : ℝ) * (1 / n)) * (1 / Real.sqrt n) := by
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    calc (v : ℝ) * ((16 / (n : ℝ) ^ 2) / (1 / Real.sqrt n))
        = (16 * (v : ℝ)) * ((Real.sqrt n) ^ 2 / (n : ℝ) ^ 2) * (1 / Real.sqrt n) := by
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      _ = (16 * (v : ℝ) * (1 / n)) * (1 / Real.sqrt n) := by rw [hsq]; field_simp [hn_pos.ne']
  have hinv_c : 16 * (v : ℝ) * (1 / n) ≤ c := by
    have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < c / (16 * (v : ℝ)) := by simpa [one_div] using hN
    have hnN' : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right 2 (N + 1)) hn
    have hle := (one_div_le_one_div_of_le (by positivity) hnN').trans hN'.le
    calc 16 * (v : ℝ) * (1 / n) ≤ 16 * (v : ℝ) * (c / (16 * (v : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = c := by field_simp [hv_pos.ne']
  calc ‖(v : ℝ) * Real.sqrt a - (v : ℝ) * Real.sqrt b‖
      = (v : ℝ) * |Real.sqrt a - Real.sqrt b| := by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg v.coe_nonneg]
    _ ≤ (v : ℝ) * ((16 / (n : ℝ) ^ 2) / (1 / Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left hdiff_le v.coe_nonneg
    _ = (16 * (v : ℝ) * (1 / n)) * (1 / Real.sqrt n) := h16_eq
    _ ≤ c * (1 / Real.sqrt n) := mul_le_mul_of_nonneg_right hinv_c (by positivity)
    _ = c * ‖1 / Real.sqrt n‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end IMIAndBuBound

end Papers.arxiv_2012_09922
