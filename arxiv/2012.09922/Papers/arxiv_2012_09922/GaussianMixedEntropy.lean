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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mutual Information of a Symmetric Bimodal Gaussian Mixture

This module formalizes Lemma `lem:mixed-Gaussian` from Ruida Zhou,
Chao Tian, and Tie Liu, *Individually Conditional Individual Mutual Information Bound on
Generalization Error* (`arXiv:2012.09922v2`, lines 442–448 and Appendix lines 724–764), together
with a global upper bound and a disproof of the exponent typo in the appendix integral evaluation
at line 741.

Given a Rademacher selector $R \sim \mathrm{Unif}(\{\mathrm{false}, \mathrm{true}\})$ and a
symmetric bimodal Gaussian observation $V \mid (R = \mathrm{true}) \sim N(\nu, v)$,
$V \mid (R = \mathrm{false}) \sim N(-\nu, v)$, we define their joint law `mixedGaussianLaw ν v` on
`ℝ × Bool` and prove:
1. Marginal identifications and the global variational upper bound
   `mutualInfo (mixedGaussianLaw ν v) ≤ ENNReal.ofReal (ν ^ 2 / (2 * (v : ℝ)))` for `v ≠ 0` via the
   golden formula against `(gaussianReal 0 v).prod uniformBoolMeasure`.
2. Scale invariance `mutualInfo (mixedGaussianLaw ν v) = mutualInfo (mixedGaussianLaw (|ν| / √v) 1)`
   and the exact integral representation (`eqn:mixed-Gaussian`, line 727)
   `(mutualInfo (mixedGaussianLaw ν v)).toReal = α ^ 2 - I(α)` for `α = |ν| / √v`.
3. Exact evaluation of the Gaussian second-moment integral from line 741 as
   `2⁻¹ * (1 - α ^ 2) ^ (-3 / 2 : ℝ)` and an explicit disproof of the claimed `2⁻¹ / √(1 - α ^ 2)`
   at `α = 2⁻¹`.
4. The small-separation asymptotic expansion `I(V; R) = ν ^ 2 / (2 * v) + o(ν ^ 2 / v)` as `ν → 0`
   (and `= α ^ 2 / 2 + o(α ^ 2)` as `α → 0`).

## Main declarations

* **Joint law and marginals**: `Papers.arxiv_2012_09922.mixedGaussianLaw`,
  `Papers.arxiv_2012_09922.mixedGaussianLaw_def`,
  `Papers.arxiv_2012_09922.instIsProbabilityMeasureMixedGaussianLaw`,
  `Papers.arxiv_2012_09922.fst_mixedGaussianLaw`,
  `Papers.arxiv_2012_09922.snd_mixedGaussianLaw`.
* **Global upper bound and scale invariance**:
  `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_le`,
  `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_ne_top`,
  `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_eq_abs_div_sqrt`.
* **Exact integral identity and line-741 disproof**:
  `Papers.arxiv_2012_09922.toReal_mutualInfo_mixedGaussianLaw_eq`,
  `Papers.arxiv_2012_09922.mixedGaussian_line741_integral`,
  `Papers.arxiv_2012_09922.mixedGaussian_line741_disproof`.
* **Asymptotic expansions**:
  `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO_alpha`,
  `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 727):
    `Papers.arxiv_2012_09922.toReal_mutualInfo_mixedGaussianLaw_eq`.
  *  (lines 442–448, 724–764):
    `Papers.arxiv_2012_09922.mixedGaussianLaw`,
    `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_le`,
    `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO_alpha`,
    `Papers.arxiv_2012_09922.mutualInfo_mixedGaussianLaw_isLittleO`.
  * Line 741 exponent correction:
    `Papers.arxiv_2012_09922.mixedGaussian_line741_integral`,
    `Papers.arxiv_2012_09922.mixedGaussian_line741_disproof`.

## Formalization Notes

* `main.tex` (`arXiv:2012.09922v2`, Appendix line 741):
  the identity `(2π)⁻¹/² ∫₀^∞ t² exp(-t² (1 - α²) / 2) dt = 2⁻¹ (1 - α²)⁻¹/²` omits the factor
  `(1 - α²)⁻¹`; the true value is `2⁻¹ (1 - α²)⁻³/²` (`mixedGaussian_line741_integral`), which
  strictly exceeds `2⁻¹ / √(1 - α²)` at `α = 2⁻¹` (`mixedGaussian_line741_disproof`). The
  resulting `α → 0` asymptotic `I(V; R) = 2⁻¹ α² + o(α²)` remains valid because `(1 - α²)⁻³/² → 1`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_09922

section MixedGaussianLaw

/-- Symmetric bimodal Gaussian mixture joint law on `ℝ × Bool`: given `R ∼ uniformBoolMeasure`,
the real component `V` has conditional law `gaussianReal ν v` when `R = true` and
`gaussianReal (-ν) v` when `R = false`. -/
noncomputable def mixedGaussianLaw (ν : ℝ) (v : ℝ≥0) : Measure (ℝ × Bool) :=
  (2⁻¹ : ℝ≥0∞) • (gaussianReal ν v).prod (Measure.dirac true) +
    (2⁻¹ : ℝ≥0∞) • (gaussianReal (-ν) v).prod (Measure.dirac false)

/-- Definitional unfolding of `mixedGaussianLaw`. -/
theorem mixedGaussianLaw_def (ν : ℝ) (v : ℝ≥0) :
    mixedGaussianLaw ν v =
      (2⁻¹ : ℝ≥0∞) • (gaussianReal ν v).prod (Measure.dirac true) +
        (2⁻¹ : ℝ≥0∞) • (gaussianReal (-ν) v).prod (Measure.dirac false) :=
  (rfl)

/-- `mixedGaussianLaw ν v` is a probability measure on `ℝ × Bool`. -/
instance instIsProbabilityMeasureMixedGaussianLaw (ν : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (mixedGaussianLaw ν v) where
  measure_univ := by
    simp [mixedGaussianLaw_def, ENNReal.inv_two_add_inv_two]

/-- The first marginal of `mixedGaussianLaw ν v` is the equal-weight mixture of `gaussianReal ν v`
and `gaussianReal (-ν) v`. -/
theorem fst_mixedGaussianLaw (ν : ℝ) (v : ℝ≥0) :
    (mixedGaussianLaw ν v).fst =
      (2⁻¹ : ℝ≥0∞) • gaussianReal ν v + (2⁻¹ : ℝ≥0∞) • gaussianReal (-ν) v := by
  ext s hs
  have hpre : (Prod.fst : ℝ × Bool → ℝ) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨x, b⟩; simp
  rw [Measure.fst_apply hs, mixedGaussianLaw_def, add_apply, smul_apply, smul_apply,
    add_apply, smul_apply, smul_apply, hpre]
  simp [Measure.prod_prod]

/-- The second marginal of `mixedGaussianLaw ν v` is `uniformBoolMeasure`. -/
@[simp]
theorem snd_mixedGaussianLaw (ν : ℝ) (v : ℝ≥0) :
    (mixedGaussianLaw ν v).snd = uniformBoolMeasure := by
  ext s hs
  have hpre : (Prod.snd : ℝ × Bool → Bool) ⁻¹' s = Set.univ ×ˢ s := by ext ⟨x, b⟩; simp
  rw [Measure.snd_apply hs, mixedGaussianLaw_def, add_apply, smul_apply, smul_apply,
    uniformBoolMeasure_def, add_apply, smul_apply, smul_apply, hpre]
  simp [Measure.prod_prod, ENNReal.smul_def, add_comm]

private lemma prod_gaussianReal_uniformBoolMeasure (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).prod uniformBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • (gaussianReal m v).prod (Measure.dirac true) +
        (2⁻¹ : ℝ≥0∞) • (gaussianReal m v).prod (Measure.dirac false) := by
  ext s hs
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.prod_apply hs,
    Measure.prod_apply hs, Measure.prod_apply hs]
  have hdirac : ∀ b : Bool, ∀ x : ℝ,
      (Measure.dirac b) (Prod.mk x ⁻¹' s) = (Prod.mk x ⁻¹' s).indicator 1 b := fun b x ↦
    Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)
  simp_rw [hdirac]
  have hbool : ∀ x : ℝ,
      uniformBoolMeasure (Prod.mk x ⁻¹' s) =
        (2⁻¹ : ℝ≥0∞) * (Prod.mk x ⁻¹' s).indicator 1 true +
          (2⁻¹ : ℝ≥0∞) * (Prod.mk x ⁻¹' s).indicator 1 false := fun x ↦ by
    simp [uniformBoolMeasure_def, ENNReal.smul_def, hdirac, add_comm]
  simp_rw [hbool]
  have hm1 : Measurable (fun x : ℝ ↦ (Prod.mk x ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) true) :=
    (measurable_indicator_const_iff 1).mpr (hs.preimage (measurable_id.prodMk measurable_const))
  have hm2 : Measurable (fun x : ℝ ↦ (Prod.mk x ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) false) :=
    (measurable_indicator_const_iff 1).mpr (hs.preimage (measurable_id.prodMk measurable_const))
  rw [lintegral_add_left (f := fun x ↦ (2⁻¹ : ℝ≥0∞) * (Prod.mk x ⁻¹' s).indicator 1 true)
      (measurable_const.mul hm1),
    lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]

/-- **Global mutual-information upper bound** for `mixedGaussianLaw ν v`: for `v ≠ 0`,
`mutualInfo (mixedGaussianLaw ν v) ≤ ENNReal.ofReal (ν ^ 2 / (2 * (v : ℝ)))`. -/
theorem mutualInfo_mixedGaussianLaw_le (ν : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    mutualInfo (mixedGaussianLaw ν v) ≤ ENNReal.ofReal (ν ^ 2 / (2 * (v : ℝ))) := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hcoe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by simp
  have hle : klDiv (mixedGaussianLaw ν v) ((gaussianReal 0 v).prod uniformBoolMeasure) ≤
      (2⁻¹ : ℝ≥0) * klDiv ((gaussianReal ν v).prod (Measure.dirac true))
          ((gaussianReal 0 v).prod (Measure.dirac true)) +
        (2⁻¹ : ℝ≥0) * klDiv ((gaussianReal (-ν) v).prod (Measure.dirac false))
          ((gaussianReal 0 v).prod (Measure.dirac false)) := by
    rw [mixedGaussianLaw_def, prod_gaussianReal_uniformBoolMeasure]
    simp_rw [← hcoe, Measure.coe_nnreal_smul]
    exact klDiv_smul_add_smul_le_add hhalf
  have hgold : mutualInfo (mixedGaussianLaw ν v) ≤
      klDiv (mixedGaussianLaw ν v) ((gaussianReal 0 v).prod uniformBoolMeasure) := by
    rw [← snd_mixedGaussianLaw ν v, klDiv_prod_snd_eq_mutualInfo_add]
    exact le_self_add
  refine hgold.trans (hle.trans_eq ?_)
  simp only [Measure.klDiv_prod_left, measure_univ, one_mul,
    klDiv_gaussianReal_same_var _ 0 hv, sub_zero, neg_sq]
  rw [← add_mul, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    ENNReal.inv_two_add_inv_two, one_mul]

/-- The mutual information of `mixedGaussianLaw ν v` is finite for every `ν` and `v`. -/
theorem mutualInfo_mixedGaussianLaw_ne_top (ν : ℝ) (v : ℝ≥0) :
    mutualInfo (mixedGaussianLaw ν v) ≠ ∞ :=
  mutualInfo_ne_top_of_finite_right (mixedGaussianLaw ν v)

private lemma mutualInfo_mixedGaussianLaw_neg (ν : ℝ) (v : ℝ≥0) :
    mutualInfo (mixedGaussianLaw (-ν) v) = mutualInfo (mixedGaussianLaw ν v) := by
  have hmap : (mixedGaussianLaw ν v).map (Prod.map id Bool.not) = mixedGaussianLaw (-ν) v := by
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap Measurable.of_discrete) hs,
      mixedGaussianLaw_def, mixedGaussianLaw_def, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.prod_apply (hs.preimage (measurable_id.prodMap Measurable.of_discrete)),
      Measure.prod_apply (hs.preimage (measurable_id.prodMap Measurable.of_discrete)),
      Measure.prod_apply hs, Measure.prod_apply hs]
    have hpre1 : ∀ x : ℝ,
        (Measure.dirac true) (Prod.mk x ⁻¹' (Prod.map id Bool.not ⁻¹' s)) =
          (Measure.dirac false) (Prod.mk x ⁻¹' s) := fun x ↦ by
      have hm : MeasurableSet (Prod.mk x ⁻¹' (Prod.map id Bool.not ⁻¹' s)) :=
        (hs.preimage (measurable_id.prodMap Measurable.of_discrete)).preimage measurable_prodMk_left
      rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      rfl
    have hpre2 : ∀ x : ℝ,
        (Measure.dirac false) (Prod.mk x ⁻¹' (Prod.map id Bool.not ⁻¹' s)) =
          (Measure.dirac true) (Prod.mk x ⁻¹' s) := fun x ↦ by
      have hm : MeasurableSet (Prod.mk x ⁻¹' (Prod.map id Bool.not ⁻¹' s)) :=
        (hs.preimage (measurable_id.prodMap Measurable.of_discrete)).preimage measurable_prodMk_left
      rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      rfl
    simp_rw [hpre1, hpre2, neg_neg]
    rw [add_comm]
  refine le_antisymm ?_ ?_
  · rw [← hmap]
    exact mutualInfo_map_prodMap_le _ measurable_id Measurable.of_discrete
  · have hback : (mixedGaussianLaw (-ν) v).map (Prod.map id Bool.not) = mixedGaussianLaw ν v := by
      rw [← hmap, Measure.map_map (measurable_id.prodMap Measurable.of_discrete)
        (measurable_id.prodMap Measurable.of_discrete)]
      have hcomp : (Prod.map id Bool.not ∘ Prod.map id Bool.not : ℝ × Bool → ℝ × Bool) = id := by
        ext ⟨x, b⟩ <;> simp
      rw [hcomp, Measure.map_id]
    rw [← hback]
    exact mutualInfo_map_prodMap_le _ measurable_id Measurable.of_discrete

/-- Scale and sign invariance of the mixture mutual information: for `v ≠ 0`,
`mutualInfo (mixedGaussianLaw ν v) = mutualInfo (mixedGaussianLaw (|ν| / Real.sqrt v) 1)`. -/
theorem mutualInfo_mixedGaussianLaw_eq_abs_div_sqrt (ν : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    mutualInfo (mixedGaussianLaw ν v) =
      mutualInfo (mixedGaussianLaw (|ν| / Real.sqrt v) 1) := by
  have hsign : mutualInfo (mixedGaussianLaw ν v) = mutualInfo (mixedGaussianLaw |ν| v) := by
    rcases le_total 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_nonpos hν, mutualInfo_mixedGaussianLaw_neg]
  rw [hsign]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hvar : v / NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne',
      NNReal.coe_one]
  have hfwd : (mixedGaussianLaw |ν| v).map (Prod.map (· / Real.sqrt v) id) =
      mixedGaussianLaw (|ν| / Real.sqrt v) 1 := by
    ext s hs
    have hm : Measurable (Prod.map (· / Real.sqrt v) (id : Bool → Bool)) := by fun_prop
    rw [Measure.map_apply hm hs, mixedGaussianLaw_def, mixedGaussianLaw_def,
      add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hterm : ∀ m : ℝ, ∀ b : Bool,
        ((gaussianReal m v).prod (Measure.dirac b)) (Prod.map (· / Real.sqrt v) id ⁻¹' s) =
          ((gaussianReal (m / Real.sqrt v) 1).prod (Measure.dirac b)) s := fun m b ↦ by
      have hg : (gaussianReal m v).map (· / Real.sqrt v) = gaussianReal (m / Real.sqrt v) 1 := by
        rw [gaussianReal_map_div_const (Real.sqrt v), hvar]
      rw [← hg, ← Measure.map_id (μ := Measure.dirac b),
        Measure.map_prod_map (gaussianReal m v) (Measure.dirac b) (by fun_prop) measurable_id,
        Measure.map_apply hm hs, Measure.map_id]
    rw [hterm |ν| true, hterm (-|ν|) false, neg_div]
  have hbwd : (mixedGaussianLaw (|ν| / Real.sqrt v) 1).map (Prod.map (· * Real.sqrt v) id) =
      mixedGaussianLaw |ν| v := by
    rw [← hfwd, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (Prod.map (· * Real.sqrt v) (id : Bool → Bool) ∘ Prod.map (· / Real.sqrt v) id) =
        id := by
      ext ⟨x, b⟩
      · simp [div_mul_cancel₀ _ hsq_pos.ne']
      · rfl
    rw [hcomp, Measure.map_id]
  refine le_antisymm ?_ ?_
  · rw [← hbwd]
    exact mutualInfo_map_prodMap_le _ (by fun_prop) measurable_id
  · rw [← hfwd]
    exact mutualInfo_map_prodMap_le _ (by fun_prop) measurable_id

end MixedGaussianLaw

section ExactIntegralAndLine741

private lemma log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) := by
  refine Real.log_nonneg ?_
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma log_cosh_le_abs (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos x), Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

private lemma log_cosh_le_sq_div_two (x : ℝ) : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos x)]
  exact Real.cosh_le_exp_half_sq x

private noncomputable def mixedGaussianCondKernel (α : ℝ) : Kernel Bool ℝ :=
  ⟨fun b : Bool ↦ gaussianReal (if b then α else -α) 1, Measurable.of_discrete⟩

private instance instIsMarkovKernelMixedGaussianCondKernel (α : ℝ) :
    IsMarkovKernel (mixedGaussianCondKernel α) :=
  ⟨fun b ↦ by change IsProbabilityMeasure (gaussianReal (if b then α else -α) 1); infer_instance⟩

private lemma mixedGaussian_kl_to_std_joint (α : ℝ) :
    klDiv (mixedGaussianLaw α 1) ((gaussianReal 0 1).prod uniformBoolMeasure) =
      ENNReal.ofReal (α ^ 2 / 2) := by
  let e : (ℝ × Bool) ≃ᵐ (Bool × ℝ) := MeasurableEquiv.prodComm
  have hmap1 : (mixedGaussianLaw α 1).map e = uniformBoolMeasure ⊗ₘ mixedGaussianCondKernel α := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, mixedGaussianLaw_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.compProd_apply hs]
    have hprod_comm : ∀ m : ℝ, ∀ b : Bool,
        ((gaussianReal m 1).prod (Measure.dirac b)) (e ⁻¹' s) =
          (gaussianReal m 1) (Prod.mk b ⁻¹' s) := fun m b ↦ by
      rw [Measure.prod_apply_symm (hs.preimage e.measurable), lintegral_dirac]
      rfl
    rw [hprod_comm α true, hprod_comm (-α) false, lintegral_fintype, Fintype.sum_bool,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_comm _ (2 : ℝ≥0∞)⁻¹]
    rfl
  have hmap2 : ((gaussianReal 0 1).prod uniformBoolMeasure).map e =
      uniformBoolMeasure ⊗ₘ Kernel.const Bool (gaussianReal 0 1) := by
    rw [Measure.compProd_const]
    exact Measure.prod_swap
  have hkl_e : klDiv (mixedGaussianLaw α 1) ((gaussianReal 0 1).prod uniformBoolMeasure) =
      klDiv (uniformBoolMeasure ⊗ₘ mixedGaussianCondKernel α)
        (uniformBoolMeasure ⊗ₘ Kernel.const Bool (gaussianReal 0 1)) := by
    rw [← hmap1, ← hmap2]
    refine le_antisymm ?_ ?_
    · have h := klDiv_map_le ((mixedGaussianLaw α 1).map e)
          (((gaussianReal 0 1).prod uniformBoolMeasure).map e) e.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
    · exact klDiv_map_le _ _ e.measurable
  rw [hkl_e, TauCeti.klDiv_compProd_right, lintegral_fintype, Fintype.sum_bool,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hKt : klDiv (mixedGaussianCondKernel α true) ((Kernel.const Bool (gaussianReal 0 1)) true) =
      ENNReal.ofReal (α ^ 2 / 2) := by
    change klDiv (gaussianReal α 1) (gaussianReal 0 1) = ENNReal.ofReal (α ^ 2 / 2)
    rw [klDiv_gaussianReal_same_var _ 0 one_ne_zero, sub_zero, NNReal.coe_one, mul_one]
  have hKf : klDiv (mixedGaussianCondKernel α false)
      ((Kernel.const Bool (gaussianReal 0 1)) false) = ENNReal.ofReal (α ^ 2 / 2) := by
    change klDiv (gaussianReal (-α) 1) (gaussianReal 0 1) = ENNReal.ofReal (α ^ 2 / 2)
    rw [klDiv_gaussianReal_same_var _ 0 one_ne_zero, sub_zero, neg_sq, NNReal.coe_one, mul_one]
  rw [hKt, hKf, mul_comm _ 2⁻¹, ← mul_add, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma gaussianPDFReal_zero_one_mul_exp_cosh (α x : ℝ) :
    gaussianPDFReal 0 1 x * (Real.exp (-α ^ 2 / 2) * Real.cosh (α * x)) =
      2⁻¹ * gaussianPDFReal α 1 x + 2⁻¹ * gaussianPDFReal (-α) 1 x := by
  rw [gaussianPDFReal, gaussianPDFReal, gaussianPDFReal, Real.cosh_eq]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp1 : Real.exp (-(x ^ 2) / 2) * Real.exp (-(α ^ 2) / 2) * Real.exp (α * x) =
      Real.exp (-(x - α) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(x ^ 2) / 2) * Real.exp (-(α ^ 2) / 2) * Real.exp (-(α * x)) =
      Real.exp (-(x - -α) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hneg : -α ^ 2 / 2 = -(α ^ 2) / 2 := by ring
  rw [hneg]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
        (Real.exp (-(α ^ 2) / 2) * ((Real.exp (α * x) + Real.exp (-(α * x))) / 2))
      = 2⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(x ^ 2) / 2) * Real.exp (-(α ^ 2) / 2) * Real.exp (α * x) +
           Real.exp (-(x ^ 2) / 2) * Real.exp (-(α ^ 2) / 2) * Real.exp (-(α * x))) := by ring
    _ = 2⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - α) ^ 2 / 2)) +
        2⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - -α) ^ 2 / 2)) := by
          rw [hexp1, hexp2]; ring

private lemma fst_mixedGaussianLaw_one_eq_withDensity (α : ℝ) :
    (mixedGaussianLaw α 1).fst =
      (gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-α ^ 2 / 2) * Real.cosh (α * x))) := by
  let r : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-α ^ 2 / 2) * Real.cosh (α * x))
  have hr_meas : Measurable r := by fun_prop
  have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) :=
    (ENNReal.ofReal_inv_of_pos two_pos).trans (by simp)
  have hprod : (gaussianPDF 0 1 * r) =
      (fun x ↦ (2⁻¹ : ℝ≥0∞) * gaussianPDF α 1 x) +
        (fun x ↦ (2⁻¹ : ℝ≥0∞) * gaussianPDF (-α) 1 x) := by
    ext x
    change gaussianPDF 0 1 x * r x =
      (2⁻¹ : ℝ≥0∞) * gaussianPDF α 1 x + (2⁻¹ : ℝ≥0∞) * gaussianPDF (-α) 1 x
    rw [gaussianPDF, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_zero_one_mul_exp_cosh,
      ENNReal.ofReal_add (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hhalf]
  rw [fst_mixedGaussianLaw, gaussianReal_of_var_ne_zero α one_ne_zero,
    gaussianReal_of_var_ne_zero (-α) one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hr_meas, hprod,
    withDensity_add_left (f := fun x ↦ (2⁻¹ : ℝ≥0∞) * gaussianPDF α 1 x)
      ((measurable_gaussianPDF α 1).const_mul (2⁻¹ : ℝ≥0∞)) _]
  congr 1
  · exact (withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero)).symm
  · exact (withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero)).symm

private lemma integrable_log_cosh_mul_fst_mixedGaussianLaw (α : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log (Real.cosh (α * x))) ((mixedGaussianLaw α 1).fst) := by
  have h1 : Integrable (fun x : ℝ ↦ α ^ 2 / 2 + |α| * |x|) (gaussianReal α 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal α 1).const_mul _)
  have h2 : Integrable (fun x : ℝ ↦ α ^ 2 / 2 + |α| * |x|) (gaussianReal (-α) 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal (-α) 1).const_mul _)
  have hdom : Integrable (fun x : ℝ ↦ α ^ 2 / 2 + |α| * |x|) ((mixedGaussianLaw α 1).fst) := by
    rw [fst_mixedGaussianLaw]
    exact (h1.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
      (h2.smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (Real.cosh (α * x)))
      ((mixedGaussianLaw α 1).fst) :=
    (Real.measurable_log.comp
      (Real.continuous_cosh.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  refine Integrable.mono' hdom hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (log_cosh_nonneg (α * x))]
  have hle : Real.log (Real.cosh (α * x)) ≤ |α| * |x| := by
    simpa [abs_mul] using log_cosh_le_abs (α * x)
  linarith [sq_nonneg α]

private lemma toReal_klDiv_fst_mixedGaussianLaw (α : ℝ) :
    (klDiv ((mixedGaussianLaw α 1).fst) (gaussianReal 0 1)).toReal =
      -(α ^ 2 / 2) +
        2 / Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) := by
  let p := (mixedGaussianLaw α 1).fst
  let N₀ : Measure ℝ := gaussianReal 0 1
  let r : ℝ → ℝ := fun x ↦ Real.exp (-α ^ 2 / 2) * Real.cosh (α * x)
  have hp_eq : p = N₀.withDensity (fun x ↦ ENNReal.ofReal (r x)) :=
    fst_mixedGaussianLaw_one_eq_withDensity α
  have hac : p ≪ N₀ := by
    rw [hp_eq]
    exact withDensity_absolutelyContinuous _ _
  have hrn : p.rnDeriv N₀ =ᵐ[N₀] fun x ↦ ENNReal.ofReal (r x) := by
    rw [hp_eq]
    exact Measure.rnDeriv_withDensity N₀ (by fun_prop)
  have hllr : llr p N₀ =ᵐ[p] fun x ↦ -α ^ 2 / 2 + Real.log (Real.cosh (α * x)) := by
    filter_upwards [hac.ae_le hrn] with x hx
    have hr_pos : 0 < r x := mul_pos (Real.exp_pos _) (Real.cosh_pos _)
    rw [llr, hx, ENNReal.toReal_ofReal hr_pos.le,
      Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  have hint_log := integrable_log_cosh_mul_fst_mixedGaussianLaw α
  have hint_llr : Integrable (llr p N₀) p :=
    (integrable_congr hllr).mpr ((integrable_const _).add hint_log)
  have hkl_toReal :
      (klDiv p N₀).toReal = ∫ x, (-α ^ 2 / 2 + Real.log (Real.cosh (α * x))) ∂p := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr]
  have h_add : ∫ x, (-α ^ 2 / 2 + Real.log (Real.cosh (α * x))) ∂p =
      -(α ^ 2 / 2) + ∫ x, Real.log (Real.cosh (α * x)) ∂p := by
    rw [integral_add (integrable_const _) hint_log, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    ring
  have hp_vol :
      p = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x * r x)) := by
    rw [hp_eq, show N₀ = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  have hint_vol : ∫ x, Real.log (Real.cosh (α * x)) ∂p =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-α ^ 2 / 2) *
        ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) := by
    have hlt : ∀ x, ENNReal.ofReal (gaussianPDFReal 0 1 x * r x) < ∞ :=
      fun _ ↦ ENNReal.ofReal_lt_top
    rw [hp_vol, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ hlt),
      ← integral_const_mul]
    congr 1
    ext t
    have hnn : 0 ≤ gaussianPDFReal 0 1 t * r t :=
      mul_nonneg (gaussianPDFReal_nonneg 0 1 t)
        (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero, r]
    ring
  have heven :
      ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) =
        2 * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) := by
    let g : ℝ → ℝ :=
      fun t ↦ Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t))
    have hcomp : ∀ t : ℝ, g t = g |t| := fun t ↦ by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht]
        simp [g, mul_neg, Real.cosh_neg]
    calc ∫ t : ℝ, g t = ∫ t : ℝ, g |t| := integral_congr_ae (ae_of_all _ hcomp)
      _ = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := integral_comp_abs (f := g)
  rw [hkl_toReal, h_add, hint_vol, heven]
  ring

private lemma toReal_mutualInfo_mixedGaussianLaw_one_eq (α : ℝ) :
    (mutualInfo (mixedGaussianLaw α 1)).toReal =
      α ^ 2 -
        2 / Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) := by
  let ρ := mixedGaussianLaw α 1
  have hgold : klDiv ρ ((gaussianReal 0 1).prod uniformBoolMeasure) =
      mutualInfo ρ + klDiv ρ.fst (gaussianReal 0 1) := by
    rw [← snd_mixedGaussianLaw α 1]
    exact klDiv_prod_snd_eq_mutualInfo_add ρ (gaussianReal 0 1)
  rw [mixedGaussian_kl_to_std_joint α] at hgold
  have hmi_ne : mutualInfo ρ ≠ ∞ := mutualInfo_mixedGaussianLaw_ne_top α 1
  have hkl_ne : klDiv ρ.fst (gaussianReal 0 1) ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hgold
    exact ENNReal.ofReal_ne_top hgold
  have hreal := congrArg ENNReal.toReal hgold
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hmi_ne hkl_ne,
    toReal_klDiv_fst_mixedGaussianLaw α] at hreal
  linarith

/-- **Exact integral representation** of the mutual information (`eqn:mixed-Gaussian`, line 727):
for `v ≠ 0` and `α = |ν| / Real.sqrt v`,
`(mutualInfo (mixedGaussianLaw ν v)).toReal = α ^ 2 - I(α)` where
`I(α) = 2 / √(2π) * exp (-α^2 / 2) * ∫_{0}^∞ exp (-t^2 / 2) * cosh (α t) * log (cosh (α t)) dt`.
-/
theorem toReal_mutualInfo_mixedGaussianLaw_eq (ν : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (mutualInfo (mixedGaussianLaw ν v)).toReal =
      (|ν| / Real.sqrt v) ^ 2 -
        2 / Real.sqrt (2 * Real.pi) * Real.exp (-(|ν| / Real.sqrt v) ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (|ν| / Real.sqrt v * t) *
              Real.log (Real.cosh (|ν| / Real.sqrt v * t)) := by
  rw [mutualInfo_mixedGaussianLaw_eq_abs_div_sqrt ν hv]
  exact toReal_mutualInfo_mixedGaussianLaw_one_eq (|ν| / Real.sqrt v)

/-- **Exact second-moment Gaussian integral for line 741**: for `α ^ 2 < 1`,
`(√(2π))⁻¹ * ∫ t in Ioi 0, t ^ 2 * exp (-t ^ 2 * (1 - α ^ 2) / 2) = 2⁻¹ * (1 - α ^ 2) ^ (-3 / 2)`.
-/
theorem mixedGaussian_line741_integral {α : ℝ} (hα : α ^ 2 < 1) :
    (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2) =
      2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have h1a : 0 < 1 - α ^ 2 := sub_pos.mpr hα
  let b : ℝ := (1 - α ^ 2) / 2
  have hb : 0 < b := by positivity
  have hint_eq :
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (2 : ℝ) * Real.exp (-b * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_two]
    congr 2
    dsimp only [b]
    ring
  rw [hint_eq, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num : (-1 : ℝ) < 2) hb]
  have hgamma : Real.Gamma (((2 : ℝ) + 1) / 2) = 2⁻¹ * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    norm_num
  have hrpow : b ^ (-((2 : ℝ) + 1) / 2) =
      (2 : ℝ) * Real.sqrt 2 * (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have hinv : b⁻¹ = 2 * (1 - α ^ 2)⁻¹ := by
      dsimp only [b]
      rw [inv_div, div_eq_mul_inv]
    rw [show (-((2 : ℝ) + 1) / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hb.le, ← Real.inv_rpow hb.le, hinv,
      Real.mul_rpow zero_le_two (inv_nonneg.mpr h1a.le),
      Real.inv_rpow h1a.le, ← Real.rpow_neg h1a.le]
    congr 1
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hgamma, hrpow]
  have hsqrt_prod : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  rw [hsqrt_prod]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h2ne, hpne]

/-- **Disproof of line 741 exponent typo**: at `α = 2⁻¹`, the exact integral
`(√(2π))⁻¹ * ∫ t in Ioi 0, t ^ 2 * exp (-t ^ 2 * (1 - α ^ 2) / 2)` equals
`2⁻¹ * (1 - α ^ 2) ^ (-3 / 2 : ℝ)` and strictly exceeds `2⁻¹ / √(1 - α ^ 2)`. -/
theorem mixedGaussian_line741_disproof :
    let α : ℝ := 2⁻¹
    2⁻¹ / Real.sqrt (1 - α ^ 2) <
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2) := by
  intro α
  have hα : α ^ 2 < 1 := by norm_num [α]
  have h1a : 0 < 1 - α ^ 2 := sub_pos.mpr hα
  have h1a_lt : 1 - α ^ 2 < 1 := by norm_num [α]
  rw [mixedGaussian_line741_integral hα]
  have hsplit : (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) =
      (1 - α ^ 2)⁻¹ * (Real.sqrt (1 - α ^ 2))⁻¹ := by
    rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
      Real.rpow_add h1a, Real.rpow_neg_one, Real.rpow_neg h1a.le, ← Real.sqrt_eq_rpow]
  rw [hsplit, div_eq_mul_inv]
  have hgt1 : 1 < (1 - α ^ 2)⁻¹ := one_lt_inv_iff₀.mpr ⟨h1a, h1a_lt⟩
  have hpos : 0 < 2⁻¹ * (Real.sqrt (1 - α ^ 2))⁻¹ :=
    mul_pos (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr h1a))
  nlinarith

end ExactIntegralAndLine741

section Asymptotics

private lemma integrable_exp_neg_sq_mul_cosh_mul_sq (α : ℝ) (hα : α ^ 2 < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2)) (Set.Ioi 0) := by
  have hb : 0 < (1 - α ^ 2) / 2 := div_pos (sub_pos.mpr hα) zero_lt_two
  have hint := integrableOn_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_two]
  congr 2
  ring

private lemma mixedGaussian_alpha_diff_bound {α : ℝ} (hα : α ^ 2 < 1) :
    |(mutualInfo (mixedGaussianLaw α 1)).toReal - α ^ 2 / 2| ≤
      α ^ 2 * (2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) - 2⁻¹) := by
  have hup : (mutualInfo (mixedGaussianLaw α 1)).toReal ≤ α ^ 2 / 2 := by
    have h := mutualInfo_mixedGaussianLaw_le α one_ne_zero
    simpa only [NNReal.coe_one, mul_one] using
      ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hI_le :
      2 / Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) ≤
        α ^ 2 * (2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ))) := by
    have hexp_le : Real.exp (-α ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg α])
    have hint_le :
        ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t)) ≤
          ∫ t in Set.Ioi (0 : ℝ),
            2⁻¹ * α ^ 2 * (t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ ?_)
        ((integrable_exp_neg_sq_mul_cosh_mul_sq α hα).const_mul (2⁻¹ * α ^ 2)) ?_
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) (log_cosh_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have hc1 : Real.cosh (α * t) ≤ Real.exp ((α * t) ^ 2 / 2) :=
          Real.cosh_le_exp_half_sq (α * t)
        have hc2 : Real.log (Real.cosh (α * t)) ≤ (α * t) ^ 2 / 2 :=
          log_cosh_le_sq_div_two (α * t)
        have hexp_mul : Real.exp (-t ^ 2 / 2) * Real.exp ((α * t) ^ 2 / 2) =
            Real.exp (-t ^ 2 * (1 - α ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t))
            ≤ Real.exp (-t ^ 2 / 2) * Real.exp ((α * t) ^ 2 / 2) * ((α * t) ^ 2 / 2) := by
              gcongr
              · exact log_cosh_nonneg _
          _ = 2⁻¹ * α ^ 2 * (t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2)) := by
              rw [hexp_mul]; ring
    rw [integral_const_mul] at hint_le
    calc 2 / Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t ^ 2 / 2) * Real.cosh (α * t) * Real.log (Real.cosh (α * t))
        ≤ 2 / Real.sqrt (2 * Real.pi) * 1 *
            (2⁻¹ * α ^ 2 *
              ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hint_le
            (integral_nonneg fun t ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (Real.cosh_pos _).le) (log_cosh_nonneg _)) (by positivity)
      _ = α ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 * (1 - α ^ 2) / 2)) := by ring
      _ = α ^ 2 * (2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ))) := by
          rw [mixedGaussian_line741_integral hα]
  have hlo : α ^ 2 / 2 - α ^ 2 * (2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) - 2⁻¹) ≤
      (mutualInfo (mixedGaussianLaw α 1)).toReal := by
    have h_eq := toReal_mutualInfo_mixedGaussianLaw_one_eq α
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic expansion of the bimodal mixture mutual information in `α`**
(`lem:mixed-Gaussian`): `(mutualInfo (mixedGaussianLaw α 1)).toReal = α ^ 2 / 2 + o(α ^ 2)`
as `α → 0`. -/
theorem mutualInfo_mixedGaussianLaw_isLittleO_alpha :
    (fun α : ℝ ↦ (mutualInfo (mixedGaussianLaw α 1)).toReal - α ^ 2 / 2) =o[𝓝 0]
      (fun α : ℝ ↦ α ^ 2) := by
  let g : ℝ → ℝ := fun α ↦ 2⁻¹ * (1 - α ^ 2) ^ (-(3 / 2 : ℝ)) - 2⁻¹
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun α : ℝ ↦ 1 - α ^ 2) 0 := by fun_prop
    have hne : (1 : ℝ) - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (1 - (0 : ℝ) ^ 2) :=
      continuousAt_id.rpow_const (Or.inl hne)
    exact ((ContinuousAt.comp (g := fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ)))
      (f := fun α : ℝ ↦ 1 - α ^ 2) hrpow h1).const_mul 2⁻¹).sub continuousAt_const
  have hg0 : g 0 = 0 := by norm_num [g]
  have hlim : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using hg_cont.tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h_ev1 : ∀ᶠ α in 𝓝 (0 : ℝ), α ^ 2 < 1 :=
    (continuous_pow 2).continuousAt.tendsto.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1))
  have h_ev2 : ∀ᶠ α in 𝓝 (0 : ℝ), g α ≤ c :=
    (hlim.eventually (Iio_mem_nhds hc)).mono fun _ h ↦ h.le
  filter_upwards [h_ev1, h_ev2] with α hα1 hα2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α), mul_comm c (α ^ 2)]
  exact (mixedGaussian_alpha_diff_bound hα1).trans (mul_le_mul_of_nonneg_left hα2 (sq_nonneg α))

/-- **Asymptotic expansion of the bimodal mixture mutual information (`lem:mixed-Gaussian`)**:
for any `v ≠ 0`, `I(V; R) = ν ^ 2 / (2 * v) + o(ν ^ 2 / v)` as `ν → 0`. -/
theorem mutualInfo_mixedGaussianLaw_isLittleO {v : ℝ≥0} (hv : v ≠ 0) :
    (fun ν : ℝ ↦ (mutualInfo (mixedGaussianLaw ν v)).toReal - ν ^ 2 / (2 * (v : ℝ))) =o[𝓝 0]
      (fun ν : ℝ ↦ ν ^ 2 / (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcont : Tendsto (fun ν : ℝ ↦ |ν| / Real.sqrt v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.div_const (Real.sqrt v)).tendsto (0 : ℝ)
  have hcomp := mutualInfo_mixedGaussianLaw_isLittleO_alpha.comp_tendsto hcont
  refine hcomp.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun ν ↦ ?_)
  · dsimp only [Function.comp_apply]
    rw [mutualInfo_mixedGaussianLaw_eq_abs_div_sqrt ν hv, div_pow, sq_abs,
      Real.sq_sqrt hv_pos.le]
    ring_nf
  · dsimp only [Function.comp_apply]
    rw [div_pow, sq_abs, Real.sq_sqrt hv_pos.le]

end Asymptotics

end Papers.arxiv_2012_09922
