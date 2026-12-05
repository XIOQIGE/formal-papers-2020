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

public import Papers.arxiv_2012_09922.GaussianMeanCmi
public import Papers.arxiv_2012_09922.GaussianMeanExample

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Papers.arxiv_2012_09922.UnifiedBounds

/-!
# Conditional Laws and Sample-Conditioned CGF Lower Bounds for CMI and CIMI

This module formalizes the supersample-conditioned laws, sample-conditioned mutual information,
and sample-conditioned cumulant generating function (CGF) and inverse Fenchel conjugate lower
bounds for the strengthened conditional mutual information (CMI) and conditional individual mutual
information (CIMI) bounds in Gaussian mean estimation ( in
`main.tex`, `arXiv:2012.09922v2`, lines 630–720).

## Main declarations

* **Supersample mean and loss differences**: `Papers.arxiv_2012_09922.supersampleMean`,
  `Papers.arxiv_2012_09922.supersampleMean_def`,
  `Papers.arxiv_2012_09922.measurable_supersampleMean`,
  `Papers.arxiv_2012_09922.supersampleMean_sub_const`, `Papers.arxiv_2012_09922.deltaMean`,
  `Papers.arxiv_2012_09922.deltaMean_def`, `Papers.arxiv_2012_09922.measurable_deltaMean`,
  `Papers.arxiv_2012_09922.sqLoss_sub_sqLoss_eq`, `Papers.arxiv_2012_09922.deltaMean_eq`,
  `Papers.arxiv_2012_09922.deltaMean_sub_const`, `Papers.arxiv_2012_09922.deltaMean_fin_one`.
* **Conditional expectations and mutual information**:
  `Papers.arxiv_2012_09922.integral_fst_gaussianMeanFullCondKernel`,
  `Papers.arxiv_2012_09922.integral_sqLoss_sub_gaussianMeanFullCondKernel`,
  `Papers.arxiv_2012_09922.condDistrib_W_gaussianMean_ae`,
  `Papers.arxiv_2012_09922.integral_condDistrib_W_gaussianMean_ae`,
  `Papers.arxiv_2012_09922.integral_sqLoss_sub_condDistrib_W_gaussianMean_ae`,
  `Papers.arxiv_2012_09922.cmi_sampleCondMutualInfo_ae_gaussianMean`.
* **Sample-conditioned CGF and inverse Fenchel conjugate lower bounds**:
  `Papers.arxiv_2012_09922.sampleCondCGF_decoupled_gaussianMean_ae`,
  `Papers.arxiv_2012_09922.sampleCondCGF_cimi_eq_joint_ae`,
  `Papers.arxiv_2012_09922.integral_rademacherSign_mul_prod_eq_zero`,
  `Papers.arxiv_2012_09922.sampleCondCGF_cmi_finOne_ae`,
  `Papers.arxiv_2012_09922.sampleCondCGF_cimi_finOne_ae`,
  `Papers.arxiv_2012_09922.invFenchelConj_cmi_finOne_ae`,
  `Papers.arxiv_2012_09922.invFenchelConj_cimi_finOne_ae`,
  `Papers.arxiv_2012_09922.sampleCondCGF_cmi_ge_ae`,
  `Papers.arxiv_2012_09922.invFenchelConj_cmi_ge_ae`,
  `Papers.arxiv_2012_09922.sampleCondCGF_cimi_ge_ae`,
  `Papers.arxiv_2012_09922.invFenchelConj_cimi_ge_ae`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 648):
    `Papers.arxiv_2012_09922.integral_fst_gaussianMeanFullCondKernel`,
    `Papers.arxiv_2012_09922.integral_condDistrib_W_gaussianMean_ae`.
  *  (line 668):
    `Papers.arxiv_2012_09922.integral_sqLoss_sub_gaussianMeanFullCondKernel`,
    `Papers.arxiv_2012_09922.integral_sqLoss_sub_condDistrib_W_gaussianMean_ae`.
  *  (`n = 1`, lines 631–640):
    `Papers.arxiv_2012_09922.sampleCondCGF_cmi_finOne_ae`,
    `Papers.arxiv_2012_09922.sampleCondCGF_cimi_finOne_ae`,
    `Papers.arxiv_2012_09922.invFenchelConj_cmi_finOne_ae`,
    `Papers.arxiv_2012_09922.invFenchelConj_cimi_finOne_ae`.
  * – (lines 675–681),
     (line 691), and lines 703–712:
    `Papers.arxiv_2012_09922.sampleCondCGF_cmi_ge_ae`,
    `Papers.arxiv_2012_09922.invFenchelConj_cmi_ge_ae`,
    `Papers.arxiv_2012_09922.sampleCondCGF_cimi_ge_ae`,
    `Papers.arxiv_2012_09922.invFenchelConj_cimi_ge_ae`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section SupersampleMeanAndDelta

/-- The overall sample mean `(2 * n)⁻¹ * ∑ j, ((zTable j).1 + (zTable j).2)` of the $2 \times n$
supersample table `zTable`. -/
noncomputable def supersampleMean {n : ℕ} (zTable : Fin n → ℝ × ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, ((zTable j).1 + (zTable j).2)

/-- Definitional unfolding of `supersampleMean`. -/
theorem supersampleMean_def {n : ℕ} (zTable : Fin n → ℝ × ℝ) :
    supersampleMean zTable = (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, ((zTable j).1 + (zTable j).2) :=
  (rfl)

/-- Measurability of `supersampleMean`. -/
@[fun_prop]
theorem measurable_supersampleMean {n : ℕ} : Measurable (supersampleMean (n := n)) := by
  change Measurable fun zTable : Fin n → ℝ × ℝ ↦
    (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, ((zTable j).1 + (zTable j).2)
  fun_prop

/-- Shifting every entry of a nonempty supersample table by `μ` shifts `supersampleMean` by `μ`. -/
theorem supersampleMean_sub_const {n : ℕ} [NeZero n] (zTable : Fin n → ℝ × ℝ) (μ : ℝ) :
    supersampleMean (fun j ↦ ((zTable j).1 - μ, (zTable j).2 - μ)) =
      supersampleMean zTable - μ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [supersampleMean_def]
  have hsum : ∑ j : Fin n, ((zTable j).1 - μ + ((zTable j).2 - μ)) =
      ∑ j : Fin n, ((zTable j).1 + (zTable j).2) - (n : ℝ) * (2 * μ) := by
    simp_rw [show ∀ j : Fin n, (zTable j).1 - μ + ((zTable j).2 - μ) =
        ((zTable j).1 + (zTable j).2) - 2 * μ from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]; field_simp [hn]

/-- The signed squared-loss difference `sqLoss (supersampleMean zTable) (zTable i).1 -
sqLoss (supersampleMean zTable) (zTable i).2` evaluated at the supersample table mean. -/
noncomputable def deltaMean {n : ℕ} (zTable : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  sqLoss (supersampleMean zTable) (zTable i).1 - sqLoss (supersampleMean zTable) (zTable i).2

/-- Definitional unfolding of `deltaMean`. -/
theorem deltaMean_def {n : ℕ} (zTable : Fin n → ℝ × ℝ) (i : Fin n) :
    deltaMean zTable i =
      sqLoss (supersampleMean zTable) (zTable i).1 -
        sqLoss (supersampleMean zTable) (zTable i).2 := (rfl)

/-- Measurability of `zTable ↦ deltaMean zTable i` for every coordinate `i`. -/
@[fun_prop]
theorem measurable_deltaMean {n : ℕ} (i : Fin n) :
    Measurable (fun zTable : Fin n → ℝ × ℝ ↦ deltaMean zTable i) := by
  change Measurable fun zTable : Fin n → ℝ × ℝ ↦
    sqLoss (supersampleMean zTable) (zTable i).1 - sqLoss (supersampleMean zTable) (zTable i).2
  exact (measurable_sqLoss.comp (measurable_supersampleMean.prodMk
      (measurable_fst.comp (measurable_pi_apply i)))).sub
    (measurable_sqLoss.comp (measurable_supersampleMean.prodMk
      (measurable_snd.comp (measurable_pi_apply i))))

/-- Affine-in-`w` identity for squared-loss differences:
`sqLoss w a - sqLoss w b = (a - b) * (a + b - 2 * w)`. -/
theorem sqLoss_sub_sqLoss_eq (w a b : ℝ) :
    sqLoss w a - sqLoss w b = (a - b) * (a + b - 2 * w) := by
  rw [sqLoss_def, sqLoss_def]; ring

/-- Product expansion of `deltaMean zTable i`. -/
theorem deltaMean_eq {n : ℕ} (zTable : Fin n → ℝ × ℝ) (i : Fin n) :
    deltaMean zTable i =
      ((zTable i).1 - (zTable i).2) *
        ((zTable i).1 + (zTable i).2 - 2 * supersampleMean zTable) :=
  sqLoss_sub_sqLoss_eq _ _ _

/-- Translation invariance of `deltaMean` under uniform shifts of a nonempty supersample table. -/
theorem deltaMean_sub_const {n : ℕ} [NeZero n] (zTable : Fin n → ℝ × ℝ) (μ : ℝ) (i : Fin n) :
    deltaMean (fun j ↦ ((zTable j).1 - μ, (zTable j).2 - μ)) i = deltaMean zTable i := by
  rw [deltaMean_eq, deltaMean_eq, supersampleMean_sub_const]; ring

/-- For sample size `n = 1`, `deltaMean zTable 0` vanishes identically. -/
theorem deltaMean_fin_one (zTable : Fin 1 → ℝ × ℝ) : deltaMean zTable 0 = 0 := by
  rw [deltaMean_eq, supersampleMean_def]; simp only [Nat.cast_one, mul_one, Fin.sum_univ_one]; ring

end SupersampleMeanAndDelta

section ConditionalExpectations

private lemma integral_pickPair_uniformBool (p : ℝ × ℝ) :
    ∫ b : Bool, pickPair p b ∂uniformBoolMeasure = 2⁻¹ * (p.1 + p.2) := by
  rw [integral_uniformBoolMeasure, pickPair_true, pickPair_false]; ring

private lemma integral_pi_uniformBool_eval {n : ℕ} (f : Bool → ℝ) (j : Fin n) :
    ∫ rVec : Fin n → Bool, f (rVec j) ∂(Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) =
      ∫ b : Bool, f b ∂uniformBoolMeasure := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) j
  rw [← integral_map (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmp.map_eq]

/-- Under `gaussianMeanFullCondKernel zTable`, the expectation of `W` equals
`supersampleMean zTable`. -/
theorem integral_fst_gaussianMeanFullCondKernel {n : ℕ} (zTable : Fin n → ℝ × ℝ) :
    ∫ p : ℝ × (Fin n → Bool), p.1 ∂(gaussianMeanFullCondKernel zTable) =
      supersampleMean zTable := by
  rw [gaussianMeanFullCondKernel_eq_map, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_pi_uniformBool_eval, integral_pickPair_uniformBool, ← Finset.mul_sum,
    supersampleMean_def]
  ring

/-- Under `gaussianMeanFullCondKernel zTable`, the expectation of
`sqLoss W (zTable i).1 - sqLoss W (zTable i).2` equals `deltaMean zTable i`. -/
theorem integral_sqLoss_sub_gaussianMeanFullCondKernel {n : ℕ} (zTable : Fin n → ℝ × ℝ)
    (i : Fin n) :
    ∫ p : ℝ × (Fin n → Bool), (sqLoss p.1 (zTable i).1 - sqLoss p.1 (zTable i).2)
        ∂(gaussianMeanFullCondKernel zTable) =
      deltaMean zTable i := by
  have hint_w : Integrable (fun p : ℝ × (Fin n → Bool) ↦ p.1)
      (gaussianMeanFullCondKernel zTable) := by
    rw [gaussianMeanFullCondKernel_eq_map]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr Integrable.of_finite
  rw [show (fun p : ℝ × (Fin n → Bool) ↦ sqLoss p.1 (zTable i).1 - sqLoss p.1 (zTable i).2) =
      fun p ↦ ((zTable i).1 - (zTable i).2) * ((zTable i).1 + (zTable i).2 - 2 * p.1)
      from funext fun p ↦ sqLoss_sub_sqLoss_eq p.1 _ _,
    integral_const_mul, integral_sub (integrable_const _) (hint_w.const_mul 2), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_fst_gaussianMeanFullCondKernel, deltaMean_eq]

/-- For `P.map Z`-almost every `zTable`, the regular conditional distribution of `W` given
`Z_{[n]}^± = zTable` under `supersampleLaw (gaussianReal μ v) (meanAlg n)` is the uniform
pushforward over `rVec : Fin n → Bool` of `(n : ℝ)⁻¹ * ∑ j, pickPair (zTable j) (rVec j)`. -/
theorem condDistrib_W_gaussianMean_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    ∀ᵐ zTable ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map fun p ↦ p.1.1),
      condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
          (fun p ↦ p.1.1) (supersampleLaw (gaussianReal μ v) (meanAlg n)) zTable =
        (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).map
          (fun rVec : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j)) := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  have hcomp := condDistrib_comp (μ := P) (X := fun p ↦ p.1.1) (Y := fun p ↦ (p.2, p.1.2))
    (by fun_prop) (by fun_prop) measurable_fst
  filter_upwards [hcomp, condDistrib_gaussianMean (n := n) μ v] with zTable hc hf
  change condDistrib (fun p ↦ p.2) (fun p ↦ p.1.1) P zTable = _
  rw [show (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2) =
      Prod.fst ∘ (fun p ↦ (p.2, p.1.2)) from rfl, hc, Kernel.map_apply _ measurable_fst, hf,
    gaussianMeanFullCondKernel_eq_map, Measure.map_map measurable_fst (by fun_prop)]
  rfl

/-- `P.map Z`-almost everywhere under `supersampleLaw (gaussianReal μ v) (meanAlg n)`, the
conditional expectation of `W` given `Z_{[n]}^± = zTable` is `supersampleMean zTable`. -/
theorem integral_condDistrib_W_gaussianMean_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    ∀ᵐ zTable ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map fun p ↦ p.1.1),
      ∫ w : ℝ, w ∂(condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
          (fun p ↦ p.1.1) (supersampleLaw (gaussianReal μ v) (meanAlg n)) zTable) =
        supersampleMean zTable := by
  filter_upwards [condDistrib_W_gaussianMean_ae (n := n) μ v] with zTable hcd
  rw [hcd, show (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).map
      (fun rVec : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j)) =
      (gaussianMeanFullCondKernel zTable).map Prod.fst by
        rw [gaussianMeanFullCondKernel_eq_map, Measure.map_map measurable_fst (by fun_prop)]; rfl,
    integral_map (f := fun w : ℝ ↦ w) measurable_fst.aemeasurable (by fun_prop)]
  exact integral_fst_gaussianMeanFullCondKernel zTable

/-- `P.map Z`-almost everywhere under `supersampleLaw (gaussianReal μ v) (meanAlg n)`, the
conditional expectation of `sqLoss W (zTable i).1 - sqLoss W (zTable i).2` given
`Z_{[n]}^± = zTable` is `deltaMean zTable i`. -/
theorem integral_sqLoss_sub_condDistrib_W_gaussianMean_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    ∀ᵐ zTable ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map fun p ↦ p.1.1),
      ∫ w : ℝ, (sqLoss w (zTable i).1 - sqLoss w (zTable i).2)
          ∂(condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
            (fun p ↦ p.1.1) (supersampleLaw (gaussianReal μ v) (meanAlg n)) zTable) =
        deltaMean zTable i := by
  filter_upwards [condDistrib_W_gaussianMean_ae (n := n) μ v] with zTable hcd
  rw [hcd, show (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).map
      (fun rVec : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j)) =
      (gaussianMeanFullCondKernel zTable).map Prod.fst by
        rw [gaussianMeanFullCondKernel_eq_map, Measure.map_map measurable_fst (by fun_prop)]; rfl,
    integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact integral_sqLoss_sub_gaussianMeanFullCondKernel zTable i

/-- Sample-conditioned mutual information `I_{Z_{[n]}^±}(W; R_{[n]}) = n * log 2` almost
everywhere under `P.map Z` for `[NeZero n]` and `v ≠ 0`. -/
theorem cmi_sampleCondMutualInfo_ae_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    ∀ᵐ zTable ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map fun p ↦ p.1.1),
      sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
          (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleLaw (gaussianReal μ v) (meanAlg n)) zTable =
        ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  let μZ := P.map fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1
  let f := sampleCondMutualInfo
    (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
  let c : ℝ := (n : ℝ) * Real.log 2
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)
  have hle : ∀ zTable, f zTable ≤ ENNReal.ofReal c := fun zTable ↦ by
    simpa [f, c, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Real.log_pow] using
      sampleCondMutualInfo_le_log_card
        (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2) (fun p ↦ p.1.2)
        (fun p ↦ p.1.1) P zTable
  have hfin : ∀ zTable, f zTable < ∞ := fun zTable ↦ (hle zTable).trans_lt ENNReal.ofReal_lt_top
  have htoReal_le : ∀ zTable, (f zTable).toReal ≤ c := fun zTable ↦
    ENNReal.toReal_le_of_le_ofReal hc_nn (hle zTable)
  have h_f_int : Integrable (fun zTable ↦ (f zTable).toReal) μZ :=
    Integrable.of_bound measurable_sampleCondMutualInfo.ennreal_toReal.aestronglyMeasurable c
      (ae_of_all _ fun zTable ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact htoReal_le _)
  have h_int_eq : ∫ zTable, (c - (f zTable).toReal) ∂μZ = 0 := by
    rw [integral_sub (integrable_const c) h_f_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_toReal measurable_sampleCondMutualInfo.aemeasurable (ae_of_all _ hfin)]
    change c - (∫⁻ zTable, f zTable ∂μZ).toReal = 0
    rw [← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (by fun_prop) (by fun_prop)
        (by fun_prop),
      cmi_condMutualInfoRV_gaussianMean μ hv, ENNReal.toReal_ofReal hc_nn, sub_self]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun zTable ↦ sub_nonneg.mpr (htoReal_le zTable))
    ((integrable_const c).sub h_f_int)).mp h_int_eq
  filter_upwards [hae0] with zTable hz
  have hz_eq : (f zTable).toReal = c := by have : c - (f zTable).toReal = 0 := hz; linarith
  change f zTable = ENNReal.ofReal c
  rw [← ENNReal.ofReal_toReal (hfin zTable).ne, hz_eq]

end ConditionalExpectations

section CGFAndInvFenchelLowerBounds

/-- Under the joint conditionally decoupled law of `(W, R_{[n]})` given `Z_{[n]}^±`, the
sample-conditioned CGF of `g(Z_{[n]}^±, (W̃, R̃_{[n]}))` equals almost everywhere the finite
uniform-Boolean centered CGF over `(rVec', rVec) ∈ (Fin n → Bool)²`. -/
theorem sampleCondCGF_decoupled_gaussianMean_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    {g : (Fin n → ℝ × ℝ) → ℝ × (Fin n → Bool) → ℝ}
    (hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦ g p.1 p.2)) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ,
      sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ g q.1 q.2)
          Prod.fst Q lam zTable =
        centeredCGF (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦
          g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rr'.1 j), rr'.2))
          (μR.prod μR) lam := by
  intro P Q μR
  have hcd := condDistrib_comp_condDecoupledLaw_ae
    (X := fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
    (Y := fun p ↦ p.1.2) (U := fun p ↦ p.1.1) (P := P) (by fun_prop) (by fun_prop)
    (indepFun_supersample_rVec_zTable (gaussianReal μ v) (meanAlg n))
    (map_supersample_rVec (gaussianReal μ v) (meanAlg n))
    (f := fun w rVec zTable ↦ g zTable (w, rVec)) (by fun_prop)
  filter_upwards [hcd, condDistrib_W_gaussianMean_ae (n := n) μ v] with zTable h1 h2 lam
  have hgz : Measurable (g zTable) := hg.comp (measurable_const.prodMk measurable_id)
  have hmap_prod : ((μR.map (fun rVec' : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j))).prod μR).map (g zTable) =
      (μR.prod μR).map (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦
        g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rr'.1 j), rr'.2)) := by
    have hmp := Measure.map_prod_map μR μR
      (f := fun rVec' : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j))
      (g := id) (by fun_prop) measurable_id
    rw [Measure.map_id] at hmp
    rw [hmp, Measure.map_map hgz (by fun_prop)]; rfl
  rw [sampleCondCGF_def, h1, h2, hmap_prod]
  rw [← centeredCGF_map (X := fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦
      g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rr'.1 j), rr'.2))
    (f := id) (hgz.comp (by fun_prop)).aemeasurable measurable_id.aestronglyMeasurable lam]; rfl

private lemma sampleCondCGF_cimi_Q_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n)
    {g : (Fin n → ℝ × ℝ) → ℝ × Bool → ℝ}
    (hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × Bool) ↦ g p.1 p.2)) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ,
      sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦ g q.1 q.2)
          Prod.fst Qi lam zTable =
        centeredCGF (fun rb : (Fin n → Bool) × Bool ↦
          g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rb.1 j), rb.2))
          (μR.prod uniformBoolMeasure) lam := by
  intro P Qi μR
  have hcd := condDistrib_comp_condDecoupledLaw_ae
    (X := fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
    (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1) (P := P) (by fun_prop) (by fun_prop)
    (indepFun_supersample_rVec_eval_zTable (gaussianReal μ v) (meanAlg n) i)
    (map_supersample_rVec_eval (gaussianReal μ v) (meanAlg n) i)
    (f := fun w b zTable ↦ g zTable (w, b)) (by fun_prop)
  filter_upwards [hcd, condDistrib_W_gaussianMean_ae (n := n) μ v] with zTable h1 h2 lam
  have hgz : Measurable (g zTable) := hg.comp (measurable_const.prodMk measurable_id)
  have hmap_prod : ((μR.map (fun rVec' : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j))).prod
        uniformBoolMeasure).map (g zTable) =
      (μR.prod uniformBoolMeasure).map (fun rb : (Fin n → Bool) × Bool ↦
        g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rb.1 j), rb.2)) := by
    have hmp := Measure.map_prod_map μR uniformBoolMeasure
      (f := fun rVec' : Fin n → Bool ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j))
      (g := id) (by fun_prop) measurable_id
    rw [Measure.map_id] at hmp
    rw [hmp, Measure.map_map hgz (by fun_prop)]; rfl
  rw [sampleCondCGF_def, h1, h2, hmap_prod]
  rw [← centeredCGF_map (X := fun rb : (Fin n → Bool) × Bool ↦
      g zTable ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rb.1 j), rb.2))
    (f := id) (hgz.comp (by fun_prop)).aemeasurable measurable_id.aestronglyMeasurable lam]; rfl

/-- The coordinatewise CIMI sample-conditioned CGF under `condDecoupledLaw W R_i Z_{[n]}^±` agrees
almost everywhere with the `i`-th coordinate CGF under the joint `condDecoupledLaw W R_{[n]}
Z_{[n]}^±`. -/
theorem sampleCondCGF_cimi_eq_joint_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    let Qi := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ,
      sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Qi lam zTable =
        sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
          rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable := by
  intro P Q Qi
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let g1 : (Fin n → ℝ × ℝ) → ℝ × Bool → ℝ := fun zTable wb ↦
    rademacherSign wb.2 * (sqLoss wb.1 (zTable i).1 - sqLoss wb.1 (zTable i).2)
  let g2 : (Fin n → ℝ × ℝ) → ℝ × (Fin n → Bool) → ℝ := fun zTable wr ↦
    rademacherSign (wr.2 i) * (sqLoss wr.1 (zTable i).1 - sqLoss wr.1 (zTable i).2)
  have hg1 : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × Bool) ↦ g1 p.1 p.2) := by fun_prop
  have hg2 : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦ g2 p.1 p.2) := by
    fun_prop
  have hmp : MeasurePreserving (Prod.map (id : (Fin n → Bool) → _) (Function.eval i))
      (μR.prod μR) (μR.prod uniformBoolMeasure) :=
    (MeasurePreserving.id μR).prod (measurePreserving_eval (fun _ ↦ uniformBoolMeasure) i)
  filter_upwards [sampleCondCGF_cimi_Q_ae μ v i (g := g1) hg1,
    sampleCondCGF_decoupled_gaussianMean_ae μ v (g := g2) hg2] with zTable h1 h2 lam
  rw [h1 lam, h2 lam]
  dsimp only [μR] at hmp
  rw [← hmp.map_eq,
    ← centeredCGF_map (by fun_prop) Measurable.of_discrete.aestronglyMeasurable]; rfl

/-- Under independent uniform Boolean vectors `(rr'.1, rr'.2)`, multiplying `f rr'.1` by the
Rademacher sign `rademacherSign (rr'.2 i)` has zero expectation. -/
theorem integral_rademacherSign_mul_prod_eq_zero {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    ∫ rr' : (Fin n → Bool) × (Fin n → Bool), rademacherSign (rr'.2 i) * f rr'.1
        ∂((Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).prod
          (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)) = 0 := by
  rw [show (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦ rademacherSign (rr'.2 i) * f rr'.1) =
      fun rr' ↦ f rr'.1 * rademacherSign (rr'.2 i) from funext fun _ ↦ mul_comm _ _,
    integral_prod_mul (f := f) (g := fun rVec : Fin n → Bool ↦ rademacherSign (rVec i)),
    integral_pi_uniformBool_eval, integral_rademacherSign_uniformBoolMeasure, mul_zero]

private lemma measurable_eTilde_coord {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦
      rademacherSign (p.2.2 i) * (sqLoss p.2.1 (p.1 i).1 - sqLoss p.2.1 (p.1 i).2)) :=
  (measurable_rademacherSign.comp
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).mul
    ((measurable_sqLoss.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))).sub
    (measurable_sqLoss.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))))

/-- Exact sample-conditioned CGF for CMI at `n = 1` (,
line 633): a.e. in `zTable`, `sampleCondCGF` at `lam` equals
`ENNReal.ofReal (Real.log (Real.cosh (((zTable 0).1 - (zTable 0).2) ^ 2 * lam)))`. -/
theorem sampleCondCGF_cmi_finOne_ae (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg 1)
    let Q := condDecoupledLaw (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ,
      sampleCondCGF (fun q : (Fin 1 → ℝ × ℝ) × ℝ × (Fin 1 → Bool) ↦
          (1 : ℝ)⁻¹ * ∑ i : Fin 1,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable =
        ENNReal.ofReal (Real.log (Real.cosh (((zTable 0).1 - (zTable 0).2) ^ 2 * lam))) := by
  intro P Q
  let g : (Fin 1 → ℝ × ℝ) → ℝ × (Fin 1 → Bool) → ℝ := fun zTable wr ↦
    (1 : ℝ)⁻¹ * ∑ i : Fin 1,
      rademacherSign (wr.2 i) * (sqLoss wr.1 (zTable i).1 - sqLoss wr.1 (zTable i).2)
  have hg : Measurable (fun p : (Fin 1 → ℝ × ℝ) × (ℝ × (Fin 1 → Bool)) ↦ g p.1 p.2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_eTilde_coord i).const_mul _
  filter_upwards [sampleCondCGF_decoupled_gaussianMean_ae (n := 1) μ v hg] with zTable hz lam
  rw [hz lam, centeredCGF_eq_ofReal_log Integrable.of_finite, Nat.cast_one]
  let μR : Measure (Fin 1 → Bool) := Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure
  have hmean : ∫ rr' : (Fin 1 → Bool) × (Fin 1 → Bool),
      g zTable ((1 : ℝ)⁻¹ * ∑ j : Fin 1, pickPair (zTable j) (rr'.1 j), rr'.2)
      ∂(μR.prod μR) = 0 := by
    simp only [g, inv_one, one_mul, Fin.sum_univ_one]
    exact integral_rademacherSign_mul_prod_eq_zero (fun rVec' : Fin 1 → Bool ↦
      sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).1 -
        sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).2) (0 : Fin 1)
  rw [hmean]; congr 2
  simp only [sub_zero, g, inv_one, one_mul, Fin.sum_univ_one]
  rw [integral_prod _ Integrable.of_finite]
  have hinner : ∀ rVec' : Fin 1 → Bool,
      ∫ rVec : Fin 1 → Bool, Real.exp (lam * (rademacherSign (rVec 0) *
          (sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).1 -
            sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).2))) ∂μR =
        Real.cosh (((zTable 0).1 - (zTable 0).2) ^ 2 * lam) := fun rVec' ↦ by
    rw [integral_pi_uniformBool_eval (fun b ↦ Real.exp (lam * (rademacherSign b *
        (sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).1 -
          sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).2)))) 0,
      integral_uniformBoolMeasure, rademacherSign_true, rademacherSign_false]
    cases rVec' 0
    · simp only [pickPair_false, sqLoss_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub, one_mul, mul_neg, neg_one_mul, neg_neg]
      rw [Real.cosh_eq, mul_comm (((zTable 0).1 - (zTable 0).2) ^ 2) lam, add_comm]
    · simp only [pickPair_true, sqLoss_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero, one_mul, neg_one_mul, mul_neg]
      rw [Real.cosh_eq, show (zTable 0).2 - (zTable 0).1 = -((zTable 0).1 - (zTable 0).2) by ring,
        neg_sq, mul_comm (((zTable 0).1 - (zTable 0).2) ^ 2) lam]
  dsimp only [μR] at hinner ⊢
  rw [show (fun rVec' : Fin 1 → Bool ↦ ∫ rVec : Fin 1 → Bool, Real.exp (lam *
      (rademacherSign (rVec 0) * (sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).1 -
        sqLoss (pickPair (zTable 0) (rVec' 0)) (zTable 0).2)))
      ∂(Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure)) =
      fun _ ↦ Real.cosh (((zTable 0).1 - (zTable 0).2) ^ 2 * lam) from funext hinner,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact sample-conditioned CGF for CIMI at `n = 1`: identical to `sampleCondCGF_cmi_finOne_ae`.
-/
theorem sampleCondCGF_cimi_finOne_ae (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg 1)
    let Q := condDecoupledLaw (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ,
      sampleCondCGF (fun q : (Fin 1 → ℝ × ℝ) × ℝ × (Fin 1 → Bool) ↦
          rademacherSign (q.2.2 0) * (sqLoss q.2.1 (q.1 0).1 - sqLoss q.2.1 (q.1 0).2))
          Prod.fst Q lam zTable =
        ENNReal.ofReal (Real.log (Real.cosh (((zTable 0).1 - (zTable 0).2) ^ 2 * lam))) := by
  intro P Q
  filter_upwards [sampleCondCGF_cmi_finOne_ae μ v] with zTable hz lam
  simpa only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] using hz lam

private lemma invFenchelConj_log_cosh_sq_ge (d : ℝ) :
    ENNReal.ofReal (2⁻¹ * d ^ 2) ≤
      invFenchelConj (fun lam ↦ ENNReal.ofReal (Real.log (Real.cosh (d ^ 2 * lam))))
        (ENNReal.ofReal (Real.log 2)) := by
  rw [invFenchelConj_def]; refine le_iInf₂ fun lam hlam ↦ ?_
  have hcosh_ge : Real.exp (d ^ 2 * lam) / 2 ≤ Real.cosh (d ^ 2 * lam) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(d ^ 2 * lam))]
  have hlog_ge : d ^ 2 * lam - Real.log 2 ≤ Real.log (Real.cosh (d ^ 2 * lam)) := by
    calc d ^ 2 * lam - Real.log 2 = Real.log (Real.exp (d ^ 2 * lam) / 2) := by
          rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
      _ ≤ Real.log (Real.cosh (d ^ 2 * lam)) := Real.log_le_log (by positivity) hcosh_ge
  have h1le_cosh : 1 ≤ Real.cosh (d ^ 2 * lam) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (d ^ 2 * lam), Real.add_one_le_exp (-(d ^ 2 * lam))]
  rw [← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg h1le_cosh),
    ← ENNReal.ofReal_div_of_pos hlam]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hlam).mpr (by nlinarith [sq_nonneg d]))

/-- Inverse Fenchel conjugate lower bound for CMI at `n = 1` when `v ≠ 0`
(, line 639). -/
theorem invFenchelConj_cmi_finOne_ae (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg 1)
    let Q := condDecoupledLaw (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      ENNReal.ofReal (2⁻¹ * ((zTable 0).1 - (zTable 0).2) ^ 2) ≤
        invFenchelConj (fun lam ↦ sampleCondCGF (fun q : (Fin 1 → ℝ × ℝ) × ℝ × (Fin 1 → Bool) ↦
            (1 : ℝ)⁻¹ * ∑ i : Fin 1,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam zTable)
          (sampleCondMutualInfo (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
            (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable) := by
  intro P Q
  filter_upwards [sampleCondCGF_cmi_finOne_ae μ v,
    cmi_sampleCondMutualInfo_ae_gaussianMean (n := 1) μ hv] with zTable hcgf hmi
  rw [show (fun lam ↦ sampleCondCGF _ Prod.fst Q lam zTable) = _ from funext hcgf, hmi,
    Nat.cast_one, one_mul]
  exact invFenchelConj_log_cosh_sq_ge ((zTable 0).1 - (zTable 0).2)

/-- Inverse Fenchel conjugate lower bound for CIMI at `n = 1` when `v ≠ 0`. -/
theorem invFenchelConj_cimi_finOne_ae (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg 1)
    let Q := condDecoupledLaw (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      ENNReal.ofReal (2⁻¹ * ((zTable 0).1 - (zTable 0).2) ^ 2) ≤
        invFenchelConj (fun lam ↦ sampleCondCGF (fun q : (Fin 1 → ℝ × ℝ) × ℝ × (Fin 1 → Bool) ↦
            rademacherSign (q.2.2 0) * (sqLoss q.2.1 (q.1 0).1 - sqLoss q.2.1 (q.1 0).2))
            Prod.fst Q lam zTable)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1) P zTable) := by
  intro P Q
  have hcimi : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      sampleCondMutualInfo (fun p : ((Fin 1 → ℝ × ℝ) × (Fin 1 → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2 0) (fun p ↦ p.1.1) P zTable = ENNReal.ofReal (Real.log 2) :=
    (ae_map_iff (by fun_prop)
      (measurableSet_eq_fun measurable_sampleCondMutualInfo measurable_const)).mpr
      (cimi_sampleCondMutualInfo_ae_gaussianMean μ hv 0)
  filter_upwards [sampleCondCGF_cimi_finOne_ae μ v, hcimi] with zTable hcgf hmi
  rw [show (fun lam ↦ sampleCondCGF _ Prod.fst Q lam zTable) = _ from funext hcgf, hmi]
  exact invFenchelConj_log_cosh_sq_ge ((zTable 0).1 - (zTable 0).2)

private lemma integral_pi_uniformBool_eq_avg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ rVec : Fin n → Bool, f rVec ∂(Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) =
      (2 ^ n : ℝ)⁻¹ * ∑ rVec : Fin n → Bool, f rVec := by
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ rVec : Fin n → Bool,
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).real {rVec} = (2 ^ n : ℝ)⁻¹ := fun rVec ↦ by
    rw [Measure.real_def, Measure.pi_singleton]
    simp [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.inv_pow, ENNReal.toReal_inv]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private lemma exp_integral_pi_uniformBool_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Real.exp (∫ rVec : Fin n → Bool, f rVec ∂(Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)) ≤
      ∫ rVec : Fin n → Bool, Real.exp (f rVec)
        ∂(Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) := by
  rw [integral_pi_uniformBool_eq_avg, integral_pi_uniformBool_eq_avg]
  have hw1 : ∑ _rVec : Fin n → Bool, (2 ^ n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using
    convexOn_exp.map_sum_le (p := f) (fun _ _ ↦ by positivity) hw1 (fun _ _ ↦ Set.mem_univ _)

private lemma integral_exp_rademacherSign_mul (c : ℝ) :
    ∫ b : Bool, Real.exp (c * rademacherSign b) ∂uniformBoolMeasure = Real.cosh c := by
  rw [integral_uniformBoolMeasure, rademacherSign_true, rademacherSign_false, Real.cosh_eq]
  simp only [mul_one, mul_neg]

private lemma log_integral_exp_rademacher_ge {n : ℕ} (zTable : Fin n → ℝ × ℝ) (c : Fin n → ℝ) :
    ∑ i : Fin n, min 1 (|c i * deltaMean zTable i| / 2) * (|c i * deltaMean zTable i| / 2) ≤
      Real.log (∫ rr' : (Fin n → Bool) × (Fin n → Bool),
        Real.exp (∑ i : Fin n, c i * (rademacherSign (rr'.2 i) *
          (sqLoss ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rr'.1 j)) (zTable i).1 -
            sqLoss ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rr'.1 j)) (zTable i).2)))
        ∂((Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).prod
          (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))) := by
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let wMean : (Fin n → Bool) → ℝ :=
    fun rVec' ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j)
  have h_delta_wMean : ∀ i : Fin n, ∫ rVec' : Fin n → Bool,
      (sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2) ∂μR =
      deltaMean zTable i := fun i ↦ by
    have hsq := integral_sqLoss_sub_gaussianMeanFullCondKernel zTable i
    rwa [gaussianMeanFullCondKernel_eq_map, integral_map (by fun_prop) (by fun_prop)] at hsq
  have hswap : ∫ rr' : (Fin n → Bool) × (Fin n → Bool), Real.exp (∑ i : Fin n, c i *
        (rademacherSign (rr'.2 i) * (sqLoss (wMean rr'.1) (zTable i).1 -
          sqLoss (wMean rr'.1) (zTable i).2))) ∂(μR.prod μR) =
      ∫ rVec : Fin n → Bool, (∫ rVec' : Fin n → Bool, Real.exp (∑ i : Fin n, c i *
        (rademacherSign (rVec i) * (sqLoss (wMean rVec') (zTable i).1 -
          sqLoss (wMean rVec') (zTable i).2))) ∂μR) ∂μR := by
    simpa using integral_prod_symm (μ := μR) (ν := μR)
      (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦ Real.exp (∑ i : Fin n, c i *
        (rademacherSign (rr'.2 i) * (sqLoss (wMean rr'.1) (zTable i).1 -
          sqLoss (wMean rr'.1) (zTable i).2)))) Integrable.of_finite
  have hjensen : ∀ rVec : Fin n → Bool,
      Real.exp (∑ i : Fin n, (c i * deltaMean zTable i) * rademacherSign (rVec i)) ≤
        ∫ rVec' : Fin n → Bool, Real.exp (∑ i : Fin n, c i * (rademacherSign (rVec i) *
          (sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2))) ∂μR :=
    fun rVec ↦ by
      have hexp_eq : ∑ i : Fin n, (c i * deltaMean zTable i) * rademacherSign (rVec i) =
          ∫ rVec' : Fin n → Bool, ∑ i : Fin n, c i * (rademacherSign (rVec i) *
            (sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2)) ∂μR := by
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (fun rVec' : Fin n → Bool ↦ c i * (rademacherSign (rVec i) *
              (sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2))) =
            fun rVec' ↦ (c i * rademacherSign (rVec i)) *
              (sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2)
            from funext fun _ ↦ by ring,
          integral_const_mul, h_delta_wMean i]; ring
      rw [hexp_eq]; exact exp_integral_pi_uniformBool_le _
  have houter : ∏ i : Fin n, Real.cosh (c i * deltaMean zTable i) ≤
      ∫ rr' : (Fin n → Bool) × (Fin n → Bool), Real.exp (∑ i : Fin n, c i *
        (rademacherSign (rr'.2 i) * (sqLoss (wMean rr'.1) (zTable i).1 -
          sqLoss (wMean rr'.1) (zTable i).2))) ∂(μR.prod μR) := by
    rw [hswap]
    refine le_trans ?_ (integral_mono Integrable.of_finite Integrable.of_finite hjensen)
    rw [show (fun rVec : Fin n → Bool ↦
          Real.exp (∑ i : Fin n, (c i * deltaMean zTable i) * rademacherSign (rVec i))) =
        fun rVec ↦ ∏ i : Fin n, Real.exp ((c i * deltaMean zTable i) * rademacherSign (rVec i))
        from funext fun rVec ↦ Real.exp_sum Finset.univ _]
    dsimp only [μR]
    rw [integral_fintype_prod_eq_prod
      (fun i b ↦ Real.exp ((c i * deltaMean zTable i) * rademacherSign b))]
    exact le_of_eq (Finset.prod_congr rfl fun i _ ↦
      (integral_exp_rademacherSign_mul (c i * deltaMean zTable i)).symm)
  calc ∑ i : Fin n, min 1 (|c i * deltaMean zTable i| / 2) * (|c i * deltaMean zTable i| / 2)
      ≤ ∑ i : Fin n, Real.log (Real.cosh (c i * deltaMean zTable i)) :=
        Finset.sum_le_sum fun i _ ↦ min_one_half_abs_mul_le_log_cosh _
    _ = Real.log (∏ i : Fin n, Real.cosh (c i * deltaMean zTable i)) :=
        (Real.log_prod fun i _ ↦ (Real.cosh_pos _).ne').symm
    _ ≤ Real.log _ := Real.log_le_log (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _) houter

private lemma sampleCondCGF_rademacher_ge_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0)
    (w : Fin n → ℝ)
    (hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦
      ∑ i : Fin n, w i * (rademacherSign (p.2.2 i) *
        (sqLoss p.2.1 (p.1 i).1 - sqLoss p.2.1 (p.1 i).2)))) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal (∑ i : Fin n,
          min 1 (|lam * w i * deltaMean zTable i| / 2) *
            (|lam * w i * deltaMean zTable i| / 2)) ≤
        sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
            ∑ i : Fin n, w i * (rademacherSign (q.2.2 i) *
              (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2)))
          Prod.fst Q lam zTable := by
  intro P Q
  let g : (Fin n → ℝ × ℝ) → ℝ × (Fin n → Bool) → ℝ := fun zTable wr ↦
    ∑ i : Fin n, w i * (rademacherSign (wr.2 i) *
      (sqLoss wr.1 (zTable i).1 - sqLoss wr.1 (zTable i).2))
  have hg' : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦ g p.1 p.2) := hg
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  filter_upwards [sampleCondCGF_decoupled_gaussianMean_ae (n := n) μ v hg'] with zTable hz lam _
  rw [hz lam, centeredCGF_eq_ofReal_log Integrable.of_finite]
  let wMean : (Fin n → Bool) → ℝ :=
    fun rVec' ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j)
  have hmean : ∫ rr' : (Fin n → Bool) × (Fin n → Bool), g zTable (wMean rr'.1, rr'.2)
      ∂(μR.prod μR) = 0 := by
    simp only [g]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦ w i * (rademacherSign (rr'.2 i) *
            (sqLoss (wMean rr'.1) (zTable i).1 - sqLoss (wMean rr'.1) (zTable i).2))) =
          fun rr' ↦ w i * (rademacherSign (rr'.2 i) *
            (sqLoss (wMean rr'.1) (zTable i).1 - sqLoss (wMean rr'.1) (zTable i).2)) from rfl,
        integral_const_mul, integral_rademacherSign_mul_prod_eq_zero
          (fun rVec' ↦ sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2) i,
        mul_zero]
  rw [hmean]
  have hge := log_integral_exp_rademacher_ge zTable (fun i ↦ lam * w i)
  rw [show (fun rr' : (Fin n → Bool) × (Fin n → Bool) ↦
        Real.exp (∑ i : Fin n, (lam * w i) * (rademacherSign (rr'.2 i) *
          (sqLoss (wMean rr'.1) (zTable i).1 - sqLoss (wMean rr'.1) (zTable i).2)))) =
      fun rr' ↦ Real.exp (lam * (g zTable (wMean rr'.1, rr'.2) - 0)) from funext fun rr' ↦ by
        simp only [g, sub_zero, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring] at hge
  exact ENNReal.ofReal_le_ofReal hge

/-- Sample-conditioned CGF lower bound for CMI (–,
lines 675–681): a.e. in `zTable`, for every `lam > 0`,
`∑ i, min 1 (lam * |deltaMean zTable i| / (2 * n)) * (lam * |deltaMean zTable i| / (2 * n))`
lower-bounds `sampleCondCGF`. -/
theorem sampleCondCGF_cmi_ge_ae {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal (∑ i : Fin n,
          min 1 (lam * |deltaMean zTable i| / (2 * n)) *
            (lam * |deltaMean zTable i| / (2 * n))) ≤
        sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable := by
  intro P Q
  have hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦
      ∑ i : Fin n, (n : ℝ)⁻¹ * (rademacherSign (p.2.2 i) *
        (sqLoss p.2.1 (p.1 i).1 - sqLoss p.2.1 (p.1 i).2))) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_eTilde_coord i).const_mul _
  filter_upwards [sampleCondCGF_rademacher_ge_ae (n := n) μ v (fun _ ↦ (n : ℝ)⁻¹) hg] with
    zTable hz lam hlam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  simpa only [Finset.mul_sum, abs_mul, abs_inv, abs_of_pos hlam, abs_of_pos hn_pos,
    show ∀ x : ℝ, lam * (n : ℝ)⁻¹ * |x| / 2 = lam * |x| / (2 * n) from fun _ ↦ by ring]
    using hz lam hlam

private lemma half_le_sqrt_log_two : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log 2) := by
  have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact Real.le_sqrt_of_sq_le (by linarith [(Real.lt_log_iff_exp_lt two_pos).mpr hexp_lt])

private lemma min_div_le_add_min_div {η a lam : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam) :
    min a (2 * Real.sqrt η * a) ≤ (η + min 1 (lam * a) * (lam * a)) / lam := by
  rw [le_div_iff₀ hlam]
  by_cases h1 : 1 ≤ lam * a
  · rw [min_eq_left h1, one_mul]
    calc min a (2 * Real.sqrt η * a) * lam
        ≤ a * lam := mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le
      _ ≤ η + lam * a := by linarith
  · rw [min_eq_right (lt_of_not_ge h1).le]
    have hsqrt_sq : (Real.sqrt η - lam * a) ^ 2 ≥ 0 := sq_nonneg _
    have hmul_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
    calc min a (2 * Real.sqrt η * a) * lam
        ≤ (2 * Real.sqrt η * a) * lam := mul_le_mul_of_nonneg_right (min_le_right _ _) hlam.le
      _ ≤ η + lam * a * (lam * a) := by nlinarith

private lemma invFenchelConj_sum_min_le {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ≥0∞} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hψ : ∀ lam > 0, ENNReal.ofReal (∑ i, min 1 (lam * a i) * (lam * a i)) ≤ ψ lam) :
    ENNReal.ofReal (∑ i, a i) ≤
      invFenchelConj ψ (ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.log 2)) := by
  rw [invFenchelConj_def]; refine le_iInf₂ fun lam hlam ↦ ?_
  have hsum_nn : 0 ≤ ∑ i, min 1 (lam * a i) * (lam * a i) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_min zero_le_one (mul_nonneg hlam.le (ha i))) (mul_nonneg hlam.le (ha i))
  have hstep1 :
      ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.log 2 +
            ∑ i, min 1 (lam * a i) * (lam * a i)) / ENNReal.ofReal lam ≤
        (ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.log 2) + ψ lam) / ENNReal.ofReal lam := by
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)) hsum_nn]
    gcongr; exact hψ lam hlam
  refine le_trans ?_ hstep1
  rw [← ENNReal.ofReal_div_of_pos hlam]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show (Fintype.card ι : ℝ) * Real.log 2 = ∑ _i : ι, Real.log 2 by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul],
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmin_eq : a i = min (a i) (2 * Real.sqrt (Real.log 2) * a i) := by
    refine (min_eq_left ?_).symm
    have hmul := mul_le_mul_of_nonneg_right half_le_sqrt_log_two (ha i); linarith
  conv_lhs => rw [hmin_eq]
  exact min_div_le_add_min_div (Real.log_nonneg one_le_two) hlam

/-- Inverse Fenchel conjugate lower bound for CMI when `v ≠ 0`
(, line 691): a.e. in `zTable`,
`∑ i, |deltaMean zTable i| / (2 * n)` lower-bounds `invFenchelConj`. -/
theorem invFenchelConj_cmi_ge_ae {n : ℕ} [NeZero n] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      ENNReal.ofReal (∑ i : Fin n, |deltaMean zTable i| / (2 * n)) ≤
        invFenchelConj (fun lam ↦ sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam zTable)
          (sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
            (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable) := by
  intro P Q
  filter_upwards [sampleCondCGF_cmi_ge_ae (n := n) μ v,
    cmi_sampleCondMutualInfo_ae_gaussianMean (n := n) μ hv] with zTable hcgf hmi
  rw [hmi]
  have hle := invFenchelConj_sum_min_le (ι := Fin n)
    (ψ := fun lam ↦ sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 -
        sqLoss q.2.1 (q.1 i).2)) Prod.fst Q lam zTable)
    (a := fun i ↦ |deltaMean zTable i| / (2 * n)) (fun _ ↦ by positivity) fun lam hlam ↦ by
      simpa only [show ∀ i : Fin n, lam * (|deltaMean zTable i| / (2 * n)) =
        lam * |deltaMean zTable i| / (2 * n) from fun _ ↦ by ring] using hcgf lam hlam
  simpa only [Fintype.card_fin] using hle

/-- Sample-conditioned CGF lower bound for CIMI (lines 703–705): a.e. in `zTable`, for every
`lam > 0`, `min 1 (lam * |deltaMean zTable i| / 2) * (lam * |deltaMean zTable i| / 2)`
lower-bounds `sampleCondCGF`. -/
theorem sampleCondCGF_cimi_ge_ae {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1), ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal (min 1 (lam * |deltaMean zTable i| / 2) *
          (lam * |deltaMean zTable i| / 2)) ≤
        sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable := by
  intro P Q
  have hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦
      ∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * (rademacherSign (p.2.2 j) *
        (sqLoss p.2.1 (p.1 j).1 - sqLoss p.2.1 (p.1 j).2))) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_eTilde_coord j).const_mul _
  filter_upwards [sampleCondCGF_rademacher_ge_ae (n := n) μ v
    (fun j ↦ if j = i then (1 : ℝ) else 0) hg] with zTable hz lam hlam
  have h1 := hz lam hlam
  have hfn : (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
      ∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * (rademacherSign (q.2.2 j) *
        (sqLoss q.2.1 (q.1 j).1 - sqLoss q.2.1 (q.1 j).2))) =
      fun q ↦ rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2) := by
    ext q; simp
  rw [hfn, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ i) h)] at h1
  simpa only [↓reduceIte, mul_one, abs_mul, abs_of_pos hlam] using h1

/-- Inverse Fenchel conjugate lower bound for CIMI when `v ≠ 0` (line 711): a.e. in `zTable`,
`2⁻¹ * |deltaMean zTable i|` lower-bounds `invFenchelConj`. -/
theorem invFenchelConj_cimi_ge_ae {n : ℕ} (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      ENNReal.ofReal (2⁻¹ * |deltaMean zTable i|) ≤
        invFenchelConj (fun lam ↦ sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam zTable)
          (sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
            (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable) := by
  intro P Q
  have hcimi : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable = ENNReal.ofReal (Real.log 2) :=
    (ae_map_iff (by fun_prop)
      (measurableSet_eq_fun measurable_sampleCondMutualInfo measurable_const)).mpr
      (cimi_sampleCondMutualInfo_ae_gaussianMean μ hv i)
  filter_upwards [sampleCondCGF_cimi_ge_ae (n := n) μ v i, hcimi] with zTable hcgf hmi
  rw [hmi]
  have hle := invFenchelConj_sum_min_le (ι := Fin 1)
    (ψ := fun lam ↦ sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
      rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
      Prod.fst Q lam zTable)
    (a := fun _ ↦ |deltaMean zTable i| / 2) (fun _ ↦ by positivity) fun lam hlam ↦ by
      simpa only [Fin.sum_univ_one, show lam * (|deltaMean zTable i| / 2) =
        lam * |deltaMean zTable i| / 2 by ring] using hcgf lam hlam
  simpa only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, one_mul,
    show 2⁻¹ * |deltaMean zTable i| = |deltaMean zTable i| / 2 by ring] using hle

end CGFAndInvFenchelLowerBounds

end Papers.arxiv_2012_09922
