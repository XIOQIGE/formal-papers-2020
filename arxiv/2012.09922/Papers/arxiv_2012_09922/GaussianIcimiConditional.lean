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

public import Papers.arxiv_2012_09922.GaussianMeanExample

import Papers.arxiv_2012_09922.GaussianMixedEntropy
import Papers.arxiv_2012_09922.UnifiedBounds

/-!
# Conditional Laws and Sample-Conditioned Mutual Information for Gaussian Mean Estimation

This module characterizes the regular conditional distributions of `(W, R_i)`, `W`, and the
decoupled signed loss difference given `Z_i^\pm` under `supersampleLaw (gaussianReal μ v)
(meanAlg n)`, and establishes the non-asymptotic sample-conditioned mutual information upper bound
used in Proposition `prop:ICIMI-Gaussian` (`arXiv:2012.09922v2`, lines 431–483).

## Main declarations

* **Conditional kernels and decoupled loss law**: `Papers.arxiv_2012_09922.icimiPairCondKernel`,
  `Papers.arxiv_2012_09922.icimiPairCondKernel_def`,
  `Papers.arxiv_2012_09922.icimiPairCondKernel_apply`,
  `Papers.arxiv_2012_09922.instIsMarkovKernelIcimiPairCondKernel`,
  `Papers.arxiv_2012_09922.icimiWCondKernel`, `Papers.arxiv_2012_09922.icimiWCondKernel_def`,
  `Papers.arxiv_2012_09922.icimiWCondKernel_apply`,
  `Papers.arxiv_2012_09922.instIsMarkovKernelIcimiWCondKernel`,
  `Papers.arxiv_2012_09922.icimiCondLossLaw`, `Papers.arxiv_2012_09922.icimiCondLossLaw_def`,
  `Papers.arxiv_2012_09922.instIsProbabilityMeasureIcimiCondLossLaw`.
* **Regular conditional distribution identifications**:
  `Papers.arxiv_2012_09922.condDistrib_pair_icimi_gaussianMean`,
  `Papers.arxiv_2012_09922.condDistrib_W_icimi_gaussianMean`,
  `Papers.arxiv_2012_09922.condDistrib_icimiCondLossLaw_ae`.
* **Sample-conditioned mutual information bound**:
  `Papers.arxiv_2012_09922.mutualInfo_icimiPairCondKernel_le`,
  `Papers.arxiv_2012_09922.sampleCondMutualInfo_icimi_gaussianMean_le`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  and  (lines 452–483, 766–770):
    `icimiPairCondKernel`, `icimiWCondKernel`, `icimiCondLossLaw`,
    `condDistrib_pair_icimi_gaussianMean`, `condDistrib_W_icimi_gaussianMean`,
    `condDistrib_icimiCondLossLaw_ae`, `mutualInfo_icimiPairCondKernel_le`,
    `sampleCondMutualInfo_icimi_gaussianMean_le`.

## Formalization Notes

* In `main.tex` (`arXiv:2012.09922v2`, Appendix line 767), the
  conditional distribution of `W̃` given `Z_i^\pm = (z_-, z_+)` is written as
  `N(z_±/n, (n-1)σ²/n²)` instead of `N((z_± + (n-1)μ)/n, (n-1)σ²/n²)`. Here
  `icimiPairCondKernel` and `icimiWCondKernel` record the exact `μ`-dependent conditional laws.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section ConditionalLaws

private lemma measurable_gaussianReal_prod_dirac {α : Type*} [MeasurableSpace α]
    {m : α → ℝ} (hm : Measurable m) (v : ℝ≥0) (b : Bool) :
    Measurable fun z : α ↦ (gaussianReal (m z) v).prod (Measure.dirac b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun z : α ↦ ((gaussianReal (m z) v).prod (Measure.dirac b)) s) =
      fun z ↦ (gaussianReal (m z) v) ((fun x : ℝ ↦ (x, b)) ⁻¹' s) := by
    ext z; rw [Measure.prod_apply_symm hs, lintegral_dirac]
  rw [h_eq]
  exact (Measure.measurable_coe (hs.preimage (measurable_id.prodMk measurable_const))).comp
    (measurable_gaussianReal.comp (hm.prodMk measurable_const))

/-- Regular conditional distribution kernel of `(W, R_i)` given `Z_i^\pm = (z_-, z_+)` under
`supersampleLaw (gaussianReal μ v) (meanAlg n)`: equal-weight mixture of
`gaussianReal ((z_+ + (n - 1) * μ) / n) v_rest × dirac true` and
`gaussianReal ((z_- + (n - 1) * μ) / n) v_rest × dirac false`. -/
noncomputable def icimiPairCondKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    Kernel (ℝ × ℝ) (ℝ × Bool) where
  toFun z :=
    (2⁻¹ : ℝ≥0∞) •
        (gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac true) +
      (2⁻¹ : ℝ≥0∞) •
        (gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac false)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm1 := measurable_gaussianReal_prod_dirac
      (m := fun z : ℝ × ℝ ↦ (z.2 + ((n : ℝ) - 1) * μ) / n) (by fun_prop)
      ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) true
    have hm2 := measurable_gaussianReal_prod_dirac
      (m := fun z : ℝ × ℝ ↦ (z.1 + ((n : ℝ) - 1) * μ) / n) (by fun_prop)
      ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) false
    exact ((Measure.measurable_coe hs).comp hm1 |>.const_mul _).add
      ((Measure.measurable_coe hs).comp hm2 |>.const_mul _)

/-- Definitional unfolding of `icimiPairCondKernel`. -/
theorem icimiPairCondKernel_def (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    icimiPairCondKernel n μ v z =
      (2⁻¹ : ℝ≥0∞) •
          (gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
            ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac true) +
        (2⁻¹ : ℝ≥0∞) •
          (gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
            ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac false) :=
  (rfl)

/-- Evaluation of `icimiPairCondKernel` at `z : ℝ × ℝ`. -/
@[simp]
theorem icimiPairCondKernel_apply (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    icimiPairCondKernel n μ v z =
      (2⁻¹ : ℝ≥0∞) •
          (gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
            ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac true) +
        (2⁻¹ : ℝ≥0∞) •
          (gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
            ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)).prod (Measure.dirac false) :=
  (rfl)

/-- `icimiPairCondKernel n μ v` is a Markov kernel. -/
instance instIsMarkovKernelIcimiPairCondKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (icimiPairCondKernel n μ v) where
  isProbabilityMeasure z := ⟨by simp [icimiPairCondKernel_apply, ENNReal.inv_two_add_inv_two]⟩

/-- Regular conditional distribution kernel of `W` given `Z_i^\pm = (z_-, z_+)` under
`supersampleLaw (gaussianReal μ v) (meanAlg n)`: equal-weight Gaussian mixture of
`gaussianReal ((z_- + (n - 1) * μ) / n) v_rest` and
`gaussianReal ((z_+ + (n - 1) * μ) / n) v_rest`. -/
noncomputable def icimiWCondKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Kernel (ℝ × ℝ) ℝ where
  toFun z :=
    (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
        ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) +
      (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
        ((((n : ℝ) - 1) / n ^ 2).toNNReal * v)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm1 := measurable_gaussianReal.comp
      (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ((z.1 + ((n : ℝ) - 1) * μ) / n,
        (((n : ℝ) - 1) / n ^ 2).toNNReal * v))
    have hm2 := measurable_gaussianReal.comp
      (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ((z.2 + ((n : ℝ) - 1) * μ) / n,
        (((n : ℝ) - 1) / n ^ 2).toNNReal * v))
    exact ((Measure.measurable_coe hs).comp hm1 |>.const_mul _).add
      ((Measure.measurable_coe hs).comp hm2 |>.const_mul _)

/-- Definitional unfolding of `icimiWCondKernel`. -/
theorem icimiWCondKernel_def (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    icimiWCondKernel n μ v z =
      (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) +
        (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) :=
  (rfl)

/-- Evaluation of `icimiWCondKernel` at `z : ℝ × ℝ`. -/
@[simp]
theorem icimiWCondKernel_apply (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    icimiWCondKernel n μ v z =
      (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.1 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) +
        (2⁻¹ : ℝ≥0∞) • gaussianReal ((z.2 + ((n : ℝ) - 1) * μ) / n)
          ((((n : ℝ) - 1) / n ^ 2).toNNReal * v) :=
  (rfl)

/-- `icimiWCondKernel n μ v` is a Markov kernel. -/
instance instIsMarkovKernelIcimiWCondKernel (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (icimiWCondKernel n μ v) where
  isProbabilityMeasure z := ⟨by simp [icimiWCondKernel_apply, ENNReal.inv_two_add_inv_two]⟩

/-- Conditional law of the decoupled signed loss difference
`rademacherSign R̃ * (sqLoss W̃ z_- - sqLoss W̃ z_+)` given `Z_i^\pm = z_±`. -/
noncomputable def icimiCondLossLaw (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) : Measure ℝ :=
  ((icimiWCondKernel n μ v z).prod uniformBoolMeasure).map
    (fun wr : ℝ × Bool ↦ rademacherSign wr.2 * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2))

/-- Definitional unfolding of `icimiCondLossLaw`. -/
theorem icimiCondLossLaw_def (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    icimiCondLossLaw n μ v z =
      ((icimiWCondKernel n μ v z).prod uniformBoolMeasure).map
        (fun wr : ℝ × Bool ↦ rademacherSign wr.2 * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2)) :=
  (rfl)

private lemma measurable_signedSqLossDiff (z : ℝ × ℝ) :
    Measurable fun wr : ℝ × Bool ↦
      rademacherSign wr.2 * (sqLoss wr.1 z.1 - sqLoss wr.1 z.2) :=
  (measurable_rademacherSign.comp measurable_snd).mul
    ((measurable_sqLoss.comp (measurable_fst.prodMk measurable_const)).sub
      (measurable_sqLoss.comp (measurable_fst.prodMk measurable_const)))

/-- `icimiCondLossLaw n μ v z` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureIcimiCondLossLaw (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    IsProbabilityMeasure (icimiCondLossLaw n μ v z) := by
  rw [icimiCondLossLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_signedSqLossDiff z).aemeasurable).mpr inferInstance

private lemma icimiPairCondKernel_map_fst (n : ℕ) (μ : ℝ) (v : ℝ≥0) (z : ℝ × ℝ) :
    (icimiPairCondKernel n μ v z).map Prod.fst = icimiWCondKernel n μ v z := by
  ext s hs
  have hpre : (Prod.fst : ℝ × Bool → ℝ) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨x, b⟩; simp
  rw [Measure.map_apply measurable_fst hs, icimiPairCondKernel_apply, icimiWCondKernel_apply,
    add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply, hpre,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one, add_comm]

private lemma map_pickPair_gaussianProd (μ : ℝ) (v : ℝ≥0) (b : Bool) :
    ((gaussianReal μ v).prod (gaussianReal μ v)).map (fun p : ℝ × ℝ ↦ pickPair p b) =
      gaussianReal μ v := by
  cases b
  · simp_rw [pickPair_false]; rw [← Measure.fst, Measure.fst_prod]
  · simp_rw [pickPair_true]; rw [← Measure.snd, Measure.snd_prod]

private lemma map_succ_rest_sum_gaussian {m : ℕ} (μ : ℝ) (v : ℝ≥0) (r' : Fin m → Bool) :
    (Measure.pi fun _ : Fin m ↦ (gaussianReal μ v).prod (gaussianReal μ v)).map
        (fun z' : Fin m → ℝ × ℝ ↦
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, pickPair (z' j) (r' j)) =
      gaussianReal ((((m + 1 : ℕ) : ℝ) - 1) / (m + 1 : ℕ) * μ)
        (((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) ^ 2).toNNReal * v) := by
  let ξ := gaussianReal μ v
  let sel : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun z' j ↦ pickPair (z' j) (r' j)
  have hsel : (Measure.pi fun _ : Fin m ↦ ξ.prod ξ).map sel = Measure.pi fun _ : Fin m ↦ ξ := by
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ ξ.prod ξ)
      (f := fun j (p : ℝ × ℝ) ↦ pickPair p (r' j)) (fun j ↦ by fun_prop)
    rw [show (fun x : Fin m → ℝ × ℝ ↦ fun j : Fin m ↦ pickPair (x j) (r' j)) = sel from rfl] at hpi
    rw [hpi]; congr 1; funext j; exact map_pickPair_gaussianProd μ v (r' j)
  have hlin : (fun z' : Fin m → ℝ × ℝ ↦
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, pickPair (z' j) (r' j)) =
      (fun x : Fin m → ℝ ↦ ∑ j : Fin m, ((m + 1 : ℕ) : ℝ)⁻¹ * x j) ∘ sel := by
    ext z'; simp only [Function.comp_apply, sel, Finset.mul_sum]
  rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop), hsel, map_linearCombo_pi_gaussianReal]
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hm1.ne']; ring
  · congr 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hm1.ne']; ring

private lemma measurePreserving_prodProdSwapMid {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun q : (A × B) × (C × D) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD)
  have h4 := measurePreserving_prodAssoc μC μB μD
  have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  convert h5.comp (((MeasurePreserving.id μA).prod (h4.comp (h3.comp h2))).comp h1) using 1
  ext q <;> rfl

private lemma condDistrib_pair_icimi_gaussianMean_succ {m : ℕ} (μ : ℝ) (v : ℝ≥0)
    (i : Fin (m + 1)) :
    condDistrib (fun p : ((Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → Bool)) × ℝ ↦ (p.2, p.1.2 i))
        (fun p ↦ p.1.1 i) (supersampleLaw (gaussianReal μ v) (meanAlg (m + 1))) =ᵐ[
          (supersampleLaw (gaussianReal μ v) (meanAlg (m + 1))).map (fun p ↦ p.1.1 i)]
      icimiPairCondKernel (m + 1) μ v := by
  let n := m + 1
  let ξ := gaussianReal μ v
  let P := supersampleLaw ξ (meanAlg n)
  let P₀ := supersampleBaseLaw ξ n
  let μZZ := ξ.prod ξ
  let μTable := Measure.pi fun _ : Fin n ↦ μZZ
  let μR := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let v_rest : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  let m_rest : ℝ := ((n : ℝ) - 1) / n * μ
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
  rw [map_supersample_zTable_eval]
  let S_rest : ((Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → Bool)) → ℝ := fun zr ↦
    (n : ℝ)⁻¹ * ∑ j : Fin m, pickPair (zr.1 (i.succAbove j)) (zr.2 (i.succAbove j))
  let eZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) i
  let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool) i
  let μZ' := Measure.pi fun _ : Fin m ↦ μZZ
  let μR' := Measure.pi fun _ : Fin m ↦ uniformBoolMeasure
  let splitBase : ((Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → Bool)) → ((ℝ × ℝ) × Bool) × ℝ :=
    fun zr ↦ ((zr.1 i, zr.2 i), S_rest zr)
  let restSum : (Fin m → ℝ × ℝ) × (Fin m → Bool) → ℝ :=
    fun q ↦ (n : ℝ)⁻¹ * ∑ j : Fin m, pickPair (q.1 j) (q.2 j)
  have hrestSum_meas : Measurable restSum := by dsimp only [restSum]; fun_prop
  have hrestSum_map : (μZ'.prod μR').map restSum = gaussianReal m_rest v_rest := by
    ext A hA
    rw [Measure.map_apply hrestSum_meas hA, ← lintegral_indicator_one (hA.preimage hrestSum_meas)]
    change (∫⁻ p, A.indicator 1 (restSum p) ∂(μZ'.prod μR')) = (gaussianReal m_rest v_rest) A
    rw [lintegral_prod_symm (fun p : (Fin m → ℝ × ℝ) × (Fin m → Bool) ↦ A.indicator 1 (restSum p))
        (((measurable_const.indicator hA).comp hrestSum_meas).aemeasurable)]
    have h_in : ∀ r' : Fin m → Bool,
        ∫⁻ z' : Fin m → ℝ × ℝ, A.indicator 1 (restSum (z', r')) ∂μZ' =
          (gaussianReal m_rest v_rest) A := fun r' ↦ by
      have hm_z : Measurable (fun z' : Fin m → ℝ × ℝ ↦ restSum (z', r')) :=
        hrestSum_meas.comp (measurable_id.prodMk measurable_const)
      rw [← map_succ_rest_sum_gaussian (m := m) μ v r', Measure.map_apply hm_z hA,
        ← lintegral_indicator_one (hA.preimage hm_z)]; rfl
    simp_rw [h_in, lintegral_const, measure_univ, mul_one]
  let swapMid :
      ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) × (Bool × (Fin m → Bool)) →
        ((ℝ × ℝ) × Bool) × ((Fin m → ℝ × ℝ) × (Fin m → Bool)) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswapMid_mp := measurePreserving_prodProdSwapMid μZZ μZ' uniformBoolMeasure μR'
  have hsplitBase_map : P₀.map splitBase = (μZZ.prod uniformBoolMeasure).prod
      (gaussianReal m_rest v_rest) := by
    have hcomp : splitBase = (Prod.map id restSum ∘ swapMid) ∘ (Prod.map eZ eR) := by
      ext zr <;> rfl
    have hprod_map :
        P₀.map (Prod.map eZ eR) = (μZZ.prod μZ').prod (uniformBoolMeasure.prod μR') := by
      rw [show P₀ = μTable.prod μR from supersampleBaseLaw_def ξ n,
        ← Measure.map_prod_map μTable μR eZ.measurable eR.measurable,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μZZ) i).map_eq,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ uniformBoolMeasure) i).map_eq]
    calc P₀.map splitBase
        = (P₀.map (Prod.map eZ eR)).map (Prod.map id restSum ∘ swapMid) := by
          rw [hcomp, ← Measure.map_map ((measurable_id.prodMap hrestSum_meas).comp
            hswapMid_mp.measurable) (eZ.measurable.prodMap eR.measurable)]
      _ = ((μZZ.prod uniformBoolMeasure).prod (μZ'.prod μR')).map (Prod.map id restSum) := by
          rw [hprod_map, ← Measure.map_map (measurable_id.prodMap hrestSum_meas)
            hswapMid_mp.measurable, hswapMid_mp.map_eq]
      _ = (μZZ.prod uniformBoolMeasure).prod (gaussianReal m_rest v_rest) := by
          rw [← Measure.map_prod_map _ _ measurable_id hrestSum_meas, Measure.map_id, hrestSum_map]
  let postMap : (((ℝ × ℝ) × Bool) × ℝ) → ((ℝ × ℝ) × (ℝ × Bool)) :=
    fun q ↦ (q.1.1, ((n : ℝ)⁻¹ * pickPair q.1.1 q.1.2 + q.2, q.1.2))
  have hpostMap_meas : Measurable postMap := by dsimp only [postMap]; fun_prop
  have hsplitBase_meas : Measurable splitBase := by dsimp only [splitBase, S_rest]; fun_prop
  have hP_map : P.map (fun p ↦ (p.1.1 i, (p.2, p.1.2 i))) =
      ((μZZ.prod uniformBoolMeasure).prod (gaussianReal m_rest v_rest)).map postMap := by
    have hP_comp : P = P₀.map (fun zr ↦ (zr, (n : ℝ)⁻¹ *
        ∑ k : Fin (m + 1), pickPair (zr.1 k) (zr.2 k))) := by
      ext s hs
      rw [show P = supersampleLaw ξ (meanAlg n) from rfl, supersampleLaw_def,
        Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
        ← lintegral_indicator_one (hs.preimage (by fun_prop))]
      refine lintegral_congr fun zr ↦ ?_
      rw [Kernel.comap_apply, meanAlg_apply,
        Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      simp_rw [trainSample_def]; rfl
    have hfun : (fun p : ((Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → Bool)) × ℝ ↦
          (p.1.1 i, (p.2, p.1.2 i))) ∘
        (fun zr : (Fin (m + 1) → ℝ × ℝ) × (Fin (m + 1) → Bool) ↦
          (zr, (n : ℝ)⁻¹ * ∑ k : Fin (m + 1), pickPair (zr.1 k) (zr.2 k))) =
        postMap ∘ splitBase := by
      refine funext fun zr ↦ Prod.ext rfl (Prod.ext ?_ rfl)
      simp only [Function.comp_apply, postMap, splitBase, S_rest]
      rw [Fin.sum_univ_succAbove (fun k ↦ pickPair (zr.1 k) (zr.2 k)) i, mul_add]
    rw [hP_comp, Measure.map_map (by fun_prop) (by fun_prop), hfun,
      ← Measure.map_map hpostMap_meas hsplitBase_meas, hsplitBase_map]
  rw [hP_map]
  ext s hs
  rw [Measure.map_apply hpostMap_meas hs, ← lintegral_indicator_one (hs.preimage hpostMap_meas),
    Measure.compProd_apply hs]
  have hm_post : Measurable (fun q : ((ℝ × ℝ) × Bool) × ℝ ↦
      s.indicator (1 : (ℝ × ℝ) × (ℝ × Bool) → ℝ≥0∞) (postMap q)) :=
    (measurable_indicator_const_iff 1).mpr (hs.preimage hpostMap_meas)
  change (∫⁻ q, s.indicator 1 (postMap q) ∂
      ((μZZ.prod uniformBoolMeasure).prod (gaussianReal m_rest v_rest))) = _
  rw [lintegral_prod _ hm_post.aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' hm_post).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_fintype, Fintype.sum_bool, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, icimiPairCondKernel_apply, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hbranch : ∀ (b : Bool) (z_sel : ℝ), pickPair z b = z_sel →
      (n : ℝ)⁻¹ * z_sel + m_rest = (z_sel + ((n : ℝ) - 1) * μ) / n →
      (∫⁻ r : ℝ, s.indicator 1 (z, ((n : ℝ)⁻¹ * pickPair z b + r, b))
          ∂gaussianReal m_rest v_rest) =
        ((gaussianReal ((z_sel + ((n : ℝ) - 1) * μ) / n) v_rest).prod
          (Measure.dirac b)) (Prod.mk z ⁻¹' s) := fun b z_sel hpick hmean ↦ by
    have hg : (gaussianReal m_rest v_rest).map (fun r ↦ (n : ℝ)⁻¹ * z_sel + r) =
        gaussianReal ((z_sel + ((n : ℝ) - 1) * μ) / n) v_rest := by
      rw [gaussianReal_map_const_add, add_comm, hmean]
    have hs_pre : MeasurableSet ((fun x : ℝ ↦ (x, b)) ⁻¹' (Prod.mk z ⁻¹' s)) :=
      (hs.preimage measurable_prodMk_left).preimage (measurable_id.prodMk measurable_const)
    rw [Measure.prod_apply_symm (hs.preimage measurable_prodMk_left), lintegral_dirac, ← hg,
      Measure.map_apply (measurable_const_add ((n : ℝ)⁻¹ * z_sel)) hs_pre,
      ← lintegral_indicator_one (hs_pre.preimage (measurable_const_add _)), hpick]
    rfl
  rw [hbranch true z.2 (pickPair_true z) (by simp only [m_rest]; field_simp [hn0]),
    hbranch false z.1 (pickPair_false z) (by simp only [m_rest]; field_simp [hn0]),
    mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_comm _ (2 : ℝ≥0∞)⁻¹]

/-- Regular conditional distribution of `(W, R_i)` given `Z_i^\pm` under
`supersampleLaw (gaussianReal μ v) (meanAlg n)` agrees almost everywhere with
`icimiPairCondKernel n μ v`. -/
theorem condDistrib_pair_icimi_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ (p.2, p.1.2 i))
        (fun p ↦ p.1.1 i) (supersampleLaw (gaussianReal μ v) (meanAlg n)) =ᵐ[
          (supersampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p ↦ p.1.1 i)]
      icimiPairCondKernel n μ v := by
  revert i; rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  intro i; exact condDistrib_pair_icimi_gaussianMean_succ μ v i

/-- Regular conditional distribution of `W` given `Z_i^\pm` under
`supersampleLaw (gaussianReal μ v) (meanAlg n)` agrees almost everywhere with
`icimiWCondKernel n μ v`. -/
theorem condDistrib_W_icimi_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.1 i) (supersampleLaw (gaussianReal μ v) (meanAlg n)) =ᵐ[
          (supersampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p ↦ p.1.1 i)]
      icimiWCondKernel n μ v := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  have hcomp := condDistrib_comp (μ := P)
    (X := fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1 i)
    (Y := fun p ↦ (p.2, p.1.2 i))
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).aemeasurable
    (measurable_snd.prodMk ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_fst))).aemeasurable measurable_fst
  filter_upwards [hcomp, condDistrib_pair_icimi_gaussianMean μ v i] with z hz1 hz2
  have h1 : condDistrib (fun p ↦ p.2) (fun p ↦ p.1.1 i) P z =
      (condDistrib (fun p ↦ (p.2, p.1.2 i)) (fun p ↦ p.1.1 i) P z).map Prod.fst := by
    rw [← Kernel.map_apply _ measurable_fst]
    simpa only [Function.comp_def] using hz1
  rw [h1, hz2, icimiPairCondKernel_map_fst]

/-- Almost everywhere in `Z_i^\pm`, the regular conditional distribution of the decoupled signed
loss difference `R̃_i (sqLoss W̃ Z_i^- - sqLoss W̃ Z_i^+)` under `condDecoupledLaw` equals
`icimiCondLossLaw n μ v z_±`. -/
theorem condDistrib_icimiCondLossLaw_ae {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    ∀ᵐ z ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p ↦ p.1.1 i)),
      condDistrib (fun q : (ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 q.1.1 - sqLoss q.2.1 q.1.2))
        Prod.fst
        (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)
          (supersampleLaw (gaussianReal μ v) (meanAlg n))) z =
        icimiCondLossLaw n μ v z := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  let f : ℝ → Bool → (ℝ × ℝ) → ℝ :=
    fun w r z ↦ rademacherSign r * (sqLoss w z.1 - sqLoss w z.2)
  have hf_meas : Measurable (fun p : ℝ × Bool × (ℝ × ℝ) ↦ f p.1 p.2.1 p.2.2) :=
    (measurable_rademacherSign.comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_sqLoss.comp (measurable_fst.prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).sub
        (measurable_sqLoss.comp (measurable_fst.prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hcd := condDistrib_comp_condDecoupledLaw_ae
    (X := fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
    (Y := fun p ↦ p.1.2 i) (U := fun p ↦ p.1.1 i) (P := P)
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).aemeasurable
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).aemeasurable
    (indepFun_supersample_rVec_eval_zTable_eval (gaussianReal μ v) (meanAlg n) i)
    (map_supersample_rVec_eval (gaussianReal μ v) (meanAlg n) i) hf_meas
  filter_upwards [hcd, condDistrib_W_icimi_gaussianMean μ v i] with z hz1 hz2
  rw [hz1, hz2, icimiCondLossLaw_def]

end ConditionalLaws

section SampleCondMutualInfoBound

private lemma mutualInfo_map_sub_left {m : ℝ} (ρ : Measure (ℝ × Bool)) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map (Prod.map (· - m) id)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ (by fun_prop) measurable_id) ?_
  have hback : (ρ.map (Prod.map (· - m) id)).map (Prod.map (· + m) id) = ρ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (Prod.map (· + m) (id : Bool → Bool) ∘ Prod.map (· - m) id) = id := by
      ext ⟨x, b⟩ <;> simp
    rw [hcomp, Measure.map_id]
  conv_lhs => rw [← hback]
  exact mutualInfo_map_prodMap_le _ (by fun_prop) measurable_id

/-- Pointwise mutual information upper bound on `icimiPairCondKernel`: for `2 ≤ n` and `v ≠ 0`,
`mutualInfo (icimiPairCondKernel n μ v z) ≤ ENNReal.ofReal ((z.1 - z.2) ^ 2 / (8 * v * (n - 1)))`.
-/
theorem mutualInfo_icimiPairCondKernel_le {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (z : ℝ × ℝ) :
    mutualInfo (icimiPairCondKernel n μ v z) ≤
      ENNReal.ofReal ((z.1 - z.2) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let v_rest : ℝ≥0 := (((n : ℝ) - 1) / n ^ 2).toNNReal * v
  have hv_rest_coe : (v_rest : ℝ) = ((n : ℝ) - 1) / n ^ 2 * v := by
    simp [v_rest, show 0 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 by positivity]
  have hv_rest_ne : v_rest ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_rest_coe]; positivity
  let m_avg : ℝ := ((z.1 + z.2) / 2 + ((n : ℝ) - 1) * μ) / n
  let ν : ℝ := (z.2 - z.1) / (2 * n)
  have hm1 : (z.2 + ((n : ℝ) - 1) * μ) / n - m_avg = ν := by
    dsimp only [m_avg, ν]; field_simp [hn0]; ring
  have hm2 : (z.1 + ((n : ℝ) - 1) * μ) / n - m_avg = -ν := by
    dsimp only [m_avg, ν]; field_simp [hn0]; ring
  have hmap : (icimiPairCondKernel n μ v z).map (Prod.map (· - m_avg) id) =
      mixedGaussianLaw ν v_rest := by
    ext s hs
    have hmeas : Measurable (Prod.map (· - m_avg) (id : Bool → Bool)) := by fun_prop
    rw [Measure.map_apply hmeas hs, icimiPairCondKernel_apply, mixedGaussianLaw_def,
      add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hterm : ∀ m₀ : ℝ, ∀ b : Bool,
        ((gaussianReal m₀ v_rest).prod (Measure.dirac b)) (Prod.map (· - m_avg) id ⁻¹' s) =
          ((gaussianReal (m₀ - m_avg) v_rest).prod (Measure.dirac b)) s := fun m₀ b ↦ by
      rw [← gaussianReal_map_sub_const m_avg, ← Measure.map_id (μ := Measure.dirac b),
        Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_apply hmeas hs,
        Measure.map_id]
    rw [hterm _ true, hterm _ false, hm1, hm2]
  rw [← mutualInfo_map_sub_left (m := m_avg), hmap]
  refine (mutualInfo_mixedGaussianLaw_le ν hv_rest_ne).trans_eq ?_
  congr 1; rw [hv_rest_coe]; dsimp only [ν]; field_simp [hn0, hn1_pos.ne', hv_pos.ne']; ring

/-- Almost-everywhere upper bound on the sample-conditioned mutual information
`sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1 i)` under
`supersampleLaw (gaussianReal μ v) (meanAlg n)`:
`I_{Z_i^\pm}(W; R_i) ≤ (Z_i^- - Z_i^+) ^ 2 / (8 * v * (n - 1))` a.e. -/
theorem sampleCondMutualInfo_icimi_gaussianMean_le {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (i : Fin n) :
    ∀ᵐ z ∂((supersampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p ↦ p.1.1 i)),
      sampleCondMutualInfo
          (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
          (fun p ↦ p.1.2 i)
          (fun p ↦ p.1.1 i)
          (supersampleLaw (gaussianReal μ v) (meanAlg n)) z ≤
        ENNReal.ofReal ((z.1 - z.2) ^ 2 / (8 * (v : ℝ) * ((n : ℝ) - 1))) := by
  have : NeZero n := ⟨by omega⟩
  filter_upwards [condDistrib_pair_icimi_gaussianMean μ v i] with z hz
  rw [sampleCondMutualInfo_def, hz]
  exact mutualInfo_icimiPairCondKernel_le hn μ hv z

end SampleCondMutualInfoBound

end Papers.arxiv_2012_09922
