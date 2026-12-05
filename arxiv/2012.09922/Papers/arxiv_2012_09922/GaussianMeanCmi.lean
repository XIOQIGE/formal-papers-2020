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

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# CMI and CIMI Evaluations and Hyperbolic Log-Cosh Lower Bound

This module completes the motivating Gaussian mean-estimation evaluations
(,
lines 203–204) and establishes the elementary hyperbolic bound (,
lines 806–831) from Ruida Zhou, Chao Tian, and Tie Liu,
*Individually Conditional Individual Mutual Information Bound on Generalization Error*
(`arXiv:2012.09922v2`).

We prove:
1. Almost-everywhere injectivity of the training-set sample mean as a function of the Rademacher
   selectors `rVec : Fin n → Bool`, the explicit conditional kernel `gaussianMeanFullCondKernel`,
   and the exact evaluations `I(W; R_{[n]} | Z_{[n]}^±) = n * log 2`,
   `I_{Z_{[n]}^±}(W; R_i) = log 2` a.s., and `I(W; R_i | Z_{[n]}^±) = log 2`.
2. The lower bound `min 1 (|x| / 2) * (|x| / 2) ≤ log (cosh x)` for all `x : ℝ`.

## Main declarations

* **CMI and CIMI mutual information**:
  `Papers.arxiv_2012_09922.ae_injective_trainSample_mean`,
  `Papers.arxiv_2012_09922.gaussianMeanFullCondKernel`,
  `Papers.arxiv_2012_09922.gaussianMeanFullCondKernel_def`,
  `Papers.arxiv_2012_09922.gaussianMeanFullCondKernel_apply`,
  `Papers.arxiv_2012_09922.instIsMarkovKernelGaussianMeanFullCondKernel`,
  `Papers.arxiv_2012_09922.gaussianMeanFullCondKernel_eq_map`,
  `Papers.arxiv_2012_09922.condDistrib_gaussianMean`,
  `Papers.arxiv_2012_09922.cmi_condMutualInfoRV_gaussianMean`,
  `Papers.arxiv_2012_09922.cimi_sampleCondMutualInfo_ae_gaussianMean`,
  `Papers.arxiv_2012_09922.cimi_condMutualInfoRV_gaussianMean`.
* **Hyperbolic lower bound**: `Papers.arxiv_2012_09922.min_one_half_abs_mul_le_log_cosh`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (lines 203–204):
    `Papers.arxiv_2012_09922.ae_injective_trainSample_mean`,
    `Papers.arxiv_2012_09922.gaussianMeanFullCondKernel`,
    `Papers.arxiv_2012_09922.condDistrib_gaussianMean`,
    `Papers.arxiv_2012_09922.cmi_condMutualInfoRV_gaussianMean`,
    `Papers.arxiv_2012_09922.cimi_sampleCondMutualInfo_ae_gaussianMean`,
    `Papers.arxiv_2012_09922.cimi_condMutualInfoRV_gaussianMean`.
  *  (line 806):
    `Papers.arxiv_2012_09922.min_one_half_abs_mul_le_log_cosh`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section CMIAndCIMI

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma map_supersample_table_pi {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)).map
        (fun zTable (k : Fin n × Bool) ↦ pickPair (zTable k.1) k.2) =
      Measure.pi fun _ : Fin n × Bool ↦ gaussianReal μ v := by
  let e : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n × Bool → ℝ) :=
    { toFun := fun zTable k ↦ pickPair (zTable k.1) k.2
      invFun := fun y i ↦ (y (i, false), y (i, true))
      left_inv := fun zTable ↦ by ext i <;> simp [pickPair_def]
      right_inv := fun y ↦ by ext ⟨i, b⟩; cases b <;> simp [pickPair_def]
      measurable_toFun := by
        rw [measurable_pi_iff]
        intro ⟨i, b⟩
        exact measurable_pickPair.comp
          ((measurable_pi_apply i).prodMk (measurable_const : Measurable fun _ : Fin n → ℝ × ℝ ↦ b))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro i
        exact (measurable_pi_apply (i, false)).prodMk (measurable_pi_apply (i, true)) }
  change (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)).map e = _
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n ↦ s (i, false) ×ˢ s (i, true)) := by
    ext zTable
    constructor
    · intro h i _
      have h1 : pickPair (zTable i) false ∈ s (i, false) := h (i, false) (Set.mem_univ _)
      have h2 : pickPair (zTable i) true ∈ s (i, true) := h (i, true) (Set.mem_univ _)
      rw [pickPair_false] at h1
      rw [pickPair_true] at h2
      exact ⟨h1, h2⟩
    · intro h ⟨i, b⟩ _
      change pickPair (zTable i) b ∈ s (i, b)
      cases b
      · rw [pickPair_false]; exact (h i (Set.mem_univ _)).1
      · rw [pickPair_true]; exact (h i (Set.mem_univ _)).2
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_prod, Fintype.prod_bool, mul_comm]

/-- For `Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)`-almost every
supersample table `zTable`, the sample mean map `rVec ↦ n⁻¹ * ∑ i, pickPair (zTable i) (rVec i)` is
injective on `Fin n → Bool` when `n ≠ 0` and `v ≠ 0`. -/
theorem ae_injective_trainSample_mean {n : ℕ} [NeZero n] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ zTable ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)),
      Function.Injective (fun rVec : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i)) := by
  let μTable := Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)
  let f : (Fin n → ℝ × ℝ) → (Fin n → Bool) → ℝ :=
    fun zTable rVec ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i)
  have hnull_pair : ∀ (r₁ r₂ : Fin n → Bool), r₁ ≠ r₂ →
      μTable {zTable | f zTable r₁ = f zTable r₂} = 0 := by
    intro r₁ r₂ hne
    have hex : ∃ i₀ : Fin n, r₁ i₀ ≠ r₂ i₀ := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    let c : Fin n × Bool → ℝ := fun k ↦
      (if k.2 = r₁ k.1 then (n : ℝ)⁻¹ else 0) - (if k.2 = r₂ k.1 then (n : ℝ)⁻¹ else 0)
    let L : (Fin n × Bool → ℝ) → ℝ := fun y ↦ ∑ k : Fin n × Bool, c k * y k
    have hL_eq : ∀ zTable : Fin n → ℝ × ℝ,
        L (fun k ↦ pickPair (zTable k.1) k.2) = f zTable r₁ - f zTable r₂ := by
      intro zTable
      dsimp only [L, c, f]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Fintype.sum_prod_type]
      have hs1 : ∑ i : Fin n, ∑ b : Bool,
          (if b = r₁ i then (n : ℝ)⁻¹ * pickPair (zTable i) b else 0) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (r₁ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp
      have hs2 : ∑ i : Fin n, ∑ b : Bool,
          (if b = r₂ i then (n : ℝ)⁻¹ * pickPair (zTable i) b else 0) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (r₂ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp
      rw [hs1, hs2]
    have hc_ne : c (i₀, r₁ i₀) ≠ 0 := by
      dsimp only [c]
      simp [hi₀, Nat.cast_ne_zero.mpr (NeZero.ne n)]
    have hsum_sq_pos : 0 < ∑ k : Fin n × Bool, c k ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg (c k))
        ⟨(i₀, r₁ i₀), Finset.mem_univ _, sq_pos_of_ne_zero hc_ne⟩
    have hsub : {zTable | f zTable r₁ = f zTable r₂} ⊆
        (fun zTable (k : Fin n × Bool) ↦ pickPair (zTable k.1) k.2) ⁻¹' {y | L y = 0} := by
      intro zTable hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hL_eq]
      exact sub_eq_zero.mpr hz
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const),
      map_supersample_table_pi μ v]
    have hmapL : (Measure.pi fun _ : Fin n × Bool ↦ gaussianReal μ v).map L =
        gaussianReal (∑ k : Fin n × Bool, c k * μ)
          ((∑ k : Fin n × Bool, c k ^ 2).toNNReal * v) := by
      let e : (Fin n × Bool) ≃ Fin (Fintype.card (Fin n × Bool)) := Fintype.equivFin _
      let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card (Fin n × Bool)) ↦ ℝ) e
      have hmp : MeasurePreserving φ
          (Measure.pi fun _ : Fin n × Bool ↦ gaussianReal μ v)
          (Measure.pi fun _ : Fin (Fintype.card (Fin n × Bool)) ↦ gaussianReal μ v) :=
        measurePreserving_piCongrLeft (fun _ ↦ gaussianReal μ v) e
      have hLe : L = (fun w : Fin (Fintype.card (Fin n × Bool)) → ℝ ↦
          ∑ j, c (e.symm j) * w j) ∘ φ := by
        ext y
        simp only [Function.comp_apply, L, φ, MeasurableEquiv.coe_piCongrLeft,
          Equiv.piCongrLeft_apply, eqRec_eq_cast, cast_eq]
        exact (Equiv.sum_comp e.symm fun k ↦ c k * y k).symm
      rw [hLe, ← Measure.map_map (by fun_prop) φ.measurable, hmp.map_eq,
        map_linearCombo_pi_gaussianReal]
      congr 1
      · exact Equiv.sum_comp e.symm fun k ↦ c k * μ
      · congr 1
        exact congrArg Real.toNNReal (Equiv.sum_comp e.symm fun k ↦ c k ^ 2)
    have hv'_ne : (∑ k : Fin n × Bool, c k ^ 2).toNNReal * v ≠ 0 := by
      rw [← NNReal.coe_ne_zero, NNReal.coe_mul, Real.coe_toNNReal _ hsum_sq_pos.le]
      exact mul_ne_zero hsum_sq_pos.ne' (NNReal.coe_ne_zero.mpr hv)
    rw [show {x | L x = 0} = L ⁻¹' {(0 : ℝ)} from rfl,
      ← Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ)), hmapL]
    have := nullSingletonClass_gaussianReal (μ := ∑ k, c k * μ) hv'_ne
    exact measure_singleton (0 : ℝ)
  have h_all : ∀ᵐ zTable ∂μTable,
      ∀ p : (Fin n → Bool) × (Fin n → Bool), p.1 ≠ p.2 → f zTable p.1 ≠ f zTable p.2 := by
    rw [ae_all_iff]
    intro ⟨r₁, r₂⟩
    by_cases h : r₁ = r₂
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h hne
    · filter_upwards [compl_mem_ae_iff.mpr (hnull_pair r₁ r₂ h)] with zTable hz _
      exact hz
  filter_upwards [h_all] with zTable hz r₁ r₂ hreq
  by_contra hne
  exact hz (r₁, r₂) hne hreq

/-- Explicit regular conditional probability kernel of `(W, R_{[n]})` given `Z_{[n]}^± = zTable`
under `supersampleLaw (gaussianReal μ v) (meanAlg n)`: uniform mixture over `rVec : Fin n → Bool`
of point masses at `(n⁻¹ * ∑ i, pickPair (zTable i) (rVec i), rVec)`. -/
noncomputable def gaussianMeanFullCondKernel {n : ℕ} :
    Kernel (Fin n → ℝ × ℝ) (ℝ × (Fin n → Bool)) where
  toFun zTable :=
    (2 ^ n : ℝ≥0∞)⁻¹ • ∑ rVec : Fin n → Bool,
      Measure.dirac ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hsum : (fun zTable : Fin n → ℝ × ℝ ↦
        ((2 ^ n : ℝ≥0∞)⁻¹ • ∑ rVec : Fin n → Bool,
          Measure.dirac ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)) s) =
        fun zTable ↦ (2 ^ n : ℝ≥0∞)⁻¹ * ∑ rVec : Fin n → Bool,
          s.indicator 1 ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec) := by
      ext zTable
      rw [smul_apply, smul_eq_mul, measure_finset_sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun rVec _ ↦ ?_
      rw [Measure.dirac_apply' _ hs]
    rw [hsum]
    refine Measurable.const_mul (Finset.measurable_sum _ fun rVec _ ↦ ?_) _
    have hmap : Measurable (fun zTable : Fin n → ℝ × ℝ ↦
        ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)) := by fun_prop
    exact measurable_one.indicator (hs.preimage hmap)

/-- Definitional unfolding of `gaussianMeanFullCondKernel`. -/
theorem gaussianMeanFullCondKernel_def {n : ℕ} (zTable : Fin n → ℝ × ℝ) :
    gaussianMeanFullCondKernel zTable =
      (2 ^ n : ℝ≥0∞)⁻¹ • ∑ rVec : Fin n → Bool,
        Measure.dirac ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec) :=
  (rfl)

/-- Evaluation of `gaussianMeanFullCondKernel` at a supersample table `zTable`. -/
@[simp]
theorem gaussianMeanFullCondKernel_apply {n : ℕ} (zTable : Fin n → ℝ × ℝ) :
    gaussianMeanFullCondKernel zTable =
      (2 ^ n : ℝ≥0∞)⁻¹ • ∑ rVec : Fin n → Bool,
        Measure.dirac ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec) :=
  (rfl)

/-- `gaussianMeanFullCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianMeanFullCondKernel {n : ℕ} :
    IsMarkovKernel (gaussianMeanFullCondKernel (n := n)) where
  isProbabilityMeasure zTable := ⟨by
    rw [gaussianMeanFullCondKernel_apply, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (ENNReal.pow_ne_zero two_ne_zero n)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

private lemma pi_uniformBool_singleton {n : ℕ} (rVec : Fin n → Bool) :
    (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) {rVec} = (2 ^ n : ℝ≥0∞)⁻¹ := by
  have hpi : ({rVec} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {rVec i} := by
    ext x; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  simp only [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow]

/-- `gaussianMeanFullCondKernel zTable` equals the pushforward of the uniform Rademacher measure
along `rVec ↦ (n⁻¹ * ∑ i, pickPair (zTable i) (rVec i), rVec)`. -/
theorem gaussianMeanFullCondKernel_eq_map {n : ℕ} (zTable : Fin n → ℝ × ℝ) :
    gaussianMeanFullCondKernel zTable =
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).map
        (fun rVec : Fin n → Bool ↦
          ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)) := by
  ext s hs
  rw [gaussianMeanFullCondKernel_apply, smul_apply, smul_eq_mul, measure_finset_sum_apply,
    Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop)),
    lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rVec _ ↦ ?_
  rw [pi_uniformBool_singleton, Measure.dirac_apply' _ hs, mul_comm]
  rfl

/-- Under `supersampleLaw (gaussianReal μ v) (meanAlg n)`, the regular conditional distribution of
`(W, R_{[n]})` given `Z_{[n]}^±` agrees almost everywhere with `gaussianMeanFullCondKernel`. -/
theorem condDistrib_gaussianMean {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    condDistrib
        (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ (p.2, p.1.2))
        (fun p ↦ p.1.1)
        (supersampleLaw (gaussianReal μ v) (meanAlg n)) =ᵐ[
          (supersampleLaw (gaussianReal μ v) (meanAlg n)).map (fun p ↦ p.1.1)]
      gaussianMeanFullCondKernel := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  let μTable := Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
  rw [map_supersample_zTable]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
  change ∫⁻ a, s.indicator 1 (a.1.1, a.2, a.1.2) ∂P = (μTable ⊗ₘ gaussianMeanFullCondKernel) s
  have hinner : ∀ zr : (Fin n → ℝ × ℝ) × (Fin n → Bool),
      ∫⁻ w : ℝ, s.indicator 1 (zr.1, w, zr.2) ∂(meanAlg n (trainSample zr.1 zr.2)) =
        s.indicator 1 (zr.1, (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zr.1 i) (zr.2 i), zr.2) :=
    fun zr ↦ by simp_rw [meanAlg_apply, trainSample_def, lintegral_dirac]
  calc ∫⁻ a, s.indicator 1 (a.1.1, a.2, a.1.2) ∂P
      = ∫⁻ a, s.indicator 1 (a.1.1, a.2, a.1.2) ∂(supersampleBaseLaw (gaussianReal μ v) n ⊗ₘ
          (meanAlg n).comap (fun zr ↦ trainSample zr.1 zr.2) measurable_trainSample) := by
          rw [show P = _ from supersampleLaw_def (gaussianReal μ v) (meanAlg n)]
    _ = ∫⁻ zr, ∫⁻ w : ℝ, s.indicator 1 (zr.1, w, zr.2) ∂(meanAlg n (trainSample zr.1 zr.2))
          ∂supersampleBaseLaw (gaussianReal μ v) n :=
        Measure.lintegral_compProd (((measurable_indicator_const_iff 1).mpr hs).comp
          (by fun_prop : Measurable fun a : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦
            (a.1.1, a.2, a.1.2)))
    _ = ∫⁻ zr, s.indicator 1 (zr.1, (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zr.1 i) (zr.2 i), zr.2)
          ∂supersampleBaseLaw (gaussianReal μ v) n := lintegral_congr hinner
    _ = ∫⁻ zTable, ∫⁻ rVec,
          s.indicator 1 (zTable, (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)
            ∂μR ∂μTable := by
        rw [supersampleBaseLaw_def]
        exact lintegral_prod _ ((measurable_indicator_const_iff 1).mpr hs |>.comp
          (by fun_prop : Measurable fun zr : (Fin n → ℝ × ℝ) × (Fin n → Bool) ↦
            (zr.1, (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zr.1 i) (zr.2 i), zr.2))).aemeasurable
    _ = (μTable ⊗ₘ gaussianMeanFullCondKernel) s := by
        rw [Measure.compProd_apply hs]
        refine lintegral_congr fun zTable ↦ ?_
        rw [gaussianMeanFullCondKernel_eq_map,
          Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
          ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage (by fun_prop))]
        rfl

private lemma mutualInfo_diag_pi_uniformBool (n : ℕ) :
    mutualInfo ((Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).map fun r ↦ (r, r)) =
      ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  let ρ := μR.map fun r ↦ (r, r)
  have hfst : ρ.fst = μR :=
    (Measure.fst_map_prodMk (X := id) (Y := id) measurable_id measurable_id).trans Measure.map_id
  have hsnd : ρ.snd = μR :=
    (Measure.snd_map_prodMk (X := id) (Y := id) measurable_id measurable_id).trans Measure.map_id
  have hprod_sing : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      (μR.prod μR) {p} = (2 ^ n : ℝ≥0∞)⁻¹ * (2 ^ n : ℝ≥0∞)⁻¹ := fun ⟨r₁, r₂⟩ ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, pi_uniformBool_singleton r₁,
      pi_uniformBool_singleton r₂]
  have hne : ∀ p : (Fin n → Bool) × (Fin n → Bool), (μR.prod μR) {p} ≠ 0 := fun p ↦ by
    rw [hprod_sing p]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  have hρ_sing : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      ρ {p} = if p.1 = p.2 then (2 ^ n : ℝ≥0∞)⁻¹ else 0 := fun ⟨r₁, r₂⟩ ↦ by
    rw [show ρ {(r₁, r₂)} = μR.map (fun r ↦ (r, r)) {(r₁, r₂)} from rfl,
      Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    by_cases h : r₁ = r₂
    · subst h
      have hpre : (fun r : Fin n → Bool ↦ (r, r)) ⁻¹' {(r₁, r₁)} = {r₁} := by ext r; simp
      rw [hpre]
      simp only [↓reduceIte]
      exact pi_uniformBool_singleton r₁
    · have hpre : (fun r : Fin n → Bool ↦ (r, r)) ⁻¹' {(r₁, r₂)} = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact h
      simp [h, hpre]
  rw [mutualInfo_def, hfst, hsnd, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  rw [Fintype.sum_prod_type]
  have hterm : ∀ r₁ : Fin n → Bool,
      (∑ r₂ : Fin n → Bool, (ρ {(r₁, r₂)}).toReal *
        Real.log ((ρ {(r₁, r₂)}).toReal / ((μR.prod μR) {(r₁, r₂)}).toReal)) =
      (2 ^ n : ℝ)⁻¹ * Real.log (2 ^ n : ℝ) := fun r₁ ↦ by
    rw [Finset.sum_eq_single r₁]
    · simp only [hρ_sing (r₁, r₁), ↓reduceIte, hprod_sing (r₁, r₁)]
      have h2n : ((2 ^ n : ℝ≥0∞)⁻¹).toReal = (2 ^ n : ℝ)⁻¹ := by simp [ENNReal.toReal_inv]
      rw [ENNReal.toReal_mul, h2n]
      have hratio : (2 ^ n : ℝ)⁻¹ / ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹) = (2 ^ n : ℝ) := by
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        field_simp [hpos.ne']
      rw [hratio]
    · intro r₂ _ hr₂
      rw [hρ_sing (r₁, r₂)]
      simp [hr₂.symm]
    · intro hr₁
      exact absurd (Finset.mem_univ r₁) hr₁
  rw [Finset.sum_congr rfl fun r₁ _ ↦ hterm r₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul, Real.log_pow]

private lemma measurable_leftInv_of_injective_finite {β : Type*} [Finite β] [Nonempty β]
    [MeasurableSpace β] {f : β → ℝ} (hf : Function.Injective f) :
    ∃ g : ℝ → β, Measurable g ∧ ∀ b : β, g (f b) = b := by
  classical
  let b₀ : β := Classical.arbitrary β
  let g : ℝ → β := fun w ↦ if h : ∃ b : β, f b = w then h.choose else b₀
  have hgw : ∀ w ∉ Set.range f, g w = b₀ := fun w hw ↦ by
    dsimp only [g]; split_ifs with h'
    · exact absurd h' hw
    · rfl
  refine ⟨g, fun {s} _ ↦ ?_, fun b ↦ ?_⟩
  · by_cases hb₀ : b₀ ∈ s
    · refine ((Set.finite_range f).subset fun w hw ↦ ?_).measurableSet.of_compl
      by_contra hw_r
      exact hw (by simpa [hgw w hw_r] using hb₀)
    · refine ((Set.finite_range f).subset fun w hw ↦ ?_).measurableSet
      by_contra hw_r
      exact hb₀ (by simpa [hgw w hw_r] using hw)
  · dsimp only [g]
    split_ifs with hex
    · exact hf hex.choose_spec
    · exact absurd ⟨b, rfl⟩ hex

/-- Conditional mutual information `I(W; R_{[n]} | Z_{[n]}^±) = n * log 2` for `[NeZero n]` and
`v ≠ 0`. -/
theorem cmi_condMutualInfoRV_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    condMutualInfoRV
        (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2)
        (fun p ↦ p.1.1)
        (supersampleLaw (gaussianReal μ v) (meanAlg n)) =
      ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  let μTable := Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have hup : condMutualInfoRV (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P ≤ ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
    have hcard := condMutualInfoRV_le_log_card
      (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    simpa [Fintype.card_fun, Fintype.card_bool, Real.log_pow] using hcard
  have hmapU : P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1) = μTable :=
    map_supersample_zTable (gaussianReal μ v) (meanAlg n)
  have hae_inj : ∀ᵐ zTable ∂(P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1)),
      Function.Injective (fun rVec : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i)) := by
    rw [hmapU]
    exact ae_injective_trainSample_mean μ hv
  have hae_sample : ∀ᵐ zTable ∂(P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1)),
      sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable =
        ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
    filter_upwards [condDistrib_gaussianMean (n := n) μ v, hae_inj] with zTable hcd hinj
    rw [sampleCondMutualInfo_def, hcd, gaussianMeanFullCondKernel_eq_map]
    obtain ⟨g, hg_meas, hg_inv⟩ := measurable_leftInv_of_injective_finite hinj
    let ρ := μR.map fun rVec : Fin n → Bool ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, pickPair (zTable i) (rVec i), rVec)
    have hdpi := mutualInfo_map_prodMap_le ρ hg_meas measurable_id
    have hcomp : ρ.map (Prod.map g id) = μR.map fun rVec ↦ (rVec, rVec) := by
      rw [show ρ = _ from rfl, Measure.map_map (hg_meas.prodMap measurable_id) (by fun_prop)]
      exact congrArg (μR.map ·) (funext fun rVec ↦ Prod.ext (hg_inv rVec) rfl)
    rw [hcomp, mutualInfo_diag_pi_uniformBool] at hdpi
    have hcard : mutualInfo ρ ≤ ENNReal.ofReal ((n : ℝ) * Real.log 2) := by
      simpa [Fintype.card_fun, Fintype.card_bool, Real.log_pow] using mutualInfo_le_log_card ρ
    exact le_antisymm hcard hdpi
  have hlo : ENNReal.ofReal ((n : ℝ) * Real.log 2) ≤
      condMutualInfoRV (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2) (fun p ↦ p.1.1) P := by
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (by fun_prop) (by fun_prop)
        (by fun_prop),
      lintegral_congr_ae hae_sample, lintegral_const, measure_univ, mul_one]
  exact le_antisymm hup hlo

/-- Sample-conditioned individual mutual information `I_{Z_{[n]}^±}(W; R_i) = log 2` almost
surely under `supersampleLaw (gaussianReal μ v) (meanAlg n)` for `v ≠ 0`. -/
theorem cimi_sampleCondMutualInfo_ae_gaussianMean {n : ℕ} (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) :
    ∀ᵐ p ∂(supersampleLaw (gaussianReal μ v) (meanAlg n)),
      sampleCondMutualInfo
          (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
          (fun p ↦ p.1.2 i)
          (fun p ↦ p.1.1)
          (supersampleLaw (gaussianReal μ v) (meanAlg n))
          p.1.1 =
        ENNReal.ofReal (Real.log 2) := by
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have hcomp_cd : condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ (p.2, p.1.2 i))
      (fun p ↦ p.1.1) P =ᵐ[P.map (fun p ↦ p.1.1)]
      (condDistrib (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ (p.2, p.1.2))
        (fun p ↦ p.1.1) P).map (Prod.map id (Function.eval i)) :=
    condDistrib_comp (μ := P) (X := fun p ↦ p.1.1) (Y := fun p ↦ (p.2, p.1.2))
      (by fun_prop) (by fun_prop) (measurable_id.prodMap (measurable_pi_apply i))
  have hae_inj : ∀ᵐ zTable ∂(P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1)),
      Function.Injective (fun rVec : Fin n → Bool ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j)) := by
    rw [map_supersample_zTable]
    exact ae_injective_trainSample_mean μ hv
  have hae_map : ∀ᵐ zTable ∂(P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1)),
      sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable =
        ENNReal.ofReal (Real.log 2) := by
    filter_upwards [hcomp_cd, condDistrib_gaussianMean (n := n) μ v, hae_inj] with
      zTable hcomp hfull hinj
    rw [sampleCondMutualInfo_def, hcomp,
      Kernel.map_apply _ (measurable_id.prodMap (measurable_pi_apply i)),
      hfull, gaussianMeanFullCondKernel_eq_map,
      Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) (by fun_prop)]
    obtain ⟨g, hg_meas, hg_inv⟩ := measurable_leftInv_of_injective_finite hinj
    have hg_i_meas : Measurable (Function.eval i ∘ g) := (measurable_pi_apply i).comp hg_meas
    let ρ := μR.map fun rVec : Fin n → Bool ↦
      ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j), rVec i)
    have hdpi := mutualInfo_map_prodMap_le ρ hg_i_meas measurable_id
    have hdiag : ρ.map (Prod.map (Function.eval i ∘ g) id) = diagonalBoolMeasure := by
      rw [show ρ = _ from rfl, Measure.map_map (hg_i_meas.prodMap measurable_id) (by fun_prop),
        diagonalBoolMeasure_def]
      have hfun : (Prod.map (Function.eval i ∘ g) id ∘ fun rVec : Fin n → Bool ↦
            ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j), rVec i)) =
          (fun b : Bool ↦ (b, b)) ∘ Function.eval i :=
        funext fun rVec ↦ Prod.ext (congrArg (Function.eval i) (hg_inv rVec)) rfl
      rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
        (measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) i).map_eq]
    rw [hdiag, mutualInfo_diagonalBoolMeasure] at hdpi
    have hcard : mutualInfo ρ ≤ ENNReal.ofReal (Real.log 2) := by
      simpa [Fintype.card_bool] using mutualInfo_le_log_card ρ
    exact le_antisymm hcard hdpi
  exact ae_of_ae_map (by fun_prop) hae_map

/-- Averaged conditional individual mutual information `I(W; R_i | Z_{[n]}^±) = log 2` for
`v ≠ 0`. -/
theorem cimi_condMutualInfoRV_gaussianMean {n : ℕ} (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin n) :
    condMutualInfoRV
        (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2 i)
        (fun p ↦ p.1.1)
        (supersampleLaw (gaussianReal μ v) (meanAlg n)) =
      ENNReal.ofReal (Real.log 2) := by
  let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
  have hae_map : ∀ᵐ zTable ∂(P.map (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.1.1)),
      sampleCondMutualInfo (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
        (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable =
        ENNReal.ofReal (Real.log 2) :=
    (ae_map_iff (by fun_prop)
      (measurableSet_eq_fun measurable_sampleCondMutualInfo measurable_const)).mpr
      (cimi_sampleCondMutualInfo_ae_gaussianMean μ hv i)
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (by fun_prop) (by fun_prop)
      (by fun_prop),
    lintegral_congr_ae hae_map, lintegral_const, measure_univ, mul_one]

end CMIAndCIMI

section HyperbolicLowerBound

private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    simpa [Real.cosh_neg] using h
  have hint_eq : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hsinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := by
    intro t ht
    let f₁ : ℝ → ℝ := fun u ↦ Real.sinh u - u
    have hf₁_d : ∀ u : ℝ, HasDerivAt f₁ (Real.cosh u - 1) u := fun u ↦
      (Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id u)
    have hf₁_mono : MonotoneOn f₁ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun u _ ↦ (hf₁_d u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
      rw [(hf₁_d u).deriv]
      have hcosh1 : 1 ≤ Real.cosh u := by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
      linarith
    have := hf₁_mono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f₁, Real.sinh_zero, sub_zero] at this
    linarith
  let f₂ : ℝ → ℝ := fun u ↦ Real.cosh u - (1 + u ^ 2 / 2)
  have hf₂_d : ∀ u : ℝ, HasDerivAt f₂ (Real.sinh u - u) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) (2 * u / 2) u := by
      simpa using (((hasDerivAt_id u).fun_pow 2).div_const 2).const_add 1
    simpa using (Real.hasDerivAt_cosh u).fun_sub h1
  have hf₂_mono : MonotoneOn f₂ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cosh.sub (by fun_prop)).continuousOn
      (fun u _ ↦ (hf₂_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    have hu' : 0 < u := Set.mem_Ioi.mp (hint_eq ▸ hu)
    rw [(hf₂_d u).deriv]
    linarith [hsinh u hu'.le]
  have := hf₂_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f₂, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at this
  linarith

/-- Hyperbolic log-cosh lower bound:
`min 1 (|x| / 2) * (|x| / 2) ≤ Real.log (Real.cosh x)` for all `x : ℝ`. -/
theorem min_one_half_abs_mul_le_log_cosh (x : ℝ) :
    min 1 (|x| / 2) * (|x| / 2) ≤ Real.log (Real.cosh x) := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    simpa [abs_neg, Real.cosh_neg] using h
  rw [abs_of_nonneg hx]
  by_cases hx2 : 2 ≤ x
  · have hmin : min (1 : ℝ) (x / 2) = 1 := min_eq_left (by linarith)
    rw [hmin, one_mul, Real.le_log_iff_exp_le (Real.cosh_pos x)]
    have hexp1 : (2 : ℝ) ≤ Real.exp (x / 2) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hexp_mul : Real.exp (x / 2) ≤ Real.exp x / 2 := by
      have : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      nlinarith [Real.exp_pos (x / 2)]
    have hcosh_ge : Real.exp x / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-x)]
    exact hexp_mul.trans hcosh_ge
  · have hx_lt : x < 2 := lt_of_not_ge hx2
    have hmin : min (1 : ℝ) (x / 2) = x / 2 := min_eq_right (by linarith)
    rw [hmin, Real.le_log_iff_exp_le (Real.cosh_pos x)]
    rw [show x / 2 * (x / 2) = x ^ 2 / 4 by ring]
    let u : ℝ := x ^ 2 / 4
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by dsimp only [u]; nlinarith
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlin : (1 - u) + u * Real.exp 1 ≤ 1 + 2 * u := by nlinarith
    have hcosh : 1 + 2 * u ≤ Real.cosh x := by
      rw [show 1 + 2 * u = 1 + x ^ 2 / 2 by dsimp only [u]; ring]
      exact one_add_sq_div_two_le_cosh x
    exact hconv.trans (hlin.trans hcosh)

end HyperbolicLowerBound

end Papers.arxiv_2012_09922
