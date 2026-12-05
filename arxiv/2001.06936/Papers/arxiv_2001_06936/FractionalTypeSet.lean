module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.TypeSetConvexity
public import Papers.arxiv_2001_06936.TypeSetNecessary
public import Papers.arxiv_2001_06936.TypeSetRegions

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Dyadic Fractional Interpolation and Trapezoid Interior for $E_{\nu_\gamma}$

This module formalizes the dyadic decomposition of the fractional graph measures $\nu_\gamma$,
countable subadditivity of quantitative $L^p \to L^q$ convolution bounds, the dyadic Riesz–Thorin
interpolation along $[D, (1, 1)]$, and the trapezoid interior characterization for
$E_{\nu_\gamma}$ from Section 3 of Pablo Rocha, *"$L^p$-improving properties of certain singular
measures on the Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.nuGammaDyadic`,
  `Papers.arxiv_2001_06936.isFiniteMeasure_nuGammaDyadic`,
  `Papers.arxiv_2001_06936.nuGamma_eq_tsum_dyadic`,
  `Papers.arxiv_2001_06936.nuGammaDyadic_le_nuZero`,
  `Papers.arxiv_2001_06936.nuGammaDyadic_univ_le`.
- `Papers.arxiv_2001_06936.HasLpBoundWith.measure_sum`,
  `Papers.arxiv_2001_06936.segment_D_one_subset_typeSet_of_bestVertex`.
- `Papers.arxiv_2001_06936.typeTrapezoid_sdiff_segment_subset_typeSet_of_bestVertex`,
  `Papers.arxiv_2001_06936.interior_typeTrapezoid_nonempty`,
  `Papers.arxiv_2001_06936.interior_eq_interior_typeTrapezoid`,
  `Papers.arxiv_2001_06936.interior_typeSet_eq_interior_typeTrapezoid`,
  `Papers.arxiv_2001_06936.interior_typeSet_nonempty`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L337–L378`): dyadic fractional measures $\nu_{\gamma, k}$, Riesz–Thorin
    interpolation to $(D, (1, 1))$ (with $\theta = \gamma / (2n)$ and
    $1 - \theta = (2n - \gamma) / (2n)$, matching $D$ in `L327`), duality, and trapezoid interior
    characterization.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### 1. Dyadic Fractional Measures $\nu_{\gamma, k}$ -/

section DyadicMeasures

variable {n : ℕ}

/-- Dyadic piece $\nu_{\gamma, k}$ of the fractional measure $\nu_\gamma$ supported on the graph
of $\varphi_A$ over the dyadic annulus $A_k = \{y \in \mathbb{R}^{2n} : 2^{-k} < |y| \le
2^{-k+1}\}$. -/
noncomputable def nuGammaDyadic (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (γ : ℝ) (k : ℕ) :
    Measure (HeisenbergGroup n) :=
  Measure.map (graphMap A)
    ((volume.restrict (dyadicAnnulus n k)).withDensity fun y ↦
      ENNReal.ofReal (η y * ‖y‖ ^ (-γ)))

/-- Definitional unfolding of `nuGammaDyadic`. -/
theorem nuGammaDyadic_def (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (γ : ℝ) (k : ℕ) :
    nuGammaDyadic n A η γ k = Measure.map (graphMap A)
      ((volume.restrict (dyadicAnnulus n k)).withDensity fun y ↦
        ENNReal.ofReal (η y * ‖y‖ ^ (-γ))) := by rfl

/-- Lebesgue integral against `nuGammaDyadic n A η γ k`. -/
theorem lintegral_nuGammaDyadic (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η) (γ : ℝ) (k : ℕ)
    {f : HeisenbergGroup n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(nuGammaDyadic n A η γ k) =
      ∫⁻ y in dyadicAnnulus n k, f (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) := by
  rw [nuGammaDyadic, lintegral_map hf (continuous_graphMap A).measurable]
  change ∫⁻ y, (f ∘ graphMap A) y
    ∂((volume.restrict (dyadicAnnulus n k)).withDensity fun y ↦
      ENNReal.ofReal (η y * ‖y‖ ^ (-γ))) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hf.comp (continuous_graphMap A).measurable).aemeasurable]
  simp [mul_comm]

/-- Measure of a Borel set under `nuGammaDyadic n A η γ k`. -/
theorem nuGammaDyadic_apply (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η) (γ : ℝ) (k : ℕ)
    {E : Set (HeisenbergGroup n)} (hE : MeasurableSet E) :
    nuGammaDyadic n A η γ k E =
      ∫⁻ y in dyadicAnnulus n k,
        E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) := by
  rw [← lintegral_indicator_one hE,
    lintegral_nuGammaDyadic A hη γ k (measurable_one.indicator hE)]

/-- Total-mass finiteness of `nuGammaDyadic n A η γ k` for all $n, A, \eta, \gamma, k$. -/
theorem isFiniteMeasure_nuGammaDyadic (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) (γ : ℝ) (k : ℕ) :
    IsFiniteMeasure (nuGammaDyadic n A η γ k) := by
  constructor
  rw [nuGammaDyadic_apply A hη.measurable γ k MeasurableSet.univ]
  let B : ℝ := max (((2⁻¹ : ℝ) ^ k) ^ (-γ)) ((2 * (2⁻¹ : ℝ) ^ k) ^ (-γ))
  have hle : ∫⁻ y in dyadicAnnulus n k,
      Set.univ.indicator (1 : HeisenbergGroup n → ℝ≥0∞) (graphMap A y) *
        ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) ≤
      ENNReal.ofReal B * volume (dyadicAnnulus n k) := by
    rw [← setLIntegral_const (dyadicAnnulus n k) (ENNReal.ofReal B)]
    refine setLIntegral_mono_ae' (measurableSet_dyadicAnnulus n k) (ae_of_all _ fun y hy ↦ ?_)
    have hy' := mem_dyadicAnnulus_iff.mp hy
    simp only [Set.indicator_univ, Pi.one_apply, one_mul]
    have hpow : ‖y‖ ^ (-γ) ≤ B := by
      rcases le_total 0 γ with hγ₀ | hγ₀
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hy'.1.le (neg_nonpos.mpr hγ₀)).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow (norm_nonneg _) hy'.2 (neg_nonneg.mpr hγ₀)).trans
          (le_max_right _ _)
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη.le_one y)).trans hpow)
  have hvol : volume (dyadicAnnulus n k) < ⊤ :=
    (measure_mono fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_dyadicAnnulus_iff.mp hy).2).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
        (2 * (2⁻¹ : ℝ) ^ k)).measure_lt_top
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)

/-- Countable dyadic decomposition $\nu_\gamma = \sum_{k=0}^\infty \nu_{\gamma, k}$ for
$1 \le n$. -/
theorem nuGamma_eq_tsum_dyadic {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) (γ : ℝ) :
    nuGamma A η γ = Measure.sum (nuGammaDyadic n A η γ) := by
  have hnull0 : (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) {0} = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * n))) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      exact Nat.mul_pos zero_lt_two hn
    exact measure_singleton 0
  ext E hE
  rw [Measure.sum_apply _ hE, nuGamma_apply A hη.measurable γ hE]
  simp_rw [nuGammaDyadic_apply A hη.measurable γ _ hE]
  let f : EuclideanSpace ℝ (Fin (2 * n)) → ℝ≥0∞ :=
    fun y ↦ E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ))
  have hf_meas : Measurable f :=
    ((measurable_one.indicator hE).comp (continuous_graphMap A).measurable).mul
      ((hη.measurable.mul (measurable_norm.pow_const (-γ))).ennreal_ofReal)
  rw [← lintegral_iUnion (measurableSet_dyadicAnnulus n) (dyadicAnnulus_pairwise_disjoint n) f]
  have hU_meas : MeasurableSet (⋃ k : ℕ, dyadicAnnulus n k) :=
    MeasurableSet.iUnion (measurableSet_dyadicAnnulus n)
  rw [← lintegral_indicator hU_meas]
  refine (lintegral_congr_ae ?_).symm
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hnull0
  simp only [Set.mem_ofPred_eq] at hy
  by_contra hy0
  by_cases hy2 : ‖y‖ ≤ 2
  · have hyU : y ∈ ⋃ k : ℕ, dyadicAnnulus n k := (iUnion_dyadicAnnulus n).symm ▸ ⟨hy0, hy2⟩
    exact hy (Set.indicator_of_mem hyU f)
  · have hη0 : η y = 0 := hη.eq_zero_of_two_le_norm (not_le.mp hy2).le
    have hyU : y ∉ ⋃ k : ℕ, dyadicAnnulus n k := by
      rw [iUnion_dyadicAnnulus n]
      rintro ⟨_, hle⟩
      exact hy2 hle
    exact hy (by simp [f, hη0, Set.indicator_of_notMem hyU])

/-- Pointwise dyadic domination $\nu_{\gamma, k} \le 2^{k\gamma} \nu_0$ for $\gamma \ge 0$. -/
theorem nuGammaDyadic_le_nuZero (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (k : ℕ) :
    nuGammaDyadic n A η γ k ≤ ((((2 : ℝ≥0) ^ γ) ^ k : ℝ≥0) : ℝ≥0∞) • nuGamma A η 0 := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  have hm0 : Measurable fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦
      E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ))) :=
    ((measurable_one.indicator hE).comp (continuous_graphMap A).measurable).mul
      ((hη.measurable.mul (measurable_norm.pow_const (-(0 : ℝ)))).ennreal_ofReal)
  rw [nuGammaDyadic_apply A hη.measurable γ k hE, smul_apply, smul_eq_mul,
    nuGamma_apply A hη.measurable 0 hE, ← lintegral_indicator (measurableSet_dyadicAnnulus n k),
    ← lintegral_const_mul ((((2 : ℝ≥0) ^ γ) ^ k : ℝ≥0) : ℝ≥0∞) hm0]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ dyadicAnnulus n k
  · have hy' := mem_dyadicAnnulus_iff.mp hy
    rw [Set.indicator_of_mem hy]
    have hpow : ‖y‖ ^ (-γ) ≤ (((2 : ℝ≥0) ^ γ) ^ k : ℝ) := by
      have h1 : ‖y‖ ^ (-γ) ≤ ((2⁻¹ : ℝ) ^ k) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy'.1.le (neg_nonpos.mpr hγ₀)
      have h2 : ((2⁻¹ : ℝ) ^ k) ^ (-γ) = (((2 : ℝ≥0) ^ γ) ^ k : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ γ) k, ← Real.rpow_mul zero_le_two,
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1; ring
      exact h1.trans_eq h2
    have hcoe : ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) ≤
        ((((2 : ℝ≥0) ^ γ) ^ k : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ))) := by
      rw [neg_zero, Real.rpow_zero, mul_one,
        ← ENNReal.ofReal_coe_nnreal (p := ((2 : ℝ≥0) ^ γ) ^ k),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hpow (hη.nonneg y)).trans_eq (mul_comm _ _))
    calc E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ))
        ≤ E.indicator 1 (graphMap A y) *
            (((((2 : ℝ≥0) ^ γ) ^ k : ℝ≥0) : ℝ≥0∞) *
              ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcoe zero_le
      _ = ((((2 : ℝ≥0) ^ γ) ^ k : ℝ≥0) : ℝ≥0∞) *
            (E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ)))) := by ring
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- Total mass bound $\nu_{\gamma, k}(\mathbb{H}^n) \le C_1 \, (2^{-(2n - \gamma)})^k$ for
$\gamma \ge 0$, with explicit constant $C_1 = |B(0, 1)| \, 2^{2n}$. -/
theorem nuGammaDyadic_univ_le (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (k : ℕ) :
    (nuGammaDyadic n A η γ k Set.univ).toNNReal ≤
      (unitBallVol n * 2 ^ (2 * n)).toNNReal * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hvol_pos : 0 ≤ unitBallVol n := (unitBallVol_pos n).le
  have hvol_ball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).measure_lt_top.ne
  have hvol_k : volume (dyadicAnnulus n k) ≤
      ENNReal.ofReal (unitBallVol n * (2 * (2⁻¹ : ℝ) ^ k) ^ (2 * n)) := by
    refine (measure_mono (t := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
      (2 * (2⁻¹ : ℝ) ^ k)) fun y hy ↦ ?_).trans_eq ?_
    · rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_dyadicAnnulus_iff.mp hy).2
    · rw [Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) 0
        (by positivity), hfin, ← ENNReal.ofReal_toReal hvol_ball, ← unitBallVol_def,
        ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
      congr 1; ring
  have hmass : nuGammaDyadic n A η γ k Set.univ ≤
      ENNReal.ofReal (unitBallVol n * 2 ^ (2 * n) * ((2⁻¹ : ℝ) ^ (2 * n - γ)) ^ k) := by
    rw [nuGammaDyadic_apply A hη.measurable γ k MeasurableSet.univ]
    have hpt : ∫⁻ y in dyadicAnnulus n k,
        Set.univ.indicator (1 : HeisenbergGroup n → ℝ≥0∞) (graphMap A y) *
          ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) ≤
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ)) * volume (dyadicAnnulus n k) := by
      rw [← setLIntegral_const (dyadicAnnulus n k) (ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ)))]
      refine setLIntegral_mono_ae' (measurableSet_dyadicAnnulus n k) (ae_of_all _ fun y hy ↦ ?_)
      simp only [Set.indicator_univ, Pi.one_apply, one_mul]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη.le_one y)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (mem_dyadicAnnulus_iff.mp hy).1.le
            (neg_nonpos.mpr hγ₀)))
    refine hpt.trans ?_
    refine (mul_le_mul_of_nonneg_left hvol_k zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp : ((2⁻¹ : ℝ) ^ k) ^ (-γ) * ((2⁻¹ : ℝ) ^ k) ^ (2 * n) =
        ((2⁻¹ : ℝ) ^ (2 * n - γ)) ^ k := by
      rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ k) (2 * n),
        ← Real.rpow_add (by positivity), ← Real.rpow_natCast (2⁻¹ : ℝ) k,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2 * n - γ)) k,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    calc ((2⁻¹ : ℝ) ^ k) ^ (-γ) * (unitBallVol n * (2 * (2⁻¹ : ℝ) ^ k) ^ (2 * n))
        = unitBallVol n * 2 ^ (2 * n) *
            (((2⁻¹ : ℝ) ^ k) ^ (-γ) * ((2⁻¹ : ℝ) ^ k) ^ (2 * n)) := by rw [mul_pow]; ring
      _ = unitBallVol n * 2 ^ (2 * n) * ((2⁻¹ : ℝ) ^ (2 * n - γ)) ^ k := by rw [hexp]
  have hnn : (nuGammaDyadic n A η γ k Set.univ).toNNReal ≤
      (ENNReal.ofReal (unitBallVol n * 2 ^ (2 * n) *
        ((2⁻¹ : ℝ) ^ (2 * n - γ)) ^ k)).toNNReal :=
    ENNReal.toNNReal_mono ENNReal.ofReal_lt_top.ne hmass
  refine hnn.trans_eq ?_
  have hr_nonneg : 0 ≤ unitBallVol n * 2 ^ (2 * n) * ((2⁻¹ : ℝ) ^ (2 * n - γ)) ^ k :=
    mul_nonneg (mul_nonneg hvol_pos (by positivity)) (by positivity)
  rw [ENNReal.ofReal_eq_coe_nnreal hr_nonneg, ENNReal.toNNReal_coe]
  ext
  rw [NNReal.coe_mk, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hvol_pos (by positivity))]
  push_cast; rfl

end DyadicMeasures

/-! ### 2. Countable Subadditivity of `HasLpBoundWith` -/

section MeasureSum

variable {n : ℕ}

private lemma rightConv_simpleFunc_nnreal_enorm_of_isFiniteMeasure
    {ν : Measure (HeisenbergGroup n)} [IsFiniteMeasure ν]
    (s : SimpleFunc (HeisenbergGroup n) ℝ≥0) (a : HeisenbergGroup n) :
    ‖rightConv ν (fun x ↦ (s x : ℂ)) a‖ₑ = ∫⁻ w, (s (a * w⁻¹) : ℝ≥0∞) ∂ν := by
  let sR : HeisenbergGroup n → ℝ := fun x ↦ (s x : ℝ)
  have hsR_meas : Measurable sR := NNReal.continuous_coe.measurable.comp s.measurable
  have hint : Integrable (fun w ↦ sR (a * w⁻¹)) ν :=
    Integrable.of_bound
      (hsR_meas.comp ((measurable_const (a := a)).mul measurable_inv)).aestronglyMeasurable
      (s.range.sup id : ℝ≥0) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast Finset.le_sup (f := id) (s.mem_range_self _))
  have hrc : rightConv ν (fun x ↦ (s x : ℂ)) a = ((∫ w, sR (a * w⁻¹) ∂ν : ℝ) : ℂ) := by
    rw [rightConv_def]; exact integral_ofReal
  rw [hrc, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ NNReal.coe_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
  exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal

/-- Countable subadditivity of quantitative $L^p \to L^q$ convolution bounds for $q \ge 1$:
if $\|T_{\mu_k}\|_{p, q} \le M_k$ with $\sum_k M_k < \infty$, then
$\|T_{\sum_k \mu_k}\|_{p, q} \le \sum_k M_k$. -/
theorem HasLpBoundWith.measure_sum {μ : ℕ → Measure (HeisenbergGroup n)}
    [∀ k, IsFiniteMeasure (μ k)] [IsFiniteMeasure (Measure.sum μ)]
    {p q : ℝ≥0∞} (hq : 1 ≤ q) {M : ℕ → ℝ≥0} (hM : Summable M)
    (hB : ∀ k, HasLpBoundWith n (μ k) p q (M k)) :
    HasLpBoundWith n (Measure.sum μ) p q (∑' k, M k) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine HasLpBoundWith.of_compact_simpleFunc hq0 fun s _ _ _ hs_lt ↦ ?_
  let f : HeisenbergGroup n → ℂ := fun x ↦ (s x : ℂ)
  have hf_meas : Measurable f :=
    (NNReal.continuous_coe.measurable.comp s.measurable).complex_ofReal
  let u : ℕ → HeisenbergGroup n → ℝ≥0∞ := fun k a ↦ ‖rightConv (μ k) f a‖ₑ
  have hu_meas (k : ℕ) : Measurable (u k) := (measurable_rightConv hf_meas).eNorm
  let U : ℕ → HeisenbergGroup n → ℝ≥0∞ := fun N a ↦ ∑ k ∈ Finset.range N, u k a
  have hU_meas (N : ℕ) : Measurable (U N) :=
    Finset.measurable_sum (Finset.range N) fun k _ ↦ hu_meas k
  have hU_mono : ∀ᵐ a ∂volume, Monotone fun N ↦ U N a :=
    ae_of_all _ fun a N₁ N₂ hN ↦
      Finset.sum_le_sum_of_subset (Finset.range_mono hN)
  have hpt (a : HeisenbergGroup n) : ‖rightConv (Measure.sum μ) f a‖ₑ = ⨆ N, U N a := by
    rw [rightConv_simpleFunc_nnreal_enorm_of_isFiniteMeasure (ν := Measure.sum μ) s a,
      lintegral_sum_measure]
    simp_rw [← rightConv_simpleFunc_nnreal_enorm_of_isFiniteMeasure s a]
    exact ENNReal.tsum_eq_iSup_nat
  have hbound_N (N : ℕ) :
      eLpNorm (U N) q volume ≤ ((∑' k, M k : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by
    have hsum_eq : U N = ∑ k ∈ Finset.range N, u k := by
      ext a; simp [U]
    rw [hsum_eq]
    refine (eLpNorm_sum_le hq).trans ?_
    have hterm (k : ℕ) : eLpNorm (u k) q volume ≤ (M k : ℝ≥0∞) * eLpNorm f p volume := by
      rw [eLpNorm_eNorm _ (measurable_rightConv hf_meas).aestronglyMeasurable]
      exact hasLpBoundWith_iff.mp (hB k) f hf_meas hs_lt
    have hsum_coe : (∑ k ∈ Finset.range N, (M k : ℝ≥0∞)) =
        ((∑ k ∈ Finset.range N, M k : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← Finset.sum_mul, hsum_coe]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (hM.sum_le_tsum (Finset.range N) fun _ _ ↦ zero_le))
      zero_le
  calc eLpNorm (rightConv (Measure.sum μ) f) q volume
      ≤ eLpNorm (fun a ↦ ⨆ N, U N a) q volume :=
        eLpNorm_mono_eNorm (measurable_rightConv hf_meas).aestronglyMeasurable fun a ↦ by
          rw [hpt a, eNorm_eq_self]
    _ = ⨆ N, eLpNorm (U N) q volume :=
        eLpNorm_iSup_eq_iSup_eLpNorm (fun N ↦ (hU_meas N).aemeasurable) hU_mono
    _ ≤ ((∑' k, M k : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := iSup_le hbound_N

end MeasureSum

/-! ### 3. Dyadic Riesz–Thorin Interpolation along $[D, (1, 1)]$ -/

section DyadicInterpolation

variable {n : ℕ}

private lemma hasLpBoundWith_interpolate_pair {μ : Measure (HeisenbergGroup n)}
    [IsFiniteMeasure μ]
    {z₀ z₁ : ℝ × ℝ} (hz₀ : z₀.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z₀.2 ∈ Set.Icc (0 : ℝ) 1)
    (hz₁ : z₁.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z₁.2 ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {M₀ M₁ : ℝ≥0}
    (h₀ : HasLpBoundWith n μ (ENNReal.ofReal z₀.1)⁻¹ (ENNReal.ofReal z₀.2)⁻¹ M₀)
    (h₁ : HasLpBoundWith n μ (ENNReal.ofReal z₁.1)⁻¹ (ENNReal.ofReal z₁.2)⁻¹ M₁) :
    HasLpBoundWith n μ
      (ENNReal.ofReal ((1 - θ) • z₀ + θ • z₁).1)⁻¹
      (ENNReal.ofReal ((1 - θ) • z₀ + θ • z₁).2)⁻¹
      (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have hone {x : ℝ} (hx : x ≤ 1) : 1 ≤ (ENNReal.ofReal x)⁻¹ := by
    rw [← inv_one]; exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_one.mpr hx)
  have hinv {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
      ((ENNReal.ofReal ((1 - θ) * x₀ + θ * x₁))⁻¹)⁻¹ =
        ENNReal.ofReal (1 - θ) * ((ENNReal.ofReal x₀)⁻¹)⁻¹ +
          ENNReal.ofReal θ * ((ENNReal.ofReal x₁)⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv, inv_inv,
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) hx₀) (mul_nonneg hθ.1.le hx₁),
      ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ENNReal.ofReal_mul hθ.1.le]
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
    HasLpBoundWith.interpolate (hone hz₀.2.2) (hone hz₁.2.2) hθ
      (hinv hz₀.1.1 hz₁.1.1) (hinv hz₀.2.1 hz₁.2.1) h₀ h₁

/-- **Dyadic interpolation lemma** (`main.tex` L348–L373): if `bestVertex n` lies in
$E_{\nu_0(A, \eta)}$ and $0 < \gamma < 2n$, then the half-open segment
$((1 - \tau) D + \tau (1, 1))$ for $\tau \in (0, 1)$ lies in $E_{\nu_\gamma(A, \eta)}$. -/
theorem segment_D_one_subset_typeSet_of_bestVertex {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n)
    (hbest : bestVertex n ∈ typeSet n (nuGamma A η 0))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - τ) • vertexD n γ + τ • ((1, 1) : ℝ × ℝ) ∈ typeSet n (nuGamma A η γ) := by
  have : IsFiniteMeasure (nuGamma A η 0) := isFiniteMeasure_nuZero n A hη
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀.le hγ
  have hfin_k (k : ℕ) : IsFiniteMeasure (nuGammaDyadic n A η γ k) :=
    isFiniteMeasure_nuGammaDyadic n A hη γ k
  have hsum_eq : nuGamma A η γ = Measure.sum (nuGammaDyadic n A η γ) :=
    nuGamma_eq_tsum_dyadic hn A hη γ
  have hfin_sum : IsFiniteMeasure (Measure.sum (nuGammaDyadic n A η γ)) := by
    rwa [← hsum_eq]
  rw [mem_typeSet_iff] at hbest
  obtain ⟨hbest₁, hbest₂, hbest_bd⟩ := hbest
  obtain ⟨M₀, hM₀⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hbest_bd
  have hqB0 : (ENNReal.ofReal (bestVertex n).2)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  let C₁ : ℝ≥0 := (unitBallVol n * 2 ^ (2 * n)).toNNReal
  have hk_best (k : ℕ) :
      HasLpBoundWith n (nuGammaDyadic n A η γ k)
        (ENNReal.ofReal (bestVertex n).1)⁻¹ (ENNReal.ofReal (bestVertex n).2)⁻¹
        (((2 : ℝ≥0) ^ γ) ^ k * M₀) :=
    HasLpBoundWith.mono_measure (nuGammaDyadic_le_nuZero n A hη hγ₀.le k) hqB0 hM₀
  have hk_one (k : ℕ) :
      HasLpBoundWith n (nuGammaDyadic n A η γ k)
        (ENNReal.ofReal ((1, 1) : ℝ × ℝ).1)⁻¹ (ENNReal.ofReal ((1, 1) : ℝ × ℝ).2)⁻¹
        (C₁ * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) := by
    have hdiag : HasLpBoundWith n (nuGammaDyadic n A η γ k) 1 1
        (nuGammaDyadic n A η γ k Set.univ).toNNReal :=
      HasLpBoundWith.diag_of_isFiniteMeasure _ le_rfl
    simpa only [ENNReal.ofReal_one, inv_one] using
      HasLpBoundWith.mono_const (nuGammaDyadic_univ_le n A hη hγ₀.le k) hdiag
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let θ : ℝ := γ / (2 * (n : ℝ))
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hγ₀ h2n_pos, (div_lt_one h2n_pos).mpr hγ⟩
  have hD_eq : (1 - θ) • bestVertex n + θ • ((1, 1) : ℝ × ℝ) = vertexD n γ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, bestVertex_fst, vertexD_fst, θ]
      field_simp [hn_pos.ne', h2n2.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, bestVertex_snd, vertexD_snd, θ]
      field_simp [hn_pos.ne', h2n2.ne']; ring
  have hIcc_one : ((1, 1) : ℝ × ℝ).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      ((1, 1) : ℝ × ℝ).2 ∈ Set.Icc (0 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hIcc_D : (vertexD n γ).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (vertexD n γ).2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hD_eq]
    exact ⟨convex_Icc 0 1 hbest₁ hIcc_one.1 (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ),
      convex_Icc 0 1 hbest₂ hIcc_one.2 (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)⟩
  let M_D : ℝ≥0 := M₀ ^ (1 - θ) * C₁ ^ θ
  have hk_D (k : ℕ) :
      HasLpBoundWith n (nuGammaDyadic n A η γ k)
        (ENNReal.ofReal (vertexD n γ).1)⁻¹ (ENNReal.ofReal (vertexD n γ).2)⁻¹ M_D := by
    have hinterp := hasLpBoundWith_interpolate_pair ⟨hbest₁, hbest₂⟩ hIcc_one hθ
      (hk_best k) (hk_one k)
    rw [hD_eq] at hinterp
    have hconst : (((2 : ℝ≥0) ^ γ) ^ k * M₀) ^ (1 - θ) *
        (C₁ * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ θ = M_D := by
      have h1 : (((2 : ℝ≥0) ^ γ) ^ k) ^ (1 - θ) * (((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ θ = 1 := by
        ext
        push_cast
        rw [← Real.rpow_natCast ((2 : ℝ) ^ γ) k, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2 * n - γ)) k,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_add zero_lt_two]
        have hexp : γ * (k : ℝ) * (1 - θ) + -((2 * (n : ℝ) - γ) * ((k : ℝ) * θ)) = 0 := by
          dsimp [θ]; field_simp [h2n_pos.ne']; ring
        rw [hexp, Real.rpow_zero]
      calc (((2 : ℝ≥0) ^ γ) ^ k * M₀) ^ (1 - θ) *
            (C₁ * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ θ
          = ((((2 : ℝ≥0) ^ γ) ^ k) ^ (1 - θ) * (((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ θ) *
              (M₀ ^ (1 - θ) * C₁ ^ θ) := by
            rw [NNReal.mul_rpow, NNReal.mul_rpow]; ring
        _ = M_D := by rw [h1, one_mul]
    rwa [hconst] at hinterp
  let zτ : ℝ × ℝ := (1 - τ) • vertexD n γ + τ • ((1, 1) : ℝ × ℝ)
  let r : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ ((2 * (n : ℝ) - γ) * τ)
  let C₂ : ℝ≥0 := M_D ^ (1 - τ) * C₁ ^ τ
  let M : ℕ → ℝ≥0 := fun k ↦ C₂ * r ^ k
  have hk_τ (k : ℕ) :
      HasLpBoundWith n (nuGammaDyadic n A η γ k)
        (ENNReal.ofReal zτ.1)⁻¹ (ENNReal.ofReal zτ.2)⁻¹ (M k) := by
    have hinterp := hasLpBoundWith_interpolate_pair hIcc_D hIcc_one hτ (hk_D k) (hk_one k)
    have hconst : M_D ^ (1 - τ) * (C₁ * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ τ = M k := by
      have hrk : (((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ τ = r ^ k := by
        ext
        dsimp only [r]
        push_cast
        rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2 * n - γ)) k,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ ((2 * n - γ) * τ)) k,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hC₁r : (C₁ * ((2⁻¹ : ℝ≥0) ^ (2 * n - γ)) ^ k) ^ τ = C₁ ^ τ * r ^ k := by
        rw [NNReal.mul_rpow, hrk]
      dsimp only [M, C₂]
      rw [hC₁r]; ring
    rwa [hconst] at hinterp
  have hr_lt : r < 1 := by
    change (r : ℝ) < (1 : ℝ)
    exact Real.rpow_lt_one (by positivity) (by norm_num) (mul_pos (sub_pos.mpr hγ) hτ.1)
  have hM_sum : Summable M := by
    rw [← NNReal.summable_coe]
    exact (summable_geometric_of_lt_one (NNReal.coe_nonneg r) hr_lt).mul_left (C₂ : ℝ)
  have hqτ : 1 ≤ (ENNReal.ofReal zτ.2)⁻¹ := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_one.mpr
      (convex_Icc 0 1 hIcc_D.2 hIcc_one.2 (sub_nonneg.mpr hτ.2.le) hτ.1.le
        (sub_add_cancel 1 τ)).2)
  have hsum_bd : HasLpBoundWith n (nuGamma A η γ)
      (ENNReal.ofReal zτ.1)⁻¹ (ENNReal.ofReal zτ.2)⁻¹ (∑' k, M k) := by
    rw [hsum_eq]
    exact HasLpBoundWith.measure_sum hqτ hM_sum hk_τ
  rw [mem_typeSet_iff]
  refine ⟨convex_Icc 0 1 hIcc_D.1 hIcc_one.1 (sub_nonneg.mpr hτ.2.le) hτ.1.le
      (sub_add_cancel 1 τ),
    convex_Icc 0 1 hIcc_D.2 hIcc_one.2 (sub_nonneg.mpr hτ.2.le) hτ.1.le
      (sub_add_cancel 1 τ),
    hsum_bd.hasLpBoundedness⟩

end DyadicInterpolation

/-! ### 4. Trapezoid Coverage and Interior Characterization -/

section TrapezoidInterior

/-- **Theorem 6 lower-bound core** (`main.tex` L373–L377): assuming `bestVertex n` belongs to
$E_{\nu_0(A, \eta)}$ and $E_{\nu_0(-A, \eta(-\cdot))}$, every point of
$\mathrm{typeTrapezoid}\,n\,\gamma$ outside the closed segment $[D, D']$ belongs to
$E_{\nu_\gamma(A, \eta)}$. -/
theorem typeTrapezoid_sdiff_segment_subset_typeSet_of_bestVertex {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n)
    (hbest : bestVertex n ∈ typeSet n (nuGamma A η 0))
    (hbest_dual : bestVertex n ∈ typeSet n (nuGamma (-A) (fun y ↦ η (-y)) 0)) :
    typeTrapezoid n γ \ segment ℝ (vertexD n γ) (vertexDPrime n γ) ⊆
      typeSet n (nuGamma A η γ) := by
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀.le hγ
  intro z ⟨hz_trap, hz_nseg⟩
  rw [mem_typeTrapezoid_iff hn hγ₀ hγ] at hz_trap
  rcases hz_trap with ⟨h₁, h₂, h₃, h₄⟩
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hsub_pos : 0 < 2 * (n : ℝ) - γ := sub_pos.mpr hγ
  rw [div_le_iff₀ h2n1] at h₃
  let s : ℝ := (2 * (n : ℝ) + 2) * (z.1 - z.2) / (2 * (n : ℝ) - γ)
  have hs₀ : 0 ≤ s := div_nonneg (mul_nonneg h2n2.le (sub_nonneg.mpr h₁)) hsub_pos.le
  have hs₁ : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one hsub_pos]
    have h₄' : z.1 - z.2 ≤ (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by linarith
    rwa [le_div_iff₀' h2n2] at h₄'
  let L₁ : ℝ := (2 * (n : ℝ) + 1) * z.2 - z.1
  let L₂ : ℝ := 2 * (n : ℝ) + z.2 - (2 * (n : ℝ) + 1) * z.1
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; linarith
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; linarith
  have hL_sum : L₁ + L₂ = (1 - s) * (2 * (n : ℝ)) + s * γ := by
    dsimp [L₁, L₂, s]; field_simp [hsub_pos.ne']; ring
  have hL_pos : 0 < L₁ + L₂ := by
    rw [hL_sum]
    rcases eq_or_lt_of_le hs₀ with hs_zero | hs_pos
    · rw [← hs_zero]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₁) (by positivity))
        (mul_pos hs_pos hγ₀)
  let t : ℝ := L₁ / (L₁ + L₂)
  have ht₀ : 0 ≤ t := div_nonneg hL₁ hL_pos.le
  have ht₁ : t ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
  have hD_L1 : (2 * (n : ℝ) + 1) * (vertexD n γ).2 - (vertexD n γ).1 = γ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD_L2 : 2 * (n : ℝ) + (vertexD n γ).2 - (2 * (n : ℝ) + 1) * (vertexD n γ).1 = 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD'_L1 : (2 * (n : ℝ) + 1) * (vertexDPrime n γ).2 - (vertexDPrime n γ).1 = 0 := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_L2]
  have hD'_L2 : 2 * (n : ℝ) + (vertexDPrime n γ).2 - (2 * (n : ℝ) + 1) * (vertexDPrime n γ).1 =
      γ := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_L1]
  let QD : ℝ × ℝ := s • vertexD n γ + (1 - s) • ((1, 1) : ℝ × ℝ)
  let QDp : ℝ × ℝ := s • vertexDPrime n γ + (1 - s) • ((0, 0) : ℝ × ℝ)
  let Q : ℝ × ℝ := (1 - t) • QDp + t • QD
  have hQ_L1 : (2 * (n : ℝ) + 1) * Q.2 - Q.1 = L₁ := by
    have hQD_1 : (2 * (n : ℝ) + 1) * QD.2 - QD.1 = s * γ + (1 - s) * (2 * (n : ℝ)) := by
      simp only [QD, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination s * hD_L1
    have hQDp_1 : (2 * (n : ℝ) + 1) * QDp.2 - QDp.1 = 0 := by
      simp only [QDp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination s * hD'_L1
    have hQ_step : (2 * (n : ℝ) + 1) * Q.2 - Q.1 =
        (1 - t) * ((2 * (n : ℝ) + 1) * QDp.2 - QDp.1) +
          t * ((2 * (n : ℝ) + 1) * QD.2 - QD.1) := by
      simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hQ_step, hQD_1, hQDp_1, mul_zero, zero_add, mul_comm, add_comm (s * γ), ← hL_sum]
    exact mul_div_cancel₀ _ hL_pos.ne'
  have hQ_L2 : 2 * (n : ℝ) + Q.2 - (2 * (n : ℝ) + 1) * Q.1 = L₂ := by
    have hQD_2 : 2 * (n : ℝ) + QD.2 - (2 * (n : ℝ) + 1) * QD.1 = 0 := by
      simp only [QD, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hs_eq : 2 * (n : ℝ) = s * (2 * (n : ℝ)) + (1 - s) * (2 * (n : ℝ)) := by ring
      linear_combination s * hD_L2 + hs_eq
    have hQDp_2 : 2 * (n : ℝ) + QDp.2 - (2 * (n : ℝ) + 1) * QDp.1 =
        s * γ + (1 - s) * (2 * (n : ℝ)) := by
      simp only [QDp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hs_eq : 2 * (n : ℝ) = s * (2 * (n : ℝ)) + (1 - s) * (2 * (n : ℝ)) := by ring
      linear_combination s * hD'_L2 + hs_eq
    have hQ_step : 2 * (n : ℝ) + Q.2 - (2 * (n : ℝ) + 1) * Q.1 =
        (1 - t) * (2 * (n : ℝ) + QDp.2 - (2 * (n : ℝ) + 1) * QDp.1) +
          t * (2 * (n : ℝ) + QD.2 - (2 * (n : ℝ) + 1) * QD.1) := by
      simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have ht_eq : 2 * (n : ℝ) = (1 - t) * (2 * (n : ℝ)) + t * (2 * (n : ℝ)) := by ring
      linear_combination ht_eq
    have h1t : 1 - t = L₂ / (L₁ + L₂) := by
      dsimp [t]; rw [one_sub_div hL_pos.ne', add_sub_cancel_left]
    rw [hQ_step, hQD_2, hQDp_2, mul_zero, add_zero, h1t, mul_comm, add_comm (s * γ), ← hL_sum]
    exact mul_div_cancel₀ _ hL_pos.ne'
  have hdet_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 - 1 := by nlinarith
  have hQ_eq : Q = z := by
    dsimp [L₁, L₂] at hQ_L1 hQ_L2
    have h1 : ((2 * (n : ℝ) + 1) ^ 2 - 1) * (Q.1 - z.1) = 0 := by
      linear_combination hQ_L1 - (2 * (n : ℝ) + 1) * hQ_L2
    have h2 : ((2 * (n : ℝ) + 1) ^ 2 - 1) * (Q.2 - z.2) = 0 := by
      linear_combination (2 * (n : ℝ) + 1) * hQ_L1 - hQ_L2
    ext
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet_pos.ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdet_pos.ne')
  have hs_lt : s < 1 := by
    refine lt_of_le_of_ne hs₁ fun hs_eq ↦ hz_nseg ?_
    rw [segment_symm, segment_eq_image]
    refine ⟨t, ⟨ht₀, ht₁⟩, ?_⟩
    rw [← hQ_eq]
    simp [Q, QD, QDp, hs_eq]
  have hQD_mem : QD ∈ typeSet n (nuGamma A η γ) := by
    rcases eq_or_lt_of_le hs₀ with hs_zero | hs_pos
    · have hQD_one : QD = (1, 1) := by simp [QD, ← hs_zero]
      rw [hQD_one]
      exact mem_typeSet_diag_of_isFiniteMeasure _ ⟨zero_le_one, le_rfl⟩
    · have hτ : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs_lt, by linarith⟩
      have hQD_eq : QD = (1 - (1 - s)) • vertexD n γ + (1 - s) • ((1, 1) : ℝ × ℝ) := by
        simp [QD]
      rw [hQD_eq]
      exact segment_D_one_subset_typeSet_of_bestVertex hn A hη hγ₀ hγ hbest hτ
  have hQDp_mem : QDp ∈ typeSet n (nuGamma A η γ) := by
    rcases eq_or_lt_of_le hs₀ with hs_zero | hs_pos
    · have hQDp_zero : QDp = (0, 0) := by simp [QDp, ← hs_zero]
      rw [hQDp_zero]
      exact mem_typeSet_diag_of_isFiniteMeasure _ ⟨le_rfl, zero_le_one⟩
    · have hτ : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs_lt, by linarith⟩
      let R : ℝ × ℝ := (1 - (1 - s)) • vertexD n γ + (1 - s) • ((1, 1) : ℝ × ℝ)
      have hR_mem : R ∈ typeSet n (nuGamma (-A) (fun y ↦ η (-y)) γ) :=
        segment_D_one_subset_typeSet_of_bestVertex hn (-A) hη.comp_neg hγ₀ hγ hbest_dual hτ
      have hdual := mem_typeSet_nuGamma_dual hn A hη hγ₀.le hγ hR_mem
      have hQDp_eq : (1 - R.2, 1 - R.1) = QDp := by
        ext <;> simp [R, QDp, vertexDPrime_fst, vertexDPrime_snd] <;> ring
      rwa [hQDp_eq] at hdual
  rw [← hQ_eq]
  exact convex_typeSet n (nuGamma A η γ) hQDp_mem hQD_mem (sub_nonneg.mpr ht₁) ht₀
    (sub_add_cancel 1 t)

/-- Nonemptiness of the interior of `typeTrapezoid n γ` for $1 \le n$ and $0 < \gamma < 2n$. -/
theorem interior_typeTrapezoid_nonempty {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ : γ < 2 * n) : (interior (typeTrapezoid n γ)).Nonempty := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  let U : Set (ℝ × ℝ) :=
    {w | w.2 < w.1 ∧ (2 * (n : ℝ) + 1) * w.1 - 2 * (n : ℝ) < w.2 ∧
      w.1 / (2 * (n : ℝ) + 1) < w.2 ∧ w.1 - (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) < w.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_snd continuous_fst).inter
      ((isOpen_lt (by fun_prop) continuous_snd).inter
        ((isOpen_lt (by fun_prop) continuous_snd).inter
          (isOpen_lt (by fun_prop) continuous_snd)))
  have hU_sub : U ⊆ typeTrapezoid n γ := fun w hw ↦
    (mem_typeTrapezoid_iff hn hγ₀ hγ).mpr ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  let δ : ℝ := (2 * (n : ℝ) - γ) / (4 * (n : ℝ) + 4)
  let z₀ : ℝ × ℝ := (1 / 2, 1 / 2 - δ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hγ) (by positivity)
  have hδ_lt_frac : δ < (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) h2n2]
    nlinarith [sub_pos.mpr hγ]
  have hδ_lt_n : δ < (n : ℝ) := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hδ_lt_div : δ < (n : ℝ) / (2 * (n : ℝ) + 1) := by
    have hlt1 : δ < (n : ℝ) / (2 * (n : ℝ) + 2) := by
      dsimp [δ]
      rw [div_lt_div_iff₀ (by positivity) h2n2]
      nlinarith
    have hlt2 : (n : ℝ) / (2 * (n : ℝ) + 2) < (n : ℝ) / (2 * (n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ h2n2 h2n1]
      nlinarith
    exact hlt1.trans hlt2
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith, ?_, by dsimp [z₀]; linarith⟩
    dsimp [z₀]
    have hdiv_eq : (1 / 2 : ℝ) / (2 * (n : ℝ) + 1) + (n : ℝ) / (2 * (n : ℝ) + 1) = 1 / 2 := by
      field_simp [h2n1.ne']; ring
    linarith
  exact ⟨z₀, interior_maximal hU_sub hU_open hz₀_mem⟩

/-- Any set sandwiched between $\mathrm{typeTrapezoid}\,n\,\gamma \setminus [D, D']$ and
$\mathrm{typeTrapezoid}\,n\,\gamma$ has the same interior as $\mathrm{typeTrapezoid}\,n\,\gamma$.
-/
theorem interior_eq_interior_typeTrapezoid {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ : γ < 2 * n) {E : Set (ℝ × ℝ)}
    (h_low : typeTrapezoid n γ \ segment ℝ (vertexD n γ) (vertexDPrime n γ) ⊆ E)
    (h_up : E ⊆ typeTrapezoid n γ) :
    interior E = interior (typeTrapezoid n γ) := by
  refine subset_antisymm (interior_mono h_up)
    (interior_maximal (fun z hz ↦ h_low ?_) isOpen_interior)
  refine ⟨interior_subset hz, fun hz_seg ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hD_diff : (vertexD n γ).1 - (vertexD n γ).2 = (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD'_diff : (vertexDPrime n γ).1 - (vertexDPrime n γ).2 =
      (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_diff]
  rw [segment_eq_image] at hz_seg
  obtain ⟨t, _, rfl⟩ := hz_seg
  have hz_diff : ((1 - t) • vertexD n γ + t • vertexDPrime n γ).1 -
      ((1 - t) • vertexD n γ + t • vertexDPrime n γ).2 =
      (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 - t) * hD_diff + t * hD'_diff
  let z₀ : ℝ × ℝ := (1 - t) • vertexD n γ + t • vertexDPrime n γ
  have hnhds : typeTrapezoid n γ ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.mp hz
  have hcont : ContinuousAt (fun ε : ℝ ↦ (z₀.1 + ε, z₀.2)) 0 :=
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt
  have h0 : (fun ε : ℝ ↦ (z₀.1 + ε, z₀.2)) 0 = z₀ := by ext <;> simp
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (z₀.1 + ε, z₀.2) ∈ typeTrapezoid n γ :=
    hcont.eventually (by rw [h0]; exact hnhds)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hmem : (z₀.1 + δ / 2, z₀.2) ∈ typeTrapezoid n γ := hδ_ball hdist
  have hfrac := ((mem_typeTrapezoid_iff hn hγ₀ hγ).mp hmem).2.2.2
  dsimp only at hfrac
  linarith [hz_diff, half_pos hδ_pos]

/-- Interior characterization for $E_{\nu_\gamma}$ (`main.tex` Theorem 6):
$\mathrm{int}(E_{\nu_\gamma}) = \mathrm{int}(\mathrm{typeTrapezoid}\,n\,\gamma)$. -/
theorem interior_typeSet_eq_interior_typeTrapezoid {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n)
    (hbest : bestVertex n ∈ typeSet n (nuGamma A η 0))
    (hbest_dual : bestVertex n ∈ typeSet n (nuGamma (-A) (fun y ↦ η (-y)) 0)) :
    interior (typeSet n (nuGamma A η γ)) = interior (typeTrapezoid n γ) :=
  interior_eq_interior_typeTrapezoid hn hγ₀ hγ
    (typeTrapezoid_sdiff_segment_subset_typeSet_of_bestVertex hn A hη hγ₀ hγ hbest hbest_dual)
    (typeSet_nuGamma_subset_typeTrapezoid hn A hη hγ₀ hγ)

/-- Nonemptiness of $\mathrm{int}(E_{\nu_\gamma})$ under `bestVertex` membership in
$E_{\nu_0}$. -/
theorem interior_typeSet_nonempty {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n)
    (hbest : bestVertex n ∈ typeSet n (nuGamma A η 0))
    (hbest_dual : bestVertex n ∈ typeSet n (nuGamma (-A) (fun y ↦ η (-y)) 0)) :
    (interior (typeSet n (nuGamma A η γ))).Nonempty := by
  rw [interior_typeSet_eq_interior_typeTrapezoid hn A hη hγ₀ hγ hbest hbest_dual]
  exact interior_typeTrapezoid_nonempty hn hγ₀ hγ

end TrapezoidInterior

end Papers.arxiv_2001_06936
