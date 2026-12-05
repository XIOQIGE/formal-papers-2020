module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.GaussianCorrelation.Royen
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Concentration, Bellec Localized Width, Sub-Gamma Maxima, and Tail/Net Bounds

Concentration and Gaussian-process bounds supporting the four concrete Gaussian applications of
Chinot, Löffler, and van de Geer (`arXiv:2012.00807`, Section 3 and Appendices A–C):

- **Bellec (2019) Proposition 1** (localized Gaussian width of a finite convex hull and rescaled
  `Σ^{1/2}` corollary): `integral_sSup_inner_l1Ball_inter_le_bellec`,
  `integral_sSup_inner_sqrt_l1Ball_le_bellec`.
- **Sub-gamma and `χ²` maximal expectation bounds** (Boucheron–Lugosi–Massart Theorem 2.5 and
  Example 2.7): `integral_sup'_le_of_hasSubGammaMGF`,
  `integral_sup'_groupNormSq_stdGaussian_le`.
- **Tail and net bounds**: Gaussian lower tail (`measureReal_abs_le_gaussianReal_le`), sphere
  `ε`-net (`exists_sphere_eps_net_three_div`), Gaussian matrix row-norm tail
  (`measureReal_max_row_norm_gt_two_sqrt_stdGaussianMatrix_le`), Laurent–Massart `χ²` lower tail
  (`measureReal_chiSquared_le_sub_le`), and Davidson–Szarek operator norm bounds
  (`integral_opNorm_stdGaussianMatrix_le`, `measureReal_opNorm_stdGaussianMatrix_gt_le`).

## Main declarations

- `Papers.arxiv_2012_00807.integral_sSup_inner_l1Ball_inter_le_bellec`,
  `Papers.arxiv_2012_00807.integral_sSup_inner_sqrt_l1Ball_le_bellec`.
- `Papers.arxiv_2012_00807.integral_sup'_le_of_hasSubGammaMGF`,
  `Papers.arxiv_2012_00807.integral_sup'_groupNormSq_stdGaussian_le`.
- `Papers.arxiv_2012_00807.measureReal_abs_le_gaussianReal_le`,
  `Papers.arxiv_2012_00807.exists_sphere_eps_net_three_div`,
  `Papers.arxiv_2012_00807.measureReal_max_row_norm_gt_two_sqrt_stdGaussianMatrix_le`,
  `Papers.arxiv_2012_00807.measureReal_chiSquared_le_sub_le`,
  `Papers.arxiv_2012_00807.integral_opNorm_stdGaussianMatrix_le`,
  `Papers.arxiv_2012_00807.measureReal_opNorm_stdGaussianMatrix_gt_le`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Section 5 (`lines 900–906`, `988–995`, `1066–1072`) and Appendices A–C (`lines 1116–1214`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Bellec (2019) Proposition 1 — Localized Gaussian Width of a Finite Convex Hull -/

section BellecGaussianWidth

private lemma integral_infDist_stdGaussian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hA_pos : 0 < (stdGaussian E).real A) :
    ∫ g, Metric.infDist g A ∂(stdGaussian E) ≤
      Real.sqrt (2 * Real.log (((stdGaussian E).real A)⁻¹)) := by
  set M : ℝ := ∫ g, Metric.infDist g A ∂(stdGaussian E)
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ Metric.infDist_nonneg
  have hlip : LipschitzWith 1 (fun g : E ↦ -Metric.infDist g A) :=
    (Metric.lipschitz_infDist_pt A).neg
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hM_nonneg
  have hsub : A ⊆
      {g : E | M ≤ -Metric.infDist g A - ∫ y, -Metric.infDist y A ∂(stdGaussian E)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hg, neg_zero, zero_sub, integral_neg,
      neg_neg, M, le_refl]
  have hA_le : (stdGaussian E).real A ≤ Real.exp (-M ^ 2 / 2) := by
    refine (measureReal_mono hsub).trans (hconc.trans_eq ?_)
    simp only [NNReal.coe_one, one_pow, mul_one]
  have hlog : M ^ 2 ≤ 2 * Real.log (((stdGaussian E).real A)⁻¹) := by
    have h1 : Real.log ((stdGaussian E).real A) ≤ -M ^ 2 / 2 := by
      rw [← Real.log_exp (-M ^ 2 / 2)]; exact Real.log_le_log hA_pos hA_le
    rw [Real.log_inv]; linarith
  rw [← Real.sqrt_sq hM_nonneg]
  exact Real.sqrt_le_sqrt hlog

private lemma measureReal_abs_inner_le_stdGaussian_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t ^ 2 / 2) ≤ (stdGaussian E).real {y : E | |⟪y, u⟫_ℝ| ≤ t} := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [show {y : E | |⟪y, (0 : E)⟫_ℝ| ≤ t} = Set.univ from by ext y; simp [ht], probReal_univ]
    linarith [Real.exp_pos (-t ^ 2 / 2)]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hlaw : (stdGaussian E).map (fun y : E ↦ ⟪y, u⟫_ℝ) =
      gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩ := by
    let L : StrongDual ℝ E := innerSL ℝ u
    have hL : (L : E → ℝ) = fun y ↦ ⟪y, u⟫_ℝ := by
      ext y; simp [L, innerSL_apply_apply, real_inner_comm]
    rw [← hL, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
    congr 1; ext; simp only [Real.coe_toNNReal _ (sq_nonneg _)]; rfl
  have hmeas_set : MeasurableSet (Set.Icc (-t) t) := measurableSet_Icc
  have hpre : (fun y : E ↦ ⟪y, u⟫_ℝ) ⁻¹' Set.Icc (-t) t = {y : E | |⟪y, u⟫_ℝ| ≤ t} := by
    ext y; simp [abs_le]
  rw [← hpre, ← map_measureReal_apply (by fun_prop) hmeas_set, hlaw]
  have hnorm_map : gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩ =
      (gaussianReal 0 1).map (fun z : ℝ ↦ ‖u‖ * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
  rw [hnorm_map, map_measureReal_apply (by fun_prop) hmeas_set]
  have hpre2 : Set.Icc (-t / ‖u‖) (t / ‖u‖) ⊆ (fun z : ℝ ↦ ‖u‖ * z) ⁻¹' Set.Icc (-t) t := by
    intro z hz; simp only [Set.mem_preimage, Set.mem_Icc] at hz ⊢
    exact ⟨calc -t = ‖u‖ * (-t / ‖u‖) := by field_simp [hu_pos.ne']
        _ ≤ ‖u‖ * z := mul_le_mul_of_nonneg_left hz.1 hu_pos.le,
      calc ‖u‖ * z ≤ ‖u‖ * (t / ‖u‖) := mul_le_mul_of_nonneg_left hz.2 hu_pos.le
        _ = t := by field_simp [hu_pos.ne']⟩
  refine le_trans ?_ (measureReal_mono hpre2)
  have ht_ge : t ≤ t / ‖u‖ := le_div_self ht hu_pos hu
  have hsub_t : Set.Icc (-t) t ⊆ Set.Icc (-t / ‖u‖) (t / ‖u‖) := fun z hz ↦ by
    simp only [Set.mem_Icc] at hz ⊢; exact ⟨by rw [neg_div]; linarith, hz.2.trans ht_ge⟩
  refine le_trans ?_ (measureReal_mono hsub_t)
  have hcompl : (gaussianReal 0 1).real (Set.Icc (-t) t) =
      1 - (gaussianReal 0 1).real (Set.Icc (-t) t)ᶜ := by
    rw [probReal_compl_eq_one_sub measurableSet_Icc]; ring
  rw [hcompl]
  have hcompl_sub : (Set.Icc (-t) t)ᶜ ⊆ Set.Ioi t ∪ Set.Iio (-t) := fun z hz ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hz
    rcases hz with h | h <;> [exact Or.inr h; exact Or.inl h]
  have hneg_tail : (gaussianReal 0 1).real (Set.Iio (-t)) = gaussianQ t := by
    have hpre_neg : (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi t = Set.Iio (-t) := by ext z; simp
    rw [← hpre_neg, ← map_measureReal_apply measurable_neg measurableSet_Ioi,
      gaussianReal_map_neg, neg_zero, gaussianQ_eq_measureReal_Ioi]
  have htail_le : (gaussianReal 0 1).real (Set.Icc (-t) t)ᶜ ≤ Real.exp (-t ^ 2 / 2) :=
    calc (gaussianReal 0 1).real (Set.Icc (-t) t)ᶜ
        ≤ (gaussianReal 0 1).real (Set.Ioi t ∪ Set.Iio (-t)) := measureReal_mono hcompl_sub
      _ ≤ (gaussianReal 0 1).real (Set.Ioi t) + (gaussianReal 0 1).real (Set.Iio (-t)) :=
          measureReal_union_le _ _
      _ = 2 * gaussianQ t := by rw [← gaussianQ_eq_measureReal_Ioi, hneg_tail, two_mul]
      _ ≤ 2 * ((1 / 2) * Real.exp (-t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two ht) zero_le_two
      _ = Real.exp (-t ^ 2 / 2) := by ring
  linarith

private lemma integral_norm_stdGaussian_le {p : ℕ} :
    ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
      Real.sqrt p := by
  have hch := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin p))
  rw [finrank_euclideanSpace_fin] at hch
  have hmap : ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∫ r : ℝ, r ∂((stdGaussian (EuclideanSpace ℝ (Fin p))).map norm) :=
    (integral_map continuous_norm.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmap, hch]
  simpa using TauCeti.Probability.integral_id_chiMeasure_le (k := (p : ℝ)) zero_le_one

/-- **Bellec (2019) Proposition 1** (localized Gaussian width of the convex hull of `2p` unit
vectors): for `p > 0`, vectors `u : Fin p → EuclideanSpace ℝ (Fin p)` with `‖u j‖ ≤ 1`, and
`s > 0`, let `S = {v | (∃ h, ∑ j, |h j| ≤ 1 ∧ v = ∑ j, h j • u j) ∧ ‖v‖ ≤ s}`. Then
`E_g sup_{v ∈ S} ⟪g, v⟫ ≤ 4 * √(max (log (8 * e * p * s²)) 1)`. -/
theorem integral_sSup_inner_l1Ball_inter_le_bellec {p : ℕ} (hp : 0 < p)
    (u : Fin p → EuclideanSpace ℝ (Fin p)) (hu : ∀ j, ‖u j‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    let S : Set (EuclideanSpace ℝ (Fin p)) :=
      {v | (∃ h : Fin p → ℝ, (∑ j, |h j| ≤ 1) ∧ v = ∑ j, h j • u j) ∧ ‖v‖ ≤ s}
    ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
      4 * Real.sqrt (max (Real.log (8 * Real.exp 1 * p * s ^ 2)) 1) := by
  intro S
  have hS_ne : S.Nonempty := ⟨0, ⟨0, by simp, by simp⟩, by simpa using hs.le⟩
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
    exact ⟨s, fun v hv ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2⟩
  have hint_LHS : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    integrable_sSup_inner_stdGaussian hS_ne hS_bdd
  set L : ℝ := max (Real.log (8 * Real.exp 1 * p * s ^ 2)) 1
  have hL1 : 1 ≤ L := le_max_right _ _
  by_cases hsmall : 2 * (p : ℝ) * s ^ 2 ≤ 2
  · have hpt_cs (g : EuclideanSpace ℝ (Fin p)) :
        sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ≤ s * ‖g‖ := by
      refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨v, hv, rfl⟩
      calc ⟪g, v⟫_ℝ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
        _ ≤ ‖g‖ * s := mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
        _ = s * ‖g‖ := mul_comm _ _
    have hnorm_int : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖g‖)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin p)))).norm
    have hps_le : s * Real.sqrt p ≤ 1 := by
      have h1 : (s * Real.sqrt p) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; linarith
      nlinarith [mul_nonneg hs.le (Real.sqrt_nonneg p)]
    calc ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
        ≤ ∫ g, s * ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
          integral_mono hint_LHS (hnorm_int.const_mul s) hpt_cs
      _ = s * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := integral_const_mul _ _
      _ ≤ s * Real.sqrt p := mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le hs.le
      _ ≤ 1 := hps_le
      _ ≤ 4 * Real.sqrt L := by linarith [Real.one_le_sqrt.mpr hL1]
  · push Not at hsmall
    set M : ℝ := 2 * (p : ℝ) * s ^ 2
    have hM_gt2 : 2 < M := hsmall
    have hM_pos : 0 < M := lt_trans (by norm_num) hM_gt2
    set t : ℝ := Real.sqrt (2 * Real.log M)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have htsq : t ^ 2 / 2 = Real.log M := by
      have hlogM_nonneg : 0 ≤ Real.log M := (Real.log_pos (by linarith)).le
      rw [Real.sq_sqrt (by positivity)]; ring
    have hexp_t : Real.exp (-t ^ 2 / 2) = M⁻¹ := by
      rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, htsq, Real.exp_neg, Real.exp_log hM_pos]
    let K : Fin p → Set (EuclideanSpace ℝ (Fin p)) := fun j ↦ {y | |⟪y, u j⟫_ℝ| ≤ t}
    let A : Set (EuclideanSpace ℝ (Fin p)) := ⋂ j : Fin p, K j
    have hK_meas (j : Fin p) : MeasurableSet (K j) :=
      (isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const))
        continuous_const).measurableSet
    have hK_conv (j : Fin p) : Convex ℝ (K j) := by
      intro x hx y hy a b ha hb hab
      simp only [K, Set.mem_ofPred_eq] at hx hy ⊢
      calc |⟪a • x + b • y, u j⟫_ℝ|
          = |a * ⟪x, u j⟫_ℝ + b * ⟪y, u j⟫_ℝ| := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        _ ≤ |a * ⟪x, u j⟫_ℝ| + |b * ⟪y, u j⟫_ℝ| := abs_add_le _ _
        _ = a * |⟪x, u j⟫_ℝ| + b * |⟪y, u j⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * t + b * t := by gcongr
        _ = (a + b) * t := (add_mul a b t).symm
        _ = t := by rw [hab, one_mul]
    have hK_sym (j : Fin p) : ∀ x ∈ K j, -x ∈ K j := fun x hx ↦ by
      simpa [K, inner_neg_left, abs_neg] using hx
    have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric
      (stdGaussian (EuclideanSpace ℝ (Fin p))) integral_id_stdGaussian
      (Finset.univ : Finset (Fin p)) (fun j _ ↦ hK_meas j) (fun j _ ↦ hK_conv j)
      (fun j _ ↦ hK_sym j)
    have hA_eq_biInter : A = ⋂ j ∈ (Finset.univ : Finset (Fin p)), K j := by ext y; simp [A]
    have hprod_le : ∏ j : Fin p, (stdGaussian (EuclideanSpace ℝ (Fin p))).real (K j) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin p))).real A := by
      rw [hA_eq_biInter, measureReal_def]; simp_rw [measureReal_def]; rw [← ENNReal.toReal_prod]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hroyen
    have hK_real (j : Fin p) : 1 - M⁻¹ ≤ (stdGaussian (EuclideanSpace ℝ (Fin p))).real (K j) := by
      rw [← hexp_t]; exact measureReal_abs_inner_le_stdGaussian_ge (hu j) ht_nonneg
    have hM_inv_le_half : M⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hM_inv_nonneg : 0 ≤ M⁻¹ := by positivity
    have h1m_nonneg : 0 ≤ 1 - M⁻¹ := by linarith
    have h1m_pos : 0 < 1 - M⁻¹ := by linarith
    have hA_lower : (1 - M⁻¹) ^ p ≤ (stdGaussian (EuclideanSpace ℝ (Fin p))).real A := by
      calc (1 - M⁻¹) ^ p = ∏ _j : Fin p, (1 - M⁻¹) := by simp
        _ ≤ ∏ j : Fin p, (stdGaussian (EuclideanSpace ℝ (Fin p))).real (K j) := by
            gcongr with j _
            exact hK_real j
        _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin p))).real A := hprod_le
    have hneg_log : -Real.log (1 - M⁻¹) ≤ 2 * M⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (x := (1 - M⁻¹)⁻¹) (inv_pos.mpr h1m_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - M⁻¹)⁻¹ - 1 ≤ 2 * M⁻¹ := by
        rw [inv_eq_one_div, div_sub_one h1m_pos.ne', div_le_iff₀ h1m_pos]
        nlinarith [hM_inv_le_half, hM_inv_nonneg]
      linarith
    have hA_exp_lower :
        Real.exp (-(s ^ 2)⁻¹) ≤ (stdGaussian (EuclideanSpace ℝ (Fin p))).real A := by
      refine le_trans ?_ hA_lower
      rw [← Real.exp_log (pow_pos h1m_pos p), Real.exp_le_exp, Real.log_pow]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have h1 : (p : ℝ) * (2 * M⁻¹) ≤ (s ^ 2)⁻¹ := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hM_pos, inv_mul_eq_div,
          le_div_iff₀ (sq_pos_of_pos hs)]
        dsimp [M]; ring_nf; rfl
      linarith [mul_le_mul_of_nonneg_left hneg_log hp_pos.le]
    have hA_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin p))).real A :=
      lt_of_lt_of_le (Real.exp_pos _) hA_exp_lower
    have hdist_int_le :
        s * ∫ g, Metric.infDist g A ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤ Real.sqrt 2 := by
      have hinf := integral_infDist_stdGaussian_le hA_pos
      have hlog_inv :
          Real.log (((stdGaussian (EuclideanSpace ℝ (Fin p))).real A)⁻¹) ≤ (s ^ 2)⁻¹ := by
        rw [Real.log_inv, neg_le, ← Real.log_exp (-(s ^ 2)⁻¹)]
        exact Real.log_le_log (Real.exp_pos _) hA_exp_lower
      calc s * ∫ g, Metric.infDist g A ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
          ≤ s * Real.sqrt (2 * Real.log (((stdGaussian (EuclideanSpace ℝ (Fin p))).real A)⁻¹)) :=
            mul_le_mul_of_nonneg_left hinf hs.le
        _ ≤ s * Real.sqrt (2 * (s ^ 2)⁻¹) := by gcongr
        _ = Real.sqrt 2 := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_inv, Real.sqrt_sq hs.le]; field_simp [hs.ne']
    have hA_ne : A.Nonempty := ⟨0, Set.mem_iInter.mpr fun j ↦ by simp [K, ht_nonneg]⟩
    have hpt (g : EuclideanSpace ℝ (Fin p)) :
        sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ≤ t + s * Metric.infDist g A := by
      refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨v, ⟨⟨h, hh1, rfl⟩, hvs⟩, rfl⟩
      have ha_bound (a : EuclideanSpace ℝ (Fin p)) (ha : a ∈ A) :
          ⟪g, ∑ j, h j • u j⟫_ℝ ≤ t + s * dist g a := by
        have ha_t (j : Fin p) : |⟪a, u j⟫_ℝ| ≤ t := by simpa [A, K] using Set.mem_iInter.mp ha j
        have h1 : ⟪a, ∑ j, h j • u j⟫_ℝ ≤ t := by
          rw [inner_sum]
          calc ∑ j, ⟪a, h j • u j⟫_ℝ
              = ∑ j, h j * ⟪a, u j⟫_ℝ := Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right _ _ _
            _ ≤ ∑ j, |h j * ⟪a, u j⟫_ℝ| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
            _ = ∑ j, |h j| * |⟪a, u j⟫_ℝ| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
            _ ≤ ∑ j, |h j| * t := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (ha_t j) (abs_nonneg _)
            _ = (∑ j, |h j|) * t := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * t := mul_le_mul_of_nonneg_right hh1 ht_nonneg
            _ = t := one_mul t
        have h2 : ⟪g - a, ∑ j, h j • u j⟫_ℝ ≤ s * dist g a := by
          rw [dist_eq_norm]
          calc ⟪g - a, ∑ j, h j • u j⟫_ℝ
              ≤ ‖g - a‖ * ‖∑ j, h j • u j‖ := real_inner_le_norm _ _
            _ ≤ ‖g - a‖ * s := mul_le_mul_of_nonneg_left hvs (norm_nonneg _)
            _ = s * ‖g - a‖ := mul_comm _ _
        have hsplit :
            ⟪g, ∑ j, h j • u j⟫_ℝ = ⟪a, ∑ j, h j • u j⟫_ℝ + ⟪g - a, ∑ j, h j • u j⟫_ℝ := by
          rw [← inner_add_left, add_sub_cancel]
        linarith
      have hdist_le : (⟪g, ∑ j, h j • u j⟫_ℝ - t) / s ≤ Metric.infDist g A := by
        have : Nonempty ↑A := hA_ne.coe_sort
        rw [Metric.infDist_eq_iInf]
        refine le_ciInf fun ⟨a, ha⟩ ↦ ?_
        rw [div_le_iff₀ hs]; linarith [ha_bound a ha]
      rw [div_le_iff₀ hs] at hdist_le; linarith
    have hint_inf : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ Metric.infDist g A)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (show (stdGaussian (EuclideanSpace ℝ (Fin p))).LogSobolevInequality ((1 : ℝ≥0) : ℝ) by
        simpa using logSobolevInequality_stdGaussian (EuclideanSpace ℝ (Fin p)))
      |>.integrable_of_lipschitzWith (Metric.lipschitz_infDist_pt A)
    have hint_RHS : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ t + s * Metric.infDist g A)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (integrable_const t).add (hint_inf.const_mul s)
    have hmono :
        ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
          t + Real.sqrt 2 := by
      calc ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
          ≤ ∫ g, (t + s * Metric.infDist g A) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
            integral_mono hint_LHS hint_RHS hpt
        _ = t + s * ∫ g, Metric.infDist g A ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
            rw [integral_add (integrable_const t) (hint_inf.const_mul s), integral_const,
              integral_const_mul]; simp
        _ ≤ t + Real.sqrt 2 := by linarith
    have hM_le : M ≤ 8 * Real.exp 1 * p * s ^ 2 := by
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hps : 0 ≤ (p : ℝ) * s ^ 2 := by positivity
      calc M = 2 * ((p : ℝ) * s ^ 2) := by ring
        _ ≤ 8 * Real.exp 1 * ((p : ℝ) * s ^ 2) := by nlinarith
        _ = 8 * Real.exp 1 * p * s ^ 2 := by ring
    have hlog_le : Real.log M ≤ L := (Real.log_le_log hM_pos hM_le).trans (le_max_left _ _)
    have ht_le : t ≤ Real.sqrt 2 * Real.sqrt L := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
    have h2_le : Real.sqrt 2 ≤ Real.sqrt 2 * Real.sqrt L :=
      le_mul_of_one_le_right (Real.sqrt_nonneg 2) (Real.one_le_sqrt.mpr hL1)
    have h2sq_lt : 2 * Real.sqrt 2 ≤ 4 := by
      have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    calc ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S) ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
        ≤ t + Real.sqrt 2 := hmono
      _ ≤ 2 * Real.sqrt 2 * Real.sqrt L := by linarith
      _ ≤ 4 * Real.sqrt L := mul_le_mul_of_nonneg_right h2sq_lt (Real.sqrt_nonneg L)

/-- Rescaled corollary of Bellec (2019) Proposition 1 for `Σ^{1/2}`:
`E_g sup_{h ∈ B_1^p, ‖Σ^{1/2} h‖ ≤ r} ⟪g, Σ^{1/2} h⟫` is at most
`4 √(maxDiag * max (log (8 e p r² / maxDiag)) 1)`, where `∀ j, Σ j j ≤ maxDiag` (`0 < maxDiag`). -/
theorem integral_sSup_inner_sqrt_l1Ball_le_bellec {p : ℕ} (hp : 0 < p)
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosSemidef)
    {maxDiag r : ℝ} (hmax_pos : 0 < maxDiag)
    (hdiag : ∀ j : Fin p, C j j ≤ maxDiag) (hr : 0 < r) :
    let S : Set (EuclideanSpace ℝ (Fin p)) :=
      {h | (∑ j, |h j| ≤ 1) ∧ ‖(CFC.sqrt C).toEuclideanLin h‖ ≤ r}
    ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
      4 * Real.sqrt (maxDiag * max (Real.log (8 * Real.exp 1 * p * r ^ 2 / maxDiag)) 1) := by
  intro S
  let σ := Real.sqrt maxDiag
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hmax_pos
  have hσ_sq : σ ^ 2 = maxDiag := Real.sq_sqrt hmax_pos.le
  let u : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ σ⁻¹ • (CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j 1)
  have hu (j : Fin p) : ‖u j‖ ≤ 1 := by
    have hnorm_sq : ‖(CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
        C j j := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        cfcSqrt_toEuclideanLin_adjoint C]
      have hmul : (CFC.sqrt C).toEuclideanLin ((CFC.sqrt C).toEuclideanLin
          (EuclideanSpace.single j (1 : ℝ))) =
          C.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
        ext k
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          CFC.sqrt_mul_sqrt_self C hC.nonneg]
      rw [hmul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply]
    have hle : ‖(CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ≤ σ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]; exact Real.sqrt_le_sqrt (hdiag j)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
    calc σ⁻¹ * ‖(CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖
        ≤ σ⁻¹ * σ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hσ_pos.le)
      _ = 1 := inv_mul_cancel₀ hσ_pos.ne'
  let s : ℝ := r / σ
  have hs_pos : 0 < s := div_pos hr hσ_pos
  let S' : Set (EuclideanSpace ℝ (Fin p)) :=
    {v | (∃ h : Fin p → ℝ, (∑ j, |h j| ≤ 1) ∧ v = ∑ j, h j • u j) ∧ ‖v‖ ≤ s}
  have heq_img (g : EuclideanSpace ℝ (Fin p)) :
      (fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S =
        σ • ((fun v ↦ ⟪g, v⟫_ℝ) '' S') := by
    ext y; simp only [mem_image, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨h, ⟨hh1, hhr⟩, rfl⟩
      let v : EuclideanSpace ℝ (Fin p) := ∑ j, h j • u j
      have hv_eq : (CFC.sqrt C).toEuclideanLin h = σ • v := by
        have hexp : h = ∑ j : Fin p, h j • EuclideanSpace.single j (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc (CFC.sqrt C).toEuclideanLin h
            = (CFC.sqrt C).toEuclideanLin (∑ j, h j • EuclideanSpace.single j (1 : ℝ)) := by
              conv_lhs => rw [hexp]
          _ = ∑ j, h j • (CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
          _ = σ • ∑ j, h j • u j := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [u]; rw [smul_smul, smul_smul]
              congr 1; field_simp [hσ_pos.ne']
      have hv_norm : ‖v‖ ≤ s := by
        rw [hv_eq, norm_smul, Real.norm_of_nonneg hσ_pos.le] at hhr
        exact (le_div_iff₀' hσ_pos).mpr hhr
      exact ⟨⟪g, v⟫_ℝ, ⟨v, ⟨⟨h, hh1, rfl⟩, hv_norm⟩, rfl⟩, by rw [hv_eq, real_inner_smul_right]⟩
    · rintro ⟨_, ⟨v, ⟨⟨h_vec, hh1, rfl⟩, hv_norm⟩, rfl⟩, rfl⟩
      let h : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 h_vec
      have hexp : h = ∑ j : Fin p, h j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hv_eq : (CFC.sqrt C).toEuclideanLin h = σ • ∑ j, h_vec j • u j := by
        calc (CFC.sqrt C).toEuclideanLin h
            = (CFC.sqrt C).toEuclideanLin (∑ j, h j • EuclideanSpace.single j (1 : ℝ)) := by
              conv_lhs => rw [hexp]
          _ = ∑ j, h j • (CFC.sqrt C).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
          _ = σ • ∑ j, h_vec j • u j := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [u, h]; rw [smul_smul, smul_smul]
              congr 1; field_simp [hσ_pos.ne']
      have hhr : ‖(CFC.sqrt C).toEuclideanLin h‖ ≤ r := by
        rw [hv_eq, norm_smul, Real.norm_of_nonneg hσ_pos.le]
        exact (le_div_iff₀' hσ_pos).mp hv_norm
      exact ⟨h, ⟨hh1, hhr⟩, by rw [hv_eq, real_inner_smul_right]⟩
  have hsup_eq :
      (fun g ↦ sSup ((fun h ↦ ⟪g, (CFC.sqrt C).toEuclideanLin h⟫_ℝ) '' S)) =
        fun g ↦ σ * sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S') := by
    funext g; rw [heq_img g, Real.sSup_smul_of_nonneg hσ_pos.le, smul_eq_mul]
  rw [hsup_eq, integral_const_mul]
  have hbellec := integral_sSup_inner_l1Ball_inter_le_bellec hp u hu hs_pos
  have hs_sq : s ^ 2 = r ^ 2 / maxDiag := by dsimp [s]; rw [div_pow, hσ_sq]
  calc σ * ∫ g, sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' S') ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      ≤ σ * (4 * Real.sqrt (max (Real.log (8 * Real.exp 1 * p * s ^ 2)) 1)) :=
        mul_le_mul_of_nonneg_left hbellec hσ_pos.le
    _ = 4 * (Real.sqrt maxDiag *
          Real.sqrt (max (Real.log (8 * Real.exp 1 * p * r ^ 2 / maxDiag)) 1)) := by
        rw [hs_sq, show 8 * Real.exp 1 * p * (r ^ 2 / maxDiag) =
          8 * Real.exp 1 * p * r ^ 2 / maxDiag by ring]; simp only [σ]; ring
    _ = 4 * Real.sqrt (maxDiag * max (Real.log (8 * Real.exp 1 * p * r ^ 2 / maxDiag)) 1) := by
        rw [← Real.sqrt_mul hmax_pos.le]

end BellecGaussianWidth

/-! ### 2. Sub-Gamma and `χ²` Maximal Expectation Bounds (BLM Thm 2.5 & Ex. 2.7) -/

section SubGammaMaximal

private lemma continuous_finset_sup' {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  revert hs hf
  induction s using Finset.induction_on with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | @insert a s' ha ih =>
    intro hs hf
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun x ↦ (insert a s').sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s'.sup' hs' (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert hs' _]
      exact (hf a (Finset.mem_insert_self a s')).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  classical
  revert hs hf
  induction s using Finset.induction_on with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | @insert a s' ha ih =>
    intro hs hf
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun ω ↦ (insert a s').sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s'.sup' hs' (fun i ↦ f i ω)) from
          funext fun ω ↦ Finset.sup'_insert hs' _]
      exact (hf a (Finset.mem_insert_self a s')).sup
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Boucheron–Lugosi–Massart Theorem 2.5**: for any finite nonempty family `Y i` (`i ∈ s`) with
`HasSubGammaMGF (Y i) v c P` on a probability space `(Ω, P)`,
`∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂P ≤ √(2 * v * log s.card) + c * log s.card`. -/
theorem integral_sup'_le_of_hasSubGammaMGF {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ} {v c : ℝ≥0} (hY : ∀ i ∈ s, HasSubGammaMGF (Y i) v c P)
    (hY_int : ∀ i ∈ s, Integrable (Y i) P) :
    ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂P ≤
      Real.sqrt (2 * (v : ℝ) * Real.log s.card) + (c : ℝ) * Real.log s.card := by
  have hint_sup : Integrable (fun ω ↦ s.sup' hs (fun i ↦ Y i ω)) P := by
    have hdom : Integrable (fun ω ↦ ∑ i ∈ s, |Y i ω|) P :=
      integrable_finsetSum s fun i hi ↦ (hY_int i hi).abs
    have hmeas : AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ Y i ω)) P :=
      aestronglyMeasurable_finset_sup' s hs Y fun i hi ↦ (hY_int i hi).aestronglyMeasurable
    refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨i₀, hi₀, heq⟩ := s.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
    have hle_sum : s.sup' hs (fun i ↦ Y i ω) ≤ ∑ i ∈ s, |Y i ω| := by
      rw [heq]
      exact (le_abs_self (Y i₀ ω)).trans
        (Finset.single_le_sum (f := fun i ↦ |Y i ω|) (fun _ _ ↦ abs_nonneg _) hi₀)
    have hge_neg_sum : -(∑ i ∈ s, |Y i ω|) ≤ s.sup' hs (fun i ↦ Y i ω) := by
      obtain ⟨j₀, hj₀⟩ := hs
      have h1 : -(∑ i ∈ s, |Y i ω|) ≤ -|Y j₀ ω| :=
        neg_le_neg (Finset.single_le_sum (f := fun i ↦ |Y i ω|) (fun _ _ ↦ abs_nonneg _) hj₀)
      exact h1.trans ((neg_abs_le _).trans (Finset.le_sup' (fun i ↦ Y i ω) hj₀))
    exact ⟨hge_neg_sum, hle_sum⟩
  set M : ℝ := ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂P
  rcases eq_or_lt_of_le (Finset.one_le_card.mpr hs) with hc1 | hc_gt
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hc1.symm
    simp only [Finset.card_singleton, Nat.cast_one, Real.log_one, mul_zero,
      Real.sqrt_zero, add_zero]
    rw [show M = ∫ ω, Y i₀ ω ∂P by simp [M]]
    exact (hY i₀ (Finset.mem_singleton_self i₀)).integral_nonpos
      (hY_int i₀ (Finset.mem_singleton_self i₀))
  have hlog_pos : 0 < Real.log s.card := Real.log_pos (by exact_mod_cast hc_gt)
  have hbound : ∀ {t : ℝ}, 0 < t → (c : ℝ) * t < 1 →
      M ≤ Real.log s.card / t + (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) := fun {t} ht hct ↦ by
    have hexp_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ Real.exp (t * Y i ω)) P :=
      (hY i hi).integrable_exp_mul ht.le hct
    have hsum_exp_int : Integrable (fun ω ↦ ∑ i ∈ s, Real.exp (t * Y i ω)) P :=
      integrable_finsetSum s hexp_int
    have hsup_exp_int : Integrable (fun ω ↦ Real.exp (t * s.sup' hs (fun i ↦ Y i ω))) P := by
      refine hsum_exp_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable
        (hint_sup.aestronglyMeasurable.const_mul t)) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      obtain ⟨i₀, hi₀, heq⟩ := s.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
      rw [heq]
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * Y i ω))
        (fun _ _ ↦ (Real.exp_pos _).le) hi₀
    have hjensen : Real.exp (t * M) ≤ ∫ ω, Real.exp (t * s.sup' hs (fun i ↦ Y i ω)) ∂P := by
      have h1 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (by simp) (hint_sup.const_mul t) hsup_exp_int
      rwa [integral_const_mul] at h1
    have hmono_int : ∫ ω, Real.exp (t * s.sup' hs (fun i ↦ Y i ω)) ∂P ≤
        ∑ i ∈ s, mgf (Y i) P t := by
      calc ∫ ω, Real.exp (t * s.sup' hs (fun i ↦ Y i ω)) ∂P
          ≤ ∫ ω, (∑ i ∈ s, Real.exp (t * Y i ω)) ∂P := by
            refine integral_mono hsup_exp_int hsum_exp_int fun ω ↦ ?_
            obtain ⟨i₀, hi₀, heq⟩ := s.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
            rw [heq]
            exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * Y i ω))
              (fun _ _ ↦ (Real.exp_pos _).le) hi₀
        _ = ∑ i ∈ s, ∫ ω, Real.exp (t * Y i ω) ∂P := integral_finsetSum s hexp_int
        _ = ∑ i ∈ s, mgf (Y i) P t := rfl
    have hmgf_sum : ∑ i ∈ s, mgf (Y i) P t ≤
        (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
      calc ∑ i ∈ s, mgf (Y i) P t
          ≤ ∑ _i ∈ s, Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) :=
            Finset.sum_le_sum fun i hi ↦ (hY i hi).mgf_le ht.le hct
        _ = (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
            simp [nsmul_eq_mul]
    have hlexp : Real.exp (t * M) ≤
        (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) :=
      hjensen.trans (hmono_int.trans hmgf_sum)
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hlog := Real.log_le_log (Real.exp_pos _) hlexp
    rw [Real.log_exp, Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact ((le_div_iff₀' ht).mpr hlog).trans_eq (by field_simp [ht.ne'])
  rcases eq_or_lt_of_le v.coe_nonneg with hv0 | hv_pos
  · have hv_eq : (v : ℝ) = 0 := hv0.symm
    rw [hv_eq, mul_zero, zero_mul, Real.sqrt_zero, zero_add]
    rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
    · have hc_eq : (c : ℝ) = 0 := hc0.symm
      rw [hc_eq, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hb := hbound (t := Real.log s.card / ε) (div_pos hlog_pos hε)
        (by rw [hc_eq, zero_mul]; norm_num)
      rw [hv_eq, zero_mul, zero_div, add_zero] at hb
      exact hb.trans_eq (by field_simp [hlog_pos.ne']; ring)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let L := Real.log s.card
      let t := L / (c * L + ε)
      have ht_pos : 0 < t := div_pos hlog_pos (by positivity)
      have hct : (c : ℝ) * t < 1 := by
        dsimp [t]; rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
      have hb := hbound ht_pos hct
      rw [hv_eq, zero_mul, zero_div, add_zero] at hb
      exact hb.trans_eq (by dsimp [t, L]; field_simp [hlog_pos.ne'])
  · let u : ℝ := Real.sqrt (2 * Real.log s.card / (v : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hlog_pos) hv_pos)
    let t : ℝ := u / (1 + (c : ℝ) * u)
    have hden_pos : 0 < 1 + (c : ℝ) * u := by positivity
    have ht_pos : 0 < t := div_pos hu_pos hden_pos
    have hct : (c : ℝ) * t < 1 := by
      dsimp [t]; rw [← mul_div_assoc, div_lt_one hden_pos]; linarith
    have h1ct : 1 - (c : ℝ) * t = (1 + (c : ℝ) * u)⁻¹ := by
      dsimp [t]; field_simp [hden_pos.ne']; ring
    have hb := hbound ht_pos hct
    have hu_sq : u ^ 2 = 2 * Real.log s.card / (v : ℝ) := Real.sq_sqrt (by positivity)
    have hlog_div_u : Real.log s.card / u = (v : ℝ) * u / 2 := by
      rw [div_eq_div_iff hu_pos.ne' two_ne_zero]
      calc Real.log s.card * 2 = (v : ℝ) * (2 * Real.log s.card / (v : ℝ)) := by
            field_simp [hv_pos.ne']
        _ = (v : ℝ) * u ^ 2 := by rw [hu_sq]
        _ = (v : ℝ) * u * u := by ring
    have hsum : Real.log s.card / t + (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) =
        Real.sqrt (2 * (v : ℝ) * Real.log s.card) + (c : ℝ) * Real.log s.card := by
      have hterm1 : Real.log s.card / t = Real.log s.card / u + (c : ℝ) * Real.log s.card := by
        dsimp [t]; field_simp [hu_pos.ne', hden_pos.ne']
      have hterm2 : (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) = (v : ℝ) * u / 2 := by
        rw [h1ct]; dsimp [t]; field_simp [hden_pos.ne']
      have hsqrt_id : (v : ℝ) * u = Real.sqrt (2 * (v : ℝ) * Real.log s.card) := by
        calc (v : ℝ) * u
            = Real.sqrt ((v : ℝ) ^ 2) * Real.sqrt (2 * Real.log s.card / (v : ℝ)) := by
              rw [Real.sqrt_sq hv_pos.le]
          _ = Real.sqrt ((v : ℝ) ^ 2 * (2 * Real.log s.card / (v : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (2 * (v : ℝ) * Real.log s.card) := by
              congr 1; field_simp [hv_pos.ne']
      linarith [hterm1, hterm2, hlog_div_u, hsqrt_id]
    exact hb.trans_eq hsum

/-- **Boucheron–Lugosi–Massart Example 2.7** (maximal expectation of `χ²` group norms):
for a nonempty family of index subsets `G : Fin M → Finset (Fin p)` (`0 < M`) with maximal group
size `dMax = Finset.univ.sup' hM (fun i ↦ (G i).card)`,
`E_g max_{i} ‖g_{G_i}‖₂² ≤ dMax + 2 √(dMax * log M) + 2 * log M`. -/
theorem integral_sup'_groupNormSq_stdGaussian_le {p M : ℕ} (hM : 0 < M)
    (G : Fin M → Finset (Fin p)) :
    let hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let dMax : ℕ := Finset.univ.sup' hM_ne (fun i ↦ (G i).card)
    ∫ g : EuclideanSpace ℝ (Fin p),
        Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
      (dMax : ℝ) + 2 * Real.sqrt ((dMax : ℝ) * Real.log M) + 2 * Real.log M := by
  intro hM_ne dMax
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let dVec : Fin M → Fin p → ℝ := fun i j ↦ if j ∈ G i then 1 else 0
  let SMat : Fin M → Matrix (Fin p) (Fin p) ℝ := fun i ↦ Matrix.diagonal (dVec i)
  have hS_psd (i : Fin M) : (SMat i).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by dsimp [dVec]; split_ifs <;> norm_num
  have hinner_eq (i : Fin M) (g : EuclideanSpace ℝ (Fin p)) :
      ⟪g, (SMat i).toEuclideanLin g⟫_ℝ = ∑ j ∈ G i, (g j) ^ 2 := by
    have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (dVec i) g
    simp only [RCLike.ofReal_real_eq_id, id_eq, RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hre
    rw [real_inner_comm]
    change ⟪(Matrix.diagonal (dVec i)).toEuclideanLin g, g⟫_ℝ = _
    rw [hre, show (∑ j, g j ^ 2 * dVec i j) = ∑ j, if j ∈ G i then g j ^ 2 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by dsimp [dVec]; split_ifs <;> ring,
      Finset.sum_ite_mem, Finset.univ_inter]
  have hS_trace (i : Fin M) : (SMat i).trace = ((G i).card : ℝ) := by
    simp [SMat, dVec, Matrix.trace, Matrix.diag]
  have hSS_trace (i : Fin M) : (SMat i * SMat i).trace = ((G i).card : ℝ) := by
    simp only [SMat, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag]; simp [dVec]
  have hS_opNorm (i : Fin M) : open scoped Matrix.Norms.L2Operator in ‖SMat i‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; dsimp [dVec]; split_ifs <;> norm_num
  let Y : Fin M → EuclideanSpace ℝ (Fin p) → ℝ := fun i g ↦
    (∑ j ∈ G i, (g j) ^ 2) - (dMax : ℝ)
  have hY_sg (i : Fin M) : HasSubGammaMGF (Y i) (2 * (dMax : ℝ≥0)) 2 μ := by
    open scoped Matrix.Norms.L2Operator in
    have hbase := ProbabilityTheory.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
      (hS_psd i)
    have hbase_eq : HasSubGammaMGF (fun g : EuclideanSpace ℝ (Fin p) ↦
        (∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ))
        (2 * Real.toNNReal ((G i).card : ℝ)) (2 * ‖SMat i‖₊) μ := by
      rw [hSS_trace i] at hbase
      refine hbase.congr (.of_forall fun g ↦ ?_)
      simp only; rw [hinner_eq i g, hS_trace i]
    have hcard_le : (G i).card ≤ dMax := Finset.le_sup' (fun k ↦ (G k).card) (Finset.mem_univ i)
    have hshift : Y i = fun g ↦ ((∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ)) -
        ((dMax : ℝ) - ((G i).card : ℝ)) := by funext g; dsimp [Y]; ring
    have hsub_nonneg : 0 ≤ (dMax : ℝ) - ((G i).card : ℝ) := by
      linarith [show ((G i).card : ℝ) ≤ (dMax : ℝ) from by exact_mod_cast hcard_le]
    have hnorm_le : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) ≤ 2 := by
      push_cast; change 2 * ‖SMat i‖ ≤ 2; linarith [hS_opNorm i]
    rw [hasSubGammaMGF_iff]
    refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · have hct' : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t < 1 := by
        have hmul : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t ≤ ((2 : ℝ≥0) : ℝ) * t :=
          mul_le_mul_of_nonneg_right hnorm_le ht
        linarith
      have hint0 := hbase_eq.integrable_exp_mul ht hct'
      rw [show (fun g ↦ Real.exp (t * Y i g)) = fun g ↦
          Real.exp (-t * ((dMax : ℝ) - ((G i).card : ℝ))) *
            Real.exp (t * ((∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ))) from
          funext fun g ↦ by rw [← Real.exp_add, hshift]; congr 1; ring]
      exact hint0.const_mul _
    · have hct' : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t < 1 := by
        have hmul : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t ≤ ((2 : ℝ≥0) : ℝ) * t :=
          mul_le_mul_of_nonneg_right hnorm_le ht
        linarith
      have hmgf0 := hbase_eq.mgf_le ht hct'
      rw [mgf, show (fun g ↦ Real.exp (t * Y i g)) = fun g ↦
          Real.exp (-t * ((dMax : ℝ) - ((G i).card : ℝ))) *
            Real.exp (t * ((∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ))) from
          funext fun g ↦ by rw [← Real.exp_add, hshift]; congr 1; ring, integral_const_mul]
      have hexp_le1 : Real.exp (-t * ((dMax : ℝ) - ((G i).card : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hmgf_pos : 0 ≤ mgf (fun g ↦ (∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ)) μ t :=
        integral_nonneg fun _ ↦ (Real.exp_pos _).le
      have h1 : Real.exp (-t * ((dMax : ℝ) - ((G i).card : ℝ))) *
          mgf (fun g ↦ (∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ)) μ t ≤
          mgf (fun g ↦ (∑ j ∈ G i, (g j) ^ 2) - ((G i).card : ℝ)) μ t :=
        mul_le_of_le_one_left hmgf_pos hexp_le1
      have hvar_le : ((2 * Real.toNNReal ((G i).card : ℝ) : ℝ≥0) : ℝ) ≤
          ((2 * (dMax : ℝ≥0) : ℝ≥0) : ℝ) := by
        push_cast; rw [Real.coe_toNNReal _ (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) zero_le_two
      have hden_pos : 0 < 2 * (1 - ((2 : ℝ≥0) : ℝ) * t) := by
        have : (0 : ℝ) < 1 - ((2 : ℝ≥0) : ℝ) * t := sub_pos.mpr hct
        positivity
      have hden_le : 2 * (1 - ((2 : ℝ≥0) : ℝ) * t) ≤
          2 * (1 - ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t) := by
        have hmul : ((2 * ‖SMat i‖₊ : ℝ≥0) : ℝ) * t ≤ ((2 : ℝ≥0) : ℝ) * t :=
          mul_le_mul_of_nonneg_right hnorm_le ht
        linarith
      refine h1.trans (hmgf0.trans (Real.exp_le_exp.mpr ?_))
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hvar_le (sq_nonneg t))
        hden_pos hden_le
  have hY_int (i : Fin M) : Integrable (Y i) μ := by
    have h1 : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ∑ j ∈ G i, (g j) ^ 2) μ := by
      refine integrable_finsetSum (G i) fun j _ ↦ ?_
      have hmem := (TauCeti.Probability.memLp_inner_stdGaussian
        (EuclideanSpace.basisFun (Fin p) ℝ j) 2 (by simp)).integrable_sq
      exact hmem.congr (.of_forall fun g ↦ by simp only [EuclideanSpace.basisFun_inner])
    exact h1.sub (integrable_const _)
  have hmax_sg := integral_sup'_le_of_hasSubGammaMGF hM_ne (fun i _ ↦ hY_sg i) (fun i _ ↦ hY_int i)
  have hsup_shift : (fun g : EuclideanSpace ℝ (Fin p) ↦
      Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2)) =
      fun g ↦ Finset.univ.sup' hM_ne (fun i ↦ Y i g) + (dMax : ℝ) := by
    funext g; apply le_antisymm
    · refine Finset.sup'_le hM_ne _ fun i hi ↦ ?_
      have hle := Finset.le_sup' (fun k ↦ Y k g) hi; dsimp [Y] at hle; linarith
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le hM_ne _ fun i hi ↦ ?_
      have hle := Finset.le_sup' (fun k ↦ ∑ j ∈ G k, (g j) ^ 2) hi; dsimp [Y]; linarith
  have hint_supY : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
      Finset.univ.sup' hM_ne (fun i ↦ Y i g)) μ := by
    have hdom : Integrable (fun g ↦ ∑ i : Fin M, |Y i g|) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hY_int i).abs
    have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin p) ↦
        Finset.univ.sup' hM_ne (fun i ↦ Y i g)) :=
      continuous_finset_sup' Finset.univ hM_ne Y fun i _ ↦ by dsimp [Y]; fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨i₀, hi₀, heq⟩ := Finset.univ.exists_mem_eq_sup' hM_ne (fun i ↦ Y i g)
    have hle_sum : Finset.univ.sup' hM_ne (fun i ↦ Y i g) ≤ ∑ i : Fin M, |Y i g| := by
      rw [heq]
      exact (le_abs_self (Y i₀ g)).trans
        (Finset.single_le_sum (f := fun i ↦ |Y i g|) (fun _ _ ↦ abs_nonneg _) hi₀)
    have hge_neg_sum : -(∑ i : Fin M, |Y i g|) ≤ Finset.univ.sup' hM_ne (fun i ↦ Y i g) := by
      obtain ⟨j₀, hj₀⟩ := hM_ne
      exact (neg_le_neg (Finset.single_le_sum (f := fun i ↦ |Y i g|)
        (fun _ _ ↦ abs_nonneg _) hj₀)).trans
        ((neg_abs_le _).trans (Finset.le_sup' (fun i ↦ Y i g) hj₀))
    exact ⟨hge_neg_sum, hle_sum⟩
  rw [hsup_shift, integral_add hint_supY (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul, Finset.card_univ, Fintype.card_fin] at hmax_sg ⊢
  have hsqrt_eq : Real.sqrt (2 * ((2 * (dMax : ℝ≥0) : ℝ≥0) : ℝ) * Real.log M) =
      2 * Real.sqrt ((dMax : ℝ) * Real.log M) := by
    push_cast
    rw [show 2 * (2 * (dMax : ℝ)) * Real.log M = 2 ^ 2 * ((dMax : ℝ) * Real.log M) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  rw [hsqrt_eq] at hmax_sg; push_cast at hmax_sg; linarith

end SubGammaMaximal

/-! ### 3. Gaussian Lower Tail, `ε`-Net, Column Norms, `χ²` Lower Tail, and Operator Norms -/

section TailAndNetHelpers

/-- **Gaussian lower tail bound** (`L1Interpolation.tex` line 1127): for `t ≥ 0`,
`(gaussianReal 0 1).real {x | |x| ≤ t} ≤ 1 - √(2 / π) * exp (-t² / 2) / (t + 1)`. -/
theorem measureReal_abs_le_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} ≤
      1 - Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) / (t + 1) := by
  have hcompl : (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} =
      1 - (gaussianReal 0 1).real {x : ℝ | |x| ≤ t}ᶜ := by
    have hmeas : MeasurableSet {x : ℝ | |x| ≤ t} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    rw [probReal_compl_eq_one_sub hmeas]; ring
  have hcompl_eq : {x : ℝ | |x| ≤ t}ᶜ = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
      not_le, lt_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1; simp only [Set.mem_Iio] at hx2; linarith
  have hneg_tail : (gaussianReal 0 1).real (Set.Iio (-t)) = gaussianQ t := by
    have hpre_neg : (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi t = Set.Iio (-t) := by ext z; simp
    rw [← hpre_neg, ← map_measureReal_apply measurable_neg measurableSet_Ioi,
      gaussianReal_map_neg, neg_zero, gaussianQ_eq_measureReal_Ioi]
  have hcompl_val : (gaussianReal 0 1).real {x : ℝ | |x| ≤ t}ᶜ = 2 * gaussianQ t := by
    rw [hcompl_eq, measureReal_union hdisj measurableSet_Iio, ← gaussianQ_eq_measureReal_Ioi,
      hneg_tail, two_mul]
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ t
  have hden1 : 0 < Real.sqrt (t ^ 2 + 4) + t := by positivity
  have hrad_le : Real.sqrt (t ^ 2 + 4) ≤ t + 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hden_le : Real.sqrt (t ^ 2 + 4) + t ≤ 2 * (t + 1) := by linarith
  have hpdf : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
  have hsqrt_eq : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_comm, Real.sqrt_div zero_le_two]
    have hmul : Real.sqrt 2 * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul zero_le_two, show 2 * (2 * Real.pi) = 2 ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    field_simp [hsp.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith [hmul]
  have hQ_lb : Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) / (2 * (t + 1)) ≤ gaussianQ t := by
    have hnum_eq : 2 * gaussianPDFReal 0 1 t = Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) := by
      rw [hpdf, ← mul_assoc, hsqrt_eq]
    have h1 : 2 * gaussianPDFReal 0 1 t / (2 * (t + 1)) ≤
        2 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t) :=
      div_le_div_of_nonneg_left (by rw [hnum_eq]; positivity) hden1 hden_le
    rw [← hnum_eq]; exact h1.trans hbirn.le
  rw [hcompl, hcompl_val]
  have h2 : Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) / (t + 1) =
      2 * (Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2) / (2 * (t + 1))) := by
    have ht1 : t + 1 ≠ 0 := by linarith
    field_simp [ht1]
  linarith [hQ_lb, h2]

/-- **`ε`-net on the Euclidean unit sphere** (Vershynin Lemma 5.2): for `n : ℕ` and `0 < ε ≤ 1`,
there exists a finite `ε`-net `N ⊆ S^{n-1}` with `N.card ≤ (3 / ε) ^ n`. -/
theorem exists_sphere_eps_net_three_div (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1 ∧
      (∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ w ∈ N, ‖v - w‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (3 / ε) ^ n := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  have hη : η ≠ 0 := by intro h; exact hε0.ne' (congrArg NNReal.toReal h)
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin n)) hη
  refine ⟨N, hN_sub, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨w, hw, hdist⟩ := hN_cov hv
    exact ⟨w, hw, by rw [← dist_eq_norm]; exact edist_le_coe.mp hdist⟩
  · rw [finrank_euclideanSpace_fin] at hN_card
    have h3 : 1 + 2 / (η : ℝ) ≤ 3 / ε := by
      change 1 + 2 / ε ≤ 3 / ε
      have h1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
      linarith [show 1 / ε + 2 / ε = 3 / ε by ring]
    exact hN_card.trans (pow_le_pow_left₀ (by positivity) h3 n)

/-- **Row-norm tail bound for `stdGaussianMatrix p n`**:
`(stdGaussianMatrix p n).real {Z | ∃ j, 2 * √n < ‖WithLp.toLp 2 (Z j)‖} ≤ p * exp (-n / 2)`. -/
theorem measureReal_max_row_norm_gt_two_sqrt_stdGaussianMatrix_le (p n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix p n).real
        {Z : Matrix (Fin p) (Fin n) ℝ |
          ∃ j : Fin p, 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} ≤
      (p : ℝ) * Real.exp (-(n : ℝ) / 2) := by
  let μ := TauCeti.Probability.stdGaussianMatrix p n
  have hsub : {Z : Matrix (Fin p) (Fin n) ℝ |
        ∃ j : Fin p, 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} =
      ⋃ j : Fin p, {Z | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} := by ext Z; simp
  rw [hsub]
  have hunion : μ.real (⋃ j : Fin p, {Z | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖}) ≤
      ∑ j : Fin p, μ.real {Z | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} :=
    measureReal_iUnion_fintype_le _
  have hsingle (j : Fin p) :
      μ.real {Z : Matrix (Fin p) (Fin n) ℝ | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} ≤
        Real.exp (-(n : ℝ) / 2) := by
    have hrow : μ.map (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ WithLp.toLp 2 (Z j)) =
        stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      have hm := TauCeti.Probability.map_row_matrixNormalMeasure (0 : Matrix (Fin p) (Fin n) ℝ)
        Matrix.PosSemidef.one Matrix.PosSemidef.one j
      have h0 : WithLp.toLp 2 ((0 : Matrix (Fin p) (Fin n) ℝ) j) =
          (0 : EuclideanSpace ℝ (Fin n)) := by ext k; rfl
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) j j • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        rw [Matrix.one_apply_eq, one_smul]
      dsimp only [μ]
      rw [TauCeti.Probability.stdGaussianMatrix_def, hm, h0, h1, multivariateGaussian_zero_one]
    have hmeas_norm : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖) := by fun_prop
    have hset_eq : {Z : Matrix (Fin p) (Fin n) ℝ | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} =
        (fun Z ↦ WithLp.toLp 2 (Z j)) ⁻¹' {v : EuclideanSpace ℝ (Fin n) | 2 * Real.sqrt n < ‖v‖} :=
      rfl
    have hmeas_row : Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ WithLp.toLp 2 (Z j)) :=
      (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_apply j)
    have hmeas_set : MeasurableSet {v : EuclideanSpace ℝ (Fin n) | 2 * Real.sqrt n < ‖v‖} :=
      measurableSet_lt measurable_const hmeas_norm
    rw [hset_eq, ← map_measureReal_apply hmeas_row hmeas_set, hrow]
    by_cases hn0 : n = 0
    · subst hn0
      have hempty : {v : EuclideanSpace ℝ (Fin 0) | 2 * Real.sqrt (0 : ℕ) < ‖v‖} = ∅ := by
        ext v; simp [Subsingleton.elim v 0]
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    · have hmean_le :
          ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            Real.sqrt n := integral_norm_stdGaussian_le
      have hlip : LipschitzWith 1 (norm : EuclideanSpace ℝ (Fin n) → ℝ) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
      have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip
        (Real.sqrt_nonneg n)
      have hsub_conc : {v : EuclideanSpace ℝ (Fin n) | 2 * Real.sqrt n < ‖v‖} ⊆
          {v : EuclideanSpace ℝ (Fin n) |
            Real.sqrt n ≤ ‖v‖ - ∫ y, ‖y‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))} := by
        intro v hv; simp only [Set.mem_ofPred_eq] at hv ⊢; linarith
      refine (measureReal_mono hsub_conc).trans (hconc.trans_eq ?_)
      simp only [NNReal.coe_one, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc μ.real (⋃ j : Fin p, {Z | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖})
      ≤ ∑ j : Fin p, μ.real {Z | 2 * Real.sqrt n < ‖WithLp.toLp 2 (Z j)‖} := hunion
    _ ≤ ∑ _j : Fin p, Real.exp (-(n : ℝ) / 2) := Finset.sum_le_sum fun j _ ↦ hsingle j
    _ = (p : ℝ) * Real.exp (-(n : ℝ) / 2) := by simp

/-- **Laurent–Massart `χ²` lower tail bound**: for `d > 0`,
`g ~ stdGaussian (EuclideanSpace ℝ (Fin d))`, and `t ≥ 0`,
`(stdGaussian _).real {g | ‖g‖² ≤ d - 2 √(d t)} ≤ exp (-t)`. -/
theorem measureReal_chiSquared_le_sub_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {g | ‖g‖ ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * t)} ≤
      Real.exp (-t) := by
  have h1_ne : (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
    intro h; have h0 := congr_fun (congr_fun h ⟨0, hd⟩) ⟨0, hd⟩; simp at h0
  have hq := (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin d))))
    |>.measureReal_inner_toEuclideanLin_le_sub_stdGaussian_le Matrix.PosSemidef.one h1_ne ht
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, id_eq, Matrix.trace_one, Fintype.card_fin,
    Matrix.mul_one] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext g; simp

/-- **Davidson–Szarek expectation bound for the operator norm of a standard Gaussian matrix**:
`∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix p₁ p₂) ≤ √p₁ + √p₂`. -/
theorem integral_opNorm_stdGaussianMatrix_le (p₁ p₂ : ℕ) :
    ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂) ≤
      Real.sqrt p₁ + Real.sqrt p₂ := by
  have hchevet := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin p₁) (Fin p₁) ℝ) (1 : Matrix (Fin p₂) (Fin p₂) ℝ)
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one] at hchevet
  have hop1 : ‖(1 : Matrix (Fin p₁) (Fin p₁) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hop2 : ‖(1 : Matrix (Fin p₂) (Fin p₂) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have htr1 : (1 : Matrix (Fin p₁) (Fin p₁) ℝ).trace = p₁ := by simp
  have htr2 : (1 : Matrix (Fin p₂) (Fin p₂) ℝ).trace = p₂ := by simp
  rw [htr1, htr2] at hchevet
  calc ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix p₁ p₂)
      ≤ ‖(1 : Matrix (Fin p₁) (Fin p₁) ℝ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt p₂ +
          Real.sqrt p₁ *
            ‖(1 : Matrix (Fin p₂) (Fin p₂) ℝ).toEuclideanLin.toContinuousLinearMap‖ := hchevet
    _ ≤ 1 * Real.sqrt p₂ + Real.sqrt p₁ * 1 := by gcongr
    _ = Real.sqrt p₁ + Real.sqrt p₂ := by ring

/-- **Davidson–Szarek upper tail bound for the operator norm of a standard Gaussian matrix**:
for `u ≥ 0`, `(stdGaussianMatrix p₁ p₂).real` of
`{G | √p₁ + √p₂ + u < ‖G.toEuclideanLin.toContinuousLinearMap‖}` is `≤ exp (-u² / 2)`. -/
theorem measureReal_opNorm_stdGaussianMatrix_gt_le (p₁ p₂ : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (TauCeti.Probability.stdGaussianMatrix p₁ p₂).real
        {G | Real.sqrt p₁ + Real.sqrt p₂ + u < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-u ^ 2 / 2) := by
  by_cases hp1 : p₁ = 0
  · subst hp1
    have hempty : {G : Matrix (Fin 0) (Fin p₂) ℝ |
        Real.sqrt (0 : ℕ) + Real.sqrt p₂ + u <
          ‖G.toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext G
      have h0 : G.toEuclideanLin.toContinuousLinearMap = 0 := by ext v i; exact Fin.elim0 i
      simp only [Set.mem_ofPred_eq, h0, norm_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  by_cases hp2 : p₂ = 0
  · subst hp2
    have hempty : {G : Matrix (Fin p₁) (Fin 0) ℝ |
        Real.sqrt p₁ + Real.sqrt (0 : ℕ) + u <
          ‖G.toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext G
      have h0 : G.toEuclideanLin.toContinuousLinearMap = 0 := by
        ext v i; simp [Subsingleton.elim v 0]
      simp only [Set.mem_ofPred_eq, h0, norm_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  have hnt1 : Nontrivial (EuclideanSpace ℝ (Fin p₁)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hp1⟩ 1, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin p₁) ↦ v ⟨0, Nat.pos_of_ne_zero hp1⟩) h
    simp at h0
  have hnt2 : Nontrivial (EuclideanSpace ℝ (Fin p₂)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hp2⟩ 1, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin p₂) ↦ v ⟨0, Nat.pos_of_ne_zero hp2⟩) h
    simp at h0
  have h1 : (1 : Matrix (Fin p₁) (Fin p₁) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p₁)) := by ext v i; simp
  have h2 : (1 : Matrix (Fin p₂) (Fin p₂) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p₂)) := by ext v i; simp
  have hop1 : ‖(1 : Matrix (Fin p₁) (Fin p₁) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [h1]; exact ContinuousLinearMap.norm_id
  have hop2 : ‖(1 : Matrix (Fin p₂) (Fin p₂) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [h2]; exact ContinuousLinearMap.norm_id
  have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
    (1 : Matrix (Fin p₁) (Fin p₁) ℝ) (1 : Matrix (Fin p₂) (Fin p₂) ℝ) hu
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, hop1, hop2, one_mul,
    mul_one] at htail
  have htr1 : (1 : Matrix (Fin p₁) (Fin p₁) ℝ).trace = p₁ := by simp
  have htr2 : (1 : Matrix (Fin p₂) (Fin p₂) ℝ).trace = p₂ := by simp
  rw [htr1, htr2] at htail
  refine (le_of_eq ?_).trans htail
  congr 1; ext G; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

end TailAndNetHelpers

end Papers.arxiv_2012_00807
