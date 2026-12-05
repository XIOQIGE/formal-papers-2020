module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.Defs
public import Papers.arxiv_2011_04832.SpectralMatrix

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Elementwise Spectral Confidence Intervals (`arXiv:2011.04832v1`)

Formalization of the elementwise error decomposition (Lemma 1), row-sum Hoeffding bound
(Eq. (11)), and per-coordinate spectral confidence intervals (Eq. (12), Theorem 1, Eq. (10)) from
`analysis.tex` and `app_spectral.tex` of Kamath, Baharav, and Shomorony (*Adaptive Learning of
Rank-One Models for Efficient Pairwise Sequence Alignment*, `arXiv:2011.04832v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Also formalizes the `n = 2, m = 1` rank-1 Bernoulli counterexample to the literal `ℓ_∞` left-hand
side written in `analysis.tex:91` (see `README.md ## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2011_04832.vhatOpp`: opposite-half singular vector estimate for row `i`.
* `Papers.arxiv_2011_04832.elementwise_error_le`: per-coordinate decomposition (Lemma 1).
* `Papers.arxiv_2011_04832.elementwise_linf_error_le`: `ℓ_∞` corollary over all rows `i`.
* `Papers.arxiv_2011_04832.elementwise_linf_erratum_counterexample`: genuine `n = 2, m = 1`
  rank-1 Bernoulli counterexample to `analysis.tex:91`.
* `Papers.arxiv_2011_04832.hoeffding_row_sum_tail`, `hoeffding_row_sum_tail_le`: row-sum
  Hoeffding inequality (Eq. (11)).
* `Papers.arxiv_2011_04832.spectralEstimate_tail_C4`, `spectralEstimate_tail_C4_le`:
  unrestricted `C₄` bound (Eq. (12)).
* `Papers.arxiv_2011_04832.spectralEstimate_tail_C1_unrestricted`,
  `spectralEstimate_tail_C1_unrestricted_le`: unrestricted `C₁` bound.
* `Papers.arxiv_2011_04832.final_confidence`, `final_confidence_le`: Theorem 1 (Eq. (10)).
* `Papers.arxiv_2011_04832.final_confidence_nonvacuous_witness`: non-degenerate intended-domain
  witness inhabiting all hypotheses jointly.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_04832

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Real

/-! ### 1. Opposite-Half Singular Vector Estimate (`vhatOpp`) -/

/-- Opposite-half unit leading right singular vector used by `spectralEstimate` at row `i`:
uses `rowSplitB` when `i.1 < n / 2`, and `rowSplitA` when `n / 2 ≤ i.1`. -/
def vhatOpp (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  if i.1 < n / 2 then leadingRightSV (rowSplitB n m X) else leadingRightSV (rowSplitA n m X)

lemma vhatOpp_def (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    vhatOpp n m X i =
      if i.1 < n / 2 then leadingRightSV (rowSplitB n m X)
      else leadingRightSV (rowSplitA n m X) := by
  rw [vhatOpp]

@[simp]
lemma vhatOpp_apply_lt (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) {i : Fin n} (hi : i.1 < n / 2) :
    vhatOpp n m X i = leadingRightSV (rowSplitB n m X) := by
  rw [vhatOpp_def, ite_eq_left_iff]; exact fun h ↦ absurd hi h

@[simp]
lemma vhatOpp_apply_ge (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) {i : Fin n} (hi : n / 2 ≤ i.1) :
    vhatOpp n m X i = leadingRightSV (rowSplitA n m X) := by
  rw [vhatOpp_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr hi)

lemma vhatOpp_norm {n m : ℕ} (hm : 0 < m) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    ‖vhatOpp n m X i‖ = 1 := by
  rw [vhatOpp_def]; split_ifs <;> exact leadingRightSV_norm hm _

lemma vhatOpp_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    0 ≤ (vhatOpp n m X i).ofLp j := by
  rw [vhatOpp_def]; split_ifs <;> exact leadingRightSV_nonneg _ j

private lemma spectralEstimate_eq_inv_mul_sum {n m : ℕ} (hm : 0 < m)
    {vNorm : ℝ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    spectralEstimate vNorm X i =
      vNorm⁻¹ * ∑ j : Fin m, X i j * (vhatOpp n m X i).ofLp j := by
  by_cases hi : i.1 < n / 2
  · rw [spectralEstimate_apply_lt _ _ hi, vhatOpp_apply_lt _ _ _ hi,
      leadingRightSV_norm hm, one_mul, div_eq_mul_inv, mul_comm]
  · have hi' : n / 2 ≤ i.1 := not_lt.mp hi
    rw [spectralEstimate_apply_ge _ _ hi', vhatOpp_apply_ge _ _ _ hi',
      leadingRightSV_norm hm, one_mul, div_eq_mul_inv, mul_comm]

private lemma norm_toLp_ge_c_mul_sqrt {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {v : Fin m → ℝ}
    (hv : ∀ j, c ≤ v j) : c * Real.sqrt m ≤ ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), EuclideanSpace.norm_sq_eq]
  rw [show c ^ 2 * (m : ℝ) = ∑ _ : Fin m, c ^ 2 by simp [mul_comm]]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ hc (hv j) 2

private lemma norm_toLp_pos_of_mem {m : ℕ} (hm : 0 < m) {c C : ℝ} (hc : 0 < c) {v : Fin m → ℝ}
    (hv : ∀ j, v j ∈ Set.Icc c C) : 0 < ‖WithLp.toLp 2 v‖ :=
  lt_of_lt_of_le (by positivity) (norm_toLp_ge_c_mul_sqrt hc.le fun j ↦ (hv j).1)

private lemma aemeasurable_vhatOpp {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) :
    AEMeasurable (fun ω ↦ vhatOpp n m (X ω) i) μ := by
  by_cases hi : i.1 < n / 2
  · simp_rw [vhatOpp_apply_lt n m _ hi]; exact aemeasurable_leadingRightSV_rowSplitB hX
  · simp_rw [vhatOpp_apply_ge n m _ (not_lt.mp hi)]
    exact aemeasurable_leadingRightSV_rowSplitA hX

private lemma measurable_euclideanSpace_ofLp (m : ℕ) (j : Fin m) :
    Measurable (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable

private def euclideanSpace_proj (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  { toFun := fun w ↦ w.ofLp j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j }

private lemma integrable_vhatOpp {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) :
    Integrable (fun ω ↦ vhatOpp n m (X ω) i) μ :=
  have _ := hX.isProbabilityMeasure
  Integrable.of_bound (aemeasurable_vhatOpp hX i).aestronglyMeasurable 1
    (.of_forall fun ω ↦ (vhatOpp_norm hm (X ω) i).le)

private lemma integrable_vhatOpp_coord {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) (j : Fin m) :
    Integrable (fun ω ↦ (vhatOpp n m (X ω) i).ofLp j) μ :=
  (euclideanSpace_proj m j).integrable_comp (integrable_vhatOpp hX hm i)

private lemma integrable_entry_mul_vhatOpp_coord {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) (j : Fin m) :
    Integrable (fun ω ↦ X ω i j * (vhatOpp n m (X ω) i).ofLp j) μ := by
  have _ := hX.isProbabilityMeasure
  refine Integrable.of_bound ((hX.measurable_entry i j).aestronglyMeasurable.mul
    ((measurable_euclideanSpace_ofLp m j).comp_aemeasurable
      (aemeasurable_vhatOpp hX i)).aestronglyMeasurable) 1 ?_
  filter_upwards [hX.ae_nonneg, hX.ae_le_one] with ω h0 h1
  have hXabs : |X ω i j| ≤ 1 := abs_le.mpr ⟨by linarith [h0 i j], h1 i j⟩
  have hWabs : |(vhatOpp n m (X ω) i).ofLp j| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← vhatOpp_norm hm (X ω) i]; exact PiLp.norm_apply_le _ j
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hXabs hWabs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integral_entry_mul_vhatOpp_coord {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) (j : Fin m) :
    ∫ ω, X ω i j * (vhatOpp n m (X ω) i).ofLp j ∂μ =
      (u i * v j) * ∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ := by
  have hindep : IndepFun (fun ω ↦ X ω i j) (fun ω ↦ (vhatOpp n m (X ω) i).ofLp j) μ := by
    by_cases hi : i.1 < n / 2
    · simp_rw [vhatOpp_apply_lt n m _ hi]
      exact (indepFun_row_leadingRightSV_rowSplitB hX hi).comp (measurable_pi_apply j)
        (measurable_euclideanSpace_ofLp m j)
    · have hi' : n / 2 ≤ i.1 := not_lt.mp hi
      simp_rw [vhatOpp_apply_ge n m _ hi']
      exact (indepFun_row_leadingRightSV_rowSplitA hX hi').comp (measurable_pi_apply j)
        (measurable_euclideanSpace_ofLp m j)
  have hprod := IndepFun.integral_fun_mul_eq_mul_integral hindep
    (hX.measurable_entry i j).aestronglyMeasurable
    ((measurable_euclideanSpace_ofLp m j).comp_aemeasurable
      (aemeasurable_vhatOpp hX i)).aestronglyMeasurable
  simpa [hX.integral_entry i j] using hprod

private lemma integral_vhatOpp_ofLp {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) (j : Fin m) :
    (∫ ω, vhatOpp n m (X ω) i ∂μ).ofLp j = ∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ :=
  ((euclideanSpace_proj m j).integral_comp_comm (integrable_vhatOpp hX hm i)).symm

private lemma sum_sq_integral_vhatOpp_pos {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) :
    0 < ∑ j : Fin m, (∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ) ^ 2 := by
  have _ := hX.isProbabilityMeasure
  let w : Fin m → ℝ := fun j ↦ ∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ
  have hsum_ge_one : 1 ≤ ∑ j : Fin m, w j := by
    rw [show ∑ j : Fin m, w j = ∫ ω, (∑ j : Fin m, (vhatOpp n m (X ω) i).ofLp j) ∂μ from
      (integral_finsetSum Finset.univ fun j _ ↦ integrable_vhatOpp_coord hX hm i j).symm]
    refine (by simp : (1 : ℝ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ).trans (integral_mono (integrable_const 1)
      (integrable_finsetSum Finset.univ fun j _ ↦ integrable_vhatOpp_coord hX hm i j) fun ω ↦ ?_)
    have hsq : ∑ j : Fin m, ((vhatOpp n m (X ω) i).ofLp j) ^ 2 = 1 := by
      have hsq' : ‖vhatOpp n m (X ω) i‖ ^ 2 = 1 := by rw [vhatOpp_norm hm, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq'
    rw [← hsq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖(vhatOpp n m (X ω) i).ofLp j‖ ≤ ‖vhatOpp n m (X ω) i‖ := PiLp.norm_apply_le _ j
    rw [Real.norm_eq_abs, vhatOpp_norm hm] at h1
    nlinarith [(le_abs_self _).trans h1, vhatOpp_nonneg (X ω) i j]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)) fun h0 ↦ ?_
  have hw0 : ∀ j ∈ Finset.univ, w j = 0 := fun j hj ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (w k))).mp h0.symm j hj)
  linarith [Finset.sum_eq_zero hw0]

private lemma sum_sq_integral_vhatOpp_le_one {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hm : 0 < m) (i : Fin n) :
    ∑ j : Fin m, (∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ) ^ 2 ≤ 1 := by
  have _ := hX.isProbabilityMeasure
  let wVec : EuclideanSpace ℝ (Fin m) := ∫ ω, vhatOpp n m (X ω) i ∂μ
  have hnorm_le : ‖wVec‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans_eq <| by simp_rw [vhatOpp_norm hm]; simp
  have hsq : ∑ j : Fin m, (∫ ω, (vhatOpp n m (X ω) i).ofLp j ∂μ) ^ 2 = ‖wVec‖ ^ 2 := by
    simp only [wVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_vhatOpp_ofLp hX hm i j]
  rw [hsq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (one_pow 2)

/-! ### 2. Elementwise Decomposition (`lem:elementwise`) and `ℓ_∞` Erratum -/

/-- Lemma `lem:elementwise` (`analysis.tex:88-102`, `app_spectral.tex:25-140`), per-coordinate
form for row `i : Fin n`. -/
theorem elementwise_error_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hm : 0 < m) (i : Fin n) :
    ∀ᵐ ω ∂μ,
      |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| ≤
        (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin m, (X ω i j - u i * v j) *
          ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ| +
        (1 / c) * ‖vhatOpp n m (X ω) i - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ +
        (2 / c) * ∫ ω', ‖vhatOpp n m (X ω') i -
          (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ := by
  have _ := hX.isRankOne.isProbabilityMeasure
  have hc_pos := hX.c_pos
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_toLp_pos_of_mem hm hc_pos hX.v_mem
  have hv_lb : c * Real.sqrt m ≤ ‖WithLp.toLp 2 v‖ :=
    norm_toLp_ge_c_mul_sqrt hc_pos.le fun j ↦ (hX.v_mem j).1
  let v₀ : EuclideanSpace ℝ (Fin m) := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
  let wVec : EuclideanSpace ℝ (Fin m) := ∫ ω', vhatOpp n m (X ω') i ∂μ
  let w : Fin m → ℝ := fun j ↦ ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ
  have hw_eq (j : Fin m) : wVec.ofLp j = w j := integral_vhatOpp_ofLp hX.isRankOne hm i j
  have hwVec_sub_v0 : ‖wVec - v₀‖ ≤ ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ := by
    rw [show wVec - v₀ = ∫ ω', (vhatOpp n m (X ω') i - v₀) ∂μ by
      rw [integral_sub (integrable_vhatOpp hX.isRankOne hm i) (integrable_const v₀),
        integral_const, probReal_univ, one_smul]]
    exact norm_integral_le_integral_norm _
  let uhat : Ω → ℝ := fun ω ↦ spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i
  have huhat_eq (ω : Ω) :
      uhat ω = (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, X ω i j * (vhatOpp n m (X ω) i).ofLp j :=
    spectralEstimate_eq_inv_mul_sum hm (X ω) i
  have huhat_int :
      ∫ ω', uhat ω' ∂μ = (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, (u i * v j) * w j := by
    simp_rw [huhat_eq, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_entry_mul_vhatOpp_coord hX.isRankOne hm i j]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      integral_entry_mul_vhatOpp_coord hX.isRankOne i j)
  have hbias : |∫ ω', uhat ω' ∂μ - u i| ≤ (1 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ := by
    have hv0_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hui_eq : u i = (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, (u i * v j) * v₀.ofLp j := by
      have hsum_v : ∑ j : Fin m, v j ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      calc u i = (‖WithLp.toLp 2 v‖)⁻¹ *
            (u i * ((‖WithLp.toLp 2 v‖)⁻¹ * ‖WithLp.toLp 2 v‖ ^ 2)) := by
            field_simp [hv_pos.ne']
        _ = (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m,
              (u i * v j) * ((‖WithLp.toLp 2 v‖)⁻¹ * v j) := by
            rw [← hsum_v, Finset.mul_sum, Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
        _ = (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, (u i * v j) * v₀.ofLp j := rfl
    have hdiff : ∫ ω', uhat ω' ∂μ - u i = u i * ⟪v₀, wVec - v₀⟫_ℝ := by
      rw [huhat_int]
      conv_lhs => rhs; rw [hui_eq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hw_eq]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (‖WithLp.toLp 2 v‖)⁻¹ *
          ((u i * v j) * w j - (u i * v j) * ((‖WithLp.toLp 2 v‖)⁻¹ * v j)) =
        u i * ((w j - (‖WithLp.toLp 2 v‖)⁻¹ * v j) * ((‖WithLp.toLp 2 v‖)⁻¹ * v j))
      ring
    have hui_le : |u i| ≤ 1 / c := by
      rw [abs_of_nonneg (hc_pos.le.trans (hX.u_mem i).1)]
      exact ((hX.u_mem i).2.trans hX.C_lt_one.le).trans ((one_le_div hc_pos).mpr hX.c_lt_one.le)
    rw [hdiff, abs_mul]
    have hcs := abs_real_inner_le_norm v₀ (wVec - v₀)
    rw [hv0_norm, one_mul] at hcs
    exact mul_le_mul hui_le (hcs.trans hwVec_sub_v0) (abs_nonneg _) (by positivity)
  filter_upwards [hX.isRankOne.ae_nonneg, hX.isRankOne.ae_le_one] with ω hnn hle1
  have htri : |uhat ω - u i| ≤ |uhat ω - ∫ ω', uhat ω' ∂μ| + |∫ ω', uhat ω' ∂μ - u i| :=
    abs_sub_le _ _ _
  have hsplit : uhat ω - ∫ ω', uhat ω' ∂μ =
      (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, (X ω i j - u i * v j) * w j +
      (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, X ω i j * ((vhatOpp n m (X ω) i).ofLp j - w j) := by
    rw [huhat_eq, huhat_int, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub,
      ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hvar1 : |uhat ω - ∫ ω', uhat ω' ∂μ| ≤
      (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin m, (X ω i j - u i * v j) * w j| +
      (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, |(vhatOpp n m (X ω) i).ofLp j - w j| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr hv_pos.le)
      rw [abs_mul, abs_of_nonneg (hnn i j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hle1 i j)
  have hcs_l1 : ∑ j : Fin m, |(vhatOpp n m (X ω) i).ofLp j - w j| ≤
      Real.sqrt m * ‖vhatOpp n m (X ω) i - wVec‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), EuclideanSpace.norm_sq_eq]
    simpa [hw_eq, Real.norm_eq_abs, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ))
      (fun j ↦ |(vhatOpp n m (X ω) i).ofLp j - w j|)
  have hsqrt_div : (‖WithLp.toLp 2 v‖)⁻¹ * Real.sqrt m ≤ 1 / c := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ hv_pos hc_pos, one_mul, mul_comm]; exact hv_lb
  have hvar2 : (‖WithLp.toLp 2 v‖)⁻¹ * ∑ j : Fin m, |(vhatOpp n m (X ω) i).ofLp j - w j| ≤
      (1 / c) * ‖vhatOpp n m (X ω) i - v₀‖ +
        (1 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ := by
    have h1 := (mul_le_mul_of_nonneg_left hcs_l1 (inv_nonneg.mpr hv_pos.le)).trans_eq
      (by ring : (‖WithLp.toLp 2 v‖)⁻¹ * (Real.sqrt m * ‖vhatOpp n m (X ω) i - wVec‖) =
        ((‖WithLp.toLp 2 v‖)⁻¹ * Real.sqrt m) * ‖vhatOpp n m (X ω) i - wVec‖)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hsqrt_div (norm_nonneg _))
    have h3 : ‖vhatOpp n m (X ω) i - wVec‖ ≤ ‖vhatOpp n m (X ω) i - v₀‖ + ‖wVec - v₀‖ := by
      rw [norm_sub_rev wVec v₀]
      exact norm_sub_le_norm_sub_add_norm_sub (vhatOpp n m (X ω) i) v₀ wVec
    nlinarith [hwVec_sub_v0, (by positivity : 0 ≤ 1 / c)]
  have h2c : (1 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ +
      (1 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ =
      (2 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ := by ring
  dsimp only [uhat, v₀, w] at htri hvar1 hvar2 hbias h2c
  linarith

/-- `ℓ_∞` corollary of `elementwise_error_le` (`lem:elementwise`) over all rows `i : Fin n`,
taking the maximum of the first term over `i : Fin n` and the maximum over `rowSplitA`/`rowSplitB`
for the second and third terms. -/
theorem elementwise_linf_error_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m) :
    ∀ᵐ ω ∂μ,
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|) ≤
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦
          (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin m, (X ω i j - u i * v j) *
            ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ|) +
        (1 / c) * max
          ‖leadingRightSV (rowSplitA n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖
          ‖leadingRightSV (rowSplitB n m (X ω)) - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ +
        (2 / c) * max
          (∫ ω', ‖leadingRightSV (rowSplitA n m (X ω')) -
            (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ)
          (∫ ω', ‖leadingRightSV (rowSplitB n m (X ω')) -
            (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ elementwise_error_le hX hm i] with ω hω
  refine Finset.sup'_le _ _ fun i hi ↦ (hω i).trans (add_le_add (add_le_add ?_
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hX.c_pos.le)))
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two hX.c_pos.le)))
  · exact Finset.le_sup' (f := fun k : Fin n ↦ (‖WithLp.toLp 2 v‖)⁻¹ *
      |∑ j : Fin m, (X ω k j - u k * v j) * ∫ ω', (vhatOpp n m (X ω') k).ofLp j ∂μ|) hi
  · by_cases hlt : i.1 < n / 2
    · rw [vhatOpp_apply_lt n m _ hlt]; exact le_max_right _ _
    · rw [vhatOpp_apply_ge n m _ (not_lt.mp hlt)]; exact le_max_left _ _
  · by_cases hlt : i.1 < n / 2
    · simp_rw [vhatOpp_apply_lt n m _ hlt]; exact le_max_right _ _
    · simp_rw [vhatOpp_apply_ge n m _ (not_lt.mp hlt)]; exact le_max_left _ _

private lemma prodBernoulli_mem {n m : ℕ} {c C : ℝ} (hc0 : 0 < c) (hC1 : C < 1)
    {u : Fin n → ℝ} {v : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Icc c C)
    (hv : ∀ j, v j ∈ Set.Icc c C) (p : Fin n × Fin m) : u p.1 * v p.2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hc0.le.trans (hu p.1).1) (hc0.le.trans (hv p.2).1),
    by nlinarith [(hu p.1).2, (hv p.2).2, hc0.le.trans (hu p.1).1, hc0.le.trans (hv p.2).1]⟩

private lemma prodBernoulli_isBoundedRankOneModel {n m : ℕ} {c C : ℝ} (hc0 : 0 < c)
    (hcC : c < C) (hC1 : C < 1) {u : Fin n → ℝ} {v : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc c C) (hv : ∀ j, v j ∈ Set.Icc c C) :
    IsBoundedRankOneModel n m
      (Measure.pi fun p : Fin n × Fin m ↦
        bernoulliMeasure (1 : ℝ) 0 ⟨u p.1 * v p.2, prodBernoulli_mem hc0 hC1 hu hv p⟩)
      c C u v (fun ω ↦ Matrix.of fun i j ↦ ω (i, j)) := by
  rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]
  refine ⟨hc0, hcC, hC1, hu, hv, inferInstance, fun i j ↦ measurable_pi_apply (i, j),
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id), fun i j ↦ ?_⟩
  exact ⟨_, ⟨(measurable_pi_apply (i, j)).aemeasurable, (measurePreserving_eval _ (i, j)).map_eq⟩⟩

private lemma leadingRightSV_fin_one {r : ℕ} (A : Matrix (Fin r) (Fin 1) ℝ) :
    (leadingRightSV A).ofLp 0 = 1 := by
  have hsq : ((leadingRightSV A).ofLp 0) ^ 2 = 1 := by
    have h1 : ‖leadingRightSV A‖ ^ 2 = 1 := by
      rw [leadingRightSV_norm (r := r) Nat.zero_lt_one A, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1
  nlinarith [leadingRightSV_nonneg A 0]

/-- Discrepancy 3 counterexample (Lemma 1, `analysis.tex:91`, `README.md ## Formalization Notes`):
exhibits a genuine `n = 2, m = 1` bounded rank-one Bernoulli model where on a positive-probability
event (`21 / 64 > 0`), `sup_k |û_k - u_k|` strictly exceeds the literal `analysis.tex:91`
right-hand side evaluated at `i = 0`. -/
theorem elementwise_linf_erratum_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (c C : ℝ) (u : Fin 2 → ℝ) (v : Fin 1 → ℝ) (X : Ω → Matrix (Fin 2) (Fin 1) ℝ),
      IsBoundedRankOneModel 2 1 μ c C u v X ∧
      0 < μ.real {ω |
        (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin 1, (X ω 0 j - u 0 * v j) *
          ∫ ω', (vhatOpp 2 1 (X ω') 0).ofLp j ∂μ| +
        (1 / c) * ‖vhatOpp 2 1 (X ω) 0 - (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ +
        (2 / c) * ∫ ω', ‖vhatOpp 2 1 (X ω') 0 -
          (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ ∂μ <
        Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩ fun k : Fin 2 ↦
          |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) k - u k|} := by
  let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let v : Fin 1 → ℝ := ![1 / 2]
  have hu : ∀ i, u i ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [u]
  have hv : ∀ j, v j ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) := fun j ↦ by
    fin_cases j; constructor <;> norm_num [v]
  let μi : (p : Fin 2 × Fin 1) → Measure ℝ := fun p ↦ bernoulliMeasure (1 : ℝ) 0
    ⟨u p.1 * v p.2, prodBernoulli_mem (by norm_num) (by norm_num) hu hv p⟩
  let μ : Measure ((Fin 2 × Fin 1) → ℝ) := Measure.pi μi
  let X : ((Fin 2 × Fin 1) → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hmod : IsBoundedRankOneModel 2 1 μ (1 / 5) (4 / 5) u v X :=
    prodBernoulli_isBoundedRankOneModel (by norm_num) (by norm_num) (by norm_num) hu hv
  have _ : IsProbabilityMeasure μ := hmod.isRankOne.isProbabilityMeasure
  have hvnorm : ‖WithLp.toLp 2 v‖ = 1 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, v]
  let v₀ : EuclideanSpace ℝ (Fin 1) := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
  have hv0_zero : v₀.ofLp 0 = 1 := by
    change (‖WithLp.toLp 2 v‖)⁻¹ * v 0 = 1; rw [hvnorm]; norm_num [v]
  have hvhat_eq (A : Matrix (Fin 2) (Fin 1) ℝ) (i : Fin 2) : vhatOpp 2 1 A i = v₀ := by
    ext j; obtain rfl : j = 0 := Fin.eq_zero j; rw [vhatOpp_def]
    split_ifs <;> rw [leadingRightSV_fin_one, hv0_zero]
  let s : Fin 2 × Fin 1 → Set ℝ := fun p ↦ if p.1 = 0 then {0} else {1}
  have hsub : Set.univ.pi s ⊆ {ω |
      (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin 1, (X ω 0 j - u 0 * v j) *
        ∫ ω', (vhatOpp 2 1 (X ω') 0).ofLp j ∂μ| +
      (1 / (1 / 5 : ℝ)) * ‖vhatOpp 2 1 (X ω) 0 - v₀‖ +
      (2 / (1 / 5 : ℝ)) * ∫ ω', ‖vhatOpp 2 1 (X ω') 0 - v₀‖ ∂μ <
      Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩ fun k : Fin 2 ↦
        |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) k - u k|} := by
    intro ω hω
    have h00 : ω (0, 0) = 0 := by simpa [s] using hω (0, 0) (Set.mem_univ _)
    have h10 : ω (1, 0) = 1 := by simpa [s] using hω (1, 0) (Set.mem_univ _)
    have hint1 : ∫ ω', (vhatOpp 2 1 (X ω') 0).ofLp 0 ∂μ = 1 := by
      simp_rw [hvhat_eq, hv0_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hint2 : ∫ ω', ‖vhatOpp 2 1 (X ω') 0 - v₀‖ ∂μ = 0 := by
      simp_rw [hvhat_eq, sub_self, norm_zero, integral_zero]
    have hrhs : (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin 1, (X ω 0 j - u 0 * v j) *
          ∫ ω', (vhatOpp 2 1 (X ω') 0).ofLp j ∂μ| +
        (1 / (1 / 5 : ℝ)) * ‖vhatOpp 2 1 (X ω) 0 - v₀‖ +
        (2 / (1 / 5 : ℝ)) * ∫ ω', ‖vhatOpp 2 1 (X ω') 0 - v₀‖ ∂μ = 1 / 4 := by
      rw [hvhat_eq, sub_self, norm_zero, hint2, Fin.sum_univ_one, hint1]
      dsimp [X]; rw [hvnorm, h00]; norm_num [u, v]
    have hlhs_ge : (5 / 4 : ℝ) ≤ Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ _⟩ fun k : Fin 2 ↦
        |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) k - u k| := by
      refine le_trans ?_ (Finset.le_sup' (f := fun k : Fin 2 ↦
        |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) k - u k|) (Finset.mem_univ (1 : Fin 2)))
      rw [spectralEstimate_eq_inv_mul_sum Nat.zero_lt_one (X ω) 1, hvnorm, Fin.sum_univ_one,
        hvhat_eq, hv0_zero]
      change (5 / 4 : ℝ) ≤ |(1 / 2 : ℝ)⁻¹ * (ω (1, 0) * 1) - u 1|
      rw [h10]; norm_num [u]
    rw [Set.mem_ofPred_eq, hrhs]; linarith
  have hpi_pos : 0 < μ.real (Set.univ.pi s) := by
    rw [measureReal_def, Measure.pi_pi μi s, ENNReal.toReal_prod]
    refine Finset.prod_pos fun ⟨i, j⟩ _ ↦ ?_
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [← measureReal_def]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [show s (0, 0) = {0} by simp [s], bernoulliMeasure_real_apply_of_notMem_of_mem _
        (measurableSet_singleton 0) (by norm_num) rfl]
      change 0 < 1 - u 0 * v 0; norm_num [u, v]
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [show s (1, 0) = {1} by simp [s], bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton 1) rfl (by norm_num)]
      change 0 < u 1 * v 0; norm_num [u, v]
  exact ⟨(Fin 2 × Fin 1) → ℝ, inferInstance, μ, 1 / 5, 4 / 5, u, v, X, hmod,
    hpi_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))⟩

/-! ### 3. Row-Sum Hoeffding Tail Inequality (`eq:hoeffding`) -/

/-- Row-sum Hoeffding inequality (`eq:hoeffding`, `analysis.tex:107-111`,
`app_spectral.tex:143-165`), non-strict event `‖v‖ * t ≤ |∑ j, ...|`. -/
theorem hoeffding_row_sum_tail_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hm : 0 < m) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ‖WithLp.toLp 2 v‖ * t ≤ |∑ j : Fin m, (X ω i j - u i * v j) *
        ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ|} ≤
      2 * Real.exp (-2 * c ^ 2 * m * t ^ 2) := by
  have _ := hX.isRankOne.isProbabilityMeasure
  have hc_pos := hX.c_pos
  have hv_lb : c * Real.sqrt m ≤ ‖WithLp.toLp 2 v‖ :=
    norm_toLp_ge_c_mul_sqrt hc_pos.le fun j ↦ (hX.v_mem j).1
  let w : Fin m → ℝ := fun j ↦ ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ
  let Y : Fin m → Ω → ℝ := fun j ω ↦ (X ω i j - u i * v j) * w j
  let param : Fin m → ℝ≥0 := fun j ↦ (‖w j‖₊ / 2) ^ 2
  have hw_nn (j : Fin m) : 0 ≤ w j := integral_nonneg fun ω' ↦ vhatOpp_nonneg (X ω') i j
  have hindep : iIndepFun Y μ :=
    (hX.isRankOne.iIndepFun.precomp (g := fun j : Fin m ↦ (i, j))
      fun _ _ h ↦ by simpa using congrArg Prod.snd h).comp
      (fun j x ↦ (x - u i * v j) * w j) (fun _ ↦ by fun_prop)
  have hsubG (j : Fin m) : HasSubgaussianMGF (Y j) (param j) μ := by
    have hmean : μ[Y j] = 0 := by
      change ∫ ω, (X ω i j - u i * v j) * w j ∂μ = 0
      rw [integral_mul_const, hX.isRankOne.integral_sub_mean i j, zero_mul]
    have hbd : ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc (-(u i * v j) * w j) ((1 - u i * v j) * w j) := by
      filter_upwards [hX.isRankOne.ae_nonneg, hX.isRankOne.ae_le_one] with ω h0 h1
      exact ⟨mul_le_mul_of_nonneg_right (by linarith [h0 i j]) (hw_nn j),
        mul_le_mul_of_nonneg_right (by linarith [h1 i j]) (hw_nn j)⟩
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (((hX.isRankOne.measurable_entry i j).sub_const _).mul_const _).aemeasurable hbd hmean
    rwa [show (1 - u i * v j) * w j - -(u i * v j) * w j = w j by ring] at hsg
  have hε : 0 ≤ ‖WithLp.toLp 2 v‖ * t := mul_nonneg (norm_nonneg _) ht
  have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (s := Finset.univ) (fun j _ ↦ hsubG j) hε
  have hindep_neg : iIndepFun (fun j ω ↦ -Y j ω) μ :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
    (s := Finset.univ) (fun j _ ↦ (hsubG j).neg) hε
  have hsum_pos := sum_sq_integral_vhatOpp_pos hX.isRankOne hm i
  have hsum_le_one := sum_sq_integral_vhatOpp_le_one hX.isRankOne hm i
  have hpar_sum : ((∑ j : Fin m, param j : ℝ≥0) : ℝ) = (1 / 4 : ℝ) * ∑ j : Fin m, w j ^ 2 := by
    push_cast [param]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.norm_eq_abs, sq_abs]; ring
  have hexp_le : -(‖WithLp.toLp 2 v‖ * t) ^ 2 / (2 * ((∑ j : Fin m, param j : ℝ≥0) : ℝ)) ≤
      -2 * c ^ 2 * m * t ^ 2 := by
    rw [hpar_sum, neg_div, show -2 * c ^ 2 * (m : ℝ) * t ^ 2 = -(2 * c ^ 2 * m * t ^ 2) by ring,
      neg_le_neg_iff]
    have hv_sq : c ^ 2 * (m : ℝ) ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hv_lb 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
    calc 2 * c ^ 2 * (m : ℝ) * t ^ 2
        ≤ 2 * ‖WithLp.toLp 2 v‖ ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
      _ = (‖WithLp.toLp 2 v‖ * t) ^ 2 / (1 / 2 : ℝ) := by ring
      _ ≤ (‖WithLp.toLp 2 v‖ * t) ^ 2 / (2 * ((1 / 4 : ℝ) * ∑ j : Fin m, w j ^ 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hsub : {ω | ‖WithLp.toLp 2 v‖ * t ≤ |∑ j : Fin m, Y j ω|} ⊆
      {ω | ‖WithLp.toLp 2 v‖ * t ≤ ∑ j : Fin m, Y j ω} ∪
        {ω | ‖WithLp.toLp 2 v‖ * t ≤ ∑ j : Fin m, -Y j ω} := fun ω hω ↦ by
    rcases le_total 0 (∑ j : Fin m, Y j ω) with h0 | h0
    · left; simpa [abs_of_nonneg h0] using hω
    · right; simpa [Finset.sum_neg_distrib, abs_of_nonpos h0] using hω
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hpos_tail.trans (Real.exp_le_exp.mpr hexp_le),
    hneg_tail.trans (Real.exp_le_exp.mpr hexp_le)]

/-- Row-sum Hoeffding inequality (`eq:hoeffding`, `analysis.tex:107-111`), strict event
`‖v‖ * t < |∑ j, ...|`. -/
theorem hoeffding_row_sum_tail {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hm : 0 < m) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ‖WithLp.toLp 2 v‖ * t < |∑ j : Fin m, (X ω i j - u i * v j) *
        ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ|} ≤
      2 * Real.exp (-2 * c ^ 2 * m * t ^ 2) :=
  have _ := hX.isRankOne.isProbabilityMeasure
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (hoeffding_row_sum_tail_le hX hm i ht)

/-! ### 4. Spectral Confidence Bounds (`eq:thm1proof`, `thm:final_confidence`) -/

/-- Unrestricted `C₄` spectral confidence bound (`eq:thm1proof`, `analysis.tex:148`), non-strict
deviation event `ε ≤ |û_i - u_i|`. -/
theorem spectralEstimate_tail_C4_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      ((m + n + 2 : ℕ) : ℝ) * Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) := by
  have _ := hX.isRankOne.isProbabilityMeasure
  have hc_pos := hX.c_pos; have hc_lt1 := hX.c_lt_one
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_toLp_pos_of_mem hm hc_pos hX.v_mem
  let K : ℝ := ((m + n + 2 : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  by_cases hcond : Real.log K < constC4 c * min (m : ℝ) n * ε ^ 2
  · let v₀ : EuclideanSpace ℝ (Fin m) := (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v
    have hE_lt : (2 / c) * ∫ ω', ‖vhatOpp n m (X ω') i - v₀‖ ∂μ < ε / 3 := by
      have hcond' : Real.log ((m + n : ℕ) + 2 : ℝ) < constC4 c * min (m : ℝ) n * ε ^ 2 := by
        simpa [K, Nat.cast_add] using hcond
      by_cases hi : i.1 < n / 2
      · simp_rw [vhatOpp_apply_lt n m _ hi]
        exact davisKahan_expectation_sharp_rowSplitB hX hn hm hε0 hε1 hcond'
      · simp_rw [vhatOpp_apply_ge n m _ (not_lt.mp hi)]
        exact davisKahan_expectation_sharp_rowSplitA hX hn hm hε0 hε1 hcond'
    let A : Set Ω := {ω | ‖WithLp.toLp 2 v‖ * (ε / 3) ≤
      |∑ j : Fin m, (X ω i j - u i * v j) * ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ|}
    let B : Set Ω := {ω | c * ε / 3 ≤ ‖vhatOpp n m (X ω) i - v₀‖}
    have hae_sub : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} →
        ω ∈ A ∪ B := by
      filter_upwards [elementwise_error_le hX hm i] with ω hω hε
      change ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i| at hε
      by_contra hAB
      simp only [Set.mem_union, not_or, A, B, Set.mem_ofPred_eq, not_le] at hAB
      have hT1 : (‖WithLp.toLp 2 v‖)⁻¹ * |∑ j : Fin m, (X ω i j - u i * v j) *
          ∫ ω', (vhatOpp n m (X ω') i).ofLp j ∂μ| < ε / 3 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hv_pos]; linarith [hAB.1]
      have hT2 : (1 / c) * ‖vhatOpp n m (X ω) i - v₀‖ < ε / 3 := by
        rw [one_div_mul_eq_div, div_lt_iff₀ hc_pos]; linarith [hAB.2]
      linarith [hω]
    have hmeas_union := (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae hae_sub)).trans (measureReal_union_le A B)
    have hexp_A : -2 * c ^ 2 * m * (ε / 3) ^ 2 ≤ -constC4 c * min (m : ℝ) n * ε ^ 2 := by
      rw [constC4_def]
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_left (1 / 18 : ℝ) (constC2 c / 9)) (sq_nonneg c)
      have h3 := mul_le_mul (h1.trans (by linarith [sq_nonneg c] : c ^ 2 * (1 / 18 : ℝ) ≤
        2 * c ^ 2 / 9)) (min_le_left (m : ℝ) n) (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)]
    have hA_le : μ.real A ≤ 2 * Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) :=
      (hoeffding_row_sum_tail_le hX hm i (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_A) zero_le_two)
    have hexp_B : -constC2 c * (c * ε / 3) ^ 2 * min (m : ℝ) n ≤
        -constC4 c * min (m : ℝ) n * ε ^ 2 := by
      rw [constC4_def]
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right (1 / 18 : ℝ) (constC2 c / 9)) (sq_nonneg c)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (le_min (Nat.cast_nonneg m) (Nat.cast_nonneg n)))
        (sq_nonneg ε)
      linarith [show c ^ 2 * (constC2 c / 9) * min (m : ℝ) n * ε ^ 2 =
        constC2 c * (c * ε / 3) ^ 2 * min (m : ℝ) n by ring]
    have hB_le : μ.real B ≤
        ((m + n : ℕ) : ℝ) * Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) := by
      have hcε0 : 0 < c * ε / 3 := by positivity
      have hcε1 : c * ε / 3 < 1 := by nlinarith
      have hdk : μ.real B ≤ ((m + n : ℕ) : ℝ) *
          Real.exp (-constC2 c * (c * ε / 3) ^ 2 * min (m : ℝ) n) := by
        by_cases hi : i.1 < n / 2
        · simpa [B, vhatOpp_apply_lt n m _ hi] using davisKahan_tail_rowSplitB hX hn hm hcε0 hcε1
        · simpa [B, vhatOpp_apply_ge n m _ (not_lt.mp hi)] using
            davisKahan_tail_rowSplitA hX hn hm hcε0 hcε1
      exact hdk.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_B) (Nat.cast_nonneg _))
    refine hmeas_union.trans ((add_le_add hA_le hB_le).trans_eq ?_); push_cast; ring
  · have hle : constC4 c * min (m : ℝ) n * ε ^ 2 ≤ Real.log K := not_lt.mp hcond
    have hexp : K⁻¹ ≤ Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) := by
      rw [← Real.exp_log hK_pos, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    exact measureReal_le_one.trans (by
      calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
        _ ≤ K * Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hexp hK_pos.le)

/-- Unrestricted `C₄` spectral confidence bound (`eq:thm1proof`, `analysis.tex:148`), strict
deviation event `ε < |û_i - u_i|`. -/
theorem spectralEstimate_tail_C4 {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      ((m + n + 2 : ℕ) : ℝ) * Real.exp (-constC4 c * min (m : ℝ) n * ε ^ 2) :=
  have _ := hX.isRankOne.isProbabilityMeasure
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (spectralEstimate_tail_C4_le hX hn hm hε0 hε1 i)

/-- Unrestricted `C₁` spectral confidence bound (without assuming `m ≤ n`), non-strict event
`ε ≤ |û_i - u_i|`. -/
theorem spectralEstimate_tail_C1_unrestricted_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      ((m + n + 2 : ℕ) : ℝ) * Real.exp (-constC1 c * min (m : ℝ) n * ε ^ 2) := by
  refine (spectralEstimate_tail_C4_le hX hn hm hε0 hε1 i).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  nlinarith [constC1_le_constC4 c, (by positivity : 0 ≤ min (m : ℝ) n * ε ^ 2)]

/-- Unrestricted `C₁` spectral confidence bound (without assuming `m ≤ n`), strict event
`ε < |û_i - u_i|`. -/
theorem spectralEstimate_tail_C1_unrestricted {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      ((m + n + 2 : ℕ) : ℝ) * Real.exp (-constC1 c * min (m : ℝ) n * ε ^ 2) :=
  have _ := hX.isRankOne.isProbabilityMeasure
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (spectralEstimate_tail_C1_unrestricted_le hX hn hm hε0 hε1 i)

/-- Theorem `thm:final_confidence` (`eq:uibound`, `analysis.tex:68-75`), non-strict deviation
event `ε ≤ |û_i - u_i|`. -/
theorem final_confidence_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε ≤ |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      3 * (n : ℝ) * Real.exp (-constC1 c * (m : ℝ) * ε ^ 2) := by
  have hle := spectralEstimate_tail_C1_unrestricted_le hX hn hm hε0 hε1 i
  rw [min_eq_left (Nat.cast_le.mpr hmn)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : m + n + 2 ≤ 3 * n)) (Real.exp_pos _).le)

/-- Theorem `thm:final_confidence` (`eq:uibound`, `analysis.tex:68-75`), strict deviation event
`ε < |û_i - u_i|`. -/
theorem final_confidence {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hn : 2 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    μ.real {ω | ε < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
      3 * (n : ℝ) * Real.exp (-constC1 c * (m : ℝ) * ε ^ 2) :=
  have _ := hX.isRankOne.isProbabilityMeasure
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (final_confidence_le hX hn hm hmn hε0 hε1 i)

/-- Explicit non-degenerate intended-domain witness inhabiting all hypotheses of
`final_confidence` jointly (`n = 3, m = 2`, nonconstant `u, v`, genuine product Bernoulli
measure). -/
theorem final_confidence_nonvacuous_witness :
    ∃ (n m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (c C ε : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (X : Ω → Matrix (Fin n) (Fin m) ℝ),
      2 ≤ n ∧ 0 < m ∧ m ≤ n ∧ 0 < ε ∧ ε < 1 ∧
      (∃ i₁ i₂, u i₁ ≠ u i₂) ∧ (∃ j₁ j₂, v j₁ ≠ v j₂) ∧
      IsBoundedRankOneModel n m μ c C u v X ∧
      ∀ i : Fin n,
        μ.real {ω | ε < |spectralEstimate ‖WithLp.toLp 2 v‖ (X ω) i - u i|} ≤
          3 * (n : ℝ) * Real.exp (-constC1 c * (m : ℝ) * ε ^ 2) := by
  let u : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
  let v : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hu : ∀ i, u i ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [u]
  have hv : ∀ j, v j ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) := fun j ↦ by
    fin_cases j <;> constructor <;> norm_num [v]
  let μ : Measure ((Fin 3 × Fin 2) → ℝ) := Measure.pi fun p : Fin 3 × Fin 2 ↦
    bernoulliMeasure (1 : ℝ) 0
      ⟨u p.1 * v p.2, prodBernoulli_mem (by norm_num) (by norm_num) hu hv p⟩
  let X : ((Fin 3 × Fin 2) → ℝ) → Matrix (Fin 3) (Fin 2) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hmod : IsBoundedRankOneModel 3 2 μ (1 / 5) (4 / 5) u v X :=
    prodBernoulli_isBoundedRankOneModel (by norm_num) (by norm_num) (by norm_num) hu hv
  exact ⟨3, 2, (Fin 3 × Fin 2) → ℝ, inferInstance, μ, 1 / 5, 4 / 5, 1 / 2, u, v, X,
    by omega, by omega, by omega, by norm_num, by norm_num,
    ⟨0, 1, by norm_num [u]⟩, ⟨0, 1, by norm_num [v]⟩, hmod,
    fun i ↦ final_confidence hmod (by omega) (by omega) (by omega) (by norm_num) (by norm_num) i⟩

end Papers.arxiv_2011_04832
