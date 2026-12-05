module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2009_09304.EstimatorDefs
public import Papers.arxiv_2009_09304.SuboptimalityConcentration

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Excess-Risk Suboptimality Lower Bound for Constrained Least Squares

This module formalizes in Lean 4 under standard Lean axioms the population risk geometry, exact
unconstrained empirical risk minimizer identities, and expected excess-risk lower bound for
constrained least squares under the bounded sparse-dense mixture distribution `badDistMeasure d`
of Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via
non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023):

1. **Standing boundedness and finite-support integrability (`badDistMeasure`)**:
   `isCovariateBounded_badDistMeasure`, `isResponseBounded_badDistMeasure`,
   `isBoundedRegressionLaw_badDistMeasure`, and `hasSquareIntegrableResponse_badDistMeasure`
   verify `r = 1` and `m = 1` on `badDistMeasure d`, while `integrable_pi_badDistMeasure` and
   `integrable_and_integral_iid_badDistMeasure` establish automatic Bochner integrability on the
   finite-support product space without measurability assumptions on arbitrary ERM selectors.
2. **Population second moment, unique optimal predictor, and quadratic curvature**:
   `badDistAlpha`, `badDistBeta`, `badDistPopCov`, and `badDistOptimalPredictor` compute the
   exact population covariance `Σ = α 1 1ᵀ + β I_d`, cross-moment `𝔼[Y X]`, unique unconstrained
   and constrained optimal predictor `((√d - 1) / (2 √d - 1)) • 1` for `b ≥ √d / 2`, and the
   strong convexity lower bound `(1 / 2) d^{-3/2} ‖ω - ω*_b‖^2 ≤ R(ω) - R(ω*_b)`.
3. **Sherman–Morrison closed-form ERM identity and Euclidean norm bound**:
   `IsBadDistSample`, `erm_closed_form_cleared`, and `erm_expressions_identities` express
   `unconstrainedSampleERM X Y` in terms of `allOnesVec d`, `(sparseGramMatrix d n X)⁻¹`, and
   `centeredCountsVec d n X`, prove unique empirical optimality when `sparseGramMatrix d n X` is
   invertible, and establish `‖ω̂_∞‖^2 ≤ n^2 d^{-2} (1ᵀ A⁻² 1)`.
4. **Expected excess-risk lower bound and Shamir conjecture resolution**:
   `erm_suboptimality_lower_bound_pi`, `erm_suboptimality_lower_bound_constrainedMinRisk`,
   `erm_suboptimality_lower_bound_iid`, `exists_constants_erm_suboptimality_lower_bound`,
   `exists_bounded_law_erm_suboptimality_gap`, and `erm_suboptimality_nonvacuity_256` prove the
   `Ω(d^{3/2} / n)` expected excess-risk lower bound for any constrained least squares estimator
   when `IsSquare d`, `d ≥ 256`, `b ≥ 17 √d`, and `n ≥ 256 d^3 log d`, together with a concrete
   joint non-vacuity witness at `d = 256`, `n = 256^5`, and `b = 272`.

## Main declarations

* `Papers.arxiv_2009_09304.isCovariateBounded_badDistMeasure`,
  `Papers.arxiv_2009_09304.isResponseBounded_badDistMeasure`,
  `Papers.arxiv_2009_09304.isBoundedRegressionLaw_badDistMeasure`,
  `Papers.arxiv_2009_09304.hasSquareIntegrableResponse_badDistMeasure`,
  `Papers.arxiv_2009_09304.integrable_pi_badDistMeasure`
* `Papers.arxiv_2009_09304.badDistAlpha`, `Papers.arxiv_2009_09304.badDistBeta`,
  `Papers.arxiv_2009_09304.badDistPopCov`,
  `Papers.arxiv_2009_09304.badDistOptimalPredictor`,
  `Papers.arxiv_2009_09304.isOptimalPredictor_badDistMeasure_iff`,
  `Papers.arxiv_2009_09304.badDist_excess_risk_lower_bound`
* `Papers.arxiv_2009_09304.IsBadDistSample`,
  `Papers.arxiv_2009_09304.unnormRegGram_zero_eq_add_sparseGramMatrix`,
  `Papers.arxiv_2009_09304.erm_closed_form_cleared`,
  `Papers.arxiv_2009_09304.erm_expressions_identities`
* `Papers.arxiv_2009_09304.erm_suboptimality_lower_bound_pi`,
  `Papers.arxiv_2009_09304.erm_suboptimality_lower_bound_constrainedMinRisk`,
  `Papers.arxiv_2009_09304.erm_suboptimality_lower_bound_iid`,
  `Papers.arxiv_2009_09304.exists_constants_erm_suboptimality_lower_bound`,
  `Papers.arxiv_2009_09304.exists_bounded_law_erm_suboptimality_gap`,
  `Papers.arxiv_2009_09304.erm_suboptimality_nonvacuity_256`

## Source correspondence

* `main.tex` (`arXiv:2009.09304v2`):
  - Section 1 (Unnumbered Theorem, Equations (4)–(5), lines 210–217) & Section 3, Theorem 3.1
    (lines 549–560): `isBoundedRegressionLaw_badDistMeasure`,
    `erm_suboptimality_lower_bound_pi`, `erm_suboptimality_lower_bound_iid`,
    `exists_constants_erm_suboptimality_lower_bound`, `exists_bounded_law_erm_suboptimality_gap`.
  - Section 4.2, Lemma 4.1 (lines 887–901) and Appendix D.1 (Proof of Lemma 4.1, lines 1291–1370):
    `badDistAlpha`, `badDistBeta`, `badDistPopCov`, `badDistOptimalPredictor`,
    `isUnconstrainedOptimalPredictor_badDistMeasure_iff`,
    `isOptimalPredictor_badDistMeasure_iff`, `badDist_excess_risk_lower_bound`.
  - Section 4.2, Lemma 4.2 (Equation (35), lines 948–972) and Appendix D.2 (Proof of Lemma 4.2,
    lines 1372–1473): `unnormRegGram_zero_eq_add_sparseGramMatrix`,
    `regSampleMoment_zero_eq_add_sparseGramMatrix`, `erm_closed_form_cleared`,
    `erm_expressions_identities`.
  - Section 4.2, Proof of Theorem 3.1 (lines 1013–1061):
    `norm_unconstrainedSampleERM_le_of_goodEvent`,
    `isConstrainedERM_eq_unconstrainedSampleERM_of_goodEvent`,
    `excess_risk_ge_of_goodEvent`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Matrix Set Filter Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Standing Boundedness and Finite-Support Integrability for `badDistMeasure` -/

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq_inv_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, rpow_three_halves_eq_mul_sqrt hx]

private lemma norm_sparseCovariate_le_one_all {d : ℕ} {S : Finset (Fin d)}
    (hS : S ∈ sparseSubsets d) : ‖sparseCovariate d S‖ ≤ 1 := by
  have hsq : ‖sparseCovariate d S‖ ^ 2 ≤ 1 := by
    rw [norm_sq_sparseCovariate, mem_sparseSubsets.mp hS]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · have hk_le : (Nat.sqrt d : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.le_sqrt_of_sq_le (by simpa [sq] using (Nat.cast_le.mpr (Nat.sqrt_le d) :
          ((Nat.sqrt d * Nat.sqrt d : ℕ) : ℝ) ≤ (d : ℝ)))
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
      exact (mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hsqrt_pos.le)).trans_eq
        (inv_mul_cancel₀ hsqrt_pos.ne')
  nlinarith [norm_nonneg (sparseCovariate d S)]

/-- The sparse-dense mixture `badDistMeasure d` satisfies `IsCovariateBounded (badDistMeasure d) 1`
(`‖X‖ ≤ 1` almost surely, `r = 1`) for every dimension `d`. -/
theorem isCovariateBounded_badDistMeasure (d : ℕ) :
    IsCovariateBounded (badDistMeasure d) 1 := by
  refine ⟨zero_le_one, ?_⟩
  filter_upwards [ae_badDistMeasure_cases d] with z hz
  rcases hz with rfl | ⟨S, hS, rfl⟩
  · rw [densePoint_fst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)),
      norm_allOnesVec]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd_pos)
      have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos').ne'
      have hsq : (d : ℝ)⁻¹ * Real.sqrt (d : ℝ) = (Real.sqrt (d : ℝ))⁻¹ := by
        field_simp [hd_pos'.ne', hsqrt_ne]
        exact Real.sq_sqrt hd_pos'.le
      exact hsq ▸ inv_le_one_of_one_le₀ h1
  · rw [sparsePoint_fst]; exact norm_sparseCovariate_le_one_all hS

/-- The sparse-dense mixture `badDistMeasure d` satisfies `IsResponseBounded (badDistMeasure d) 1`
(`|Y| ≤ 1` almost surely, `m = 1`) for every dimension `d`. -/
theorem isResponseBounded_badDistMeasure (d : ℕ) :
    IsResponseBounded (badDistMeasure d) 1 := by
  refine ⟨zero_le_one, ?_⟩
  filter_upwards [ae_badDistMeasure_cases d] with z hz
  rcases hz with rfl | ⟨_, _, rfl⟩ <;> simp

/-- Joint boundedness `IsBoundedRegressionLaw (badDistMeasure d) 1 1` (`r = 1`, `m = 1`) for every
dimension `d`. -/
theorem isBoundedRegressionLaw_badDistMeasure (d : ℕ) :
    IsBoundedRegressionLaw (badDistMeasure d) 1 1 :=
  ⟨isCovariateBounded_badDistMeasure d, isResponseBounded_badDistMeasure d⟩

/-- Square-integrability `HasSquareIntegrableResponse (badDistMeasure d)` for every
dimension `d`. -/
theorem hasSquareIntegrableResponse_badDistMeasure (d : ℕ) :
    HasSquareIntegrableResponse (badDistMeasure d) :=
  (isResponseBounded_badDistMeasure d).hasSquareIntegrableResponse

/-- Finite support `{densePoint d} ∪ {sparsePoint d S | S ∈ sparseSubsets d}` of
`badDistMeasure d`. -/
def badDistSupport (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {densePoint d} ∪ sparsePoint d '' (sparseSubsets d : Set (Finset (Fin d)))

/-- Definitional expansion of `badDistSupport`. -/
theorem badDistSupport_def (d : ℕ) :
    badDistSupport d =
      {densePoint d} ∪ sparsePoint d '' (sparseSubsets d : Set (Finset (Fin d))) := by rfl

/-- Characterization of membership in `badDistSupport d`. -/
@[simp, grind =]
theorem mem_badDistSupport_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin d) × ℝ} :
    z ∈ badDistSupport d ↔
      z = densePoint d ∨ ∃ S ∈ sparseSubsets d, z = sparsePoint d S := by
  simp only [badDistSupport_def, mem_union, mem_singleton_iff, mem_image, mem_coe]
  exact or_congr_right ⟨by rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩,
    by rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩⟩

/-- `badDistSupport d` is a finite set for every `d : ℕ`. -/
theorem finite_badDistSupport (d : ℕ) : (badDistSupport d).Finite :=
  (finite_singleton (densePoint d)).union ((sparseSubsets d).finite_toSet.image (sparsePoint d))

/-- Almost every draw from `badDistMeasure d` belongs to `badDistSupport d`. -/
theorem ae_mem_badDistSupport (d : ℕ) :
    ∀ᵐ z ∂badDistMeasure d, z ∈ badDistSupport d := by
  filter_upwards [ae_badDistMeasure_cases d] with z hz
  exact mem_badDistSupport_iff.mpr hz

private lemma exists_measurable_sampleSupport_finset (d n : ℕ) :
    ∃ Fn : Finset (Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      MeasurableSet (Fn : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) ∧
      (∀ s ∈ Fn, ∀ i : Fin n, s i ∈ badDistSupport d) ∧
      (∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d),
        s ∈ (Fn : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ))) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := (finite_badDistSupport d).toFinset
  let Fn : Finset (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Fintype.piFinset fun _ : Fin n ↦ F
  have hmeas : MeasurableSet (Fn : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
    Fn.measurableSet
  have hmem : ∀ s ∈ Fn, ∀ i : Fin n, s i ∈ badDistSupport d := fun s hs i ↦
    (finite_badDistSupport d).mem_toFinset.mp (Fintype.mem_piFinset.mp hs i)
  have hae : ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d), s ∈ (Fn : Set _) := by
    have hall : ∀ i : Fin n, ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d),
        s i ∈ badDistSupport d := fun i ↦
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ badDistMeasure d) i).quasiMeasurePreserving.ae (ae_mem_badDistSupport d)
    filter_upwards [eventually_all.mpr hall] with s hs
    exact Finset.mem_coe.mpr
      (Fintype.mem_piFinset.mpr fun i ↦ (finite_badDistSupport d).mem_toFinset.mpr (hs i))
  exact ⟨Fn, hmeas, hmem, hae⟩

/-- Because `Measure.pi (fun _ : Fin n ↦ badDistMeasure d)` is supported on a finite set of
Borel-measurable singletons, **every** map `f : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → E` into a
normed group is automatically Bochner integrable (with zero measurability hypothesis on `f`). -/
theorem integrable_pi_badDistMeasure {E : Type*} [NormedAddCommGroup E] (d n : ℕ)
    (f : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → E) :
    Integrable f (Measure.pi fun _ : Fin n ↦ badDistMeasure d) := by
  obtain ⟨Fn, _, _, hae⟩ := exists_measurable_sampleSupport_finset d n
  let f_meas : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → E :=
    fun s ↦ ∑ s₀ ∈ Fn, ({s₀} : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)).indicator
      (fun _ ↦ f s₀) s
  have hint : Integrable f_meas (Measure.pi fun _ : Fin n ↦ badDistMeasure d) :=
    integrable_finsetSum Fn fun s₀ _ ↦
      (integrable_const (f s₀)).indicator (measurableSet_singleton s₀)
  refine hint.congr ?_
  filter_upwards [hae] with s hs
  simp only [f_meas, indicator_apply, mem_singleton_iff]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s₀ _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_coe.mp hs) hnot

/-- Transfer of Bochner integrability and expectation from `Measure.pi (fun _ ↦ badDistMeasure d)`
to any probability space `(Ω, μ)` carrying an i.i.d. sample `IsIIDSample μ (badDistMeasure d) X Y`,
requiring **zero** measurability assumption on `f`. -/
theorem integrable_and_integral_iid_badDistMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d n : ℕ} {μ : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hIID : IsIIDSample μ (badDistMeasure d) X Y)
    (f : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → E) :
    Integrable (fun ω₀ ↦ f (bundleSample X Y ω₀)) μ ∧
      (∫ ω₀, f (bundleSample X Y ω₀) ∂μ) =
        ∫ s, f s ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d := by
  have hlaw := hIID.hasLaw_bundleSample
  obtain ⟨Fn, hFn_meas, _, hae_pi⟩ := exists_measurable_sampleSupport_finset d n
  let f_meas : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → E :=
    ∑ s₀ ∈ Fn, ({s₀} : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)).indicator (fun _ ↦ f s₀)
  have hf_sm : StronglyMeasurable f_meas :=
    Finset.stronglyMeasurable_sum Fn fun s₀ _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton s₀)
  have hcompl_zero : (Measure.pi fun _ : Fin n ↦ badDistMeasure d) (Fn : Set _)ᶜ = 0 :=
    ae_iff.mp hae_pi
  have hae_μ : ∀ᵐ ω₀ ∂μ, bundleSample X Y ω₀ ∈ (Fn : Set _) := by
    rw [ae_iff]
    have hpre : {ω₀ | bundleSample X Y ω₀ ∉ (Fn : Set _)} =
        bundleSample X Y ⁻¹' (Fn : Set _)ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hFn_meas.compl, hlaw.map_eq]
    exact hcompl_zero
  have hpt_eq : ∀ s ∈ (Fn : Set _), f_meas s = f s := by
    intro s hs
    simp only [f_meas, Finset.sum_apply, indicator_apply, mem_singleton_iff]
    rw [Finset.sum_eq_single s]
    · simp
    · intro s₀ _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_coe.mp hs) hnot
  have hae_eq_pi : f_meas =ᵐ[Measure.pi fun _ : Fin n ↦ badDistMeasure d] f := by
    filter_upwards [hae_pi] with s hs; exact hpt_eq s hs
  have hae_eq_μ : (fun ω₀ ↦ f_meas (bundleSample X Y ω₀)) =ᵐ[μ]
      fun ω₀ ↦ f (bundleSample X Y ω₀) := by
    filter_upwards [hae_μ] with ω₀ hω₀; exact hpt_eq _ hω₀
  have hint_pi_meas : Integrable f_meas (Measure.pi fun _ : Fin n ↦ badDistMeasure d) :=
    (integrable_pi_badDistMeasure d n f).congr hae_eq_pi.symm
  have hint_μ_meas : Integrable (fun ω₀ ↦ f_meas (bundleSample X Y ω₀)) μ := by
    rw [← hlaw.map_eq] at hint_pi_meas
    exact (integrable_map_measure hf_sm.aestronglyMeasurable hlaw.aemeasurable).mp hint_pi_meas
  have hcomp_int : (∫ ω₀, f_meas (bundleSample X Y ω₀) ∂μ) =
      ∫ s, f_meas s ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d := by
    simpa only [Function.comp_apply] using hlaw.integral_comp hf_sm.aestronglyMeasurable
  exact ⟨hint_μ_meas.congr hae_eq_μ,
    (integral_congr_ae hae_eq_μ.symm).trans (hcomp_int.trans (integral_congr_ae hae_eq_pi))⟩

/-! ### 2. Population Second Moment, Optimal Predictor, and Curvature -/

/-- Off-diagonal rank-one coefficient `α = (1 - d^{-1/2}) d^{-2} + (d^2 + d^{3/2})⁻¹` of the
population second-moment matrix under `badDistMeasure d`. -/
def badDistAlpha (d : ℕ) : ℝ :=
  (1 - (Real.sqrt (d : ℝ))⁻¹) * ((d : ℝ) ^ 2)⁻¹ +
    ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹

/-- Definitional expansion of `badDistAlpha`. -/
theorem badDistAlpha_def (d : ℕ) :
    badDistAlpha d =
      (1 - (Real.sqrt (d : ℝ))⁻¹) * ((d : ℝ) ^ 2)⁻¹ +
        ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by rfl

/-- Isotropic coefficient `β = d^{-3/2} - (d^2 + d^{3/2})⁻¹` of the population second-moment
matrix under `badDistMeasure d`. -/
def badDistBeta (d : ℕ) : ℝ :=
  ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ - ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹

/-- Definitional expansion of `badDistBeta`. -/
theorem badDistBeta_def (d : ℕ) :
    badDistBeta d =
      ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ - ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by rfl

/-- Population second-moment matrix `Σ = α 1 1ᵀ + β I_d` of `badDistMeasure d`. -/
def badDistPopCov (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  badDistAlpha d • outerProd (allOnesVec d) + badDistBeta d • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `badDistPopCov`. -/
theorem badDistPopCov_def (d : ℕ) :
    badDistPopCov d =
      badDistAlpha d • outerProd (allOnesVec d) +
        badDistBeta d • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Strict positivity `0 < badDistAlpha d` for `4 ≤ d`. -/
theorem badDistAlpha_pos {d : ℕ} (hd4 : 4 ≤ d) : 0 < badDistAlpha d := by
  rw [badDistAlpha_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd4)
  have hinv_lt : (Real.sqrt (d : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact add_pos (mul_pos (sub_pos.mpr hinv_lt) (by positivity)) (by positivity)

/-- Lower bound `(1 / 2) * d^{-3/2} ≤ badDistBeta d` for `4 ≤ d`. -/
theorem badDistBeta_ge_half_rpow {d : ℕ} (hd4 : 4 ≤ d) :
    (1 / 2 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ badDistBeta d := by
  rw [badDistBeta_def, rpow_neg_three_halves_eq_inv_mul_sqrt (Nat.cast_nonneg d)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd4)
  have hd_sq : (d : ℝ) ^ 2 = Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    calc (d : ℝ) ^ 2 = (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
          rw [Real.mul_self_sqrt hd_pos.le, sq]
      _ = Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) := by ring
  have hden_ge : 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
      (d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ) := by
    have hmul : 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
        Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    linarith [hd_sq, show 0 ≤ (d : ℝ) * Real.sqrt (d : ℝ) by positivity]
  have hinv_le : ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ ≤
      (1 / 2 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
    refine (inv_anti₀ (by positivity) hden_ge).trans_eq ?_
    rw [mul_inv, one_div]
  linarith

/-- Strict positivity `0 < badDistBeta d` for `4 ≤ d`. -/
theorem badDistBeta_pos {d : ℕ} (hd4 : 4 ≤ d) : 0 < badDistBeta d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact lt_of_lt_of_le (by positivity) (badDistBeta_ge_half_rpow hd4)

/-- Symmetry of `badDistPopCov d`. -/
theorem isSymm_badDistPopCov (d : ℕ) : (badDistPopCov d).IsSymm :=
  ((isSymm_outerProd (allOnesVec d)).smul _).add (Matrix.isSymm_one.smul _)

/-- Strict positive definiteness of `badDistPopCov d` for `4 ≤ d`. -/
theorem posDef_badDistPopCov {d : ℕ} (hd4 : 4 ≤ d) : (badDistPopCov d).PosDef := by
  rw [badDistPopCov_def, add_comm]
  exact (Matrix.PosDef.one.smul (badDistBeta_pos hd4)).add_posSemidef
    ((posSemidef_outerProd (allOnesVec d)).smul (badDistAlpha_pos hd4).le)

/-- Exact population second-moment identity `∫ z, outerProd z.1 ∂badDistMeasure d = badDistPopCov d`
for `IsSquare d` and `4 ≤ d`. -/
theorem integral_outerProd_badDistMeasure {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) :
    (∫ z, outerProd z.1 ∂badDistMeasure d) = badDistPopCov d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [integral_badDistMeasure]
  have hdense : outerProd (densePoint d).1 = ((d : ℝ) ^ 2)⁻¹ • outerProd (allOnesVec d) := by
    ext i j
    simp only [densePoint_fst, outerProd_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  have hsparse : ((sparseSubsets d).card : ℝ)⁻¹ •
      ∑ S ∈ sparseSubsets d, outerProd (sparsePoint d S).1 = sparseUnitExpectedGram d := by
    simp_rw [sparsePoint_fst, outerProd_def]
    exact avg_sparseCovariate_outer_eq hd hd4
  rw [hdense, hsparse, sparseUnitExpectedGram_def, smul_smul, smul_add, smul_smul, smul_smul,
    badDistPopCov_def]
  have hprod : Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ)) =
      (d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ) := by
    calc Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ) + (d : ℝ))
        = (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) +
            (d : ℝ) * Real.sqrt (d : ℝ) := by ring
      _ = (d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le, sq]
  have hoff_mul : (Real.sqrt (d : ℝ))⁻¹ * sparseOffDiagEntry d =
      ((d : ℝ) ^ 2 + (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
    rw [sparseOffDiagEntry_def, ← mul_inv, hprod]
  have hdiag_mul : (Real.sqrt (d : ℝ))⁻¹ * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) = badDistBeta d := by
    rw [mul_sub, ← mul_inv, mul_comm (Real.sqrt (d : ℝ)) (d : ℝ), hoff_mul, badDistBeta_def]
  rw [hoff_mul, hdiag_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, outerProd_def, smul_eq_mul, badDistAlpha_def]
  ring

private lemma integral_inner_outerProd_badDistMeasure {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (u w : EuclideanSpace ℝ (Fin d)) :
    (∫ z, ⟪u, (outerProd z.1).toEuclideanLin w⟫_ℝ ∂badDistMeasure d) =
      ⟪u, (badDistPopCov d).toEuclideanLin w⟫_ℝ := by
  let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪u, M.toEuclideanLin w⟫_ℝ
      map_add' := fun M₁ M₂ ↦ by rw [map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := fun c M ↦ by
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hcomp := L.toContinuousLinearMap.integral_comp_comm
    (integrable_badDistMeasure d fun z ↦ outerProd z.1)
  rw [integral_outerProd_badDistMeasure hd hd4] at hcomp
  exact hcomp

/-- Exact quadratic-form expectation under `badDistMeasure d` for `IsSquare d` and `4 ≤ d`. -/
theorem integral_inner_sq_badDistMeasure {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫ z, ⟪v, z.1⟫_ℝ ^ 2 ∂badDistMeasure d) =
      badDistAlpha d * ⟪v, allOnesVec d⟫_ℝ ^ 2 + badDistBeta d * ‖v‖ ^ 2 := by
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪v, z.1⟫_ℝ ^ 2) =
      fun z ↦ ⟪v, (outerProd z.1).toEuclideanLin v⟫_ℝ := by
    ext z; rw [inner_toEuclideanLin_outerProd, real_inner_comm]
  rw [hpt, integral_inner_outerProd_badDistMeasure hd hd4 v v, badDistPopCov_def, map_add,
    map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_toEuclideanLin_outerProd, real_inner_comm (allOnesVec d) v,
    real_inner_self_eq_norm_sq]

/-- Exact cross-moment `∫ z, z.2 • z.1 ∂badDistMeasure d = (1 - d^{-1/2}) d⁻¹ • 1`. -/
theorem integral_response_smul_covariate_badDistMeasure (d : ℕ) :
    (∫ z, z.2 • z.1 ∂badDistMeasure d) =
      ((1 - (Real.sqrt (d : ℝ))⁻¹) * (d : ℝ)⁻¹) • allOnesVec d := by
  rw [integral_badDistMeasure]; simp [smul_smul]

/-- Closed-form population optimal predictor `ω*_b = ((√d - 1) / (2 √d - 1)) • 1` under
`badDistMeasure d`. -/
def badDistOptimalPredictor (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1)) • allOnesVec d

/-- Definitional expansion of `badDistOptimalPredictor`. -/
theorem badDistOptimalPredictor_def (d : ℕ) :
    badDistOptimalPredictor d =
      ((Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1)) • allOnesVec d := by rfl

/-- Coordinate evaluation of `badDistOptimalPredictor d`. -/
@[simp, grind =]
theorem badDistOptimalPredictor_apply (d : ℕ) (j : Fin d) :
    (badDistOptimalPredictor d).ofLp j =
      (Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1) := by
  simp [badDistOptimalPredictor]

/-- Normal equation `(badDistPopCov d) ω*_∞ = 𝔼[Y X]` for `badDistOptimalPredictor d` when
`4 ≤ d`. -/
theorem badDistPopCov_toEuclideanLin_optimal {d : ℕ} (hd4 : 4 ≤ d) :
    (badDistPopCov d).toEuclideanLin (badDistOptimalPredictor d) =
      ∫ z, z.2 • z.1 ∂badDistMeasure d := by
  rw [integral_response_smul_covariate_badDistMeasure, badDistOptimalPredictor_def,
    badDistPopCov_def, map_smul, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_outerProd,
    real_inner_self_eq_norm_sq, norm_sq_allOnesVec, Matrix.toLpLin_one, LinearMap.id_apply,
    smul_smul, ← add_smul, smul_smul]
  congr 1
  set s := Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs2 : (2 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd4)
  have hd_eq : (d : ℝ) = s ^ 2 := (Real.sq_sqrt hd_pos.le).symm
  have hden1 : 2 * s - 1 ≠ 0 := by linarith
  have hden2 : s ^ 4 + s ^ 3 ≠ 0 := by positivity
  have hsum : badDistAlpha d * (d : ℝ) + badDistBeta d = (2 * s - 1) / s ^ 3 := by
    rw [badDistAlpha_def, badDistBeta_def, show Real.sqrt (d : ℝ) = s from rfl, hd_eq,
      show (s ^ 2) ^ 2 = s ^ 4 by ring, show s ^ 2 * s = s ^ 3 by ring]
    field_simp [hs_pos.ne', hden2]
    ring
  have hrhs : (1 - s⁻¹) * (d : ℝ)⁻¹ = (s - 1) / s ^ 3 := by
    rw [hd_eq]; field_simp [hs_pos.ne']
  rw [hsum, hrhs]
  field_simp [hs_pos.ne', hden1]
  exact mul_div_cancel_right₀ _ (by linarith)

/-- First-order population residual orthogonality `∫ noiseFunc ω*_∞ z * ⟪v, z.1⟫ dP = 0` for
every `v : EuclideanSpace ℝ (Fin d)` when `IsSquare d` and `4 ≤ d`. -/
theorem integral_noiseFunc_badDistOptimalPredictor_eq_zero {d : ℕ} (hd : IsSquare d)
    (hd4 : 4 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ z, noiseFunc (badDistOptimalPredictor d) z * ⟪v, z.1⟫_ℝ ∂badDistMeasure d) = 0 := by
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      noiseFunc (badDistOptimalPredictor d) z * ⟪v, z.1⟫_ℝ) =
      fun z ↦ ⟪v, z.2 • z.1⟫_ℝ -
        ⟪v, (outerProd z.1).toEuclideanLin (badDistOptimalPredictor d)⟫_ℝ := by
    ext z
    rw [noiseFunc_apply, sub_mul, real_inner_smul_right, toEuclideanLin_outerProd,
      real_inner_smul_right, real_inner_comm (badDistOptimalPredictor d) z.1]
  rw [hpt, integral_sub (integrable_badDistMeasure d _) (integrable_badDistMeasure d _)]
  have h1 : (∫ z, ⟪v, z.2 • z.1⟫_ℝ ∂badDistMeasure d) =
      ⟪v, ∫ z, z.2 • z.1 ∂badDistMeasure d⟫_ℝ :=
    ((innerSL ℝ v).integral_comp_comm (integrable_badDistMeasure d fun z ↦ z.2 • z.1))
  rw [h1, integral_inner_outerProd_badDistMeasure hd hd4 v (badDistOptimalPredictor d),
    badDistPopCov_toEuclideanLin_optimal hd4, sub_self]

/-- Exact quadratic excess-risk identity around `badDistOptimalPredictor d`:
`R(ω) - R(ω*_∞) = α ⟪ω - ω*_∞, 1⟫^2 + β ‖ω - ω*_∞‖^2`. -/
theorem risk_sub_badDistOptimalPredictor_eq {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (ω : EuclideanSpace ℝ (Fin d)) :
    risk (badDistMeasure d) ω - risk (badDistMeasure d) (badDistOptimalPredictor d) =
      badDistAlpha d * ⟪ω - badDistOptimalPredictor d, allOnesVec d⟫_ℝ ^ 2 +
        badDistBeta d * ‖ω - badDistOptimalPredictor d‖ ^ 2 := by
  rw [risk_sub_eq_of_memLp ((isCovariateBounded_badDistMeasure d).memLp_fst 2)
    (hasSquareIntegrableResponse_badDistMeasure d) ω (badDistOptimalPredictor d),
    integral_noiseFunc_badDistOptimalPredictor_eq_zero hd hd4 (ω - badDistOptimalPredictor d),
    mul_zero, sub_zero, integral_inner_sq_badDistMeasure hd hd4]

/-- `badDistOptimalPredictor d` is an unconstrained global minimizer of `risk (badDistMeasure d)`
when `IsSquare d` and `4 ≤ d`. -/
theorem isUnconstrainedOptimalPredictor_badDistMeasure {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d) :
    IsUnconstrainedOptimalPredictor (badDistMeasure d) (badDistOptimalPredictor d) := by
  intro ω
  have hsub := risk_sub_badDistOptimalPredictor_eq hd hd4 ω
  linarith [mul_nonneg (badDistAlpha_pos hd4).le
      (sq_nonneg ⟪ω - badDistOptimalPredictor d, allOnesVec d⟫_ℝ),
    mul_nonneg (badDistBeta_pos hd4).le (sq_nonneg ‖ω - badDistOptimalPredictor d‖)]

private lemma eq_badDistOptimalPredictor_of_risk_le {d : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    {ω : EuclideanSpace ℝ (Fin d)}
    (hle : risk (badDistMeasure d) ω ≤ risk (badDistMeasure d) (badDistOptimalPredictor d)) :
    ω = badDistOptimalPredictor d := by
  have hsub : risk (badDistMeasure d) ω - risk (badDistMeasure d) (badDistOptimalPredictor d) ≤ 0 :=
    sub_nonpos.mpr hle
  rw [risk_sub_badDistOptimalPredictor_eq hd hd4 ω] at hsub
  have hα_nn : 0 ≤ badDistAlpha d * ⟪ω - badDistOptimalPredictor d, allOnesVec d⟫_ℝ ^ 2 :=
    mul_nonneg (badDistAlpha_pos hd4).le (sq_nonneg _)
  have hβ_pos := badDistBeta_pos hd4
  have hnorm_sq : ‖ω - badDistOptimalPredictor d‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖ω - badDistOptimalPredictor d‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (ω - badDistOptimalPredictor d)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Uniqueness characterization of the unconstrained population optimal predictor under
`badDistMeasure d` (`IsSquare d`, `4 ≤ d`). -/
theorem isUnconstrainedOptimalPredictor_badDistMeasure_iff {d : ℕ} (hd : IsSquare d)
    (hd4 : 4 ≤ d) {ωStar : EuclideanSpace ℝ (Fin d)} :
    IsUnconstrainedOptimalPredictor (badDistMeasure d) ωStar ↔
      ωStar = badDistOptimalPredictor d :=
  ⟨fun hOpt ↦ eq_badDistOptimalPredictor_of_risk_le hd hd4 (hOpt (badDistOptimalPredictor d)),
    fun h ↦ h ▸ isUnconstrainedOptimalPredictor_badDistMeasure hd hd4⟩

/-- Euclidean norm bound `‖badDistOptimalPredictor d‖ ≤ √d / 2` for every `d : ℕ`. -/
theorem norm_badDistOptimalPredictor_le (d : ℕ) :
    ‖badDistOptimalPredictor d‖ ≤ Real.sqrt (d : ℝ) / 2 := by
  rw [badDistOptimalPredictor_def, norm_smul, norm_allOnesVec]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · have hs1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd_pos)
    have hden_pos : 0 < 2 * Real.sqrt (d : ℝ) - 1 := by linarith
    have hfrac_nn : 0 ≤ (Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1) :=
      div_nonneg (by linarith) hden_pos.le
    have hfrac_le : (Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    rw [Real.norm_of_nonneg hfrac_nn]
    linarith [mul_le_mul_of_nonneg_right hfrac_le (Real.sqrt_nonneg (d : ℝ))]

/-- Membership `badDistOptimalPredictor d ∈ ballConstraint d b` whenever `√d / 2 ≤ b`. -/
theorem badDistOptimalPredictor_mem_ballConstraint {d : ℕ} {b : ℝ}
    (hb : Real.sqrt (d : ℝ) / 2 ≤ b) :
    badDistOptimalPredictor d ∈ ballConstraint d b :=
  mem_ballConstraint_iff.mpr ((norm_badDistOptimalPredictor_le d).trans hb)

/-- Exact characterization and uniqueness of the constrained optimal predictor over
`ballConstraint d b` when `IsSquare d`, `4 ≤ d`, and `√d / 2 ≤ b`. -/
theorem isOptimalPredictor_badDistMeasure_iff {d : ℕ} {b : ℝ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hb : Real.sqrt (d : ℝ) / 2 ≤ b) {ωStar : EuclideanSpace ℝ (Fin d)} :
    IsOptimalPredictor (badDistMeasure d) b ωStar ↔ ωStar = badDistOptimalPredictor d := by
  have hmem := badDistOptimalPredictor_mem_ballConstraint hb
  exact ⟨fun hOpt ↦ eq_badDistOptimalPredictor_of_risk_le hd hd4
      (hOpt.2 (badDistOptimalPredictor d) hmem),
    fun h ↦ h ▸ (isUnconstrainedOptimalPredictor_badDistMeasure hd hd4).isOptimalPredictor hmem⟩

/-- When `IsSquare d`, `4 ≤ d`, and `√d / 2 ≤ b`, `constrainedMinRisk (badDistMeasure d) b`
equals `risk (badDistMeasure d) (badDistOptimalPredictor d)`. -/
theorem constrainedMinRisk_badDistMeasure_eq {d : ℕ} {b : ℝ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hb : Real.sqrt (d : ℝ) / 2 ≤ b) :
    constrainedMinRisk (badDistMeasure d) b =
      risk (badDistMeasure d) (badDistOptimalPredictor d) :=
  (((isOptimalPredictor_badDistMeasure_iff hd hd4 hb).mpr rfl).risk_eq_constrainedMinRisk).symm

/-- **Population excess-risk lower bound and optimal predictor formula**:
for `IsSquare d`, `4 ≤ d`, and `√d / 2 ≤ b`, any constrained optimal predictor `ωStar` of
`badDistMeasure d` over `ballConstraint d b` equals `((√d - 1) / (2 √d - 1)) • 1` and satisfies
`(1 / 2) * d^{-3/2} * ‖ω - ωStar‖^2 ≤ R(ω) - R(ωStar)` for **every** `ω ∈ ℝ^d`. -/
theorem badDist_excess_risk_lower_bound {d : ℕ} {b : ℝ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hb : Real.sqrt (d : ℝ) / 2 ≤ b) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor (badDistMeasure d) b ωStar) :
    ωStar = badDistOptimalPredictor d ∧
      ∀ ω : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) * ‖ω - ωStar‖ ^ 2 ≤
          risk (badDistMeasure d) ω - risk (badDistMeasure d) ωStar := by
  have h_eq : ωStar = badDistOptimalPredictor d :=
    (isOptimalPredictor_badDistMeasure_iff hd hd4 hb).mp hOpt
  refine ⟨h_eq, fun ω ↦ ?_⟩
  rw [h_eq, risk_sub_badDistOptimalPredictor_eq hd hd4 ω]
  have hα_nn : 0 ≤ badDistAlpha d * ⟪ω - badDistOptimalPredictor d, allOnesVec d⟫_ℝ ^ 2 :=
    mul_nonneg (badDistAlpha_pos hd4).le (sq_nonneg _)
  have hβ_ge : (1 / 2 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) * ‖ω - badDistOptimalPredictor d‖ ^ 2 ≤
      badDistBeta d * ‖ω - badDistOptimalPredictor d‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (badDistBeta_ge_half_rpow hd4) (sq_nonneg _)
  linarith

/-! ### 3. Sherman–Morrison Closed-Form ERM Identity and Norm Bound -/

/-- Exact decomposition `unnormRegGram X 0 = (n - |I|) d⁻² (1 1ᵀ) + A` for any covariate sample
`X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem unnormRegGram_zero_eq_add_sparseGramMatrix {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    unnormRegGram X 0 =
      (((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹) •
          outerProd (allOnesVec d) +
        sparseGramMatrix d n X := by
  classical
  rw [unnormRegGram_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ X i ≠ (d : ℝ)⁻¹ • allOnesVec d)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i ≠ (d : ℝ)⁻¹ • allOnesVec d),
      outerProd (X i)) = sparseGramMatrix d n X := by
    rw [sparseGramMatrix_def, sparseIndexSet_def]
    exact Finset.sum_congr rfl fun i _ ↦ outerProd_def (X i)
  have hnot_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ X i ≠ (d : ℝ)⁻¹ • allOnesVec d) =
      (sparseIndexSet d n X)ᶜ := by
    ext i; simp [sparseIndexSet_def]
  have hterm : ∀ i ∈ (sparseIndexSet d n X)ᶜ,
      outerProd (X i) = ((d : ℝ) ^ 2)⁻¹ • outerProd (allOnesVec d) := by
    intro i hi
    have hXi : X i = (d : ℝ)⁻¹ • allOnesVec d := by simpa [sparseIndexSet_def] using hi
    rw [hXi]; ext r c
    simp only [outerProd_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
  have hcard_le : (sparseIndexSet d n X).card ≤ n := by
    simpa using (sparseIndexSet d n X).card_le_univ
  have hcard_compl : (((sparseIndexSet d n X)ᶜ.card : ℕ) : ℝ) =
      (n : ℝ) - ((sparseIndexSet d n X).card : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcard_le]
  rw [h1, hnot_eq, Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    hcard_compl, smul_smul, add_comm]

/-- Normalized sample second-moment decomposition
`regSampleMoment X 0 = n⁻¹ • (((n - |I|) d⁻²) • 1 1ᵀ + A)`. -/
theorem regSampleMoment_zero_eq_add_sparseGramMatrix {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    regSampleMoment X 0 =
      (n : ℝ)⁻¹ •
        ((((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹) •
            outerProd (allOnesVec d) +
          sparseGramMatrix d n X) := by
  rw [regSampleMoment_def, unnormRegGram_zero_eq_add_sparseGramMatrix]

/-- Whenever `1 ≤ d` and `sparseGramMatrix d n X` is invertible (`IsUnit`), the active sparse
index set `sparseIndexSet d n X` is nonempty (`0 < |I|`). -/
theorem sparseIndexSet_card_pos_of_isUnit {d n : ℕ} (hd1 : 1 ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (sparseGramMatrix d n X)) :
    0 < (sparseIndexSet d n X).card := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  by_contra h0
  have hempty : sparseIndexSet d n X = ∅ := Finset.card_eq_zero.mp (by omega)
  have hA0 : sparseGramMatrix d n X = 0 := by simp [sparseGramMatrix_def, hempty]
  rw [hA0] at hA
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [Matrix.det_zero] at hdet
  exact not_isUnit_zero hdet

/-- Whenever `sparseGramMatrix d n X` is invertible, `unnormRegGram X 0` is strictly positive
definite. -/
theorem posDef_unnormRegGram_zero_of_isUnit {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (sparseGramMatrix d n X)) : (unnormRegGram X 0).PosDef := by
  have hA_pd : (sparseGramMatrix d n X).PosDef :=
    (posDef_sparseGramMatrix_iff_isUnit d n X).mpr hA
  have hcard_le : ((sparseIndexSet d n X).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((sparseIndexSet d n X).card_le_univ.trans_eq (Fintype.card_fin n))
  have hα_nn : 0 ≤ ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (sub_nonneg.mpr hcard_le) (by positivity)
  rw [unnormRegGram_zero_eq_add_sparseGramMatrix, add_comm]
  exact hA_pd.add_posSemidef ((posSemidef_outerProd (allOnesVec d)).smul hα_nn)

private lemma empiricalSumSqLoss_sub_unconstrainedSampleERM_eq_quad {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (Y : Fin n → ℝ)
    (hG : (unnormRegGram X 0).PosDef) (ω : EuclideanSpace ℝ (Fin d)) :
    empiricalSumSqLoss X Y ω - empiricalSumSqLoss X Y (unconstrainedSampleERM X Y) =
      ⟪ω - unconstrainedSampleERM X Y,
        (unnormRegGram X 0).toEuclideanLin (ω - unconstrainedSampleERM X Y)⟫_ℝ := by
  let ωInf := unconstrainedSampleERM X Y
  have hdet : IsUnit (unnormRegGram X 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hnorm_eq : (unnormRegGram X 0).toEuclideanLin ωInf = ∑ i : Fin n, Y i • X i := by
    simp only [ωInf]
    rw [unconstrainedSampleERM_def, ridgeEstimator_def, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hgrad1 : ⟪ω - ωInf, (unnormRegGram X 0).toEuclideanLin ωInf⟫_ℝ =
      ∑ i : Fin n, Y i * ⟪ω - ωInf, X i⟫_ℝ := by
    rw [hnorm_eq, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hgrad2 : ⟪ω - ωInf, (unnormRegGram X 0).toEuclideanLin ωInf⟫_ℝ =
      ∑ i : Fin n, ⟪X i, ωInf⟫_ℝ * ⟪ω - ωInf, X i⟫_ℝ := by
    rw [toEuclideanLin_unnormRegGram, zero_smul, zero_add, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  have hloss_diff : empiricalSumSqLoss X Y ω - empiricalSumSqLoss X Y ωInf =
      (∑ i : Fin n, ⟪X i, ω - ωInf⟫_ℝ ^ 2) +
        2 * ∑ i : Fin n, (⟪X i, ωInf⟫_ℝ - Y i) * ⟪ω - ωInf, X i⟫_ℝ := by
    rw [empiricalSumSqLoss_def, empiricalSumSqLoss_def, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ⟪ω, X i⟫_ℝ = ⟪ωInf, X i⟫_ℝ + ⟪ω - ωInf, X i⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [h1, real_inner_comm (X i) (ω - ωInf), real_inner_comm (X i) ωInf]; ring
  have hsum_sub : (∑ i : Fin n, (⟪X i, ωInf⟫_ℝ - Y i) * ⟪ω - ωInf, X i⟫_ℝ) =
      (∑ i : Fin n, ⟪X i, ωInf⟫_ℝ * ⟪ω - ωInf, X i⟫_ℝ) -
        ∑ i : Fin n, Y i * ⟪ω - ωInf, X i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [inner_toEuclideanLin_unnormRegGram, zero_mul, zero_add]
  linarith

/-- When `(unnormRegGram X 0).PosDef` and `unconstrainedSampleERM X Y ∈ ballConstraint d b`,
`unconstrainedSampleERM X Y` is the **unique** constrained least squares estimator over
`ballConstraint d b`. -/
theorem isConstrainedERM_iff_eq_unconstrainedSampleERM {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} {b : ℝ}
    (hG : (unnormRegGram X 0).PosDef)
    (hb : unconstrainedSampleERM X Y ∈ ballConstraint d b)
    {ωHat : EuclideanSpace ℝ (Fin d)} :
    IsConstrainedERM X Y b ωHat ↔ ωHat = unconstrainedSampleERM X Y := by
  refine ⟨fun hERM ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hsub_ne : (ωHat - unconstrainedSampleERM X Y).ofLp ≠ 0 :=
      fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < ⟪ωHat - unconstrainedSampleERM X Y,
        (unnormRegGram X 0).toEuclideanLin (ωHat - unconstrainedSampleERM X Y)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using hG.dotProduct_mulVec_pos hsub_ne
    have hle := hERM.2 (unconstrainedSampleERM X Y) hb
    linarith [empiricalSumSqLoss_sub_unconstrainedSampleERM_eq_quad Y hG ωHat]
  · subst h
    refine ⟨hb, fun ω _ ↦ ?_⟩
    have hnn : 0 ≤ ⟪ω - unconstrainedSampleERM X Y,
        (unnormRegGram X 0).toEuclideanLin (ω - unconstrainedSampleERM X Y)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact hG.posSemidef.dotProduct_mulVec_nonneg _
    linarith [empiricalSumSqLoss_sub_unconstrainedSampleERM_eq_quad Y hG ω]

/-- Predicate stating that every sample pair `(X i, Y i)` lies in the support of
`badDistMeasure d` (`densePoint d` or `sparsePoint d S` with `S ∈ sparseSubsets d`). -/
def IsBadDistSample (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    (X i, Y i) = densePoint d ∨ ∃ S ∈ sparseSubsets d, (X i, Y i) = sparsePoint d S

/-- Definitional characterization of `IsBadDistSample`. -/
theorem isBadDistSample_def (d n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    IsBadDistSample d n X Y ↔
      ∀ i : Fin n,
        (X i, Y i) = densePoint d ∨ ∃ S ∈ sparseSubsets d, (X i, Y i) = sparsePoint d S := by
  rfl

/-- Equivalence characterization of `IsBadDistSample`. -/
@[simp, grind =]
theorem isBadDistSample_iff {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} :
    IsBadDistSample d n X Y ↔
      ∀ i : Fin n,
        (X i, Y i) = densePoint d ∨ ∃ S ∈ sparseSubsets d, (X i, Y i) = sparsePoint d S := by
  rfl

/-- Almost every sample under `Measure.pi (fun _ : Fin n ↦ badDistMeasure d)` satisfies
`IsBadDistSample`. -/
theorem ae_isBadDistSample_pi (d n : ℕ) :
    ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d),
      IsBadDistSample d n (sampleCovariates s) (sampleResponses s) := by
  obtain ⟨Fn, _, hmem, hae⟩ := exists_measurable_sampleSupport_finset d n
  filter_upwards [hae] with s hs
  rw [isBadDistSample_iff]
  intro i
  simpa only [sampleCovariates_apply, sampleResponses_apply, Prod.mk.eta,
    mem_badDistSupport_iff] using hmem s (Finset.mem_coe.mp hs) i

/-- Under `IsBadDistSample d n X Y` (`IsSquare d`, `4 ≤ d`), every active index in
`sparseIndexSet d n X` has covariate `sparseCovariate d S` (`S ∈ sparseSubsets d`) and `Y i = 0`,
while every inactive index has `X i = d⁻¹ • 1` and `Y i = 1`. -/
theorem IsBadDistSample.index_cases {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {Y : Fin n → ℝ} (hSmp : IsBadDistSample d n X Y) (hd : IsSquare d) (hd4 : 4 ≤ d) :
    (∀ i ∈ sparseIndexSet d n X,
      (∃ S ∈ sparseSubsets d, X i = sparseCovariate d S) ∧ Y i = 0) ∧
    (∀ i ∉ sparseIndexSet d n X, X i = (d : ℝ)⁻¹ • allOnesVec d ∧ Y i = 1) := by
  rw [isBadDistSample_iff] at hSmp
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases hSmp i with hdense | ⟨S, hS, hsp⟩
    · exfalso
      have hx : X i = (d : ℝ)⁻¹ • allOnesVec d := by simpa using congrArg Prod.fst hdense
      exact (mem_sparseIndexSet.mp hi) hx
    · exact ⟨⟨S, hS, by simpa using congrArg Prod.fst hsp⟩,
        by simpa using congrArg Prod.snd hsp⟩
  · have hXi : X i = (d : ℝ)⁻¹ • allOnesVec d := by simpa [mem_sparseIndexSet] using hi
    rcases hSmp i with hdense | ⟨S, hS, hsp⟩
    · exact ⟨hXi, by simpa using congrArg Prod.snd hdense⟩
    · exfalso
      have hx : sparseCovariate d S = X i := by simpa using (congrArg Prod.fst hsp).symm
      exact sparseCovariate_ne_dense hd hd4 hS (hx.trans hXi)

/-- Exact empirical cross-moment `∑ i, Y i • X i = ((n - |I|) * d⁻¹) • 1` under
`IsBadDistSample d n X Y` (`IsSquare d`, `4 ≤ d`). -/
theorem IsBadDistSample.sum_response_smul_covariate_eq {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ}
    (hSmp : IsBadDistSample d n X Y) (hd : IsSquare d) (hd4 : 4 ≤ d) :
    (∑ i : Fin n, Y i • X i) =
      (((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * (d : ℝ)⁻¹) • allOnesVec d := by
  classical
  rcases hSmp.index_cases hd hd4 with ⟨hact, hinact⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ i ∈ sparseIndexSet d n X)]
  have h1 : (∑ i ∈ Finset.univ.filter (· ∈ sparseIndexSet d n X), Y i • X i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [(hact i (Finset.mem_filter.mp hi).2).2, zero_smul]
  have hnot_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ sparseIndexSet d n X) =
      (sparseIndexSet d n X)ᶜ := by ext i; simp
  have h2 : ∀ i ∈ (sparseIndexSet d n X)ᶜ, Y i • X i = (d : ℝ)⁻¹ • allOnesVec d := fun i hi ↦ by
    rcases hinact i (Finset.mem_compl.mp hi) with ⟨hXi, hYi⟩; rw [hYi, one_smul, hXi]
  have hcard_le : (sparseIndexSet d n X).card ≤ n := by
    simpa using (sparseIndexSet d n X).card_le_univ
  have hcard_compl : (((sparseIndexSet d n X)ᶜ.card : ℕ) : ℝ) =
      (n : ℝ) - ((sparseIndexSet d n X).card : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcard_le]
  rw [h1, zero_add, hnot_eq, Finset.sum_congr rfl h2, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, hcard_compl, smul_smul]

private lemma inv_unnormRegGram_zero_allOnesVec {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (sparseGramMatrix d n X)) :
    let α : ℝ := ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹
    let y : ℝ := ⟪allOnesVec d, (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)⟫_ℝ
    0 < 1 + α * y ∧
      (unnormRegGram X 0)⁻¹.toEuclideanLin (allOnesVec d) =
        (1 + α * y)⁻¹ • (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d) := by
  intro α y
  have hA_pd : (sparseGramMatrix d n X).PosDef :=
    (posDef_sparseGramMatrix_iff_isUnit d n X).mpr hA
  have hG_pd : (unnormRegGram X 0).PosDef := posDef_unnormRegGram_zero_of_isUnit hA
  have hcard_le : ((sparseIndexSet d n X).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((sparseIndexSet d n X).card_le_univ.trans_eq (Fintype.card_fin n))
  have hα_nn : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hcard_le) (by positivity)
  have hy_nn : 0 ≤ y := by
    simp only [y, inner_toEuclideanLin_eq_dotProduct]
    exact hA_pd.inv.posSemidef.dotProduct_mulVec_nonneg _
  have h1αy_pos : 0 < 1 + α * y := by linarith [mul_nonneg hα_nn hy_nn]
  refine ⟨h1αy_pos, ?_⟩
  have hdetA : IsUnit (sparseGramMatrix d n X).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hdetG : IsUnit (unnormRegGram X 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  have hGA_inv : (unnormRegGram X 0).toEuclideanLin
      ((sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)) =
      (1 + α * y) • allOnesVec d := by
    rw [unnormRegGram_zero_eq_add_sparseGramMatrix]
    change (α • outerProd (allOnesVec d) + sparseGramMatrix d n X).toEuclideanLin
      ((sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)) = _
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdetA,
      Matrix.toLpLin_one, LinearMap.id_apply, smul_smul]
    change (α * y) • allOnesVec d + allOnesVec d = (1 + α * y) • allOnesVec d
    rw [add_comm, add_smul, one_smul]
  calc (unnormRegGram X 0)⁻¹.toEuclideanLin (allOnesVec d)
      = (unnormRegGram X 0)⁻¹.toEuclideanLin
          ((1 + α * y)⁻¹ • ((1 + α * y) • allOnesVec d)) := by
          rw [smul_smul, inv_mul_cancel₀ h1αy_pos.ne', one_smul]
    _ = (1 + α * y)⁻¹ • (unnormRegGram X 0)⁻¹.toEuclideanLin
          ((unnormRegGram X 0).toEuclideanLin
            ((sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d))) := by
          rw [map_smul, hGA_inv]
    _ = (1 + α * y)⁻¹ • (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d) := by
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.nonsing_inv_mul _ hdetG, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inv_sparseGramMatrix_allOnesVec_eq {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ}
    (hSmp : IsBadDistSample d n X Y) (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hA : IsUnit (sparseGramMatrix d n X)) :
    (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d) =
      (((sparseIndexSet d n X).card : ℝ)⁻¹ * Real.sqrt (d : ℝ)) •
        (allOnesVec d -
          (sparseGramMatrix d n X)⁻¹.toEuclideanLin (centeredCountsVec d n X)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hm_pos : 0 < ((sparseIndexSet d n X).card : ℝ) :=
    Nat.cast_pos.mpr (sparseIndexSet_card_pos_of_isUnit hd1 hA)
  have hX_sp : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S :=
    fun i hi ↦ ((hSmp.index_cases hd hd4).1 i hi).1
  have hA1 : (sparseGramMatrix d n X).toEuclideanLin (allOnesVec d) =
      (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) • allOnesVec d +
        centeredCountsVec d n X := by
    apply WithLp.ofLp_injective 2
    change sparseGramMatrix d n X *ᵥ (allOnesVec d).ofLp = _
    rw [sparseGramMatrix_mulVec_allOnesVec hd hd1 hX_sp, countsVec_eq_add_centeredCountsVec]
  have hdetA : IsUnit (sparseGramMatrix d n X).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hinv_A1 : allOnesVec d =
      (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) •
          (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d) +
        (sparseGramMatrix d n X)⁻¹.toEuclideanLin (centeredCountsVec d n X) := by
    calc allOnesVec d
        = (sparseGramMatrix d n X)⁻¹.toEuclideanLin
            ((sparseGramMatrix d n X).toEuclideanLin (allOnesVec d)) := by
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.nonsing_inv_mul _ hdetA, Matrix.toLpLin_one, LinearMap.id_apply]
      _ = _ := by rw [hA1, map_add, map_smul]
  have hsub := eq_sub_of_add_eq hinv_A1.symm
  have hmul := congrArg ((((sparseIndexSet d n X).card : ℝ)⁻¹ * Real.sqrt (d : ℝ)) • ·) hsub
  have hcancel : (((sparseIndexSet d n X).card : ℝ)⁻¹ * Real.sqrt (d : ℝ)) *
      (((sparseIndexSet d n X).card : ℝ) * (Real.sqrt (d : ℝ))⁻¹) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hm_pos.ne', mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [smul_smul, hcancel, one_smul] at hmul
  exact hmul

/-- Cleared-denominator closed form of `unconstrainedSampleERM X Y` and exact squared-norm
identity, holding for **every** `|I| ≤ n` (including `|I| = n`) whenever `sparseGramMatrix d n X`
is invertible. -/
theorem erm_closed_form_cleared {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {Y : Fin n → ℝ} (hSmp : IsBadDistSample d n X Y) (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hA : IsUnit (sparseGramMatrix d n X)) :
    let α : ℝ := ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹
    let y : ℝ := ⟪allOnesVec d, (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)⟫_ℝ
    unconstrainedSampleERM X Y =
        (((d : ℝ) ^ (3 / 2 : ℝ) * ((sparseIndexSet d n X).card : ℝ)⁻¹ * α) / (1 + α * y)) •
          (allOnesVec d -
            (sparseGramMatrix d n X)⁻¹.toEuclideanLin (centeredCountsVec d n X)) ∧
      ‖unconstrainedSampleERM X Y‖ ^ 2 =
        ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
          ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ /
            (1 + α * y) ^ 2 := by
  intro α y
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨h1αy_pos, hGinv1⟩ := inv_unnormRegGram_zero_allOnesVec hA
  have hω_raw : unconstrainedSampleERM X Y =
      ((((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * (d : ℝ)⁻¹) / (1 + α * y)) •
        (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d) := by
    rw [unconstrainedSampleERM_def, ridgeEstimator_def, hSmp.sum_response_smul_covariate_eq hd hd4,
      map_smul, hGinv1, smul_smul, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [hω_raw, inv_sparseGramMatrix_allOnesVec_eq hSmp hd hd4 hA, smul_smul,
      rpow_three_halves_eq_mul_sqrt hd_pos.le]
    congr 1
    simp only [α]
    field_simp [hd_pos.ne', h1αy_pos.ne']
  · have hA_pd : (sparseGramMatrix d n X).PosDef :=
      (posDef_sparseGramMatrix_iff_isUnit d n X).mpr hA
    have hAsymm : (sparseGramMatrix d n X)⁻¹.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hA_pd.inv.isHermitian
    have hnorm_Ainv1 : ‖(sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)‖ ^ 2 =
        ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hAsymm.eq, dotProduct_comm]
    rw [hω_raw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_Ainv1]
    field_simp [hd_pos.ne', h1αy_pos.ne']

/-- **Closed-form unconstrained ERM decomposition and Euclidean norm bound**:
under `IsBadDistSample d n X Y`, `IsSquare d`, `4 ≤ d`, and `IsUnit (sparseGramMatrix d n X)`:
1. Whenever `(sparseIndexSet d n X).card < n`,
   `ω̂_∞ = β • 1 - β • A⁻¹ ζ` with `β = d^{3/2} |I|⁻¹ / ((n - |I|)⁻¹ d^2 + 1ᵀ A⁻¹ 1)`.
2. For all `|I| ≤ n`, `‖ω̂_∞‖^2 ≤ n^2 d^{-2} (1ᵀ A⁻² 1)`. -/
theorem erm_expressions_identities {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {Y : Fin n → ℝ} (hSmp : IsBadDistSample d n X Y) (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hA : IsUnit (sparseGramMatrix d n X)) :
    ((sparseIndexSet d n X).card < n →
      let coeff : ℝ :=
        ((d : ℝ) ^ (3 / 2 : ℝ) * ((sparseIndexSet d n X).card : ℝ)⁻¹) /
          (((n : ℝ) - ((sparseIndexSet d n X).card : ℝ))⁻¹ * (d : ℝ) ^ 2 +
            ⟪allOnesVec d, (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)⟫_ℝ)
      unconstrainedSampleERM X Y =
        coeff • allOnesVec d -
          coeff • (sparseGramMatrix d n X)⁻¹.toEuclideanLin (centeredCountsVec d n X)) ∧
    ‖unconstrainedSampleERM X Y‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
        ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ := by
  obtain ⟨hform, hnorm_eq⟩ := erm_closed_form_cleared hSmp hd hd4 hA
  set α : ℝ := ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) * ((d : ℝ) ^ 2)⁻¹
  set y : ℝ := ⟪allOnesVec d, (sparseGramMatrix d n X)⁻¹.toEuclideanLin (allOnesVec d)⟫_ℝ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨h1αy_pos, _⟩ := inv_unnormRegGram_zero_allOnesVec hA
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · intro coeff
    have hdiff_pos : 0 < (n : ℝ) - ((sparseIndexSet d n X).card : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    have hα_pos : 0 < α := mul_pos hdiff_pos (by positivity)
    have hden_pos : 0 < ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ))⁻¹ * (d : ℝ) ^ 2 + y := by
      have hmul_eq : α * (((n : ℝ) - ((sparseIndexSet d n X).card : ℝ))⁻¹ * (d : ℝ) ^ 2 + y) =
          1 + α * y := by simp only [α]; field_simp [hdiff_pos.ne', hd_pos.ne']
      nlinarith
    have hcoeff_eq : (((d : ℝ) ^ (3 / 2 : ℝ) * ((sparseIndexSet d n X).card : ℝ)⁻¹ * α) /
        (1 + α * y)) = coeff := by
      simp only [coeff, α, y]
      rw [div_eq_div_iff h1αy_pos.ne' hden_pos.ne']
      field_simp [hdiff_pos.ne', hd_pos.ne']
      rfl
    rw [hform, hcoeff_eq, smul_sub]
  · have hA_pd : (sparseGramMatrix d n X).PosDef :=
      (posDef_sparseGramMatrix_iff_isUnit d n X).mpr hA
    have hx_nn : 0 ≤
        ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ := by
      have hAsymm : (sparseGramMatrix d n X)⁻¹.IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp hA_pd.inv.isHermitian
      rw [inner_toEuclideanLin_eq_dotProduct, sq, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq]
      exact dotProduct_self_star_nonneg _
    have hcard_le : ((sparseIndexSet d n X).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((sparseIndexSet d n X).card_le_univ.trans_eq (Fintype.card_fin n))
    have hα_nn : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hcard_le) (by positivity)
    have hy_nn : 0 ≤ y := by
      simp only [y, inner_toEuclideanLin_eq_dotProduct]
      exact hA_pd.inv.posSemidef.dotProduct_mulVec_nonneg _
    have h1_le_sq : 1 ≤ (1 + α * y) ^ 2 := by
      have h1 : 1 ≤ 1 + α * y := by linarith [mul_nonneg hα_nn hy_nn]
      nlinarith
    have hsub_sq_le : ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hcard_le) (sub_le_self _ (Nat.cast_nonneg _)) 2
    rw [hnorm_eq]
    calc ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
            ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ /
              (1 + α * y) ^ 2
        ≤ ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
            ⟪allOnesVec d, ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one h1_le_sq
      _ = ((n : ℝ) - ((sparseIndexSet d n X).card : ℝ)) ^ 2 *
            (((d : ℝ) ^ 2)⁻¹ *
              ⟪allOnesVec d,
                ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ) := by ring
      _ ≤ (n : ℝ) ^ 2 *
            (((d : ℝ) ^ 2)⁻¹ *
              ⟪allOnesVec d,
                ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ) :=
          mul_le_mul_of_nonneg_right hsub_sq_le (by positivity)
      _ = (n : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
            ⟪allOnesVec d,
              ((sparseGramMatrix d n X)⁻¹ ^ 2).toEuclideanLin (allOnesVec d)⟫_ℝ := by ring

/-! ### 4. Expected Excess-Risk Lower Bound and Shamir Conjecture Gap -/

/-- On `QuadraticFormsGoodEvent d n X` under `IsBadDistSample d n X Y` (`IsSquare d`, `4 ≤ d`,
`0 < n`), the unconstrained ERM satisfies `‖unconstrainedSampleERM X Y‖ ≤ 17 * √d`. -/
theorem norm_unconstrainedSampleERM_le_of_goodEvent {d n : ℕ} (hd : IsSquare d) (hd4 : 4 ≤ d)
    (hn_pos : 0 < n) {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ}
    (hSmp : IsBadDistSample d n X Y) (hGood : QuadraticFormsGoodEvent d n X) :
    ‖unconstrainedSampleERM X Y‖ ≤ 17 * Real.sqrt (d : ℝ) := by
  rw [quadraticFormsGoodEvent_def] at hGood
  rcases hGood with ⟨_, _, ⟨_, hA_unit⟩, _, _, hf_quad⟩
  have hnorm_sq := (erm_expressions_identities hSmp hd hd4 hA_unit).2
  rw [inner_toEuclideanLin_eq_dotProduct] at hnorm_sq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h260 : ‖unconstrainedSampleERM X Y‖ ^ 2 ≤ 260 * (d : ℝ) := by
    refine hnorm_sq.trans ?_
    calc (n : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ *
          ((allOnesVec d).ofLp ⬝ᵥ (((sparseGramMatrix d n X)⁻¹ ^ 2) *ᵥ (allOnesVec d).ofLp))
        ≤ (n : ℝ) ^ 2 * ((d : ℝ) ^ 2)⁻¹ * (260 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hf_quad (by positivity)
      _ = 260 * (d : ℝ) := by field_simp [hd_pos.ne', hn_pos'.ne']
  have h289 : 260 * (d : ℝ) ≤ (17 * Real.sqrt (d : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
  have hsq_le := h260.trans h289
  nlinarith [norm_nonneg (unconstrainedSampleERM X Y), Real.sqrt_nonneg (d : ℝ)]

/-- On `QuadraticFormsGoodEvent d n X` under `IsBadDistSample d n X Y` (`IsSquare d`, `4 ≤ d`,
`0 < n`), whenever `17 * √d ≤ b`, **every** constrained least squares estimator `ωHat` over
`ballConstraint d b` coincides with `unconstrainedSampleERM X Y`. -/
theorem isConstrainedERM_eq_unconstrainedSampleERM_of_goodEvent {d n : ℕ} {b : ℝ}
    (hd : IsSquare d) (hd4 : 4 ≤ d) (hn_pos : 0 < n) (hb : 17 * Real.sqrt (d : ℝ) ≤ b)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} {ωHat : EuclideanSpace ℝ (Fin d)}
    (hSmp : IsBadDistSample d n X Y) (hGood : QuadraticFormsGoodEvent d n X)
    (hERM : IsConstrainedERM X Y b ωHat) :
    ωHat = unconstrainedSampleERM X Y := by
  have hA_unit : IsUnit (sparseGramMatrix d n X) :=
    ((quadraticFormsGoodEvent_def d n X).mp hGood).2.2.1.2
  have hG_pd : (unnormRegGram X 0).PosDef := posDef_unnormRegGram_zero_of_isUnit hA_unit
  have hmem : unconstrainedSampleERM X Y ∈ ballConstraint d b :=
    mem_ballConstraint_iff.mpr
      ((norm_unconstrainedSampleERM_le_of_goodEvent hd hd4 hn_pos hSmp hGood).trans hb)
  exact (isConstrainedERM_iff_eq_unconstrainedSampleERM hG_pd hmem).mp hERM

/-- Deterministic pointwise excess-risk lower bound on `QuadraticFormsGoodEvent d n X` under
`IsBadDistSample d n X Y` (`IsSquare d`, `256 ≤ d`, `0 < n`, `17 * √d ≤ b`):
any constrained ERM `ωHat` incurs excess risk at least `(1 / 4478976) * (d^{3/2} / n)`. -/
theorem excess_risk_ge_of_goodEvent {d n : ℕ} {b : ℝ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hn_pos : 0 < n) (hb : 17 * Real.sqrt (d : ℝ) ≤ b)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} {ωHat : EuclideanSpace ℝ (Fin d)}
    (hSmp : IsBadDistSample d n X Y) (hGood : QuadraticFormsGoodEvent d n X)
    (hERM : IsConstrainedERM X Y b ωHat) :
    (1 / 4478976 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
      risk (badDistMeasure d) ωHat - risk (badDistMeasure d) (badDistOptimalPredictor d) := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hd256)
  have hb_half : Real.sqrt (d : ℝ) / 2 ≤ b := by linarith
  rw [isConstrainedERM_eq_unconstrainedSampleERM_of_goodEvent hd hd4 hn_pos hb hSmp hGood hERM]
  rw [quadraticFormsGoodEvent_def] at hGood
  rcases hGood with ⟨⟨hm_lo, hm_hi⟩, ⟨hζ_lo, hζ_hi⟩, ⟨hA_pd, hA_unit⟩, hd_quad, he_quad, _⟩
  set m : ℝ := ((sparseIndexSet d n X).card : ℝ)
  set ζ := centeredCountsVec d n X
  set A := sparseGramMatrix d n X
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hm_le_half_n : m ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have hinv_le : (Real.sqrt (d : ℝ))⁻¹ ≤ (1 / 16 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt16
    calc m ≤ (3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹ := hm_hi
      _ ≤ (3 / 2 : ℝ) * (n : ℝ) * (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) := by linarith
  have hcard_lt_n : (sparseIndexSet d n X).card < n := by
    have hm_lt : m < (n : ℝ) := by linarith
    exact Nat.cast_lt.mp hm_lt
  have hform := (erm_expressions_identities hSmp hd hd4 hA_unit).1 hcard_lt_n
  set y : ℝ := ⟪allOnesVec d, A⁻¹.toEuclideanLin (allOnesVec d)⟫_ℝ
  set β : ℝ := ((d : ℝ) ^ (3 / 2 : ℝ) * m⁻¹) / (((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 + y)
  change unconstrainedSampleERM X Y =
    β • allOnesVec d - β • A⁻¹.toEuclideanLin ζ at hform
  have hy_nn : 0 ≤ y := by
    simp only [y, inner_toEuclideanLin_eq_dotProduct]
    exact hA_pd.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hy_le : y ≤ 34 * (d : ℝ) ^ 2 / (n : ℝ) := by
    simpa only [y, inner_toEuclideanLin_eq_dotProduct] using he_quad
  have hnm_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) - m := by linarith
  have hnm_inv_le : ((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
    have h1 : ((n : ℝ) - m)⁻¹ ≤ ((1 / 2 : ℝ) * (n : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hnm_ge
    calc ((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2
        ≤ ((1 / 2 : ℝ) * (n : ℝ))⁻¹ * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * (d : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn_pos'.ne']
  have hden_pos : 0 < ((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 + y :=
    add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr (by linarith)) (by positivity)) hy_nn
  have hden_le : ((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 + y ≤ 36 * (d : ℝ) ^ 2 / (n : ℝ) := by
    calc ((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 + y
        ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) + 34 * (d : ℝ) ^ 2 / (n : ℝ) := add_le_add hnm_inv_le hy_le
      _ = 36 * (d : ℝ) ^ 2 / (n : ℝ) := by ring
  have hnum_ge : (2 / 3 : ℝ) * (d : ℝ) ^ 2 / (n : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) * m⁻¹ := by
    have hminv : ((3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹)⁻¹ ≤ m⁻¹ :=
      inv_anti₀ hm_pos hm_hi
    rw [rpow_three_halves_eq_mul_sqrt hd_pos.le]
    calc (2 / 3 : ℝ) * (d : ℝ) ^ 2 / (n : ℝ)
        = ((d : ℝ) * Real.sqrt (d : ℝ)) *
            (((3 / 2 : ℝ) * (n : ℝ) * (Real.sqrt (d : ℝ))⁻¹)⁻¹) := by
          field_simp [hn_pos'.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hd_pos.le]
      _ ≤ ((d : ℝ) * Real.sqrt (d : ℝ)) * m⁻¹ :=
          mul_le_mul_of_nonneg_left hminv (by positivity)
  have hβ_ge : (1 / 54 : ℝ) ≤ β := by
    calc (1 / 54 : ℝ)
        = ((2 / 3 : ℝ) * (d : ℝ) ^ 2 / (n : ℝ)) / (36 * (d : ℝ) ^ 2 / (n : ℝ)) := by
          field_simp [hd_pos.ne', hn_pos'.ne']; norm_num
      _ ≤ ((d : ℝ) ^ (3 / 2 : ℝ) * m⁻¹) / (36 * (d : ℝ) ^ 2 / (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ ((d : ℝ) ^ (3 / 2 : ℝ) * m⁻¹) / (((n : ℝ) - m)⁻¹ * (d : ℝ) ^ 2 + y) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hX_sp : ∀ i ∈ sparseIndexSet d n X, ∃ S ∈ sparseSubsets d, X i = sparseCovariate d S :=
    fun i hi ↦ ((hSmp.index_cases hd hd4).1 i hi).1
  have hζ1 : ⟪ζ, allOnesVec d⟫_ℝ = 0 := inner_centeredCountsVec_allOnesVec hd hd1 hX_sp
  let cStar : ℝ := (Real.sqrt (d : ℝ) - 1) / (2 * Real.sqrt (d : ℝ) - 1)
  have hdiff_vec : unconstrainedSampleERM X Y - badDistOptimalPredictor d =
      (β - cStar) • allOnesVec d - β • A⁻¹.toEuclideanLin ζ := by
    rw [hform, badDistOptimalPredictor_def]
    change β • allOnesVec d - β • A⁻¹.toEuclideanLin ζ - cStar • allOnesVec d = _
    rw [sub_right_comm, ← sub_smul]
  have hinner_diff : ⟪ζ, unconstrainedSampleERM X Y - badDistOptimalPredictor d⟫_ℝ =
      -(β * (ζ.ofLp ⬝ᵥ (A⁻¹ *ᵥ ζ.ofLp))) := by
    rw [hdiff_vec, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hζ1,
      mul_zero, zero_sub, inner_toEuclideanLin_eq_dotProduct]
  have hζ_pos : 0 < ‖ζ‖ ^ 2 := lt_of_lt_of_le (by positivity) hζ_lo
  have hcs : ⟪ζ, unconstrainedSampleERM X Y - badDistOptimalPredictor d⟫_ℝ ^ 2 ≤
      ‖ζ‖ ^ 2 * ‖unconstrainedSampleERM X Y - badDistOptimalPredictor d‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le ζ
      (unconstrainedSampleERM X Y - badDistOptimalPredictor d)
  have hnorm_diff_ge :
      (1 / 2239488 : ℝ) * ((d : ℝ) ^ 3 / (n : ℝ)) ≤
        ‖unconstrainedSampleERM X Y - badDistOptimalPredictor d‖ ^ 2 := by
    have hprod_ge : ((1 / 54 : ℝ) * ((1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ))) ^ 2 ≤
        ⟪ζ, unconstrainedSampleERM X Y - badDistOptimalPredictor d⟫_ℝ ^ 2 := by
      rw [hinner_diff, neg_sq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul hβ_ge hd_quad (by positivity) (by linarith)) 2
    have hdiv_ge : (((1 / 54 : ℝ) * ((1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ))) ^ 2) /
        (3 * (n : ℝ)) ≤
        ‖unconstrainedSampleERM X Y - badDistOptimalPredictor d‖ ^ 2 := by
      calc (((1 / 54 : ℝ) * ((1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ))) ^ 2) / (3 * (n : ℝ))
          ≤ ⟪ζ, unconstrainedSampleERM X Y - badDistOptimalPredictor d⟫_ℝ ^ 2 / (3 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hprod_ge (by positivity)
        _ ≤ ⟪ζ, unconstrainedSampleERM X Y - badDistOptimalPredictor d⟫_ℝ ^ 2 / ‖ζ‖ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) hζ_pos hζ_hi
        _ ≤ ‖unconstrainedSampleERM X Y - badDistOptimalPredictor d‖ ^ 2 :=
            (div_le_iff₀' hζ_pos).mpr hcs
    have hsq_d : ((d : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have heq_const : (1 / 2239488 : ℝ) * ((d : ℝ) ^ 3 / (n : ℝ)) =
        (((1 / 54 : ℝ) * ((1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ))) ^ 2) /
          (3 * (n : ℝ)) := by
      calc (1 / 2239488 : ℝ) * ((d : ℝ) ^ 3 / (n : ℝ))
          = (((1 / 54 : ℝ) * (1 / 16 : ℝ)) ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) ^ 2) /
              (3 * (n : ℝ)) := by rw [hsq_d]; field_simp [hn_pos'.ne']; norm_num
        _ = (((1 / 54 : ℝ) * ((1 / 16 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ))) ^ 2) /
              (3 * (n : ℝ)) := by ring
    exact heq_const.le.trans hdiv_ge
  have hcurv := (badDist_excess_risk_lower_bound hd hd4 hb_half
    ((isOptimalPredictor_badDistMeasure_iff hd hd4 hb_half).mpr rfl)).2 (unconstrainedSampleERM X Y)
  refine le_trans ?_ hcurv
  rw [rpow_neg_three_halves_eq_inv_mul_sqrt hd_pos.le, rpow_three_halves_eq_mul_sqrt hd_pos.le]
  calc (1 / 4478976 : ℝ) * (((d : ℝ) * Real.sqrt (d : ℝ)) / (n : ℝ))
      = (1 / 2 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ *
          ((1 / 2239488 : ℝ) * ((d : ℝ) ^ 3 / (n : ℝ))) := by
        field_simp [hd_pos.ne', hsqrt_pos.ne', hn_pos'.ne']
        rw [Real.sq_sqrt hd_pos.le]; ring
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹ *
          ‖unconstrainedSampleERM X Y - badDistOptimalPredictor d‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_diff_ge (by positivity)

/-- **Expected excess-risk suboptimality lower bound for constrained least squares**
(`Measure.pi` form):
under `badDistMeasure d` with `IsSquare d`, `256 ≤ d`, `17 * √d ≤ b`, and
`256 * d^3 * log d ≤ n`, **every** constrained least squares estimator `ωHat` over
`ballConstraint d b` (with zero measurability assumption on `ωHat`) satisfies
`(1 / 8957952) * (d^{3/2} / n) ≤ 𝔼 R(ωHat) - R(ω*_b)`. -/
theorem erm_suboptimality_lower_bound_pi {d n : ℕ} {b : ℝ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hb : 17 * Real.sqrt (d : ℝ) ≤ b) (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ))
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor (badDistMeasure d) b ωStar)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (1 / 8957952 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
      (∫ s, risk (badDistMeasure d) (ωHat s) ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d) -
        risk (badDistMeasure d) ωStar := by
  have hd4 : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hn_pos' : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn_pos : 0 < n := by exact_mod_cast hn_pos'
  have hb_half : Real.sqrt (d : ℝ) / 2 ≤ b := by linarith [Real.sqrt_nonneg (d : ℝ)]
  rw [(isOptimalPredictor_badDistMeasure_iff hd hd4 hb_half).mp hOpt]
  obtain ⟨Fn, hFn_meas, hFn_mem, hae_Fn⟩ := exists_measurable_sampleSupport_finset d n
  let Gset : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {s | QuadraticFormsGoodEvent d n (fun i ↦ (s i).1)}
  let Egood : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := (Fn : Set _) ∩ Gset
  have hGset_meas : MeasurableSet Gset := by
    have hproj : Continuous
        (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦ (s i).1) :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    exact (measurableSet_quadraticFormsGoodEvent d n).preimage hproj.measurable
  have hEgood_meas : MeasurableSet Egood := hFn_meas.inter hGset_meas
  have hFn_compl_zero : (Measure.pi fun _ : Fin n ↦ badDistMeasure d) (Fn : Set _)ᶜ = 0 :=
    ae_iff.mp hae_Fn
  have hprob_Egood : (1 / 2 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d).real Egood := by
    have hprob_G := bounds_on_quadratic_forms_pi hd hd256 hn
    have hsub_compl : Gset \ Egood ⊆ (Fn : Set _)ᶜ :=
      fun s hs hFn ↦ hs.2 ⟨hFn, hs.1⟩
    have hdiff_zero : (Measure.pi fun _ : Fin n ↦ badDistMeasure d) (Gset \ Egood) = 0 :=
      measure_mono_null hsub_compl hFn_compl_zero
    have hunion : Egood ∪ (Gset \ Egood) = Gset := union_sdiff_cancel inter_subset_right
    have heq_meas : (Measure.pi fun _ : Fin n ↦ badDistMeasure d) Gset =
        (Measure.pi fun _ : Fin n ↦ badDistMeasure d) Egood := by
      rw [← hunion, measure_union disjoint_sdiff_self_right (hGset_meas.diff hEgood_meas),
        hdiff_zero, add_zero]
    rw [Measure.real, ← heq_meas]
    exact hprob_G
  set c₀ : ℝ := (1 / 4478976 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ))
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hint_risk : Integrable (fun s ↦ risk (badDistMeasure d) (ωHat s))
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d) := integrable_pi_badDistMeasure d n _
  have hint_sub : Integrable
      (fun s ↦ risk (badDistMeasure d) (ωHat s) -
        risk (badDistMeasure d) (badDistOptimalPredictor d))
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d) := hint_risk.sub (integrable_const _)
  have hint_ind : Integrable (Egood.indicator fun _ ↦ c₀)
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d) :=
    (integrable_const c₀).indicator hEgood_meas
  have hpt_mono : ∀ s, Egood.indicator (fun _ ↦ c₀) s ≤
      risk (badDistMeasure d) (ωHat s) -
        risk (badDistMeasure d) (badDistOptimalPredictor d) := by
    intro s
    by_cases hs : s ∈ Egood
    · rw [indicator_of_mem hs]
      have hSmp : IsBadDistSample d n (sampleCovariates s) (sampleResponses s) := by
        rw [isBadDistSample_iff]; intro i
        simpa only [sampleCovariates_apply, sampleResponses_apply, Prod.mk.eta,
          mem_badDistSupport_iff] using hFn_mem s (Finset.mem_coe.mp hs.1) i
      have hGood_s : QuadraticFormsGoodEvent d n (sampleCovariates s) := by
        rw [sampleCovariates_def]; exact hs.2
      exact excess_risk_ge_of_goodEvent hd hd256 hn_pos hb hSmp hGood_s (hERM s)
    · rw [indicator_of_notMem hs]
      exact sub_nonneg.mpr (isUnconstrainedOptimalPredictor_badDistMeasure hd hd4 (ωHat s))
  have hint_le := integral_mono hint_ind hint_sub hpt_mono
  rw [integral_indicator_const c₀ hEgood_meas, smul_eq_mul,
    integral_sub hint_risk (integrable_const _), integral_const, probReal_univ, one_smul] at hint_le
  calc (1 / 8957952 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ))
      = (1 / 2 : ℝ) * c₀ := by simp only [c₀]; ring
    _ ≤ (Measure.pi fun _ : Fin n ↦ badDistMeasure d).real Egood * c₀ :=
          mul_le_mul_of_nonneg_right hprob_Egood hc₀_nn
    _ ≤ (∫ s, risk (badDistMeasure d) (ωHat s)
          ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d) -
          risk (badDistMeasure d) (badDistOptimalPredictor d) := hint_le

/-- Benchmark-infimum form of the constrained ERM lower bound using
`constrainedMinRisk (badDistMeasure d) b = inf_{ω ∈ W_b} R(ω)`. -/
theorem erm_suboptimality_lower_bound_constrainedMinRisk {d n : ℕ} {b : ℝ} (hd : IsSquare d)
    (hd256 : 256 ≤ d) (hb : 17 * Real.sqrt (d : ℝ) ≤ b)
    (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ))
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (1 / 8957952 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
      (∫ s, risk (badDistMeasure d) (ωHat s) ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d) -
        constrainedMinRisk (badDistMeasure d) b := by
  have hd4 : 4 ≤ d := by omega
  have hb_half : Real.sqrt (d : ℝ) / 2 ≤ b := by linarith [Real.sqrt_nonneg (d : ℝ)]
  have hOpt : IsOptimalPredictor (badDistMeasure d) b (badDistOptimalPredictor d) :=
    (isOptimalPredictor_badDistMeasure_iff hd hd4 hb_half).mpr rfl
  rw [← hOpt.risk_eq_constrainedMinRisk]
  exact erm_suboptimality_lower_bound_pi hd hd256 hb hn hOpt hERM

/-- **Expected excess-risk suboptimality lower bound for constrained least squares** on any
probability space `(Ω, μ)` carrying `IsIIDSample μ (badDistMeasure d) X Y`, with zero
measurability hypothesis on `ωHat`. -/
theorem erm_suboptimality_lower_bound_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {b : ℝ} (hd : IsSquare d) (hd256 : 256 ≤ d)
    (hb : 17 * Real.sqrt (d : ℝ) ≤ b) (hn : 256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ))
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hIID : IsIIDSample μ (badDistMeasure d) X Y)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor (badDistMeasure d) b ωStar)
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hERM : ∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (1 / 8957952 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
      (∫ ω₀, risk (badDistMeasure d) (ωHat (bundleSample X Y ω₀)) ∂μ) -
        risk (badDistMeasure d) ωStar := by
  rw [(integrable_and_integral_iid_badDistMeasure hIID
    (fun s ↦ risk (badDistMeasure d) (ωHat s))).2]
  exact erm_suboptimality_lower_bound_pi hd hd256 hb hn hOpt hERM

/-- Existential absolute-constant form of the constrained least squares lower bound in the
`b ≳ √d`, `n ≳ d^3 log d` scaling regime. -/
theorem exists_constants_erm_suboptimality_lower_bound :
    ∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d n : ℕ) (b : ℝ),
        IsSquare d → d₀ ≤ d → c_b * Real.sqrt (d : ℝ) ≤ b →
        C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
        ∀ (ωStar : EuclideanSpace ℝ (Fin d)),
          IsOptimalPredictor (badDistMeasure d) b ωStar →
        ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
          (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
          Integrable (fun s ↦ risk (badDistMeasure d) (ωHat s))
              (Measure.pi fun _ : Fin n ↦ badDistMeasure d) ∧
            c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
              (∫ s, risk (badDistMeasure d) (ωHat s)
                  ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d) -
                risk (badDistMeasure d) ωStar := by
  refine ⟨256, 17, 256, 1 / 8957952, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d n b hd hd256 hb hn ωStar hOpt ωHat hERM
  exact ⟨integrable_pi_badDistMeasure d n _,
    erm_suboptimality_lower_bound_pi hd hd256 hb hn hOpt hERM⟩

/-- **Resolution of Shamir's conjecture for constrained least squares** (informal main theorem
lower-bound half):
there exist absolute constants `d₀`, `c_b > 0`, `C_n > 0`, and `c_risk > 0` such that for every
integer-square dimension `d ≥ d₀`, there exists a probability distribution `P` on `ℝ^d × ℝ`
satisfying `IsBoundedRegressionLaw P 1 1` (`r = 1`, `m = 1`) under which, for every `b` in the
`b ~ √d` regime (`c_b √d ≤ b ≤ C_b √d`), every `n ≥ C_n d^3 log d`, and **any** constrained ERM
`ωHat`, the expected excess risk is bounded below by `c_risk * (d^{3/2} / n)` and exhibits a
`√d` multiplicative gap over Shamir's `(d m^2 + r^2 b^2) / n` benchmark. -/
theorem exists_bounded_law_erm_suboptimality_gap :
    ∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d : ℕ), IsSquare d → d₀ ≤ d →
        ∃ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
          P univ = 1 ∧ IsBoundedRegressionLaw P 1 1 ∧
          ∀ (n : ℕ) (b C_b : ℝ),
            c_b * Real.sqrt (d : ℝ) ≤ b → b ≤ C_b * Real.sqrt (d : ℝ) →
            C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
            ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
              (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
              c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b ∧
                (c_risk / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
                    (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b := by
  refine ⟨256, 17, 256, 1 / 8957952, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d hd hd256
  refine ⟨badDistMeasure d, measure_univ, isBoundedRegressionLaw_badDistMeasure d, ?_⟩
  intro n b C_b hb_lo hb_hi hn ωHat hERM
  have hmain := erm_suboptimality_lower_bound_constrainedMinRisk hd hd256 hb_lo hn hERM
  refine ⟨hmain, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hb_nn : 0 ≤ b := le_trans (by positivity) hb_lo
  have hCb_nn : 0 ≤ C_b := by
    have h1 : 0 ≤ C_b * Real.sqrt (d : ℝ) := le_trans (by positivity) (hb_lo.trans hb_hi)
    nlinarith
  have hb_sq_le : b ^ 2 ≤ C_b ^ 2 * (d : ℝ) := by
    calc b ^ 2 ≤ (C_b * Real.sqrt (d : ℝ)) ^ 2 := pow_le_pow_left₀ hb_nn hb_hi 2
      _ = C_b ^ 2 * (d : ℝ) := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
  have hshamir_le : ((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ) ≤
      (1 + C_b ^ 2) * ((d : ℝ) / (n : ℝ)) := by
    rw [one_pow, mul_one, one_mul, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have h1Cb_pos : 0 < 1 + C_b ^ 2 := by positivity
  refine le_trans ?_ hmain
  rw [rpow_three_halves_eq_mul_sqrt hd_pos.le]
  calc ((1 / 8957952 : ℝ) / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
          (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ))
      ≤ ((1 / 8957952 : ℝ) / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
          ((1 + C_b ^ 2) * ((d : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hshamir_le (by positivity)
    _ = (1 / 8957952 : ℝ) * (((d : ℝ) * Real.sqrt (d : ℝ)) / (n : ℝ)) := by
        field_simp [h1Cb_pos.ne', hn_pos.ne']

/-- Concrete intended-domain joint non-vacuity witness at `d = 256`, `n = 256 ^ 5`, and
`b = 272 = 17 * √256`: exhibits an inhabited constrained ERM estimator `ωHat` and optimal
predictor `ωStar` satisfying all hypotheses of `erm_suboptimality_lower_bound_pi` simultaneously
with strictly positive expected excess risk. -/
theorem erm_suboptimality_nonvacuity_256 :
    ∃ (ωStar : EuclideanSpace ℝ (Fin 256))
      (ωHat : (Fin (256 ^ 5) → EuclideanSpace ℝ (Fin 256) × ℝ) → EuclideanSpace ℝ (Fin 256)),
      IsBoundedRegressionLaw (badDistMeasure 256) 1 1 ∧
      IsOptimalPredictor (badDistMeasure 256) 272 ωStar ∧
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) 272 (ωHat s)) ∧
      (1 / 8957952 : ℝ) * ((256 : ℝ) ^ (3 / 2 : ℝ) / ((256 ^ 5 : ℕ) : ℝ)) ≤
        (∫ s, risk (badDistMeasure 256) (ωHat s)
            ∂Measure.pi fun _ : Fin (256 ^ 5) ↦ badDistMeasure 256) -
          risk (badDistMeasure 256) ωStar ∧
      0 < (∫ s, risk (badDistMeasure 256) (ωHat s)
            ∂Measure.pi fun _ : Fin (256 ^ 5) ↦ badDistMeasure 256) -
          risk (badDistMeasure 256) ωStar := by
  have hd : IsSquare 256 := ⟨16, by norm_num⟩
  have hd256 : 256 ≤ 256 := le_rfl
  have hsqrt : Real.sqrt (256 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : 17 * Real.sqrt (256 : ℝ) ≤ (272 : ℝ) := by rw [hsqrt]; norm_num
  have hb_half : Real.sqrt (256 : ℝ) / 2 ≤ (272 : ℝ) := by rw [hsqrt]; norm_num
  have hlog : Real.log (256 : ℝ) ≤ 256 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hn : 256 * (256 : ℝ) ^ 3 * Real.log (256 : ℝ) ≤ ((256 ^ 5 : ℕ) : ℝ) := by
    push_cast; nlinarith
  let ωStar := badDistOptimalPredictor 256
  have hOpt : IsOptimalPredictor (badDistMeasure 256) 272 ωStar :=
    (isOptimalPredictor_badDistMeasure_iff hd (by norm_num) hb_half).mpr rfl
  let ωHat : (Fin (256 ^ 5) → EuclideanSpace ℝ (Fin 256) × ℝ) → EuclideanSpace ℝ (Fin 256) :=
    fun s ↦ (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s)
      (by norm_num : (0 : ℝ) ≤ 272)).choose
  have hERM : ∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) 272 (ωHat s) :=
    fun s ↦ (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s)
      (by norm_num : (0 : ℝ) ≤ 272)).choose_spec
  have hlb := erm_suboptimality_lower_bound_pi hd hd256 hb hn hOpt hERM
  have hpos : (0 : ℝ) < (1 / 8957952 : ℝ) * ((256 : ℝ) ^ (3 / 2 : ℝ) / ((256 ^ 5 : ℕ) : ℝ)) := by
    positivity
  exact ⟨ωStar, ωHat, isBoundedRegressionLaw_badDistMeasure 256, hOpt, hERM, hlb, hpos.trans_le hlb⟩

end Papers.arxiv_2009_09304
