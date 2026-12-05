module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08850.EmpiricalConvergence
public import Papers.arxiv_2012_08850.RiskConstrained

import Mathlib.Topology.Sion

/-!
# DRRCP Constraint Min-Max Duality, Epigraph Equivalence, and Uniform Convergence

This module formalizes constraint min-max interchange, epigraph feasibility and optimal-value
equivalence, and uniform convergence of worst-case constraint functions in Section III and the
Appendix of Cherukuri and Hota, *Consistency of Distributionally Robust Risk- and Chance-Constrained
Optimization under Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved in Lean with standard
axioms.

1. **Constraint Min-Max Equality and Epigraph Equivalence**: attainment of the worst-case auxiliary
   threshold infimum `Papers.arxiv_2012_08850.exists_min_drrcpConstraintFn`, Sion min-max
   interchange `Papers.arxiv_2012_08850.drrcp_minmax_equality` on any Polish Borel metric space
   without properness assumptions, and exact feasibility and optimal-value equivalence between the
   DRRCP and its epigraph reformulation.
2. **Uniform Convergence of Worst-Case Constraint Functions**: almost-sure eventual upper-bounding
   and uniform convergence over `X × ℝ` of `Papers.arxiv_2012_08850.drrcpConstraintFn` to
   `Papers.arxiv_2012_08850.rcpConstraintFn` under shrinking Wasserstein ambiguity balls.

Asymptotic consistency, the counterexample without Slater's condition, and the continuous
two-dimensional witness are proved in `Papers.arxiv_2012_08850.RiskConstrainedConsistency`.

## Main declarations

* `Papers.arxiv_2012_08850.exists_min_drrcpConstraintFn`,
  `Papers.arxiv_2012_08850.drrcp_minmax_equality`,
  `Papers.arxiv_2012_08850.mem_drrcpFeasibleSet_iff_exists_epigraph`,
  `Papers.arxiv_2012_08850.drrcpOptimalValue_eq_epigraph`,
  `Papers.arxiv_2012_08850.drrcpOptimalValueReal_eq_epigraph`.
* `Papers.arxiv_2012_08850.bddAbove_abs_drrcpConstraintFn_sub`,
  `Papers.arxiv_2012_08850.prob_eventually_rcpConstraintFn_le_drrcpConstraintFn`,
  `Papers.arxiv_2012_08850.ae_tendsto_sup_abs_drrcpConstraintFn_sub`,
  `Papers.arxiv_2012_08850.prob_tendsto_sup_abs_drrcpConstraintFn_sub`,
  `Papers.arxiv_2012_08850.uniform_convergence_drrcpConstraintFn`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III and
Appendix:

*  and :
  `exists_min_drrcpConstraintFn`, `drrcp_minmax_equality`,
  `mem_drrcpFeasibleSet_iff_exists_epigraph`, `drrcpOptimalValue_eq_epigraph`,
  `drrcpOptimalValueReal_eq_epigraph`.
* :
  `bddAbove_abs_drrcpConstraintFn_sub`, `prob_eventually_rcpConstraintFn_le_drrcpConstraintFn`,
  `ae_tendsto_sup_abs_drrcpConstraintFn_sub`, `prob_tendsto_sup_abs_drrcpConstraintFn_sub`,
  `uniform_convergence_drrcpConstraintFn`.

## Formalization Notes

None in this module (see `Papers.arxiv_2012_08850.RiskConstrainedConsistency` for the Slater
strict-feasibility discrepancy in ).
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Min-Max Equality and DRRCP Epigraph Equivalence -/

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> cases le_total a 0 <;> cases le_total b 0 <;>
    simp only [max_eq_left, max_eq_right, *] <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma abs_hinge_integrand_le {u t α M : ℝ} (hu : |u| ≤ M) :
    |max (u + t) 0 - t * α| ≤ M + |t| + |t * α| :=
  (abs_sub _ _).trans (by
    have h1 : |max (u + t) 0| ≤ M + |t| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans ((abs_add_le u t).trans (by linarith)))
        (by linarith [abs_nonneg u, abs_nonneg t])
    linarith)

private lemma clamp_Icc_mem {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    max (-M) (min t M) ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right t M)⟩

private lemma extract_bound_on_slice {Ξ : Type*} {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : Ξ, |F (x, ω)| ≤ M := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hF_bdd x hx)
  refine ⟨max C 0, le_max_right C 0, fun ω ↦ ?_⟩
  have hmem := hC ⟨ω, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma integrable_hinge_of_bounded {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ ω : Ξ, |g ω| ≤ M) (α t : ℝ) :
    Integrable (fun ω ↦ max (g ω + t) 0 - t * α) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (M + |t| + |t * α|)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hinge_integrand_le (hM ω))

section HingeHelpers

variable {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]

private lemma integral_hinge_clamp_le {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {g : Ξ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ ω : Ξ, |g ω| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (t : ℝ) :
    ∫ ω, (max (g ω + max (-M) (min t M)) 0 - max (-M) (min t M) * α) ∂μ ≤
      ∫ ω, (max (g ω + t) 0 - t * α) ∂μ := by
  rcases lt_trichotomy t (-M) with ht_lt | rfl | ht_gt
  · rw [min_eq_left (ht_lt.le.trans (by linarith)), max_eq_left ht_lt.le]
    have hlhs : (fun ω ↦ max (g ω + -M) 0 - -M * α) = fun _ ↦ M * α := by
      ext ω; rw [max_eq_right (by linarith [(abs_le.mp (hM ω)).2])]; ring
    have hrhs : (fun ω ↦ max (g ω + t) 0 - t * α) = fun _ ↦ -t * α := by
      ext ω; rw [max_eq_right (by linarith [(abs_le.mp (hM ω)).2])]; ring
    rw [hlhs, hrhs, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    nlinarith [hα.1]
  · simp only [min_eq_left (by linarith : -M ≤ M), max_self, le_rfl]
  · rcases le_or_gt t M with ht_le | ht_gtM
    · rw [min_eq_left ht_le, max_eq_right ht_gt.le]
    · rw [min_eq_right ht_gtM.le, max_eq_right (by linarith)]
      have hg_int : Integrable g μ := Integrable.of_bound hg_cont.aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM ω)
      have hlhs : (fun ω ↦ max (g ω + M) 0 - M * α) = fun ω ↦ g ω + (1 - α) * M := by
        ext ω; rw [max_eq_left (by linarith [(abs_le.mp (hM ω)).1])]; ring
      have hrhs : (fun ω ↦ max (g ω + t) 0 - t * α) = fun ω ↦ g ω + (1 - α) * t := by
        ext ω; rw [max_eq_left (by linarith [(abs_le.mp (hM ω)).1])]; ring
      rw [hlhs, hrhs, integral_add hg_int (integrable_const _),
        integral_add hg_int (integrable_const _), integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
      nlinarith [hα.2]

private lemma integral_hinge_ge_on_Icc {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {g : Ξ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ ω : Ξ, |g ω| ≤ M) (α : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-M) M) :
    -(2 * M + M * |α|) ≤ ∫ ω, (max (g ω + t) 0 - t * α) ∂μ := by
  have ht_abs : |t| ≤ M := abs_le.mpr ht
  have hta : |t * α| ≤ M * |α| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg α)
  exact (abs_le.mp (abs_integral_le_integral_abs.trans <|
    (integral_mono (g := fun _ ↦ 2 * M + M * |α|)
      (integrable_hinge_of_bounded hg_cont hM α t).abs (integrable_const _)
      fun ω ↦ (abs_hinge_integrand_le (hM ω)).trans (by dsimp only; linarith)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))).1

private lemma lipschitzWith_integral_hinge {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {g : Ξ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ ω : Ξ, |g ω| ≤ M) (α : ℝ) :
    LipschitzWith (Real.toNNReal (1 + |α|))
      (fun t : ℝ ↦ ∫ ω, (max (g ω + t) 0 - t * α) ∂μ) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro t₁ t₂
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    ← integral_sub (integrable_hinge_of_bounded hg_cont hM α t₁)
      (integrable_hinge_of_bounded hg_cont hM α t₂)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((integrable_hinge_of_bounded hg_cont hM α t₁).sub
      (integrable_hinge_of_bounded hg_cont hM α t₂)).abs (integrable_const _) fun ω ↦ by
      calc |(max (g ω + t₁) 0 - t₁ * α) - (max (g ω + t₂) 0 - t₂ * α)|
          = |(max (g ω + t₁) 0 - max (g ω + t₂) 0) - (t₁ - t₂) * α| := by ring_nf
        _ ≤ |max (g ω + t₁) 0 - max (g ω + t₂) 0| + |(t₁ - t₂) * α| := abs_sub _ _
        _ ≤ |(g ω + t₁) - (g ω + t₂)| + |t₁ - t₂| * |α| := by
            rw [abs_mul]; exact add_le_add (abs_max_zero_sub_le _ _) le_rfl
        _ = (1 + |α|) * |t₁ - t₂| := by ring_nf).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))

end HingeHelpers

section RegularityAndMinMax

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}

private lemma bddAbove_ball_hinge (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    {x : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : ∀ ω : Ξ, |F (x, ω)| ≤ M) (t : ℝ) :
    BddAbove ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
      wassersteinAmbiguityBall1 N ξ θ) := by
  have hg_cont : Continuous (fun ω : Ξ ↦ F (x, ω)) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨M + |t| + |t * α|, ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((integral_mono (integrable_hinge_of_bounded hg_cont hM α t).abs (integrable_const _)
      fun ω ↦ abs_hinge_integrand_le (hM ω)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])))

/-- Attainment of the outer infimum over `t : ℝ` of `drrcpConstraintFn N ξ θ α F x` when
`α ∈ Set.Ioo 0 1`, `0 ≤ θ`, `F` is continuous, and `F (x, ·)` is bounded on `Ξ`. -/
theorem exists_min_drrcpConstraintFn {X : Set (EuclideanSpace ℝ (Fin n))} (N : ℕ+)
    (ξ : Fin N → Ξ) {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hθ : 0 ≤ θ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∃ tStar : ℝ, drrcpConstraintFn N ξ θ α F x tStar =
      sInf (Set.range fun t : ℝ ↦ drrcpConstraintFn N ξ θ α F x t) := by
  obtain ⟨M, hM_nn, hM⟩ := extract_bound_on_slice hF_bdd hx
  have hg_cont : Continuous (fun ω : Ξ ↦ F (x, ω)) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  let h : ℝ → ℝ := drrcpConstraintFn N ξ θ α F x
  have hS_ne := nonempty_wassersteinAmbiguityBall1 N ξ hθ
  have hh_lip : LipschitzWith (Real.toNNReal (1 + |α|)) h := by
    rw [lipschitzWith_iff_dist_le_mul]; intro t₁ t₂
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, abs_le]
    have hle : ∀ u v : ℝ, h u - h v ≤ (1 + |α|) * |u - v| := fun u v ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩
      have hdist := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_integral_hinge
        (μ := ((Q : ProbabilityMeasure Ξ) : Measure Ξ)) hg_cont hM α) u v
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq] at hdist
      have hv_le : ∫ ω, (max (F (x, ω) + v) 0 - v * α)
          ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) ≤ h v :=
        le_csSup (bddAbove_ball_hinge N ξ θ α hF_cont hM v) ⟨Q, hQ, rfl⟩
      dsimp only; linarith [(abs_le.mp hdist).2]
    have h21 := hle t₂ t₁; rw [abs_sub_comm] at h21
    exact ⟨by linarith, hle t₁ t₂⟩
  obtain ⟨tStar, _, htStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, neg_nonpos.mpr hM_nn, hM_nn⟩ hh_lip.continuous.continuousOn
  have hall : ∀ t : ℝ, h tStar ≤ h t := fun t ↦ (htStar_min (clamp_Icc_mem hM_nn t)).trans
    (csSup_le (hS_ne.image _) (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact (integral_hinge_clamp_le hg_cont hM_nn hM hα t).trans
        (le_csSup (bddAbove_ball_hinge N ξ θ α hF_cont hM t) ⟨Q, hQ, rfl⟩)))
  exact ⟨tStar, le_antisymm
    (le_csInf (Set.range_nonempty h) (by rintro _ ⟨t, rfl⟩; exact hall t))
    (csInf_le ⟨h tStar, by rintro _ ⟨t, rfl⟩; exact hall t⟩ (Set.mem_range_self tStar))⟩

/-- **Min-max equality for the DRRCP constraint function**: for `α ∈ Set.Ioo 0 1`, `0 ≤ θ`,
continuous `F`, and bounded `F (x, ·)` on `Ξ` (`x ∈ X`), the worst-case CVaR infimum over
`wassersteinAmbiguityBall1 N ξ θ` equals the outer infimum over `t : ℝ` of
`drrcpConstraintFn N ξ θ α F x t`. -/
theorem drrcp_minmax_equality {X : Set (EuclideanSpace ℝ (Fin n))} (N : ℕ+) (ξ : Fin N → Ξ)
    {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hθ : 0 ≤ θ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      sInf (Set.range fun t : ℝ ↦
        ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ))) ''
      wassersteinAmbiguityBall1 N ξ θ) =
      sInf (Set.range fun t : ℝ ↦ drrcpConstraintFn N ξ θ α F x t) := by
  obtain ⟨M, hM_nn, hM⟩ := extract_bound_on_slice hF_bdd hx
  have hg_cont : Continuous (fun ω : Ξ ↦ F (x, ω)) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  let S := wassersteinAmbiguityBall1 N ξ θ
  have hS_ne := nonempty_wassersteinAmbiguityBall1 N ξ hθ
  let K : Set ℝ := Set.Icc (-M) M
  have h0K : (0 : ℝ) ∈ K := ⟨neg_nonpos.mpr hM_nn, hM_nn⟩
  let E_dual := (Ξ →ᵇ ℝ) → ℝ
  let ι : TauCeti.WassersteinSpace 1 Ξ → E_dual :=
    fun Q f ↦ ∫ ω, f ω ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)
  let Y : Set E_dual := ι '' S
  have hY_ne : Y.Nonempty := hS_ne.image ι
  have hY_conv : Convex ℝ Y := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    obtain ⟨Q, hQ_mem, -, hQ_int⟩ :=
      exists_mem_wassersteinAmbiguityBall1_convexComb hQ₁ hQ₂ ⟨ha, by linarith⟩
    refine ⟨Q, hQ_mem, funext fun f ↦ ?_⟩
    have hb_eq : 1 - a = b := by linarith
    change ∫ ω, f ω ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) =
      a * (∫ ω, f ω ∂((Q₁ : ProbabilityMeasure Ξ) : Measure Ξ)) +
        b * (∫ ω, f ω ∂((Q₂ : ProbabilityMeasure Ξ) : Measure Ξ))
    rw [← hb_eq]
    exact hQ_int f (BoundedContinuousFunction.integrable _ f)
      (BoundedContinuousFunction.integrable _ f)
  let gBCF (t : ℝ) : Ξ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω ↦ max (F (x, ω) + t) 0 - t * α) (by fun_prop) (M + |t| + |t * α|)
    fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hinge_integrand_le (hM ω)
  let L : ℝ → E_dual → ℝ := fun t y ↦ y (gBCF t)
  have hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun t : ℝ ↦ L t y) K := by
    rintro _ ⟨Q, -, rfl⟩
    exact (lipschitzWith_integral_hinge hg_cont hM α).continuous.continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ y ∈ Y, QuasiconvexOn ℝ K (fun t : ℝ ↦ L t y) := by
    rintro _ ⟨Q, -, rfl⟩
    refine ConvexOn.quasiconvexOn ⟨convex_Icc (-M) M, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    change ∫ ω, (max (F (x, ω) + (a * t₁ + b * t₂)) 0 - (a * t₁ + b * t₂) * α)
        ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) ≤
      a * ∫ ω, (max (F (x, ω) + t₁) 0 - t₁ * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) +
        b * ∫ ω, (max (F (x, ω) + t₂) 0 - t₂ * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)
    have hpt : ∀ ω : Ξ, max (F (x, ω) + (a * t₁ + b * t₂)) 0 - (a * t₁ + b * t₂) * α ≤
        a * (max (F (x, ω) + t₁) 0 - t₁ * α) + b * (max (F (x, ω) + t₂) 0 - t₂ * α) := fun ω ↦ by
      have hlin : F (x, ω) + (a * t₁ + b * t₂) = a * (F (x, ω) + t₁) + b * (F (x, ω) + t₂) := by
        calc F (x, ω) + (a * t₁ + b * t₂)
            = (a + b) * F (x, ω) + (a * t₁ + b * t₂) := by rw [hab, one_mul]
          _ = a * (F (x, ω) + t₁) + b * (F (x, ω) + t₂) := by ring
      have hmax : max (F (x, ω) + (a * t₁ + b * t₂)) 0 ≤
          a * max (F (x, ω) + t₁) 0 + b * max (F (x, ω) + t₂) 0 := by
        rw [hlin]
        exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
          (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      linarith
    have hint1 := integrable_hinge_of_bounded
      (μ := ((Q : ProbabilityMeasure Ξ) : Measure Ξ)) hg_cont hM α t₁
    have hint2 := integrable_hinge_of_bounded
      (μ := ((Q : ProbabilityMeasure Ξ) : Measure Ξ)) hg_cont hM α t₂
    have hle : ∫ ω, (max (F (x, ω) + (a * t₁ + b * t₂)) 0 - (a * t₁ + b * t₂) * α)
          ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) ≤
        ∫ ω, (a * (max (F (x, ω) + t₁) 0 - t₁ * α) + b * (max (F (x, ω) + t₂) 0 - t₂ * α))
          ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ) :=
      integral_mono (integrable_hinge_of_bounded hg_cont hM α (a * t₁ + b * t₂))
        ((hint1.const_mul a).add (hint2.const_mul b)) hpt
    rwa [integral_add (hint1.const_mul a) (hint2.const_mul b),
      integral_const_mul, integral_const_mul] at hle
  have hfx : ∀ t ∈ K, UpperSemicontinuousOn (fun y : E_dual ↦ L t y) Y := fun t _ ↦
    (continuous_apply (gBCF t)).continuousOn.upperSemicontinuousOn
  have hfx' : ∀ t ∈ K, QuasiconcaveOn ℝ Y (fun y : E_dual ↦ L t y) := fun t _ ↦
    ConcaveOn.quasiconcaveOn ⟨hY_conv, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
  let supY : ℝ → ℝ := fun t ↦ sSup {L t y | y ∈ Y}
  let infX : E_dual → ℝ := fun y ↦ sInf {L t y | t ∈ K}
  have hsupY_eq : ∀ t : ℝ, supY t = drrcpConstraintFn N ξ θ α F x t := fun t ↦ by
    dsimp only [supY, drrcpConstraintFn_apply]; congr 1; ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Y, S]
    exact ⟨fun ⟨_, ⟨Q, hQ, rfl⟩, hr⟩ ↦ ⟨Q, hQ, hr⟩, fun ⟨Q, hQ, hr⟩ ↦ ⟨ι Q, ⟨Q, hQ, rfl⟩, hr⟩⟩
  have hsupY_lub : ∀ t ∈ K, IsLUB {L t y | y ∈ Y} (supY t) := fun t _ ↦ by
    obtain ⟨B, hB⟩ := bddAbove_ball_hinge N ξ θ α hF_cont hM t
    exact isLUB_csSup ⟨L t hY_ne.some, hY_ne.some, hY_ne.some_mem, rfl⟩
      ⟨B, by rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; exact hB ⟨Q, hQ, rfl⟩⟩
  have hinfX_glb : ∀ y ∈ Y, IsGLB {L t y | t ∈ K} (infX y) := by
    rintro _ ⟨Q, -, rfl⟩
    exact isGLB_csInf ⟨L 0 (ι Q), 0, h0K, rfl⟩
      ⟨-(2 * M + M * |α|), by rintro _ ⟨t, ht, rfl⟩; exact integral_hinge_ge_on_Icc hg_cont hM α ht⟩
  have hinf_sup_glb : IsGLB {supY t | t ∈ K} (sInf {supY t | t ∈ K}) :=
    isGLB_csInf ⟨supY 0, 0, h0K, rfl⟩ ⟨infX hY_ne.some, by
      rintro _ ⟨t, ht, rfl⟩
      exact (hinfX_glb hY_ne.some hY_ne.some_mem).1 ⟨t, ht, rfl⟩ |>.trans
        ((hsupY_lub t ht).1 ⟨hY_ne.some, hY_ne.some_mem, rfl⟩)⟩
  have hsup_inf_lub : IsLUB {infX y | y ∈ Y} (sSup {infX y | y ∈ Y}) :=
    isLUB_csSup ⟨infX hY_ne.some, hY_ne.some, hY_ne.some_mem, rfl⟩ ⟨supY 0, by
      rintro _ ⟨y, hy, rfl⟩
      exact ((hinfX_glb y hy).1 ⟨0, h0K, rfl⟩).trans ((hsupY_lub 0 h0K).1 ⟨y, hy, rfl⟩)⟩
  have hsion := Sion.minimax ⟨0, h0K⟩ isCompact_Icc hfy hfy' hY_conv hfx hfx' (convex_Icc (-M) M)
    supY hsupY_lub (sInf {supY t | t ∈ K}) hinf_sup_glb infX hinfX_glb (sSup {infX y | y ∈ Y})
    hsup_inf_lub
  have hinfQ_eq : ∀ Q : TauCeti.WassersteinSpace 1 Ξ,
      sInf (Set.range fun t : ℝ ↦ L t (ι Q)) = infX (ι Q) := fun Q ↦ by
    have hlow : ∀ t : ℝ, infX (ι Q) ≤ L t (ι Q) := fun t ↦ by
      have h1 : infX (ι Q) ≤ L (max (-M) (min t M)) (ι Q) :=
        csInf_le ⟨-(2 * M + M * |α|), by
            rintro _ ⟨s, hs, rfl⟩; exact integral_hinge_ge_on_Icc hg_cont hM α hs⟩
          ⟨max (-M) (min t M), clamp_Icc_mem hM_nn t, rfl⟩
      exact h1.trans (integral_hinge_clamp_le hg_cont hM_nn hM hα t)
    exact le_antisymm
      (le_csInf ⟨L 0 (ι Q), 0, h0K, rfl⟩ (by
        rintro _ ⟨t, -, rfl⟩
        exact csInf_le ⟨infX (ι Q), by rintro _ ⟨s, rfl⟩; exact hlow s⟩ (Set.mem_range_self t)))
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hlow t))
  have hlhs_eq : sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      sInf (Set.range fun t : ℝ ↦ L t (ι Q))) '' S) = sSup {infX y | y ∈ Y} := by
    congr 1; ext r; exact ⟨by rintro ⟨Q, hQ, rfl⟩; exact ⟨ι Q, ⟨Q, hQ, rfl⟩, (hinfQ_eq Q).symm⟩,
      by rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; exact ⟨Q, hQ, hinfQ_eq Q⟩⟩
  have hrhs_eq : sInf (Set.range fun t : ℝ ↦ drrcpConstraintFn N ξ θ α F x t) =
      sInf {supY t | t ∈ K} := by
    have hclamp : ∀ t : ℝ, supY (max (-M) (min t M)) ≤ supY t := fun t ↦ by
      rw [hsupY_eq, hsupY_eq]
      exact csSup_le (hS_ne.image _) (by
        rintro _ ⟨Q, hQ, rfl⟩
        exact (integral_hinge_clamp_le hg_cont hM_nn hM hα t).trans
          (le_csSup (bddAbove_ball_hinge N ξ θ α hF_cont hM t) ⟨Q, hQ, rfl⟩))
    have hlow : ∀ t : ℝ, sInf {supY s | s ∈ K} ≤ drrcpConstraintFn N ξ θ α F x t := fun t ↦
      (hsupY_eq t ▸ (hinf_sup_glb.1 ⟨max (-M) (min t M), clamp_Icc_mem hM_nn t, rfl⟩).trans
        (hclamp t))
    exact le_antisymm
      (le_csInf ⟨supY 0, 0, h0K, rfl⟩ (by
        rintro _ ⟨t, -, rfl⟩; rw [hsupY_eq]
        exact csInf_le ⟨sInf {supY s | s ∈ K}, by rintro _ ⟨s, rfl⟩; exact hlow s⟩
          (Set.mem_range_self t)))
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hlow t))
  change sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      sInf (Set.range fun t : ℝ ↦ L t (ι Q))) '' S) = _
  rw [hlhs_eq, hrhs_eq, hsion]

/-- Exact feasibility equivalence between `drrcpFeasibleSet` and `drrcpEpigraphFeasibleSet`:
for `α ∈ Set.Ioo 0 1`, `0 ≤ θ`, continuous `F`, and bounded `F (x, ·)` over `X`, `x` is DRRCP
feasible if and only if `(x, t)` is epigraph-DRRCP feasible for some `t : ℝ`. -/
theorem mem_drrcpFeasibleSet_iff_exists_epigraph {X : Set (EuclideanSpace ℝ (Fin n))} (N : ℕ+)
    (ξ : Fin N → Ξ) {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hθ : 0 ≤ θ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω)))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drrcpFeasibleSet X N ξ θ α F ↔ ∃ t : ℝ, (x, t) ∈ drrcpEpigraphFeasibleSet X N ξ θ α F := by
  by_cases hx : x ∈ X
  · rw [mem_drrcpFeasibleSet_iff, drrcp_minmax_equality N ξ hα hθ hF_cont hF_bdd hx]
    obtain ⟨tStar, htStar⟩ := exists_min_drrcpConstraintFn N ξ hα hθ hF_cont hF_bdd hx
    constructor
    · rintro ⟨-, hle⟩; exact ⟨tStar, hx, htStar.trans_le hle⟩
    · rintro ⟨t, -, ht⟩
      refine ⟨hx, (csInf_le ?_ (Set.mem_range_self t)).trans ht⟩
      obtain ⟨M, hM_nn, hM⟩ := extract_bound_on_slice hF_bdd hx
      have hg_cont : Continuous (fun ω : Ξ ↦ F (x, ω)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨Q₀, hQ₀⟩ := nonempty_wassersteinAmbiguityBall1 N ξ hθ
      exact ⟨-(2 * M + M * |α|), by
        rintro _ ⟨s, rfl⟩
        exact ((integral_hinge_ge_on_Icc hg_cont hM α (clamp_Icc_mem hM_nn s)).trans
          (integral_hinge_clamp_le hg_cont hM_nn hM hα s)).trans
          (le_csSup (bddAbove_ball_hinge N ξ θ α hF_cont hM s) ⟨Q₀, hQ₀, rfl⟩)⟩
  · simp only [mem_drrcpFeasibleSet_iff, mem_drrcpEpigraphFeasibleSet_iff, hx, false_and,
      exists_false]

private lemma fst_image_drrcpEpigraphFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))} (N : ℕ+)
    (ξ : Fin N → Ξ) {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hθ : 0 ≤ θ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω))) :
    Prod.fst '' drrcpEpigraphFeasibleSet X N ξ θ α F = drrcpFeasibleSet X N ξ θ α F := by
  ext x; rw [mem_drrcpFeasibleSet_iff_exists_epigraph N ξ hα hθ hF_cont hF_bdd]
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]

/-- Equality between `drrcpOptimalValue` and the `EReal` optimal value of the epigraph
reformulation `drrcpEpigraphFeasibleSet`. -/
theorem drrcpOptimalValue_eq_epigraph {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hθ : 0 ≤ θ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω))) :
    drrcpOptimalValue X c N ξ θ α F = sInf ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ((inner ℝ c xt.1 : ℝ) : EReal)) '' drrcpEpigraphFeasibleSet X N ξ θ α F) := by
  rw [drrcpOptimalValue_def, ← fst_image_drrcpEpigraphFeasibleSet N ξ hα hθ hF_cont hF_bdd,
    Set.image_image]

/-- Equality between `drrcpOptimalValueReal` and the real-valued optimal value of the epigraph
reformulation `drrcpEpigraphFeasibleSet`. -/
theorem drrcpOptimalValueReal_eq_epigraph {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hθ : 0 ≤ θ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hF_bdd : ∀ x ∈ X, Bornology.IsBounded (Set.range fun ω : Ξ ↦ F (x, ω))) :
    drrcpOptimalValueReal X c N ξ θ α F = sInf ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      inner ℝ c xt.1) '' drrcpEpigraphFeasibleSet X N ξ θ α F) := by
  rw [drrcpOptimalValueReal_def, ← fst_image_drrcpEpigraphFeasibleSet N ξ hα hθ hF_cont hF_bdd,
    Set.image_image]

end RegularityAndMinMax

/-! ### 2. Uniform Convergence of `drrcpConstraintFn` from Above -/

section UniformConvergence

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}

private lemma abs_rcpConstraintFn_sub_le_mul_dist {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    (Q₁ Q₂ : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    (t : ℝ) : |rcpConstraintFn Q₁ α F x t - rcpConstraintFn Q₂ α F x t| ≤ L * dist Q₁ Q₂ := by
  rw [rcpConstraintFn_apply, rcpConstraintFn_apply]
  refine abs_integral_sub_integral_le_mul_dist Q₁ Q₂ hL fun ξ ξ' ↦ ?_
  calc |(max (F (x, ξ) + t) 0 - t * α) - (max (F (x, ξ') + t) 0 - t * α)|
      = |max (F (x, ξ) + t) 0 - max (F (x, ξ') + t) 0| := by ring_nf
    _ ≤ |(F (x, ξ) + t) - (F (x, ξ') + t)| := abs_max_zero_sub_le _ _
    _ = |F (x, ξ) - F (x, ξ')| := by ring_nf
    _ ≤ L * dist ξ ξ' := hLip ξ ξ' x hx

private lemma bddAbove_rcpConstraintFn_wassersteinAmbiguityBall1
    {X : Set (EuclideanSpace ℝ (Fin n))} (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+)
    (ξ : Fin N → Ξ) (θ α : ℝ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (t : ℝ) :
    BddAbove ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
      wassersteinAmbiguityBall1 N ξ θ) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  obtain ⟨D, hD⟩ := bddAbove_dist_wassersteinAmbiguityBall1 P N ξ θ
  refine ⟨rcpConstraintFn P α F x t + L * D, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hdiff := abs_rcpConstraintFn_sub_le_mul_dist hL_pos.le hL Q P α hx t
  have hd : L * dist Q P ≤ L * D := mul_le_mul_of_nonneg_left (hD ⟨Q, hQ, rfl⟩) hL_pos.le
  rw [rcpConstraintFn_apply] at hdiff; linarith [(abs_le.mp hdiff).2]

private lemma abs_drrcpConstraintFn_sub_le_mul_sup_dist {X : Set (EuclideanSpace ℝ (Fin n))}
    (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+) (ξ : Fin N → Ξ) {θ : ℝ} (hθ : 0 ≤ θ) (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (t : ℝ) :
    |drrcpConstraintFn N ξ θ α F x t - rcpConstraintFn P α F x t| ≤
      L * sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
        wassersteinAmbiguityBall1 N ξ θ) := by
  let S := wassersteinAmbiguityBall1 N ξ θ
  obtain ⟨Q₀, hQ₀⟩ := nonempty_wassersteinAmbiguityBall1 N ξ hθ
  let supD : ℝ := sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) '' S)
  have hbddD := bddAbove_dist_wassersteinAmbiguityBall1 P N ξ θ
  have hbddQ : BddAbove ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) '' S) := by
    refine ⟨rcpConstraintFn P α F x t + L * supD, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
    have hdiff := abs_rcpConstraintFn_sub_le_mul_dist hL hLip Q P α hx t
    have hd := mul_le_mul_of_nonneg_left (le_csSup hbddD ⟨Q, hQ, rfl⟩) hL
    rw [rcpConstraintFn_apply] at hdiff; linarith [(abs_le.mp hdiff).2]
  rw [abs_le]; constructor
  · have hdiff := abs_rcpConstraintFn_sub_le_mul_dist hL hLip Q₀ P α hx t
    have hd := mul_le_mul_of_nonneg_left (le_csSup hbddD ⟨Q₀, hQ₀, rfl⟩) hL
    have hQ₀_le : rcpConstraintFn Q₀ α F x t ≤ drrcpConstraintFn N ξ θ α F x t :=
      le_csSup hbddQ ⟨Q₀, hQ₀, rfl⟩
    linarith [(abs_le.mp hdiff).1]
  · rw [sub_le_iff_le_add, drrcpConstraintFn_apply]
    refine csSup_le ⟨_, Q₀, hQ₀, rfl⟩ ?_; rintro _ ⟨Q, hQ, rfl⟩
    have hdiff := abs_rcpConstraintFn_sub_le_mul_dist hL hLip Q P α hx t
    have hd := mul_le_mul_of_nonneg_left (le_csSup hbddD ⟨Q, hQ, rfl⟩) hL
    rw [rcpConstraintFn_apply] at hdiff; linarith [(abs_le.mp hdiff).2]

/-- Uniform boundedness above on `X × ℝ` of `|drrcpConstraintFn N ξ θ α F x t -
rcpConstraintFn P α F x t|` when `0 ≤ θ` and `F` is uniformly Lipschitz in `ξ` over `X`. -/
theorem bddAbove_abs_drrcpConstraintFn_sub {X : Set (EuclideanSpace ℝ (Fin n))}
    (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+) (ξ : Fin N → Ξ) {θ : ℝ} (hθ : 0 ≤ θ) (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ') :
    BddAbove ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      |drrcpConstraintFn N ξ θ α F xt.1 xt.2 - rcpConstraintFn P α F xt.1 xt.2|) ''
      (X ×ˢ Set.univ)) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  refine ⟨L * sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
    wassersteinAmbiguityBall1 N ξ θ), ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
  exact abs_drrcpConstraintFn_sub_le_mul_sup_dist P N ξ hθ α hL_pos.le hL hx t

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s) : μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

/-- Eventual upper-bounding of `rcpConstraintFn` by `drrcpConstraintFn` with `P^⊗∞`-probability `1`
under `IsFiniteSampleGuarantee P β ε` and uniform Lipschitz continuity of `F` in `ξ` over `X`. -/
theorem prob_eventually_rcpConstraintFn_le_drrcpConstraintFn {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    (hFS : IsFiniteSampleGuarantee P β ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (t : ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | ∀ᶠ N : ℕ+ in atTop,
        rcpConstraintFn P α F x t ≤ drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x t} = 1 := by
  refine prob_eq_one_of_ae ?_
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hFS] with ω hω
  exact hω.mono fun N hN ↦ (drrcpConstraintFn_apply N (samplePrefix N ω) (ε N) α F x t).symm ▸
    le_csSup (bddAbove_rcpConstraintFn_wassersteinAmbiguityBall1 P N (samplePrefix N ω) (ε N) α
      hLip hx t) ⟨P, hN, rfl⟩

/-- Uniform convergence over `X × ℝ` of `drrcpConstraintFn` to `rcpConstraintFn` almost surely
under `P^⊗∞` when `IsFiniteSampleGuarantee P β ε` and uniform Lipschitz continuity of `F` in `ξ`
over `X` hold. -/
theorem ae_tendsto_sup_abs_drrcpConstraintFn_sub {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    (hFS : IsFiniteSampleGuarantee P β ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      Tendsto (fun N : ℕ+ ↦ sSup ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
        |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F xt.1 xt.2 -
          rcpConstraintFn P α F xt.1 xt.2|) '' (X ×ˢ Set.univ))) atTop (𝓝 0) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  have hε_nn : ∀ N : ℕ+, 0 ≤ ε N := fun N ↦ (hFS.2.1 N).le
  filter_upwards [ae_tendsto_sup_dist_wassersteinAmbiguityBall1 hFS] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hω.const_mul L)
    (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [Set.empty_prod, Set.image_empty, Real.sSup_empty, le_rfl]
    · exact (abs_nonneg _).trans <| le_csSup
        (bddAbove_abs_drrcpConstraintFn_sub P N (samplePrefix N ω) (hε_nn N) α ⟨L, hL_pos, hL⟩)
        ⟨(x₀, 0), ⟨hx₀, trivial⟩, rfl⟩
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [Set.empty_prod, Set.image_empty, Real.sSup_empty]
      obtain ⟨Q₀, hQ₀⟩ := nonempty_wassersteinAmbiguityBall1 N (samplePrefix N ω) (hε_nn N)
      exact mul_nonneg hL_pos.le (dist_nonneg.trans (le_csSup
        (bddAbove_dist_wassersteinAmbiguityBall1 P N (samplePrefix N ω) (ε N)) ⟨Q₀, hQ₀, rfl⟩))
    · refine csSup_le ⟨_, ⟨(x₀, 0), ⟨hx₀, trivial⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
      exact abs_drrcpConstraintFn_sub_le_mul_sup_dist P N (samplePrefix N ω) (hε_nn N) α hL_pos.le
        hL hx t

/-- Uniform convergence over `X × ℝ` of `drrcpConstraintFn` to `rcpConstraintFn` with
`P^⊗∞`-probability `1` under `IsFiniteSampleGuarantee P β ε` and uniform Lipschitz continuity of
`F` in `ξ` over `X`. -/
theorem prob_tendsto_sup_abs_drrcpConstraintFn_sub {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | Tendsto (fun N : ℕ+ ↦ sSup ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
        |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F xt.1 xt.2 -
          rcpConstraintFn P α F xt.1 xt.2|) '' (X ×ˢ Set.univ))) atTop (𝓝 0)} = 1 :=
  prob_eq_one_of_ae (ae_tendsto_sup_abs_drrcpConstraintFn_sub α hLip hFS)

/-- **Uniform convergence of `drrcpConstraintFn` from above to `rcpConstraintFn`**: under
`IsFiniteSampleGuarantee P β ε` and uniform Lipschitz continuity of `F` in `ξ` over `X`, both
eventual upper-bounding at every `(x, t) ∈ X × ℝ` and uniform convergence over `X × ℝ` hold with
`P^⊗∞`-probability `1`. -/
theorem uniform_convergence_drrcpConstraintFn {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hLip : ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ')
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (∀ x ∈ X, ∀ t : ℝ,
      (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
        {ω : ℕ → Ξ | ∀ᶠ N : ℕ+ in atTop,
          rcpConstraintFn P α F x t ≤
            drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x t} = 1) ∧
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | Tendsto (fun N : ℕ+ ↦ sSup ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
        |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F xt.1 xt.2 -
          rcpConstraintFn P α F xt.1 xt.2|) '' (X ×ˢ Set.univ))) atTop (𝓝 0)} = 1 :=
  ⟨fun _ hx t ↦ prob_eventually_rcpConstraintFn_le_drrcpConstraintFn α hLip hFS hx t,
    prob_tendsto_sup_abs_drrcpConstraintFn_sub α hLip hFS⟩

end UniformConvergence

end Papers.arxiv_2012_08850
