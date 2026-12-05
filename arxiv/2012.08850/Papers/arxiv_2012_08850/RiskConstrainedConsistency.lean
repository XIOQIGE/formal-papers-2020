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

public import Papers.arxiv_2012_08850.RiskConstrainedMinimax

/-!
# Asymptotic Consistency of Distributionally Robust Risk-Constrained Programs

This module formalizes the asymptotic consistency theorems in Section III of Cherukuri and Hota,
*Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein
Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms.

1. **Asymptotic Consistency of the DRRCP**: repaired asymptotic consistency under Slater's strict
   CVaR feasibility condition `∃ x₀ ∈ X, tailCVaR P α (F (x₀, ·)) < 0` in `EReal`
   (`Papers.arxiv_2012_08850.asymptotic_consistency_drrcp`), real-valued optimal-value form
   (`Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_real`), compact-set optimizer
   subsequence form (`Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_compact`),
   distribution-free pointwise-negative sufficiency
   (`Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_of_forall_lt_zero`), and closed
   Euclidean subset specialization
   (`Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_closedSubspace`).

The Slater strict-feasibility sharpness counterexample and the continuous two-dimensional witness
are formalized in `Papers.arxiv_2012_08850.RiskConstrainedExamples`.

## Main declarations

* `Papers.arxiv_2012_08850.asymptotic_consistency_drrcp`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_real`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_compact`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_of_forall_lt_zero`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drrcp_closedSubspace`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III:

*  (and the sufficiency discussion in ):
  `asymptotic_consistency_drrcp`, `asymptotic_consistency_drrcp_real`,
  `asymptotic_consistency_drrcp_compact`, `asymptotic_consistency_drrcp_of_forall_lt_zero`,
  `asymptotic_consistency_drrcp_closedSubspace`.

## Formalization Notes

* In `arXiv:2012.08850v1`,  assumes that the feasibility set of
   has nonempty interior in $\mathbb{R}^n$; however, nonempty interior of
  $\{x \in X \mid \mathrm{CVaR}_\alpha^{\mathbb{P}}(F(x, \xi)) \le 0\}$ does not imply Slater's
  strict feasibility condition
  $\exists x_0 \in X,\ \mathrm{CVaR}_\alpha^{\mathbb{P}}(F(x_0, \xi)) < 0$ (used in Steps 1 and 3
  of the proof and required in the cited Proposition 5.30 of Shapiro, Dentcheva, and Ruszczyński,
  2009), and optimal-value and optimizer convergence fail without Slater's condition, as proved in
  `Papers.arxiv_2012_08850.drrcp_inconsistency_counterexample_nonempty_interior`
  (`Papers.arxiv_2012_08850.RiskConstrainedExamples`). Replacing nonempty interior with Slater's
  strict feasibility condition restores all three assertions.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Asymptotic Consistency of the DRRCP -/

section ConsistencyHelpers

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s) : μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

private lemma integrable_max_add_const {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → ℝ} (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun ξ ↦ max (g ξ + t) 0) μ :=
  (hg.add (integrable_const t)).sup (integrable_const 0)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> cases le_total a 0 <;> cases le_total b 0 <;>
    simp only [max_eq_left, max_eq_right, *] <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma integrable_of_isRegularDRRCP {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {n : ℕ} (P : TauCeti.WassersteinSpace 1 Ξ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hReg : IsRegularDRRCP X F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ) := by
  rw [isRegularDRRCP_iff] at hReg
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hReg.2.2.1 x hx)
  refine Integrable.of_bound
    (hReg.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := hC ⟨ω, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma convex_of_isRegularDRRCP {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] {n : ℕ}
    (P : TauCeti.WassersteinSpace 1 Ξ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F) : Convex ℝ X := by
  rw [isRegularDRRCP_iff] at hReg
  exact (hReg.2.1 P.toProbabilityMeasure.nonempty.some).1

private lemma isClosed_rcpFeasibleSet {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (P : TauCeti.WassersteinSpace 1 Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F) :
    IsClosed (rcpFeasibleSet X P α F) := by
  have hReg' := isRegularDRRCP_iff.mp hReg
  rw [← isSeqClosed_iff_isClosed]; intro xSeq x₀ hxSeq hx_lim
  have hx₀_X : x₀ ∈ X :=
    hX_closed.isSeqClosed (fun k ↦ (mem_rcpFeasibleSet_iff.mp (hxSeq k)).1) hx_lim
  have hx₀_int := integrable_of_isRegularDRRCP P hReg hx₀_X
  let μ : Measure Ξ := ((P : ProbabilityMeasure Ξ) : Measure Ξ)
  obtain ⟨L, _, hL⟩ := hReg'.2.2.2
  let ξ₀ : Ξ := P.toProbabilityMeasure.nonempty.some
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((hReg'.1.comp (continuous_id.prodMk (continuous_const (y := ξ₀)))).continuousAt (x := x₀))
    1 zero_lt_one
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hx_lim (Metric.ball_mem_nhds x₀ hδ_pos))
  let A : Ξ → ℝ := fun ξ ↦ |F (x₀, ξ₀)| + 1 + 2 * (L * dist ξ ξ₀)
  have hA_int : Integrable A μ := (integrable_const _).add
    (((integrable_of_lipschitz_dist P zero_le_one fun ω ω' ↦ by
      rw [one_mul]; exact abs_dist_sub_le ω ω' ξ₀).const_mul L).const_mul 2)
  have h_diff_lim : Tendsto (fun k : ℕ ↦ ∫ ξ, |F (x₀, ξ) - F (xSeq (k + K), ξ)| ∂μ)
      atTop (𝓝 0) := by
    let g (k : ℕ) (ξ : Ξ) : ℝ := |F (x₀, ξ) - F (xSeq (k + K), ξ)|
    have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) μ := fun k ↦
      ((hReg'.1.comp ((continuous_const (y := x₀)).prodMk continuous_id)).sub
        (hReg'.1.comp ((continuous_const (y := xSeq (k + K))).prodMk
          continuous_id))).abs.aestronglyMeasurable
    have hlim_zero := tendsto_integral_of_dominated_convergence A hg_meas hA_int
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hd : |F (xSeq (k + K), ξ₀) - F (x₀, ξ₀)| < 1 := by
          simpa only [Function.comp_apply, id_eq, Real.dist_eq] using
            hδ (hK _ (Nat.le_add_left K k))
        have h1 := hL ξ ξ₀ x₀ hx₀_X
        have h2 := hL ξ ξ₀ (xSeq (k + K)) (mem_rcpFeasibleSet_iff.mp (hxSeq (k + K))).1
        have ht1 := abs_sub_le (F (x₀, ξ)) (F (x₀, ξ₀)) (F (xSeq (k + K), ξ))
        have ht2 := abs_sub_le (F (x₀, ξ₀)) (F (xSeq (k + K), ξ₀)) (F (xSeq (k + K), ξ))
        rw [abs_sub_comm (F (x₀, ξ₀)) (F (xSeq (k + K), ξ₀)),
          abs_sub_comm (F (xSeq (k + K), ξ₀)) (F (xSeq (k + K), ξ))] at ht2
        dsimp only [A, g]; linarith [abs_nonneg (F (x₀, ξ₀))])
      (Eventually.of_forall fun ξ ↦ by
        have hF_lim : Tendsto (fun k : ℕ ↦ F (xSeq (k + K), ξ)) atTop (𝓝 (F (x₀, ξ))) :=
          (hReg'.1.tendsto (x₀, ξ)).comp
            ((hx_lim.comp (tendsto_add_atTop_nat K)).prodMk_nhds tendsto_const_nhds)
        have h0 :
            Tendsto (fun k : ℕ ↦ |F (x₀, ξ) - F (xSeq (k + K), ξ)|) atTop (𝓝 (0 : ℝ)) := by
          simpa only [sub_self, abs_zero] using
            ((tendsto_const_nhds (x := F (x₀, ξ))).sub hF_lim).abs
        exact h0)
    simpa only [integral_zero] using hlim_zero
  rw [mem_rcpFeasibleSet_iff]
  refine ⟨hx₀_X, ge_of_tendsto (f := fun k : ℕ ↦ α⁻¹ * ∫ ξ, |F (x₀, ξ) - F (xSeq (k + K), ξ)| ∂μ)
    (by simpa only [mul_zero] using h_diff_lim.const_mul α⁻¹) (Eventually.of_forall fun k ↦ ?_)⟩
  have hk_mem := mem_rcpFeasibleSet_iff.mp (hxSeq (k + K))
  have hk_int := integrable_of_isRegularDRRCP P hReg hk_mem.1
  obtain ⟨t, ht⟩ := exists_eq_tailCVaR (P : ProbabilityMeasure Ξ) hα hk_int
  have hdiff_int : Integrable (fun ξ ↦ |F (x₀, ξ) - F (xSeq (k + K), ξ)|) μ :=
    (hx₀_int.sub hk_int).abs
  have hle_int : ∫ ξ, max (F (x₀, ξ) + t) 0 ∂μ ≤
      (∫ ξ, max (F (xSeq (k + K), ξ) + t) 0 ∂μ) + ∫ ξ, |F (x₀, ξ) - F (xSeq (k + K), ξ)| ∂μ := by
    rw [← integral_add (integrable_max_add_const hk_int t) hdiff_int]
    exact integral_mono (integrable_max_add_const hx₀_int t)
      ((integrable_max_add_const hk_int t).add hdiff_int) fun ξ ↦ by
        have hm := abs_max_zero_sub_le (F (x₀, ξ) + t) (F (xSeq (k + K), ξ) + t)
        have heq : (F (x₀, ξ) + t) - (F (xSeq (k + K), ξ) + t) =
            F (x₀, ξ) - F (xSeq (k + K), ξ) := by ring
        rw [heq] at hm; linarith [(abs_le.mp hm).2]
  have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hα.1.le)
  have hcs : tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) ≤
      α⁻¹ * ∫ ξ, max (F (x₀, ξ) + t) 0 ∂μ - t := by
    rw [tailCVaR_apply]
    exact csInf_le (bddBelow_range_tailCVaR_obj _ hα hx₀_int) ⟨t, rfl⟩
  linarith [ht, hk_mem.2]

private lemma slater_exists_rcpConstraintFn_lt_zero {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (P : TauCeti.WassersteinSpace 1 Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0) :
    ∃ x₀ ∈ X, ∃ t₀ : ℝ, rcpConstraintFn P α F x₀ t₀ < 0 := by
  obtain ⟨x₀, hx₀, hlt⟩ := hSlater
  have hx₀_int := integrable_of_isRegularDRRCP P hReg hx₀
  obtain ⟨t₀, ht₀⟩ := (tailCVaR_lt_zero_iff_exists _ hα hx₀_int).mp hlt
  exact ⟨x₀, hx₀, t₀, (rcpConstraintFn_eq_integral_sub P α hx₀_int t₀).symm ▸ ht₀⟩

private lemma exists_rcpConstraintFn_lt_zero_near {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (P : TauCeti.WassersteinSpace 1 Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ rcpFeasibleSet X P α F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x' ∈ X, ∃ t' : ℝ, dist x' xStar < ε ∧ rcpConstraintFn P α F x' t' < 0 := by
  have hReg' := isRegularDRRCP_iff.mp hReg
  have hxStar_mem := mem_rcpFeasibleSet_iff.mp hxStar
  obtain ⟨x₀, hx₀, hlt⟩ := hSlater
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have h_cvar_neg : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      let x' := (1 - lam) • xStar + lam • x₀
      x' ∈ X ∧ tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x', ξ)) < 0 := by
    intro lam hlam x'
    have h1l : 0 ≤ 1 - lam := by linarith [hlam.2]
    have hx' : x' ∈ X := (convex_of_isRegularDRRCP P hReg) hxStar_mem.1 hx₀ h1l hlam.1.le (by ring)
    have hx'_int := integrable_of_isRegularDRRCP P hReg hx'
    have hxStar_int := integrable_of_isRegularDRRCP P hReg hxStar_mem.1
    have hx₀_int := integrable_of_isRegularDRRCP P hReg hx₀
    refine ⟨hx', ?_⟩
    rw [tailCVaR_eq_rvExpectedShortfall _ hα hx'_int]
    have hmono := ProbabilityTheory.rvExpectedShortfall_mono_ae h1α hx'_int
      ((hxStar_int.smul (1 - lam)).add (hx₀_int.smul lam))
      (Eventually.of_forall fun ξ ↦ (hReg'.2.1 ξ).2 hxStar_mem.1 hx₀ h1l hlam.1.le (by ring))
    have hsub := (ProbabilityTheory.rvExpectedShortfall_add_le h1α
      (hxStar_int.smul (1 - lam)) (hx₀_int.smul lam)).trans_eq
      (congrArg₂ (· + ·)
        (ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg h1α hxStar_int h1l)
        (ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg h1α hx₀_int hlam.1.le))
    rw [← tailCVaR_eq_rvExpectedShortfall _ hα hxStar_int,
      ← tailCVaR_eq_rvExpectedShortfall _ hα hx₀_int] at hsub
    exact (hmono.trans hsub).trans_lt (add_lt_of_le_of_neg
      (mul_nonpos_of_nonneg_of_nonpos h1l hxStar_mem.2) (mul_neg_of_pos_of_neg hlam.1 hlt))
  rcases eq_or_ne (dist x₀ xStar) 0 with hdist0 | hdist_pos
  · have hx₀_int := integrable_of_isRegularDRRCP P hReg hx₀
    obtain ⟨t₀, ht₀⟩ := (tailCVaR_lt_zero_iff_exists _ hα hx₀_int).mp hlt
    exact ⟨x₀, hx₀, t₀, by rw [dist_eq_zero.mp hdist0, dist_self]; exact hε,
      (rcpConstraintFn_eq_integral_sub P α hx₀_int t₀).symm ▸ ht₀⟩
  · have hdist_gt : 0 < dist x₀ xStar := lt_of_le_of_ne dist_nonneg hdist_pos.symm
    let lam : ℝ := min (1 / 2) (ε / (2 * dist x₀ xStar))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
    obtain ⟨hx'_X, hx'_cvar⟩ := h_cvar_neg lam ⟨hlam_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hx'_int := integrable_of_isRegularDRRCP P hReg hx'_X
    obtain ⟨t', ht'⟩ := (tailCVaR_lt_zero_iff_exists _ hα hx'_int).mp hx'_cvar
    refine ⟨(1 - lam) • xStar + lam • x₀, hx'_X, t', ?_,
      (rcpConstraintFn_eq_integral_sub P α hx'_int t').symm ▸ ht'⟩
    have hdiff : ((1 - lam) • xStar + lam • x₀) - xStar = lam • (x₀ - xStar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hlam_pos.le, ← dist_eq_norm]
    calc lam * dist x₀ xStar ≤ (ε / (2 * dist x₀ xStar)) * dist x₀ xStar :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ = ε / 2 := by field_simp [hdist_gt.ne']
      _ < ε := half_lt_self hε

private lemma drrcpFeasibleSet_subset_rcpFeasibleSet_of_mem
    {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (P : TauCeti.WassersteinSpace 1 Ξ) {N : ℕ+}
    {ξ : Fin N → Ξ} {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hθ : 0 ≤ θ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hmem : P ∈ wassersteinAmbiguityBall1 N ξ θ) :
    drrcpFeasibleSet X N ξ θ α F ⊆ rcpFeasibleSet X P α F := fun x hx ↦ by
  have hReg' := isRegularDRRCP_iff.mp hReg
  have hx_X := (mem_drrcpFeasibleSet_iff.mp hx).1
  have hx_int := integrable_of_isRegularDRRCP P hReg hx_X
  obtain ⟨t, ht⟩ :=
    (mem_drrcpFeasibleSet_iff_exists_epigraph N ξ hα hθ hReg'.1 hReg'.2.2.1).mp hx
  have ht_le := (mem_drrcpEpigraphFeasibleSet_iff.mp ht).2
  obtain ⟨L, hL_pos, hL⟩ := hReg'.2.2.2
  obtain ⟨D, hD⟩ := bddAbove_dist_wassersteinAmbiguityBall1 P N ξ θ
  have hbddQ : BddAbove ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
      wassersteinAmbiguityBall1 N ξ θ) := by
    refine ⟨rcpConstraintFn P α F x t + L * D, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
    have hdiff : |rcpConstraintFn Q α F x t - rcpConstraintFn P α F x t| ≤ L * dist Q P := by
      rw [rcpConstraintFn_apply, rcpConstraintFn_apply]
      refine abs_integral_sub_integral_le_mul_dist Q P hL_pos.le fun ξ₁ ξ₂ ↦ ?_
      calc |(max (F (x, ξ₁) + t) 0 - t * α) - (max (F (x, ξ₂) + t) 0 - t * α)|
          = |max (F (x, ξ₁) + t) 0 - max (F (x, ξ₂) + t) 0| := by ring_nf
        _ ≤ |(F (x, ξ₁) + t) - (F (x, ξ₂) + t)| := abs_max_zero_sub_le _ _
        _ = |F (x, ξ₁) - F (x, ξ₂)| := by ring_nf
        _ ≤ L * dist ξ₁ ξ₂ := hL ξ₁ ξ₂ x hx_X
    have hd : L * dist Q P ≤ L * D := mul_le_mul_of_nonneg_left (hD ⟨Q, hQ, rfl⟩) hL_pos.le
    rw [rcpConstraintFn_apply] at hdiff; linarith [(abs_le.mp hdiff).2]
  have hrcp_le : rcpConstraintFn P α F x t ≤ drrcpConstraintFn N ξ θ α F x t := by
    rw [drrcpConstraintFn_apply, rcpConstraintFn_apply]
    exact le_csSup hbddQ ⟨P, hmem, rfl⟩
  exact (mem_rcpFeasibleSet_iff_exists_epigraph hα hx_int).mpr
    ⟨t, mem_rcpEpigraphFeasibleSet_iff.mpr
      ⟨hx_X, (rcpConstraintFn_eq_integral_sub P α hx_int t).symm ▸ (hrcp_le.trans ht_le)⟩⟩

private lemma eventually_drrcpOptimalValue_le_add {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n))
    (P : TauCeti.WassersteinSpace 1 Ξ) (β ε : ℕ+ → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) {ω : ℕ → Ξ}
    (h_unif : Tendsto (fun N : ℕ+ ↦ sSup ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F xt.1 xt.2 -
        rcpConstraintFn P α F xt.1 xt.2|) '' (X ×ˢ Set.univ))) atTop (𝓝 0)) :
    ∀ xStar ∈ rcpFeasibleSet X P α F, ∀ δ > 0, ∀ᶠ N : ℕ+ in atTop,
      drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F ≤
        ((inner ℝ c xStar + δ : ℝ) : EReal) := by
  have hReg' := isRegularDRRCP_iff.mp hReg
  intro xStar hxStar δ hδ
  have hε_pos : ∀ N : ℕ+, 0 ≤ ε N := fun N ↦ ((isFiniteSampleGuarantee_iff.mp hFS).2.1 N).le
  have h_pt : ∃ x' ∈ X, ∃ t' : ℝ,
      inner ℝ c x' ≤ inner ℝ c xStar + δ ∧ rcpConstraintFn P α F x' t' < 0 := by
    rcases eq_or_ne c 0 with rfl | hc_ne
    · obtain ⟨x₀, hx₀, t₀, ht₀⟩ := slater_exists_rcpConstraintFn_lt_zero P hα hReg hSlater
      exact ⟨x₀, hx₀, t₀, by simp [hδ.le], ht₀⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      obtain ⟨x', hx', t', hdist, ht'⟩ :=
        exists_rcpConstraintFn_lt_zero_near P hα hReg hSlater hxStar (div_pos hδ hc_pos)
      have hcs : inner ℝ c (x' - xStar) ≤ ‖c‖ * dist x' xStar := by
        rw [dist_eq_norm]; exact real_inner_le_norm _ _
      have hdiff : inner ℝ c x' - inner ℝ c xStar = inner ℝ c (x' - xStar) :=
        (inner_sub_right c x' xStar).symm
      have hmul : ‖c‖ * dist x' xStar ≤ ‖c‖ * (δ / ‖c‖) :=
        mul_le_mul_of_nonneg_left hdist.le hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
      exact ⟨x', hx', t', by linarith, ht'⟩
  obtain ⟨x', hx', t', hobj_le, ht'_neg⟩ := h_pt
  let η : ℝ := -(rcpConstraintFn P α F x' t')
  filter_upwards [h_unif (Iio_mem_nhds (neg_pos.mpr ht'_neg))] with N hN_lt
  have hdiff_le : |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x' t' -
      rcpConstraintFn P α F x' t'| < η :=
    (le_csSup
      (bddAbove_abs_drrcpConstraintFn_sub P N (samplePrefix N ω) (hε_pos N) α hReg'.2.2.2)
      ⟨(x', t'), ⟨hx', trivial⟩, rfl⟩).trans_lt hN_lt
  have hN_le_zero : drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x' t' ≤ 0 := by
    have h1 := (abs_le.mp hdiff_le.le).2; dsimp only [η] at h1; linarith
  have hx'_feas : x' ∈ drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F :=
    (mem_drrcpFeasibleSet_iff_exists_epigraph N (samplePrefix N ω) hα (hε_pos N)
      hReg'.1 hReg'.2.2.1).mpr ⟨t', mem_drrcpEpigraphFeasibleSet_iff.mpr ⟨hx', hN_le_zero⟩⟩
  rw [drrcpOptimalValue_def]
  exact sInf_le_of_le (Set.mem_image_of_mem _ hx'_feas) (EReal.coe_le_coe_iff.mpr hobj_le)

private lemma ae_drrcpOptimalValue_consistency {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n))
    (P : TauCeti.WassersteinSpace 1 Ξ) (β ε : ℕ+ → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      (∀ᶠ N : ℕ+ in atTop,
        rcpOptimalValue X c P α F ≤
          drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
      Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
        atTop (𝓝 (rcpOptimalValue X c P α F)) := by
  have hReg' := isRegularDRRCP_iff.mp hReg
  have hε_nn : ∀ N : ℕ+, 0 ≤ ε N := fun N ↦ ((isFiniteSampleGuarantee_iff.mp hFS).2.1 N).le
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hFS,
    ae_tendsto_sup_abs_drrcpConstraintFn_sub α hReg'.2.2.2 hFS] with ω hω_mem hω_unif
  have h_le : ∀ᶠ N : ℕ+ in atTop,
      rcpOptimalValue X c P α F ≤ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F :=
    hω_mem.mono fun N hN ↦ by
      rw [rcpOptimalValue_def, drrcpOptimalValue_def]
      exact sInf_le_sInf (Set.image_mono
        (drrcpFeasibleSet_subset_rcpFeasibleSet_of_mem P hα (hε_nn N) hReg hN))
  refine ⟨h_le, tendsto_order.mpr ⟨fun a ha ↦ h_le.mono fun N hN ↦ ha.trans_le hN, fun b hb ↦ ?_⟩⟩
  induction b using EReal.rec with
  | bot => exact False.elim (not_lt_bot hb)
  | coe b =>
    have hb' : rcpOptimalValue X c P α F < (b : EReal) := hb
    rw [rcpOptimalValue_def, sInf_lt_iff] at hb'
    obtain ⟨_, ⟨xStar, hxStar, rfl⟩, hxStar_lt⟩ := hb'
    have hxStar_real : inner ℝ c xStar < b := EReal.coe_lt_coe_iff.mp hxStar_lt
    let δ : ℝ := (b - inner ℝ c xStar) / 2
    exact (eventually_drrcpOptimalValue_le_add c P β ε hα hReg hSlater hFS hω_unif
      xStar hxStar δ (by dsimp only [δ]; linarith)).mono fun N hN ↦
        hN.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [δ]; linarith))
  | top =>
    obtain ⟨x₀, hx₀, t₀, ht₀⟩ := slater_exists_rcpConstraintFn_lt_zero P hα hReg hSlater
    let η : ℝ := -(rcpConstraintFn P α F x₀ t₀)
    filter_upwards [hω_unif (Iio_mem_nhds (neg_pos.mpr ht₀))] with N hN_lt
    have hdiff_le : |drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x₀ t₀ -
        rcpConstraintFn P α F x₀ t₀| < η :=
      (le_csSup
        (bddAbove_abs_drrcpConstraintFn_sub P N (samplePrefix N ω) (hε_nn N) α hReg'.2.2.2)
        ⟨(x₀, t₀), ⟨hx₀, trivial⟩, rfl⟩).trans_lt hN_lt
    have hN_le_zero : drrcpConstraintFn N (samplePrefix N ω) (ε N) α F x₀ t₀ ≤ 0 := by
      have h1 := (abs_le.mp hdiff_le.le).2; dsimp only [η] at h1; linarith
    have hx₀_feas : x₀ ∈ drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F :=
      (mem_drrcpFeasibleSet_iff_exists_epigraph N (samplePrefix N ω) hα (hε_nn N)
        hReg'.1 hReg'.2.2.1).mpr ⟨t₀, mem_drrcpEpigraphFeasibleSet_iff.mpr ⟨hx₀, hN_le_zero⟩⟩
    rw [drrcpOptimalValue_def]
    exact lt_of_le_of_lt (sInf_le (Set.mem_image_of_mem _ hx₀_feas)) (EReal.coe_lt_top _)

private lemma ae_clusterPt_drrcpOptimizers {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n))
    (hX_closed : IsClosed X) (P : TauCeti.WassersteinSpace 1 Ξ) (β ε : ℕ+ → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
        (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
        ∀ xBar : EuclideanSpace ℝ (Fin n), MapClusterPt xBar atTop xSeq →
          xBar ∈ rcpOptimizers X c P α F := by
  have hReg' := isRegularDRRCP_iff.mp hReg
  have hε_nn : ∀ N : ℕ+, 0 ≤ ε N := fun N ↦ ((isFiniteSampleGuarantee_iff.mp hFS).2.1 N).le
  have hclosed_rcp := isClosed_rcpFeasibleSet hX_closed P hα hReg
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hFS,
    ae_tendsto_sup_abs_drrcpConstraintFn_sub α hReg'.2.2.2 hFS] with ω hω_mem hω_unif
  intro xSeq hxSeq xBar hxBar
  have hxSeq_rcp : ∀ᶠ N : ℕ+ in atTop, xSeq N ∈ rcpFeasibleSet X P α F := by
    filter_upwards [hxSeq, hω_mem] with N hxN hmemN
    exact drrcpFeasibleSet_subset_rcpFeasibleSet_of_mem P hα (hε_nn N) hReg hmemN
      (mem_drrcpOptimizers_iff.mp hxN).1
  have hxBar_feas : xBar ∈ rcpFeasibleSet X P α F := by
    rw [← hclosed_rcp.closure_eq, Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨N, hN_ball, hN_rcp⟩ := ((mapClusterPt_iff_frequently.mp hxBar _
      (Metric.ball_mem_nhds xBar hδ)).and_eventually hxSeq_rcp).exists
    rw [Metric.mem_ball, dist_comm] at hN_ball
    exact ⟨xSeq N, hN_rcp, hN_ball⟩
  rw [mem_rcpOptimizers_iff]
  refine ⟨hxBar_feas, fun y hy ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  have hev_le : ∀ᶠ N : ℕ+ in atTop, inner ℝ c (xSeq N) ≤ inner ℝ c y + δ / 2 := by
    have hval := eventually_drrcpOptimalValue_le_add c P β ε hα hReg hSlater hFS hω_unif y hy
      (δ / 2) (half_pos hδ)
    filter_upwards [hxSeq, hval] with N hxN hvalN
    rw [drrcpOptimalValue_eq_coe_of_mem_drrcpOptimizers hxN, EReal.coe_le_coe_iff] at hvalN
    exact hvalN
  have hpre : (fun x ↦ inner ℝ c x) ⁻¹' Metric.ball (inner ℝ c xBar) (δ / 2) ∈ 𝓝 xBar :=
    (continuous_const.inner continuous_id).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hδ))
  obtain ⟨N, hN_ball, hN_le⟩ :=
    ((mapClusterPt_iff_frequently.mp hxBar _ hpre).and_eventually hev_le).exists
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hN_ball
  linarith [(abs_lt.mp hN_ball).1]

end ConsistencyHelpers

section ConsistencyTheorems

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}

/-- **Repaired asymptotic consistency of the DRRCP**: under closed `X`, `α ∈ Set.Ioo 0 1`,
`IsRegularDRRCP X F`, `IsFiniteSampleGuarantee P β ε`, and Slater's strict CVaR feasibility
condition `∃ x₀ ∈ X, tailCVaR P α (F (x₀, ·)) < 0`, with `P^⊗∞`-probability `1`:
(i) `rcpOptimalValue ≤ drrcpOptimalValue` eventually,
(ii) `drrcpOptimalValue → rcpOptimalValue` in `EReal`, and
(iii) every cluster point of any sequence of DRRCP optimizers belongs to `rcpOptimizers`. -/
theorem asymptotic_consistency_drrcp {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) (hX_closed : IsClosed X)
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ |
        (∀ᶠ N : ℕ+ in atTop,
          rcpOptimalValue X c P α F ≤
            drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValue X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop,
            xSeq N ∈ drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
          ∀ xBar : EuclideanSpace ℝ (Fin n),
            MapClusterPt xBar atTop xSeq → xBar ∈ rcpOptimizers X c P α F} = 1 := by
  refine prob_eq_one_of_ae ?_
  filter_upwards [ae_drrcpOptimalValue_consistency c P β ε hα hReg hSlater hFS,
    ae_clusterPt_drrcpOptimizers c hX_closed P β ε hα hReg hSlater hFS] with ω hval hopt
  exact ⟨hval.1, hval.2, hopt⟩

private lemma ae_asymptotic_consistency_drrcp_real {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) (hOpt : (rcpOptimizers X c P α F).Nonempty) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      (∀ᶠ N : ℕ+ in atTop,
        (drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
          rcpOptimalValueReal X c P α F ≤
            drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
      Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
        atTop (𝓝 (rcpOptimalValueReal X c P α F)) := by
  obtain ⟨xStar, hxStar⟩ := hOpt
  have hxStar_mem := mem_rcpOptimizers_iff.mp hxStar
  have hrcp_val : rcpOptimalValue X c P α F = ((rcpOptimalValueReal X c P α F : ℝ) : EReal) := by
    rw [rcpOptimalValue_eq_coe_of_mem_rcpOptimizers hxStar,
      rcpOptimalValueReal_eq_of_mem_rcpOptimizers hxStar]
  have hrcp_bdd : BddBelow ((fun x ↦ inner ℝ c x) '' rcpFeasibleSet X P α F) :=
    ⟨inner ℝ c xStar, by rintro _ ⟨y, hy, rfl⟩; exact hxStar_mem.2 y hy⟩
  have hε_nn : ∀ N : ℕ+, 0 ≤ ε N := fun N ↦ ((isFiniteSampleGuarantee_iff.mp hFS).2.1 N).le
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hFS,
    ae_drrcpOptimalValue_consistency c P β ε hα hReg hSlater hFS] with ω hω_mem hval
  have hev_ne : ∀ᶠ N : ℕ+ in atTop,
      (drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty := by
    have hlt : ∀ᶠ N : ℕ+ in atTop,
        drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F < ⊤ :=
      hval.2 (Iio_mem_nhds (by rw [hrcp_val]; exact EReal.coe_lt_top _))
    refine hlt.mono fun N hltN ↦ ?_
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [drrcpOptimalValue_def, h_empty, Set.image_empty, sInf_empty] at hltN
    exact (not_lt_of_ge le_top) hltN
  have hev_eq : ∀ᶠ N : ℕ+ in atTop,
      ((drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F : ℝ) : EReal) =
        drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F := by
    filter_upwards [hω_mem, hev_ne] with N hN_mem hN_ne
    exact (drrcpOptimalValue_eq_coe_drrcpOptimalValueReal hN_ne (hrcp_bdd.mono (Set.image_mono
      (drrcpFeasibleSet_subset_rcpFeasibleSet_of_mem P hα (hε_nn N) hReg hN_mem)))).symm
  refine ⟨by filter_upwards [hev_ne, hev_eq, hval.1] with N hne heq hle; exact ⟨hne,
    EReal.coe_le_coe_iff.mp (by rw [← hrcp_val, heq]; exact hle)⟩, ?_⟩
  have hlim_coe : Tendsto (fun N : ℕ+ ↦
      ((drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F : ℝ) : EReal))
      atTop (𝓝 ((rcpOptimalValueReal X c P α F : ℝ) : EReal)) :=
    (hrcp_val ▸ hval.2).congr' (hev_eq.mono fun N hN ↦ hN.symm)
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hmem : Set.Ioo ((rcpOptimalValueReal X c P α F - δ : ℝ) : EReal)
      ((rcpOptimalValueReal X c P α F + δ : ℝ) : EReal) ∈
      𝓝 ((rcpOptimalValueReal X c P α F : ℝ) : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
      (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_coe hmem)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_mem := hN₀ N hN
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [EReal.coe_lt_coe_iff.mp hN_mem.2],
    by linarith [EReal.coe_lt_coe_iff.mp hN_mem.1]⟩

/-- **Real-valued asymptotic consistency of the DRRCP**: under `α ∈ Set.Ioo 0 1`,
`IsRegularDRRCP X F`, Slater's strict CVaR feasibility condition, `IsFiniteSampleGuarantee P β ε`,
and nonempty `rcpOptimizers X c P α F`, with `P^⊗∞`-probability `1`, the DRRCP feasible set is
eventually nonempty, `rcpOptimalValueReal ≤ drrcpOptimalValueReal` eventually, and
`drrcpOptimalValueReal → rcpOptimalValueReal` in `ℝ`. -/
theorem asymptotic_consistency_drrcp_real {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n))
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε)
    (hOpt : (rcpOptimizers X c P α F).Nonempty) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ |
        (∀ᶠ N : ℕ+ in atTop,
          (drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
            rcpOptimalValueReal X c P α F ≤
              drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValueReal X c P α F))} = 1 :=
  prob_eq_one_of_ae (ae_asymptotic_consistency_drrcp_real c hα hReg hSlater hFS hOpt)

/-- **Compact-localization consistency of DRRCP optimizers**: under the hypotheses of
`asymptotic_consistency_drrcp`, for any compact `Y` (`IsCompact Y`), with `P^⊗∞`-probability `1`,
every sequence of DRRCP optimizers eventually lying in `Y` admits a convergent subsequence whose
limit belongs to `rcpOptimizers X c P α F ∩ Y`. -/
theorem asymptotic_consistency_drrcp_compact {X Y : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) (hX_closed : IsClosed X) (hY_comp : IsCompact Y)
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
        (∀ᶠ N : ℕ+ in atTop,
          xSeq N ∈ drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
        (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ Y) →
        ∃ xBar ∈ rcpOptimizers X c P α F ∩ Y,
          ∃ sub : ℕ → ℕ+, StrictMono sub ∧
            Tendsto (fun k : ℕ ↦ xSeq (sub k)) atTop (𝓝 xBar)} = 1 := by
  refine prob_eq_one_of_ae ?_
  filter_upwards [ae_clusterPt_drrcpOptimizers c hX_closed P β ε hα hReg hSlater hFS] with ω hω
  intro xSeq hxSeq hxY
  obtain ⟨K, hK⟩ := eventually_atTop.mp hxY
  obtain ⟨xBar, hxBar_Y, idx, hidx_mono, hidx_lim⟩ := hY_comp.tendsto_subseq (fun k : ℕ ↦
    hK ⟨k + (K : ℕ), Nat.add_pos_right k K.pos⟩ (Nat.le_add_left (K : ℕ) k))
  let sub : ℕ → ℕ+ := fun k ↦ ⟨idx k + (K : ℕ), Nat.add_pos_right (idx k) K.pos⟩
  have hsub_tendsto : Tendsto sub atTop atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hidx_mono.tendsto_atTop (eventually_ge_atTop (M : ℕ)))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    change (M : ℕ) ≤ idx k + (K : ℕ)
    exact (hk₀ k hk).trans (Nat.le_add_right _ _)
  have hcl : MapClusterPt xBar atTop xSeq := mapClusterPt_iff_frequently.mpr fun s hs ↦ by
    rw [Filter.frequently_atTop]; intro N₀
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub_tendsto (eventually_ge_atTop N₀))
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hidx_lim hs)
    exact ⟨sub (max k₀ k₁), hk₀ _ (le_max_left _ _), hk₁ _ (le_max_right _ _)⟩
  exact ⟨xBar, ⟨hω xSeq hxSeq xBar hcl, hxBar_Y⟩, sub,
    fun a b hab ↦ Subtype.mk_lt_mk.mpr (Nat.add_lt_add_right (hidx_mono hab) (K : ℕ)), hidx_lim⟩

/-- Distribution-free sufficient condition for Slater's hypothesis: replacing strict CVaR
feasibility with `∃ x₀ ∈ X, ∀ ξ : Ξ, F (x₀, ξ) < 0` yields asymptotic consistency without
knowledge of `P`. -/
theorem asymptotic_consistency_drrcp_of_forall_lt_zero {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) (hX_closed : IsClosed X)
    {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hReg : IsRegularDRRCP X F)
    (hStrict : ∃ x₀ ∈ X, ∀ ξ : Ξ, F (x₀, ξ) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ |
        (∀ᶠ N : ℕ+ in atTop,
          rcpOptimalValue X c P α F ≤
            drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValue X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop,
            xSeq N ∈ drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
          ∀ xBar : EuclideanSpace ℝ (Fin n),
            MapClusterPt xBar atTop xSeq → xBar ∈ rcpOptimizers X c P α F} = 1 := by
  obtain ⟨x₀, hx₀, hlt⟩ := hStrict
  exact asymptotic_consistency_drrcp c hX_closed hα hReg ⟨x₀, hx₀,
    tailCVaR_lt_zero_of_forall_lt_zero _ hα
      (integrable_of_isRegularDRRCP P hReg hx₀) hlt⟩ hFS

/-- Concrete closed Euclidean subset specialization of `asymptotic_consistency_drrcp` for any
closed `Ξsub : Set (EuclideanSpace ℝ (Fin m))` with the subspace Euclidean metric. -/
theorem asymptotic_consistency_drrcp_closedSubspace {m : ℕ}
    {Ξsub : Set (EuclideanSpace ℝ (Fin m))} (hΞ_closed : IsClosed Ξsub)
    {X : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n)) (hX_closed : IsClosed X)
    {P : TauCeti.WassersteinSpace 1 ↥Ξsub} {β ε : ℕ+ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × ↥Ξsub → ℝ} (hReg : IsRegularDRRCP X F)
    (hSlater : ∃ x₀ ∈ X,
      tailCVaR (P : ProbabilityMeasure ↥Ξsub) α (fun ξ ↦ F (x₀, ξ)) < 0)
    (hFS : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure ↥Ξsub) : Measure ↥Ξsub))
      {ω : ℕ → ↥Ξsub |
        (∀ᶠ N : ℕ+ in atTop,
          rcpOptimalValue X c P α F ≤
            drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValue X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop,
            xSeq N ∈ drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
          ∀ xBar : EuclideanSpace ℝ (Fin n),
            MapClusterPt xBar atTop xSeq → xBar ∈ rcpOptimizers X c P α F} = 1 := by
  have _ : CompleteSpace ↥Ξsub := hΞ_closed.completeSpace_coe
  exact asymptotic_consistency_drrcp c hX_closed hα hReg hSlater hFS

end ConsistencyTheorems

end Papers.arxiv_2012_08850
