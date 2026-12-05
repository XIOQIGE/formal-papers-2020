module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen,
   "Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative
   Model", arXiv:2005.12900 (v8), https://arxiv.org/abs/2005.12900. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12900.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2005_12900.GapSeparation
import Papers.arxiv_2005_12900.TieBreaking

/-!
# Perturbed Model-Based Planning Sample Complexity and Exact Policy Recovery

Formalization under standard Lean axioms of the main perturbed model-based planning guarantees
(Theorem 1), exponent generalization (Remark 1), sub-horizon logarithmic corollary, proof-step
counterexamples, and concrete non-vacuity witness from Li, Wei, Chi, and Chen
(`arXiv:2005.12900v8`):

- `uniformMeasure_Ioo_eq_one`, `pertBox`, `measurableSet_pertBox`,
  `perturbedRewardMeasure_box_compl_eq_zero`, `jointMeasure_real_le_of_forall_pert_slice_le`:
  support of `perturbedRewardMeasure` on `(0, ξ)^{S × A}` and Fubini perturbation-slice bound.
- `thm_sample_compl_main_alpha`: perturbed empirical planning guarantee (`≥ 1 - δ`) for general
  perturbation exponent `α ≥ 1` on `0 < ε ≤ 1 / (1 - γ)`, bounding state-value and Q-value
  suboptimality and proving exact policy recovery by empirical QVI and policy iteration.
- `thm_sample_compl_main`: specialization to `α = 5` with natural fifth powers
  `|S| ^ 5 * |A| ^ 5` (Theorem 1).
- `thm_sample_compl_main_subhorizon`: corollary with logarithmic factor
  `log(|S| |A| / ((1 - γ) ε δ))` across `0 < ε ≤ 1 / √(1 - γ)`.
- `counterexample_planning_log_step` and `counterexample_qvi_iteration_step`: counterexamples on
  `S = Fin 2, A = Fin 2` at `ε = 1 / (2 (1 - γ))` showing why the `1 / (1 - γ)^2` factor inside
  the logarithm is needed across `0 < ε ≤ 1 / (1 - γ)`.
- `exists_nontrivial_planning_witness`: concrete two-state, two-action stochastic MDP witness
  instantiating `thm_sample_compl_main` with `0 < 1 - δ`.

## Source correspondence

`main-results.tex:84-113` (Theorem 1, Remark 1) and `analysis_planning.tex:283-396` in
`arXiv:2005.12900v8`.

## Formalization notes

In `arXiv:2005.12900v8`, `analysis_planning.tex:344-352` and `analysis_planning.tex:373-396`
substitute `ξ = c₁ (1 - γ) ε / (|S|^5 |A|^5)` into `log(96 |S|^2 |A|^3 / (ξ (1 - γ)^4 δ^2))` and
`ξ δ (1 - γ) / (8 |S| |A|^2)` while writing `log(|S| |A| / ((1 - γ) ε δ))` in the final bounds.
When `ε = Θ(1 / (1 - γ))`, `(1 - γ) ε` is constant while `1 / (1 - γ)^5` inside the logarithm
grows (`counterexample_planning_log_step`, `counterexample_qvi_iteration_step`). Using
`log(|S| |A| / ((1 - γ)^2 ε δ))` repairs both bounds across `0 < ε ≤ 1 / (1 - γ)`, while
`thm_sample_compl_main_subhorizon` establishes `log(|S| |A| / ((1 - γ) ε δ))` on
`0 < ε ≤ 1 / √(1 - γ)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section PerturbationAndSlice

/-- The uniform probability measure `TauCeti.Probability.uniformMeasure 0 ξ` (`ξ > 0`) assigns mass
`1` to the open interval `Set.Ioo 0 ξ`. -/
lemma uniformMeasure_Ioo_eq_one {ξ : ℝ} (hξ : 0 < ξ) :
    TauCeti.Probability.uniformMeasure 0 ξ (Set.Ioo 0 ξ) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hξ).ne' ENNReal.ofReal_ne_top

/-- Open hypercube `{ζ : PertSample S A | ∀ p, 0 < ζ p ∧ ζ p < ξ}` supporting uniform reward
perturbations. -/
def pertBox (S A : Type*) (ξ : ℝ) : Set (PertSample S A) :=
  {ζ : PertSample S A | ∀ p : S × A, 0 < ζ p ∧ ζ p < ξ}

/-- Measurability of the open perturbation hypercube `pertBox S A ξ`. -/
lemma measurableSet_pertBox (S A : Type*) [Finite S] [Finite A] (ξ : ℝ) :
    MeasurableSet (pertBox S A ξ) := by
  have heq : pertBox S A ξ = Set.univ.pi fun (_ : S × A) ↦ Set.Ioo 0 ξ := by
    ext ζ; simp [pertBox, Set.mem_pi, Set.mem_Ioo]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The product uniform perturbation measure `perturbedRewardMeasure S A ξ` (`ξ > 0`) assigns zero
measure to the complement of `pertBox S A ξ`. -/
lemma perturbedRewardMeasure_box_compl_eq_zero (S A : Type*) [Fintype S] [Fintype A]
    {ξ : ℝ} (hξ : 0 < ξ) :
    perturbedRewardMeasure S A ξ (pertBox S A ξ)ᶜ = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  have _ : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  have heq : pertBox S A ξ = Set.univ.pi fun (_ : S × A) ↦ Set.Ioo 0 ξ := by
    ext ζ; simp [pertBox, Set.mem_pi, Set.mem_Ioo]
  have hbox : perturbedRewardMeasure S A ξ (pertBox S A ξ) = 1 := by
    change (Measure.pi fun (_ : S × A) ↦ TauCeti.Probability.uniformMeasure 0 ξ) (pertBox S A ξ) = 1
    rw [heq, Measure.pi_pi]
    simp [uniformMeasure_Ioo_eq_one hξ]
  rw [measure_compl (measurableSet_pertBox S A ξ) (measure_ne_top _ _), measure_univ, hbox,
    tsub_self]

/-- Fubini perturbation-slice bound for `jointMeasure`: if a measurable joint event `E` has
`genModelMeasure`-slice probability at most `c` (`0 ≤ c`) at every fixed perturbation vector `ζ`,
then `(jointMeasure kernel N ξ).real E ≤ c`. -/
lemma jointMeasure_real_le_of_forall_pert_slice_le {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) (ξ : ℝ)
    {E : Set (GenSample S A N × PertSample S A)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ζ : PertSample S A, (genModelMeasure kernel N).real {ω | (ω, ζ) ∈ E} ≤ c) :
    (jointMeasure kernel N ξ).real E ≤ c := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have hprob_case : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) →
      (jointMeasure kernel N ξ).real E ≤ c := fun _ ↦ by
    let E' : Set (PertSample S A × GenSample S A N) := Prod.swap ⁻¹' E
    have hE' : MeasurableSet E' := hE.preimage measurable_swap
    have hswap : ((perturbedRewardMeasure S A ξ).prod (genModelMeasure kernel N)) E' =
        jointMeasure kernel N ξ E := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hE']; rfl
    rw [measureReal_def, ← hswap, ← measureReal_def]
    exact measureReal_prod_le_of_forall_slice_le (perturbedRewardMeasure S A ξ)
      (genModelMeasure kernel N) hE' hc fun ζ ↦ hslice ζ
  rcases lt_or_ge 0 ξ with hξ | hξ
  · exact hprob_case (isProbabilityMeasure_perturbedRewardMeasure S A hξ)
  · have hunif0 : TauCeti.Probability.uniformMeasure 0 ξ = 0 :=
      TauCeti.Probability.uniformMeasure_eq_zero_of_le hξ
    have _ : SigmaFinite (TauCeti.Probability.uniformMeasure 0 ξ) := by
      rw [hunif0]; infer_instance
    by_cases hSA : IsEmpty (S × A)
    · refine hprob_case ⟨?_⟩
      change (Measure.pi fun (_ : S × A) ↦ TauCeti.Probability.uniformMeasure 0 ξ) Set.univ = 1
      rw [Measure.pi_univ]; simp
    · rcases not_isEmpty_iff.mp hSA with ⟨p₀⟩
      have hpert0 : perturbedRewardMeasure S A ξ = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        change (Measure.pi fun (_ : S × A) ↦ TauCeti.Probability.uniformMeasure 0 ξ) Set.univ = 0
        rw [Measure.pi_univ]; exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hunif0])
      have hjoint0 : jointMeasure kernel N ξ = 0 := by
        change (genModelMeasure kernel N).prod (perturbedRewardMeasure S A ξ) = 0
        rw [hpert0, Measure.prod_zero]
      rw [hjoint0]; simpa using hc

private lemma jointMeasure_box_compl_real_eq_zero {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (jointMeasure kernel N ξ).real (Set.univ ×ˢ pertBox S A ξ :
      Set (GenSample S A N × PertSample S A))ᶜ = 0 := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have _ : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  have hcompl_eq : (Set.univ ×ˢ pertBox S A ξ : Set (GenSample S A N × PertSample S A))ᶜ =
      Set.univ ×ˢ (pertBox S A ξ)ᶜ := by ext ⟨ω_s, ζ⟩; simp
  rw [hcompl_eq, measureReal_def]
  change (((genModelMeasure kernel N).prod (perturbedRewardMeasure S A ξ))
    (Set.univ ×ˢ (pertBox S A ξ)ᶜ)).toReal = 0
  rw [Measure.prod_prod, perturbedRewardMeasure_box_compl_eq_zero S A hξ, mul_zero,
    ENNReal.toReal_zero]

end PerturbationAndSlice

section PerturbedContinuityAndMeasurability

private lemma abs_perturbedReward_sub_le {S A : Type*} [Fintype S] [Fintype A]
    (r : S × A → ℝ) (ζ₁ ζ₂ : PertSample S A) (q : S × A) :
    |perturbedReward r ζ₁ q - perturbedReward r ζ₂ q| ≤ dist ζ₁ ζ₂ := by
  change |(r q + ζ₁ q) - (r q + ζ₂ q)| ≤ dist ζ₁ ζ₂
  rw [show (r q + ζ₁ q) - (r q + ζ₂ q) = ζ₁ q - ζ₂ q by ring, ← Real.dist_eq]
  exact dist_le_pi_dist ζ₁ ζ₂ q

private lemma continuous_of_perturbed_bound {S A : Type*} [Finite S] [Finite A]
    {r : S × A → ℝ} {γ : ℝ} (hγ1 : γ < 1) {f : (S × A → ℝ) → ℝ}
    (hbound : ∀ r₁ r₂ : S × A → ℝ, ∀ M : ℝ, 0 ≤ M →
      (∀ q, |r₁ q - r₂ q| ≤ M) → |f r₁ - f r₂| ≤ M / (1 - γ)) :
    Continuous (fun ζ : PertSample S A ↦ f (perturbedReward r ζ)) := by
  cases nonempty_fintype S; cases nonempty_fintype A
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  exact (LipschitzWith.of_dist_le_mul (K := ⟨(1 - γ)⁻¹, by positivity⟩) fun ζ₁ ζ₂ ↦ by
    have h := hbound _ _ _ dist_nonneg (abs_perturbedReward_sub_le r ζ₁ ζ₂)
    rw [Real.dist_eq]; change |f _ - f _| ≤ (1 - γ)⁻¹ * dist ζ₁ ζ₂
    simpa [div_eq_mul_inv, mul_comm] using h).continuous

private lemma measurableSet_strict_sep_slice {S A : Type*} [Fintype S] [Finite A]
    [Nonempty A] (kernel : S × A → PMF S) (r : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω_gap : ℝ) (π : S → A) :
    MeasurableSet {ζ : PertSample S A | ∀ s : S, ∀ a : A, a ≠ π s →
      ω_gap < optQFn kernel (perturbedReward r ζ) γ (s, π s) -
        optQFn kernel (perturbedReward r ζ) γ (s, a)} := by
  have heq : {ζ : PertSample S A | ∀ s : S, ∀ a : A, a ≠ π s →
        ω_gap < optQFn kernel (perturbedReward r ζ) γ (s, π s) -
          optQFn kernel (perturbedReward r ζ) γ (s, a)} =
      ⋂ s : S, ⋂ a : A, ⋂ (_ : a ≠ π s), {ζ : PertSample S A |
        ω_gap < optQFn kernel (perturbedReward r ζ) γ (s, π s) -
          optQFn kernel (perturbedReward r ζ) γ (s, a)} := by ext ζ; simp
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hc1 := continuous_of_perturbed_bound (r := r) hγ1 fun r₁ r₂ M hM hr ↦
    abs_optQFn_sub_le kernel r₁ r₂ hγ0 hγ1 hM hr (s, π s)
  have hc2 := continuous_of_perturbed_bound (r := r) hγ1 fun r₁ r₂ M hM hr ↦
    abs_optQFn_sub_le kernel r₁ r₂ hγ0 hγ1 hM hr (s, a)
  exact (isOpen_Ioi.preimage (hc1.sub hc2)).measurableSet

private lemma measurableSet_value_fail_slice {S A : Type*} [Fintype S] [Finite A]
    [Nonempty A] [DecidableEq S] (kernel : S × A → PMF S) (r : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (bound : ℝ) (π : S → A) :
    MeasurableSet {ζ : PertSample S A |
      ¬ ∀ s : S, optValueFn kernel (perturbedReward r ζ) γ s -
        valueFn kernel (perturbedReward r ζ) γ π s ≤ bound} := by
  have heq : {ζ : PertSample S A |
        ¬ ∀ s : S, optValueFn kernel (perturbedReward r ζ) γ s -
          valueFn kernel (perturbedReward r ζ) γ π s ≤ bound} =
      ⋃ s : S, {ζ : PertSample S A |
        bound < optValueFn kernel (perturbedReward r ζ) γ s -
          valueFn kernel (perturbedReward r ζ) γ π s} := by
    ext ζ; simp only [Set.mem_iUnion]
    exact ⟨fun h ↦ by push Not at h; exact h, fun ⟨s, hs⟩ hall ↦ not_le_of_gt hs (hall s)⟩
  rw [heq]
  refine MeasurableSet.iUnion fun s ↦ ?_
  have hc1 := continuous_of_perturbed_bound (r := r) hγ1 fun r₁ r₂ M hM hr ↦
    abs_optValueFn_sub_le kernel r₁ r₂ hγ0 hγ1 hM hr s
  have hc2 := continuous_of_perturbed_bound (r := r) hγ1 fun r₁ r₂ M hM hr ↦
    abs_valueFn_sub_reward_le kernel r₁ r₂ hγ0 hγ1 hM hr π s
  exact (isOpen_Ioi.preimage (hc1.sub hc2)).measurableSet

end PerturbedContinuityAndMeasurability

section ParameterAndDeterministicBounds

private lemma planning_W_and_omega_bounds {α sCard aCard γ δ ε : ℝ}
    (hα : 1 ≤ α) (hs : 1 ≤ sCard) (ha : 2 ≤ aCard)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε_max : ε ≤ 1 / (1 - γ)) :
    let W := sCard * aCard / ((1 - γ) ^ 2 * ε * δ)
    let ξ := (1 / 3) * (1 - γ) * ε / (sCard ^ α * aCard ^ α)
    let δ' := δ / 3
    let ω_gap := ξ * δ' * (1 - γ) / (3 * sCard * aCard ^ 2)
    2 < W ∧ 1 / 2 < Real.log W ∧ 1 / (1 - γ) ≤ W ∧ sCard * aCard ≤ W ∧ 1 / δ ≤ W ∧
    0 < ξ ∧ ξ ≤ 1 / 3 ∧ 2 * ξ / (1 - γ) ≤ ε / 3 ∧
    0 < ω_gap ∧ ω_gap < 1 ∧ 1 / ω_gap ≤ W ^ (α + 8) := by
  intro W ξ δ' ω_gap
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have h1γε_le : (1 - γ) * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hε_max h1γ.le
    rwa [mul_one_div_cancel h1γ.ne'] at h
  have hSA_ge2 : 2 ≤ sCard * aCard := by nlinarith
  have hden_pos : 0 < (1 - γ) ^ 2 * ε * δ := by positivity
  have hden_lt1 : (1 - γ) ^ 2 * ε * δ < 1 := by
    have h1 : (1 - γ) * ((1 - γ) * ε) < 1 :=
      (by nlinarith : (1 - γ) * ((1 - γ) * ε) ≤ 1 - γ).trans_lt h1γ_lt
    nlinarith [mul_lt_mul'' h1 hδ1 (by positivity) hδ0.le]
  have hW_gt2 : 2 < W := (lt_div_iff₀ hden_pos).mpr (by nlinarith)
  have hW_pos : 0 < W := by linarith
  have hlogW_half : 1 / 2 < Real.log W :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans
      (Real.log_lt_log two_pos hW_gt2)
  have hinv1γ_le_W : 1 / (1 - γ) ≤ W :=
    (one_div_le_one_div_of_le hden_pos
      (by nlinarith [show ((1 - γ) * ε) * δ ≤ 1 by nlinarith])).trans
      (div_le_div_of_nonneg_right (by linarith : 1 ≤ sCard * aCard) hden_pos.le)
  have hSA_le_W : sCard * aCard ≤ W :=
    (le_div_iff₀ hden_pos).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hden_lt1.le (by positivity : 0 ≤ sCard * aCard)])
  have hinvδ_le_W : 1 / δ ≤ W :=
    (one_div_le_one_div_of_le hden_pos
      (by nlinarith [show (1 - γ) * ((1 - γ) * ε) ≤ 1 by nlinarith])).trans
      (div_le_div_of_nonneg_right (by linarith : 1 ≤ sCard * aCard) hden_pos.le)
  have hs_rpow : 1 ≤ sCard ^ α := Real.one_le_rpow hs (by linarith)
  have ha_rpow : 2 ≤ aCard ^ α := ((Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα)).trans
      (Real.rpow_le_rpow (by norm_num) ha (by linarith))
  have hSA_rpow_ge2 : 2 ≤ sCard ^ α * aCard ^ α := by nlinarith
  have hξ_pos : 0 < ξ := by
    have hs_rpow_pos : 0 < sCard ^ α := Real.rpow_pos_of_pos (by positivity) α
    have ha_rpow_pos : 0 < aCard ^ α := Real.rpow_pos_of_pos (by positivity) α
    dsimp only [ξ]; positivity
  have hξ_le : ξ ≤ 1 / 3 := by dsimp only [ξ]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2ξ_le : 2 * ξ / (1 - γ) ≤ ε / 3 := by
    have heq : 2 * ξ / (1 - γ) = (2 * ε / 3) / (sCard ^ α * aCard ^ α) := by
      dsimp only [ξ]
      field_simp [h1γ.ne', (show sCard ^ α ≠ 0 by positivity), (show aCard ^ α ≠ 0 by positivity)]
    rw [heq, div_le_iff₀ (by positivity)]; nlinarith
  have hω_pos : 0 < ω_gap := by dsimp only [ω_gap, δ']; positivity
  have hω_lt1 : ω_gap < 1 := by
    dsimp only [ω_gap, δ']; rw [div_lt_one (by positivity)]
    have h1 : ξ * (δ / 3) ≤ 1 / 9 := by nlinarith
    have h2 : (ξ * (δ / 3)) * (1 - γ) < 1 := by nlinarith
    linarith [show (1 : ℝ) ≤ 3 * sCard * aCard ^ 2 by nlinarith]
  have hinvω_le : 1 / ω_gap ≤ W ^ (α + 8) := by
    have hs_pos : 0 < sCard := by positivity
    have ha_pos : 0 < aCard := by positivity
    have hinv_eq : 1 / ω_gap = 27 * (sCard * aCard) ^ α * aCard * W := by
      dsimp only [ω_gap, ξ, δ', W]
      rw [← Real.mul_rpow hs_pos.le ha_pos.le]
      have hpow_ne : (sCard * aCard) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
      field_simp [h1γ.ne', hε0.ne', hδ0.ne', hs_pos.ne', ha_pos.ne', hpow_ne]; ring
    have h27 : (27 : ℝ) ≤ W ^ (6 : ℕ) := (by norm_num : (27 : ℝ) ≤ 2 ^ 6).trans (by gcongr)
    have hSA_α : (sCard * aCard) ^ α ≤ W ^ α :=
      Real.rpow_le_rpow (by positivity) hSA_le_W (by linarith)
    have ha_le_W : aCard ≤ W := (by nlinarith : aCard ≤ sCard * aCard).trans hSA_le_W
    calc
      1 / ω_gap = 27 * (sCard * aCard) ^ α * aCard * W := hinv_eq
      _ ≤ W ^ (6 : ℕ) * W ^ α * W * W := by gcongr
      _ = W ^ (6 : ℝ) * W ^ α * W ^ (1 : ℝ) * W ^ (1 : ℝ) := by
            rw [← Real.rpow_natCast W 6, Real.rpow_one]; norm_num
      _ = W ^ (α + 8) := by
            rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]
            congr 1; ring
  exact ⟨hW_gt2, hlogW_half, hinv1γ_le_W, hSA_le_W, hinvδ_le_W,
    hξ_pos, hξ_le, h2ξ_le, hω_pos, hω_lt1, hinvω_le⟩

private lemma planning_N_and_B_bounds {α sCard aCard γ δ ε ω_gap W N_real : ℝ}
    (hα : 1 ≤ α) (hγ1 : γ < 1) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε_max : ε ≤ 1 / (1 - γ)) (hN_pos : 0 < N_real)
    (hW_gt2 : 2 < W) (hinv1γ_le_W : 1 / (1 - γ) ≤ W)
    (hSA_le_W : sCard * aCard ≤ W) (hinvδ_le_W : 1 / δ ≤ W)
    (hSA_pos : 0 < sCard * aCard) (hω_pos : 0 < ω_gap) (hinvω_le : 1 / ω_gap ≤ W ^ (α + 8))
    (hN : 3360 * (α + 13) * Real.log W / ((1 - γ) ^ 3 * ε ^ 2) ≤ N_real) :
    let δ' := δ / 3
    let B := 6 * Real.sqrt (2 * Real.log (32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ')) /
      (N_real * (1 - γ) ^ 3))
    3360 * Real.log (sCard * aCard / ((1 - γ) * δ' * ω_gap)) / (1 - γ) ≤ N_real ∧
    2 * B ≤ 2 * ε / 3 := by
  intro δ' B
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hW_pos : 0 < W := by linarith
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  have h1γε_le : (1 - γ) * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hε_max h1γ.le
    rwa [mul_one_div_cancel h1γ.ne'] at h
  have harg1_le : sCard * aCard / ((1 - γ) * δ' * ω_gap) ≤ W ^ (α + 13) := by
    have heq : sCard * aCard / ((1 - γ) * δ' * ω_gap) =
        3 * (sCard * aCard) * (1 / (1 - γ)) * (1 / δ) * (1 / ω_gap) := by
      dsimp only [δ']; field_simp [h1γ.ne', hδ0.ne', hω_pos.ne']
    have h3 : (3 : ℝ) ≤ W ^ (2 : ℕ) := (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans (by gcongr)
    calc
      sCard * aCard / ((1 - γ) * δ' * ω_gap)
        = 3 * (sCard * aCard) * (1 / (1 - γ)) * (1 / δ) * (1 / ω_gap) := heq
      _ ≤ W ^ (2 : ℕ) * W * W * W * W ^ (α + 8) := by gcongr
      _ = W ^ (5 : ℕ) * W ^ (α + 8) := by ring
      _ = W ^ (α + 13) := by
            rw [← Real.rpow_natCast W 5, ← Real.rpow_add hW_pos]; congr 1; norm_num; ring
  have hlog1_le : Real.log (sCard * aCard / ((1 - γ) * δ' * ω_gap)) ≤ (α + 13) * Real.log W :=
    (Real.log_le_log (by dsimp only [δ']; positivity) harg1_le).trans_eq
      (Real.log_rpow hW_pos (α + 13))
  have hN_gap : 3360 * Real.log (sCard * aCard / ((1 - γ) * δ' * ω_gap)) / (1 - γ) ≤ N_real := by
    have hden_le : (1 - γ) ^ 3 * ε ^ 2 ≤ 1 - γ := by
      have hsq : ((1 - γ) * ε) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1γε_le
      nlinarith [show (1 - γ) ^ 3 * ε ^ 2 = (1 - γ) * ((1 - γ) * ε) ^ 2 by ring]
    exact ((div_le_div_of_nonneg_right (by linarith) h1γ.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)).trans hN
  have harg2_le : 32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ') ≤ W ^ (α + 20) := by
    have heq : 32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ') =
        96 * (sCard * aCard) * (1 / (1 - γ)) ^ 3 * (1 / δ) * (1 / ω_gap) := by
      dsimp only [δ']; field_simp [h1γ.ne', hδ0.ne', hω_pos.ne']; ring
    have h96 : (96 : ℝ) ≤ W ^ (7 : ℕ) := (by norm_num : (96 : ℝ) ≤ 2 ^ 7).trans (by gcongr)
    calc
      32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ')
        = 96 * (sCard * aCard) * (1 / (1 - γ)) ^ 3 * (1 / δ) * (1 / ω_gap) := heq
      _ ≤ W ^ (7 : ℕ) * W * W ^ (3 : ℕ) * W * W ^ (α + 8) := by gcongr
      _ = W ^ (12 : ℕ) * W ^ (α + 8) := by ring
      _ = W ^ (α + 20) := by
            rw [← Real.rpow_natCast W 12, ← Real.rpow_add hW_pos]; congr 1; norm_num; ring
  have hlog2_le : Real.log (32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ')) ≤
      (α + 20) * Real.log W := by
    have hpos : 0 < 32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ') := by
      dsimp only [δ']; rw [mul_assoc]; positivity
    exact (Real.log_le_log hpos harg2_le).trans_eq (Real.log_rpow hW_pos (α + 20))
  have h2B_le : 2 * B ≤ 2 * ε / 3 := by
    have hsqrt_le : Real.sqrt (2 * Real.log (32 * sCard * aCard / ((1 - γ) ^ 3 * ω_gap * δ')) /
        (N_real * (1 - γ) ^ 3)) ≤ ε / 18 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hN_mul : 3360 * (α + 13) * Real.log W ≤ N_real * ((1 - γ) ^ 3 * ε ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hN
      have hcoeff : 648 * (α + 20) * Real.log W ≤ 3360 * (α + 13) * Real.log W :=
        mul_le_mul_of_nonneg_right (by linarith) hlogW_pos.le
      linarith [show (ε / 18) ^ 2 * (N_real * (1 - γ) ^ 3) =
        N_real * ((1 - γ) ^ 3 * ε ^ 2) / 324 by ring]
    dsimp only [B]; linarith
  exact ⟨hN_gap, h2B_le⟩

private lemma planning_value_and_q_from_perturbed {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r r_p : S × A → ℝ) (πhat_p : S → A)
    {γ ξ ε B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hξ_nn : 0 ≤ ξ)
    (hr_diff : ∀ p, |r_p p - r p| ≤ ξ)
    (h2ξ : 2 * ξ / (1 - γ) ≤ ε / 3) (h2B : 2 * B ≤ 2 * ε / 3)
    (hV_pert : ∀ s : S, optValueFn kernel r_p γ s - valueFn kernel r_p γ πhat_p s ≤ 2 * B) :
    (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
    (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πhat_p (s, a)) := by
  have hval : ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πhat_p s ≤ ε := by
    intro s
    let πstar := optPolicy kernel r γ
    have hopt_true : optValueFn kernel r γ s = valueFn kernel r γ πstar s :=
      congr_fun (valueFn_optPolicy_eq_optValueFn kernel r hγ0 hγ1).symm s
    have h1 :=
      (abs_le.mp (abs_valueFn_sub_reward_le kernel r_p r hγ0 hγ1 hξ_nn hr_diff πstar s)).1
    have h2 : valueFn kernel r_p γ πstar s ≤ optValueFn kernel r_p γ s :=
      valueFn_le_optValueFn kernel r_p hγ0 hγ1 πstar s
    have h3 := hV_pert s
    have h4 :=
      (abs_le.mp (abs_valueFn_sub_reward_le kernel r_p r hγ0 hγ1 hξ_nn hr_diff πhat_p s)).2
    rw [hopt_true]
    linarith [show ξ / (1 - γ) + ξ / (1 - γ) = 2 * ξ / (1 - γ) by ring]
  refine ⟨fun s ↦ by linarith [hval s], fun s a ↦ ?_⟩
  have hq_diff : optQFn kernel r γ (s, a) - qFn kernel r γ πhat_p (s, a) =
      γ * ∑ s' : S, (kernel (s, a) s').toReal *
        (optValueFn kernel r γ s' - valueFn kernel r γ πhat_p s') := by
    rw [optQFn_apply, qFn_apply kernel r hγ0 hγ1 πhat_p s a]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hsum_le :
      ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r γ s' - valueFn kernel r γ πhat_p s') ≤ ε := calc
    _ ≤ ∑ s' : S, (kernel (s, a) s').toReal * ε :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hval s') ENNReal.toReal_nonneg
    _ = (∑ s' : S, (kernel (s, a) s').toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [sum_pmf_toReal, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum_le hγ0]

private lemma planning_qvi_pi_recovery {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernelHat : S × A → PMF S) (r_p : S × A → ℝ)
    {α γ W ω_gap : ℝ} (hα : 1 ≤ α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hW_gt2 : 2 < W) (hlogW_half : 1 / 2 < Real.log W) (hinv1γ_le_W : 1 / (1 - γ) ≤ W)
    (hω_pos : 0 < ω_gap) (hinvω_le : 1 / ω_gap ≤ W ^ (α + 8))
    (hr_abs : ∀ p, |r_p p| ≤ 4 / 3)
    (hsep : separationEvent kernelHat r_p γ ω_gap)
    {k : ℕ} (hk : (α + 14) / (1 - γ) * Real.log W ≤ (k : ℝ)) :
    greedyQPolicy (qValueIter kernelHat r_p γ k) = optPolicy kernelHat r_p γ ∧
    policyIter kernelHat r_p γ k = optPolicy kernelHat r_p γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hW_pos : 0 < W := by linarith
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((mul_pos (div_pos (by linarith) h1γ) (by linarith)).trans_le hk))
  have hγ_pow_le : γ ^ k ≤ 1 / W ^ (α + 14) := by
    have hγ_exp : γ ≤ Real.exp (-(1 - γ)) := by linarith [Real.add_one_le_exp (-(1 - γ))]
    have hpow_exp : γ ^ k ≤ Real.exp (-(k : ℝ) * (1 - γ)) := calc
      γ ^ k ≤ (Real.exp (-(1 - γ))) ^ k := pow_le_pow_left₀ hγ0.le hγ_exp k
      _ = Real.exp ((k : ℝ) * (-(1 - γ))) := (Real.exp_nat_mul (-(1 - γ)) k).symm
      _ = Real.exp (-(k : ℝ) * (1 - γ)) := by ring_nf
    have hk_mul : (α + 14) * Real.log W ≤ (k : ℝ) * (1 - γ) := by
      have h := mul_le_mul_of_nonneg_right hk h1γ.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ h1γ.ne'] at h
    have hexp_rpow : Real.exp (-((α + 14) * Real.log W)) = 1 / W ^ (α + 14) := by
      rw [Real.rpow_def_of_pos hW_pos, mul_comm (Real.log W) (α + 14), Real.exp_neg, one_div]
    exact hpow_exp.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq hexp_rpow)
  have herr_lt : 2 * γ ^ k * (4 / 3) / (1 - γ) ^ 2 < ω_gap / 2 := by
    have hW4 : (16 / 3 : ℝ) < W ^ (4 : ℕ) := (by norm_num : (16 / 3 : ℝ) < 2 ^ 4).trans
      (pow_lt_pow_left₀ hW_gt2 (by norm_num) (by omega))
    have hW2 : (1 / (1 - γ)) ^ 2 ≤ W ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hinv1γ_le_W 2
    have hprod_lt : (16 / 3) * (1 / (1 - γ)) ^ 2 * (1 / ω_gap) < W ^ (α + 14) := by
      have hp1 : (16 / 3) * (1 / (1 - γ)) ^ 2 < W ^ (4 : ℕ) * W ^ (2 : ℕ) :=
        (mul_le_mul_of_nonneg_left hW2 (by norm_num)).trans_lt
          (mul_lt_mul_of_pos_right hW4 (by positivity))
      calc
        (16 / 3) * (1 / (1 - γ)) ^ 2 * (1 / ω_gap)
          ≤ (16 / 3) * (1 / (1 - γ)) ^ 2 * W ^ (α + 8) :=
              mul_le_mul_of_nonneg_left hinvω_le (by positivity)
        _ < (W ^ (4 : ℕ) * W ^ (2 : ℕ)) * W ^ (α + 8) :=
              mul_lt_mul_of_pos_right hp1 (Real.rpow_pos_of_pos hW_pos _)
        _ = W ^ (6 : ℕ) * W ^ (α + 8) := by ring
        _ = W ^ (α + 14) := by
              rw [← Real.rpow_natCast W 6, ← Real.rpow_add hW_pos]; congr 1; norm_num; ring
    have hmul_lt1 : ((16 / 3) * (1 / (1 - γ)) ^ 2 * (1 / ω_gap)) * γ ^ k < 1 := by
      have hW14_pos : 0 < W ^ (α + 14) := Real.rpow_pos_of_pos hW_pos _
      calc
        ((16 / 3) * (1 / (1 - γ)) ^ 2 * (1 / ω_gap)) * γ ^ k
          < W ^ (α + 14) * γ ^ k := mul_lt_mul_of_pos_right hprod_lt (pow_pos hγ0 k)
        _ ≤ W ^ (α + 14) * (1 / W ^ (α + 14)) := mul_le_mul_of_nonneg_left hγ_pow_le hW14_pos.le
        _ = 1 := mul_one_div_cancel hW14_pos.ne'
    rw [div_lt_iff₀ (sq_pos_of_pos h1γ)]
    have heq : ((16 / 3) * (1 / (1 - γ)) ^ 2 * (1 / ω_gap)) * γ ^ k *
        ((ω_gap / 2) * (1 - γ) ^ 2) = 2 * γ ^ k * (4 / 3) := by
      field_simp [h1γ.ne', hω_pos.ne']; ring
    have hpos_rhs : 0 < (ω_gap / 2) * (1 - γ) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right hmul_lt1 hpos_rhs]
  have hqvi : greedyQPolicy (qValueIter kernelHat r_p γ k) = optPolicy kernelHat r_p γ := by
    refine eq_optPolicy_of_greedyQPolicy_approx hsep fun p ↦ ?_
    have hle1 := abs_qValueIter_sub_optQFn_le kernelHat r_p hγ0.le hγ1 (by norm_num) hr_abs k p
    have hle2 : γ ^ k * ((4 / 3) / (1 - γ)) ≤ 2 * γ ^ k * (4 / 3) / (1 - γ) ^ 2 := calc
      γ ^ k * ((4 / 3) / (1 - γ)) = (γ ^ k * (4 / 3)) / (1 - γ) := by ring
      _ ≤ (2 * γ ^ k * (4 / 3)) / (1 - γ) :=
          div_le_div_of_nonneg_right (by linarith [show 0 ≤ γ ^ k * (4 / 3) by positivity]) h1γ.le
      _ ≤ 2 * γ ^ k * (4 / 3) / (1 - γ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1γ) (by nlinarith)
    exact (hle1.trans hle2).trans_lt herr_lt
  have hpi : policyIter kernelHat r_p γ k = optPolicy kernelHat r_p γ := by
    cases k with
    | zero => omega
    | succ m =>
      refine eq_optPolicy_of_greedyQPolicy_approx hsep fun p ↦ ?_
      exact (abs_qFn_policyIter_sub_optQFn_le kernelHat r_p hγ0.le hγ1
        (by norm_num) hr_abs m p).trans_lt herr_lt
  exact ⟨hqvi, hpi⟩

private lemma planning_subsingleton_action {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [Subsingleton A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ δ ε ξ k_thresh : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hξ_pos : 0 < ξ)
    {N : ℕ} (hN_pos : 0 < N) :
    1 - δ ≤ (jointMeasure kernel N ξ).real
      {x : GenSample S A N × PertSample S A |
        let r_p := perturbedReward r x.2
        let πhat_p := optPolicy (empKernel hN_pos x.1) r_p γ
        (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
        (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πhat_p (s, a)) ∧
        (∀ k : ℕ, k_thresh ≤ (k : ℝ) →
          greedyQPolicy (qValueIter (empKernel hN_pos x.1) r_p γ k) = πhat_p ∧
          policyIter (empKernel hN_pos x.1) r_p γ k = πhat_p)} := by
  have _ : IsProbabilityMeasure (jointMeasure kernel N ξ) :=
    isProbabilityMeasure_jointMeasure kernel N hξ_pos
  have huniv : {x : GenSample S A N × PertSample S A |
      let r_p := perturbedReward r x.2
      let πhat_p := optPolicy (empKernel hN_pos x.1) r_p γ
      (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
      (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πhat_p (s, a)) ∧
      (∀ k : ℕ, k_thresh ≤ (k : ℝ) →
        greedyQPolicy (qValueIter (empKernel hN_pos x.1) r_p γ k) = πhat_p ∧
        policyIter (empKernel hN_pos x.1) r_p γ k = πhat_p)} = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hpol_eq : optPolicy (empKernel hN_pos x.1) (perturbedReward r x.2) γ =
        optPolicy kernel r γ := funext fun _ ↦ Subsingleton.elim _ _
    refine ⟨fun s ↦ ?_, fun s a ↦ ?_, fun k _ ↦ ⟨funext fun _ ↦ Subsingleton.elim _ _,
      funext fun _ ↦ Subsingleton.elim _ _⟩⟩
    · rw [hpol_eq, valueFn_optPolicy_eq_optValueFn kernel r hγ0.le hγ1]; linarith
    · rw [hpol_eq, qFn_optPolicy_eq_optQFn kernel r hγ0.le hγ1]; linarith [mul_pos hγ0 hε0]
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

end ParameterAndDeterministicBounds

section MainPlanningTheorems

/-- Perturbed model-based planning sample complexity and exact iteration recovery for general
perturbation exponent `α ≥ 1`: for any `α ≥ 1`, there exist positive constants `c₀, c₁, c₂`
such that on any finite MDP `(S, A, kernel, r, γ)` with `0 ≤ r ≤ 1`, `0 < γ < 1`, `δ > 0`,
`0 < ε ≤ 1 / (1 - γ)`, and sample size `N ≥ c₀ log(|S| |A| / ((1 - γ)² ε δ)) / ((1 - γ)³ ε²)`,
under uniform reward perturbation `ξ = c₁ (1 - γ) ε / (|S|^α |A|^α)` the empirical perturbed
optimal policy `πhat_p` is `ε`-optimal in value, `γ ε`-optimal in action-value, and recovered
exactly by both empirical Q-value iteration and policy iteration in at most
`c₂ / (1 - γ) * log(|S| |A| / ((1 - γ)² ε δ))` steps with joint probability at least `1 - δ`. -/
theorem thm_sample_compl_main_alpha.{u, v} {α : ℝ} (hα : 1 ≤ α) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) ^ 2 * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ α * (Fintype.card A : ℝ) ^ α)
          1 - δ ≤ (jointMeasure kernel N ξ).real
            {x : GenSample S A N × PertSample S A |
              let r_p := perturbedReward r x.2
              let πhat_p := optPolicy (empKernel hN_pos x.1) r_p γ
              (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
              (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤
                qFn kernel r γ πhat_p (s, a)) ∧
              (∀ k : ℕ, c₂ / (1 - γ) * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
                  ((1 - γ) ^ 2 * ε * δ)) ≤ (k : ℝ) →
                greedyQPolicy (qValueIter (empKernel hN_pos x.1) r_p γ k) = πhat_p ∧
                policyIter (empKernel hN_pos x.1) r_p γ k = πhat_p)} := by
  refine ⟨3360 * (α + 13), 1 / 3, α + 14, by linarith, by norm_num, by linarith, ?_⟩
  intro S A _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_max N hN_pos hN ξ
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  push Not at hδ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hs_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hξ_pos_all : 0 < ξ := by
    have hs_rpow_pos : 0 < (Fintype.card S : ℝ) ^ α := Real.rpow_pos_of_pos hs_pos α
    have ha_rpow_pos : 0 < (Fintype.card A : ℝ) ^ α := Real.rpow_pos_of_pos ha_pos α
    dsimp only [ξ]; positivity
  by_cases hA_sub : Subsingleton A
  · exact planning_subsingleton_action kernel r hγ0 hγ1 hδ0 hε0 hξ_pos_all hN_pos
  have ha_ge2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt
      (Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hA_sub))
  have hs_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let S_r : ℝ := (Fintype.card S : ℝ)
  let A_r : ℝ := (Fintype.card A : ℝ)
  let W : ℝ := S_r * A_r / ((1 - γ) ^ 2 * ε * δ)
  let δ' : ℝ := δ / 3
  let ω_gap : ℝ := ξ * δ' * (1 - γ) / (3 * S_r * A_r ^ 2)
  let B : ℝ := 6 * Real.sqrt (2 * Real.log (32 * S_r * A_r / ((1 - γ) ^ 3 * ω_gap * δ')) /
    ((N : ℝ) * (1 - γ) ^ 3))
  rcases planning_W_and_omega_bounds hα hs_ge1 ha_ge2 hγ0 hγ1 hδ0 hδ1 hε0 hε_max with
    ⟨hW_gt2, hlogW_half, hinv1γ_le_W, hSA_le_W, hinvδ_le_W,
      _, hξ_le, h2ξ_le, hω_pos, hω_lt1, hinvω_le⟩
  rcases planning_N_and_B_bounds hα hγ1 hδ0 hε0 hε_max (Nat.cast_pos.mpr hN_pos)
      hW_gt2 hinv1γ_le_W hSA_le_W hinvδ_le_W (mul_pos hs_pos ha_pos) hω_pos hinvω_le hN with
    ⟨hN_gap, h2B_le⟩
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have _ : IsProbabilityMeasure (jointMeasure kernel N ξ) :=
    isProbabilityMeasure_jointMeasure kernel N hξ_pos_all
  let Box_joint : Set (GenSample S A N × PertSample S A) := Set.univ ×ˢ pertBox S A ξ
  have hBox_meas : MeasurableSet Box_joint :=
    MeasurableSet.univ.prod (measurableSet_pertBox S A ξ)
  have hBox_compl : (jointMeasure kernel N ξ).real Box_jointᶜ = 0 :=
    jointMeasure_box_compl_real_eq_zero kernel N hξ_pos_all
  let U_sep : GenSample S A N → (S → A) → Set (PertSample S A) := fun ω_gen π ↦
    {ζ : PertSample S A | ∀ s : S, ∀ a : A, a ≠ π s →
      ω_gap < optQFn (empKernel hN_pos ω_gen) (perturbedReward r ζ) γ (s, π s) -
        optQFn (empKernel hN_pos ω_gen) (perturbedReward r ζ) γ (s, a)}
  let E_sep_strict : Set (GenSample S A N × PertSample S A) :=
    {x : GenSample S A N × PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy (empKernel hN_pos x.1) (perturbedReward r x.2) γ s →
        ω_gap < optQFn (empKernel hN_pos x.1) (perturbedReward r x.2) γ
            (s, optPolicy (empKernel hN_pos x.1) (perturbedReward r x.2) γ s) -
          optQFn (empKernel hN_pos x.1) (perturbedReward r x.2) γ (s, a)}
  have hE_sep_eq : E_sep_strict =
      ⋃ ω_gen : GenSample S A N, ⋃ π : S → A, ({ω_gen} ×ˢ U_sep ω_gen π) := by
    ext ⟨ω_gen, ζ⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨ω_gen, optPolicy (empKernel hN_pos ω_gen) (perturbedReward r ζ) γ, rfl, h⟩,
      ?_⟩
    rintro ⟨_, π, rfl, hπ⟩
    have hpol : optPolicy (empKernel hN_pos ω_gen) (perturbedReward r ζ) γ = π :=
      eq_optPolicy_of_strict_gap hγ0.le hγ1 fun s a ha ↦ by linarith [hπ s a ha]
    change ∀ s : S, ∀ a : A,
      a ≠ optPolicy (empKernel hN_pos ω_gen) (perturbedReward r ζ) γ s → _
    rw [hpol]; exact hπ
  have hE_sep_meas : MeasurableSet E_sep_strict := by
    rw [hE_sep_eq]
    exact MeasurableSet.iUnion fun ω_gen ↦ MeasurableSet.iUnion fun π ↦
      (MeasurableSet.singleton ω_gen).prod
        (measurableSet_strict_sep_slice (empKernel hN_pos ω_gen) r hγ0.le hγ1 ω_gap π)
  have hE_sep_compl_le : (jointMeasure kernel N ξ).real E_sep_strictᶜ ≤ δ' := by
    have hge := lem_tie_breaking_joint kernel r hγ0.le hγ1 hN_pos hξ_pos_all hδ'_pos
    have hcompl : (jointMeasure kernel N ξ).real E_sep_strictᶜ =
        1 - (jointMeasure kernel N ξ).real E_sep_strict := by
      rw [measureReal_compl hE_sep_meas]; simp [measureReal_def]
    change 1 - δ' ≤ (jointMeasure kernel N ξ).real E_sep_strict at hge
    linarith
  let V_fail : (S → A) → Set (PertSample S A) := fun π ↦
    {ζ : PertSample S A |
      ¬ ∀ s : S, optValueFn kernel (perturbedReward r ζ) γ s -
        valueFn kernel (perturbedReward r ζ) γ π s ≤ 2 * B}
  let Bad_gap_strict : Set (GenSample S A N × PertSample S A) :=
    ⋃ ω_gen : GenSample S A N, ⋃ π : S → A,
      ({ω_gen} ×ˢ (pertBox S A ξ ∩ U_sep ω_gen π ∩ V_fail π))
  have hBad_gap_meas : MeasurableSet Bad_gap_strict :=
    MeasurableSet.iUnion fun ω_gen ↦ MeasurableSet.iUnion fun π ↦
      (MeasurableSet.singleton ω_gen).prod
        (((measurableSet_pertBox S A ξ).inter
          (measurableSet_strict_sep_slice (empKernel hN_pos ω_gen) r hγ0.le hγ1 ω_gap π)).inter
          (measurableSet_value_fail_slice kernel r hγ0.le hγ1 (2 * B) π))
  have hBad_gap_le : (jointMeasure kernel N ξ).real Bad_gap_strict ≤ 2 * δ' := by
    refine jointMeasure_real_le_of_forall_pert_slice_le kernel N ξ hBad_gap_meas
      (by positivity) fun ζ ↦ ?_
    by_cases hζ_box : ζ ∈ pertBox S A ξ
    · let r_p := perturbedReward r ζ
      have hr_p0 : ∀ p, 0 ≤ r_p p := fun p ↦ by
        have hb := hζ_box p; change 0 ≤ r p + ζ p; linarith [(hr p).1]
      have hr_pM : ∀ p, r_p p ≤ 4 / 3 := fun p ↦ by
        have hb := hζ_box p; change r p + ζ p ≤ 4 / 3; linarith [(hr p).2]
      have hslice_sub : {ω_gen : GenSample S A N | (ω_gen, ζ) ∈ Bad_gap_strict} ⊆
          {ω_gen : GenSample S A N |
            separationEvent (empKernel hN_pos ω_gen) r_p γ ω_gap ∧
            ¬ (let πhat := optPolicy (empKernel hN_pos ω_gen) r_p γ
               vecInfNorm (valueFn (empKernel hN_pos ω_gen) r_p γ πhat -
                 valueFn kernel r_p γ πhat) ≤ B ∧
               ∀ s : S, optValueFn kernel r_p γ s - valueFn kernel r_p γ πhat s ≤ 2 * B)} := by
        intro ω_gen hmem
        simp only [Bad_gap_strict, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨_, π, rfl, ⟨_, hU⟩, hVfail⟩
        have hpol : optPolicy (empKernel hN_pos ω_gen) r_p γ = π :=
          eq_optPolicy_of_strict_gap hγ0.le hγ1 fun s a ha ↦ by linarith [hU s a ha]
        refine ⟨fun s a ha ↦ ?_, fun hgood ↦ hVfail ?_⟩
        · rw [hpol] at ha ⊢; exact (hU s a ha).le
        · rw [← hpol]; exact hgood.2
      have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
        isProbabilityMeasure_genModelMeasure kernel N
      exact (measureReal_mono hslice_sub (measure_ne_top _ _)).trans
        (genModelMeasure_gap_bad_le_of_bound kernel (by norm_num) le_rfl hr_p0 hr_pM
          hγ0 hγ1 hω_pos hω_lt1 hδ'_pos hN_pos hN_gap)
    · have hemp : {ω_gen : GenSample S A N | (ω_gen, ζ) ∈ Bad_gap_strict} = ∅ := by
        ext ω_gen
        simp only [Bad_gap_strict, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, π, rfl, ⟨hbox, _⟩, _⟩; exact hζ_box hbox
      rw [hemp, measureReal_empty]; positivity
  let Good_core : Set (GenSample S A N × PertSample S A) :=
    Box_joint ∩ E_sep_strict ∩ Bad_gap_strictᶜ
  have hGood_core_meas : MeasurableSet Good_core :=
    (hBox_meas.inter hE_sep_meas).inter hBad_gap_meas.compl
  have hGood_core_ge : 1 - δ ≤ (jointMeasure kernel N ξ).real Good_core := by
    have hcompl_sub : Good_coreᶜ ⊆ Box_jointᶜ ∪ (E_sep_strictᶜ ∪ Bad_gap_strict) := fun x hx ↦ by
      by_cases h1 : x ∈ Box_joint
      · by_cases h2 : x ∈ E_sep_strict
        · exact Or.inr (Or.inr (by by_contra h3; exact hx ⟨⟨h1, h2⟩, h3⟩))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    have hcompl_le : (jointMeasure kernel N ξ).real Good_coreᶜ ≤ δ := calc
      (jointMeasure kernel N ξ).real Good_coreᶜ
        ≤ (jointMeasure kernel N ξ).real (Box_jointᶜ ∪ (E_sep_strictᶜ ∪ Bad_gap_strict)) :=
            measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (jointMeasure kernel N ξ).real Box_jointᶜ +
            ((jointMeasure kernel N ξ).real E_sep_strictᶜ +
              (jointMeasure kernel N ξ).real Bad_gap_strict) :=
            (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ ≤ 0 + (δ' + 2 * δ') :=
            add_le_add hBox_compl.le (add_le_add hE_sep_compl_le hBad_gap_le)
      _ = δ := by dsimp only [δ']; ring
    have heq : (jointMeasure kernel N ξ).real Good_coreᶜ =
        1 - (jointMeasure kernel N ξ).real Good_core := by
      rw [measureReal_compl hGood_core_meas]; simp [measureReal_def]
    linarith
  refine hGood_core_ge.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ⟨ω_gen, ζ⟩ ⟨⟨hBox_mem, hSep_mem⟩, hNot_bad⟩
  have hζ_box : ζ ∈ pertBox S A ξ := hBox_mem.2
  let r_p := perturbedReward r ζ
  let πhat_p := optPolicy (empKernel hN_pos ω_gen) r_p γ
  have hV_pert : ∀ s : S, optValueFn kernel r_p γ s - valueFn kernel r_p γ πhat_p s ≤ 2 * B := by
    by_contra hfail
    exact hNot_bad (Set.mem_iUnion.mpr ⟨ω_gen, Set.mem_iUnion.mpr ⟨πhat_p,
      ⟨rfl, ⟨hζ_box, hSep_mem⟩, hfail⟩⟩⟩)
  have hr_diff : ∀ p : S × A, |r_p p - r p| ≤ ξ := fun p ↦ by
    have hb := hζ_box p; change |(r p + ζ p) - r p| ≤ ξ
    rw [show (r p + ζ p) - r p = ζ p by ring, abs_of_pos hb.1]; exact hb.2.le
  have hr_abs : ∀ p : S × A, |r_p p| ≤ 4 / 3 := fun p ↦ by
    have hb := hζ_box p; change |r p + ζ p| ≤ 4 / 3
    rw [abs_of_nonneg (by linarith [(hr p).1])]; linarith [(hr p).2]
  have hvq := planning_value_and_q_from_perturbed kernel r r_p πhat_p hγ0.le hγ1 hξ_pos_all.le
    hr_diff h2ξ_le h2B_le hV_pert
  exact ⟨hvq.1, hvq.2, fun k hk ↦ planning_qvi_pi_recovery (empKernel hN_pos ω_gen) r_p
    hα hγ0 hγ1 hW_gt2 hlogW_half hinv1γ_le_W hω_pos hinvω_le hr_abs
    (fun s a ha ↦ (hSep_mem s a ha).le) hk⟩

/-- Perturbed model-based planning sample complexity and exact iteration recovery (`α = 5`):
there exist universal constants `c₀, c₁, c₂ > 0` such that on any finite MDP
`(S, A, kernel, r, γ)` with `0 ≤ r ≤ 1`, `0 < γ < 1`, `δ > 0`, `0 < ε ≤ 1 / (1 - γ)`, and sample
size `N ≥ c₀ log(|S| |A| / ((1 - γ)² ε δ)) / ((1 - γ)³ ε²)`, under uniform reward perturbation
`ξ = c₁ (1 - γ) ε / (|S|⁵ |A|⁵)` the empirical perturbed optimal policy `πhat_p` achieves
`ε`-optimal value, `γ ε`-optimal action-value, and exact recovery under both empirical Q-value
iteration and policy iteration within `c₂ / (1 - γ) * log(|S| |A| / ((1 - γ)² ε δ))` iterations
with joint probability at least `1 - δ`. -/
theorem thm_sample_compl_main.{u, v} :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) ^ 2 * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ 5 * (Fintype.card A : ℝ) ^ 5)
          1 - δ ≤ (jointMeasure kernel N ξ).real
            {x : GenSample S A N × PertSample S A |
              let r_p := perturbedReward r x.2
              let πhat_p := optPolicy (empKernel hN_pos x.1) r_p γ
              (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
              (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤
                qFn kernel r γ πhat_p (s, a)) ∧
              (∀ k : ℕ, c₂ / (1 - γ) * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
                  ((1 - γ) ^ 2 * ε * δ)) ≤ (k : ℝ) →
                greedyQPolicy (qValueIter (empKernel hN_pos x.1) r_p γ k) = πhat_p ∧
                policyIter (empKernel hN_pos x.1) r_p γ k = πhat_p)} := by
  rcases thm_sample_compl_main_alpha.{u, v} (α := 5) (by norm_num) with
    ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hmain⟩
  refine ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, ?_⟩
  intro S A _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_max N hN_pos hN
  have hres := hmain kernel hr hγ0 hγ1 hδ0 hε0 hε_max hN_pos hN
  have h5_S : (Fintype.card S : ℝ) ^ (5 : ℝ) = (Fintype.card S : ℝ) ^ (5 : ℕ) := by simp
  have h5_A : (Fintype.card A : ℝ) ^ (5 : ℝ) = (Fintype.card A : ℝ) ^ (5 : ℕ) := by simp
  simpa only [h5_S, h5_A] using hres

/-- Sub-horizon perturbed model-based planning guarantee with logarithmic factor
`log(|S| |A| / ((1 - γ) ε δ))`: on the accuracy regime `0 < ε ≤ 1 / √(1 - γ)`, there exist
universal constants `c₀, c₁, c₂ > 0` such that sample size
`N ≥ c₀ log(|S| |A| / ((1 - γ) ε δ)) / ((1 - γ)³ ε²)` and perturbation scale
`ξ = c₁ (1 - γ) ε / (|S|⁵ |A|⁵)` yield `ε`-optimal value, `γ ε`-optimal action-value, and exact
recovery by empirical Q-value iteration and policy iteration in at most
`c₂ / (1 - γ) * log(|S| |A| / ((1 - γ) ε δ))` steps with probability at least `1 - δ`. -/
theorem thm_sample_compl_main_subhorizon.{u, v} :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 →
        ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / Real.sqrt (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ 5 * (Fintype.card A : ℝ) ^ 5)
          1 - δ ≤ (jointMeasure kernel N ξ).real {x : GenSample S A N × PertSample S A |
            let r_p := perturbedReward r x.2
            let πhat_p := optPolicy (empKernel hN_pos x.1) r_p γ
            (∀ s, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
            (∀ s a, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πhat_p (s, a)) ∧
            (∀ k : ℕ, c₂ / (1 - γ) * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
                ((1 - γ) * ε * δ)) ≤ (k : ℝ) →
              greedyQPolicy (qValueIter (empKernel hN_pos x.1) r_p γ k) = πhat_p ∧
              policyIter (empKernel hN_pos x.1) r_p γ k = πhat_p)} := by
  rcases thm_sample_compl_main.{u, v} with ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hmain⟩
  refine ⟨3 * c₀, c₁, 3 * c₂, by positivity, hc₁, by positivity, ?_⟩
  intro S A _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_sqrt N hN_pos hN ξ
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  push Not at hδ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hs_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have ha_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hε_max : ε ≤ 1 / (1 - γ) :=
    hε_sqrt.trans (one_div_le_one_div_of_le h1γ (Real.le_sqrt_of_sq_le (by nlinarith)))
  let V : ℝ := (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / ((1 - γ) * ε * δ)
  let W : ℝ := (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / ((1 - γ) ^ 2 * ε * δ)
  have hlog_le3 : Real.log W ≤ 3 * Real.log V := by
    have hsqrt_pos : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
    have hε_mul_sqrt : ε * Real.sqrt (1 - γ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hε_sqrt hsqrt_pos.le
      rwa [one_div_mul_cancel hsqrt_pos.ne'] at h
    have hden_le_sqrt : (1 - γ) * ε * δ ≤ Real.sqrt (1 - γ) := by
      have hsq : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt h1γ.le
      have hprod : (ε * Real.sqrt (1 - γ)) * δ ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hprod hsqrt_pos.le]
    have hinv_sqrt_le_V : 1 / Real.sqrt (1 - γ) ≤ V :=
      (one_div_le_one_div_of_le (by positivity) hden_le_sqrt).trans
        (div_le_div_of_nonneg_right (by nlinarith : (1 : ℝ) ≤
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) (by positivity))
    have hinv1γ_le_V2 : 1 / (1 - γ) ≤ V ^ 2 := by
      rw [show 1 / (1 - γ) = (1 / Real.sqrt (1 - γ)) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt h1γ.le]]
      exact pow_le_pow_left₀ (by positivity) hinv_sqrt_le_V 2
    have hW_le_V3 : W ≤ V ^ 3 := by
      have hV_pos : 0 < V := by dsimp only [V]; positivity
      have heq : W = V * (1 / (1 - γ)) := by
        dsimp only [W, V]; field_simp [h1γ.ne', hε0.ne', hδ0.ne']
      nlinarith [mul_le_mul_of_nonneg_left hinv1γ_le_V2 hV_pos.le]
    have hlog := (Real.log_le_log (by dsimp only [W]; positivity) hW_le_V3).trans_eq
      (Real.log_pow V 3)
    norm_num at hlog; linarith
  have hN_W : c₀ * Real.log W / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hN
  have hprob := hmain kernel hr hγ0 hγ1 hδ0 hε0 hε_max hN_pos hN_W
  have _ : IsProbabilityMeasure (jointMeasure kernel N ξ) :=
    isProbabilityMeasure_jointMeasure kernel N hξ_pos
  refine hprob.trans (measureReal_mono (fun x hx ↦ ⟨hx.1, hx.2.1, fun k hk ↦ hx.2.2 k ?_⟩)
    (measure_ne_top _ _))
  have hle : c₂ / (1 - γ) * Real.log W ≤ (3 * c₂) / (1 - γ) * Real.log V := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) h1γ.le
  exact hle.trans hk

end MainPlanningTheorems

section CounterexamplesAndWitness

/-- Counterexample on `S = Fin 2, A = Fin 2` to the logarithmic sample-complexity deduction at
`ε = 1 / (2 (1 - γ))` (`arXiv:2005.12900v8`, `analysis_planning.tex:344-352`): for every `c₀ > 0`,
there exist `0 < γ < 1`, `δ = 1 / 2`, `ε = 1 / (2 (1 - γ)) ≤ 1 / (1 - γ)`, and `N > 0` satisfying
`N ≥ c₀ log(|S| |A| / ((1 - γ) ε δ)) / ((1 - γ)³ ε²)` such that with
`ξ = (1 - γ) ε / (3 |S|⁵ |A|⁵)`, the planning error bound
`12 √(2 log(96 |S|² |A|³ / (ξ (1 - γ)⁴ δ²)) / (N (1 - γ)³))` strictly exceeds `ε`. -/
theorem counterexample_planning_log_step {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (γ δ ε : ℝ) (N : ℕ),
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε ≤ 1 / (1 - γ) ∧ 0 < N ∧
      c₀ * Real.log ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) /
        ((1 - γ) * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) ∧
      let ξ := (1 - γ) * ε /
        (3 * (Fintype.card (Fin 2) : ℝ) ^ 5 * (Fintype.card (Fin 2) : ℝ) ^ 5)
      ε < 12 * Real.sqrt (2 * Real.log (96 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 3 / (ξ * (1 - γ) ^ 4 * δ ^ 2)) /
        ((N : ℝ) * (1 - γ) ^ 3)) := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  let M : ℝ := 4 * c₀ * Real.log 16 + 1
  have hM_pos : 0 < M := by positivity
  let u : ℝ := Real.exp (-M)
  have hu_pos : 0 < u := Real.exp_pos (-M)
  have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let γ : ℝ := 1 - u
  have h1γ_eq : 1 - γ = u := by ring
  let δ : ℝ := 1 / 2
  let ε : ℝ := 1 / (2 * u)
  let N : ℕ := Nat.ceil (4 * c₀ * Real.log 16 / u)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨γ, δ, ε, N, by linarith, by linarith, by norm_num, by norm_num, by positivity, ?_,
    hN_pos, ?_, ?_⟩
  · rw [h1γ_eq]; exact div_le_div_of_nonneg_left zero_le_one hu_pos (by linarith)
  · rw [hcard, h1γ_eq]
    have harg : (2 : ℝ) * 2 / (u * ε * δ) = 16 := by
      dsimp only [ε, δ]; field_simp [hu_pos.ne']; ring
    have hden : u ^ 3 * ε ^ 2 = u / 4 := by dsimp only [ε]; field_simp [hu_pos.ne']; ring
    rw [harg, hden, show c₀ * Real.log 16 / (u / 4) = 4 * c₀ * Real.log 16 / u by ring]
    exact Nat.le_ceil _
  · intro ξ
    have hN_le : (N : ℝ) ≤ M / u := calc
      (N : ℝ) ≤ 4 * c₀ * Real.log 16 / u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 4 * c₀ * Real.log 16 / u + 1 / u := by linarith [(one_le_div hu_pos).mpr hu_lt1.le]
      _ = M / u := by dsimp only [M]; ring
    have hξ_val : ξ = 1 / 6144 := by
      dsimp only [ξ, ε]; rw [hcard, h1γ_eq]; field_simp [hu_pos.ne']; norm_num
    have hratio_ge : Real.exp (4 * M) ≤
        96 * (Fintype.card (Fin 2) : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 3 /
          (ξ * (1 - γ) ^ 4 * δ ^ 2) := by
      rw [hcard, h1γ_eq, hξ_val]; dsimp only [δ]
      have hexp4 : Real.exp (4 * M) = 1 / u ^ 4 := by
        have hu_inv : 1 / u = Real.exp M := by
          dsimp only [u]; rw [one_div, ← Real.exp_neg, neg_neg]
        have hexp4' : Real.exp (4 * M) = (Real.exp M) ^ 4 := by
          simpa [mul_comm] using Real.exp_nat_mul M 4
        rw [hexp4', ← hu_inv, _root_.one_div_pow]
      rw [hexp4, show (96 : ℝ) * 2 ^ 2 * 2 ^ 3 / (1 / 6144 * u ^ 4 * (1 / 2) ^ 2) =
          75497472 / u ^ 4 by field_simp [hu_pos.ne']; norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hlog_ge : 4 * M ≤ Real.log (96 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 3 / (ξ * (1 - γ) ^ 4 * δ ^ 2)) :=
      (Real.log_exp (4 * M)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hratio_ge)
    have hN_u3_le : (N : ℝ) * (1 - γ) ^ 3 ≤ M * u ^ 2 := by
      rw [h1γ_eq]
      exact (mul_le_mul_of_nonneg_right hN_le (by positivity)).trans_eq
        (by field_simp [hu_pos.ne'])
    have hN_u3_pos : 0 < (N : ℝ) * (1 - γ) ^ 3 := by
      rw [h1γ_eq]
      have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      positivity
    have hquot_ge : (1 / u) ^ 2 ≤
        2 * Real.log (96 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
          (Fintype.card (Fin 2) : ℝ) ^ 3 / (ξ * (1 - γ) ^ 4 * δ ^ 2)) /
          ((N : ℝ) * (1 - γ) ^ 3) := calc
      (1 / u) ^ 2 ≤ 8 * M / (M * u ^ 2) := by
        rw [show 8 * M / (M * u ^ 2) = 8 / u ^ 2 by field_simp [hM_pos.ne', hu_pos.ne'],
          _root_.one_div_pow]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) hN_u3_pos hN_u3_le).trans
          (div_le_div_of_nonneg_right (by linarith) hN_u3_pos.le)
    have hsqrt_ge : 1 / u ≤ Real.sqrt (2 * Real.log (96 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 3 / (ξ * (1 - γ) ^ 4 * δ ^ 2)) /
        ((N : ℝ) * (1 - γ) ^ 3)) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 1 / u)).symm.trans_le (Real.sqrt_le_sqrt hquot_ge)
    have hε_lt : ε < 12 * (1 / u) := by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      linarith [show 12 * (1 / u) * (2 * u) = 24 by field_simp [hu_pos.ne']; ring]
    linarith

/-- Counterexample on `S = Fin 2, A = Fin 2` to the QVI/PI iteration-count deduction at
`ε = 1 / (2 (1 - γ))`: for every `c₁, c₂ > 0`, there exist `0 < γ < 1`, `δ = 1 / 2`,
`ε = 1 / (2 (1 - γ)) ≤ 1 / (1 - γ)`, and `k = ⌈(c₂ / (1 - γ)) log(|S| |A| / ((1 - γ) ε δ))⌉₊`
such that with `ξ = c₁ (1 - γ) ε / (|S|⁵ |A|⁵)`, the contraction bound `2 γ^{k+1} / (1 - γ)²`
strictly exceeds the target gap threshold `ξ δ (1 - γ) / (8 |S| |A|²)`. -/
theorem counterexample_qvi_iteration_step {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (γ δ ε : ℝ) (k : ℕ),
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε ≤ 1 / (1 - γ) ∧ 0 < k ∧
      c₂ / (1 - γ) * Real.log ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) /
        ((1 - γ) * ε * δ)) ≤ (k : ℝ) ∧
      (k : ℝ) < c₂ / (1 - γ) * Real.log ((Fintype.card (Fin 2) : ℝ) *
        (Fintype.card (Fin 2) : ℝ) / ((1 - γ) * ε * δ)) + 1 ∧
      let ξ := c₁ * (1 - γ) * ε /
        ((Fintype.card (Fin 2) : ℝ) ^ 5 * (Fintype.card (Fin 2) : ℝ) ^ 5)
      ξ * δ * (1 - γ) /
        (8 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2) <
        2 * γ ^ (k + 1) / (1 - γ) ^ 2 := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  let L₀ : ℝ := c₂ * Real.log 16
  have hL₀_pos : 0 < L₀ := by positivity
  let C_low : ℝ := Real.exp (-2 * (L₀ + 2))
  have hC_pos : 0 < C_low := Real.exp_pos _
  let u : ℝ := min (1 / 2) (262144 * C_low / c₁)
  have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
  have hu_half : u ≤ 1 / 2 := min_le_left _ _
  have hu_le_C : u ≤ 262144 * C_low / c₁ := min_le_right _ _
  let γ : ℝ := 1 - u
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  have hγ1 : γ < 1 := sub_lt_self 1 hu_pos
  have h1γ_eq : 1 - γ = u := by ring
  let δ : ℝ := 1 / 2
  let ε : ℝ := 1 / (2 * u)
  let k : ℕ := Nat.ceil (L₀ / u)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have harg : (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) /
      ((1 - γ) * ε * δ) = 16 := by
    rw [hcard, h1γ_eq]; dsimp only [ε, δ]; field_simp [hu_pos.ne']; ring
  refine ⟨γ, δ, ε, k, hγ0, hγ1, by norm_num, by norm_num, by positivity, ?_, hk_pos, ?_, ?_, ?_⟩
  · rw [h1γ_eq]; exact div_le_div_of_nonneg_left zero_le_one hu_pos (by linarith)
  · rw [harg, h1γ_eq, show c₂ / u * Real.log 16 = L₀ / u by dsimp only [L₀]; ring]
    exact Nat.le_ceil _
  · rw [harg, h1γ_eq, show c₂ / u * Real.log 16 = L₀ / u by dsimp only [L₀]; ring]
    exact Nat.ceil_lt_add_one (by positivity)
  · intro ξ
    have hk1_le : ((k + 1 : ℕ) : ℝ) * u ≤ L₀ + 2 := by
      have hk_lt : (k : ℝ) < L₀ / u + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ L₀ / u + 2) hu_pos.le
      rw [show (L₀ / u + 2) * u = L₀ + 2 * u by field_simp [hu_pos.ne']] at hmul
      push_cast; linarith
    have hlogγ_ge : -2 * u ≤ Real.log γ := by
      have hinv : -2 * u ≤ 1 - γ⁻¹ := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hγ0]
        nlinarith [show (1 + 2 * u) * γ = 1 + u - 2 * u ^ 2 by dsimp only [γ]; ring]
      exact hinv.trans (Real.one_sub_inv_le_log_of_pos hγ0)
    have hpow_ge : C_low ≤ γ ^ (k + 1) := by
      rw [← Real.exp_log hγ0, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hlogγ_ge (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))])
    rw [show ξ * δ * (1 - γ) /
        (8 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2) = c₁ * u / 262144 by
          dsimp only [ξ, ε, δ]; rw [hcard, h1γ_eq]; field_simp [hu_pos.ne']; ring, h1γ_eq]
    have hu3_lt : c₁ * u ^ 3 < 2 * 262144 * C_low := by
      have hcu : c₁ * u ≤ 262144 * C_low := by
        have h := mul_le_mul_of_nonneg_left hu_le_C hc₁.le
        rwa [mul_div_cancel₀ _ hc₁.ne'] at h
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u] : u ^ 3 ≤ u) hc₁.le]
    have hstrict : c₁ * u / 262144 < 2 * C_low / u ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact hstrict.trans_le (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Concrete non-vacuity witness on a two-state, two-action genuinely stochastic discounted MDP
(`S = Fin 2`, `A = Fin 2`, `γ = 1 / 2`, `δ = 1 / 4`, `ε = 1 / 2`) instantiating
`thm_sample_compl_main` with positive high-probability confidence `0 < 1 - δ = 3 / 4`. -/
theorem exists_nontrivial_planning_witness :
    ∃ (kernel : Fin 2 × Fin 2 → PMF (Fin 2)) (r : Fin 2 × Fin 2 → ℝ)
      (γ δ ε ξ : ℝ) (N k : ℕ) (hN : 0 < N),
      Nontrivial (Fin 2) ∧
      (∀ p s', 0 < (kernel p s').toReal ∧ (kernel p s').toReal < 1) ∧
      (∀ p, 0 ≤ r p ∧ r p ≤ 1) ∧ r (0, 1) < r (0, 0) ∧
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ 0 < 1 - δ ∧ 0 < ε ∧ ε ≤ 1 / (1 - γ) ∧
      0 < ξ ∧ 0 < k ∧
      1 - δ ≤ (jointMeasure kernel N ξ).real
        {x : GenSample (Fin 2) (Fin 2) N × PertSample (Fin 2) (Fin 2) |
          let r_p := perturbedReward r x.2
          let πhat_p := optPolicy (empKernel hN x.1) r_p γ
          (∀ s : Fin 2, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πhat_p s) ∧
          (∀ s a : Fin 2, optQFn kernel r γ (s, a) - γ * ε ≤
            qFn kernel r γ πhat_p (s, a)) ∧
          greedyQPolicy (qValueIter (empKernel hN x.1) r_p γ k) = πhat_p ∧
          policyIter (empKernel hN x.1) r_p γ k = πhat_p} := by
  rcases thm_sample_compl_main.{0, 0} with ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hmain⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let mkPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : 0 ≤ 1 - q) : PMF (Fin 2) :=
    PMF.ofFintype (fun s : Fin 2 ↦ if s = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
      (by
        rw [Fin.sum_univ_two]; simp only [h10, ↓reduceIte]
        rw [← ENNReal.ofReal_add hq0 hq1]; norm_num)
  let p0 : PMF (Fin 2) := mkPMF (3 / 4) (by norm_num) (by norm_num)
  let p1 : PMF (Fin 2) := mkPMF (1 / 4) (by norm_num) (by norm_num)
  let kernel : Fin 2 × Fin 2 → PMF (Fin 2) := fun p ↦ if p.2 = 0 then p0 else p1
  let r : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 0
  let γ : ℝ := 1 / 2
  let δ : ℝ := 1 / 4
  let ε : ℝ := 1 / 2
  let W : ℝ := (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) / ((1 - γ) ^ 2 * ε * δ)
  let N : ℕ := Nat.ceil (c₀ * Real.log W / ((1 - γ) ^ 3 * ε ^ 2)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let k : ℕ := Nat.ceil (c₂ / (1 - γ) * Real.log W) + 1
  let ξ : ℝ := c₁ * (1 - γ) * ε /
    ((Fintype.card (Fin 2) : ℝ) ^ 5 * (Fintype.card (Fin 2) : ℝ) ^ 5)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hξ_pos : 0 < ξ := by dsimp only [ξ, γ, ε]; rw [hcard]; positivity
  have hstoch : ∀ p : Fin 2 × Fin 2, ∀ s' : Fin 2,
      0 < (kernel p s').toReal ∧ (kernel p s').toReal < 1 := by
    have hmk : ∀ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : 0 ≤ 1 - q), 0 < q → q < 1 →
        ∀ s' : Fin 2, 0 < (mkPMF q hq0 hq1 s').toReal ∧ (mkPMF q hq0 hq1 s').toReal < 1 := by
      intro q hq0 hq1 hq_pos hq_lt s'
      dsimp only [mkPMF]; rw [PMF.ofFintype_apply]
      split_ifs
      · rw [ENNReal.toReal_ofReal hq0]; exact ⟨hq_pos, hq_lt⟩
      · rw [ENNReal.toReal_ofReal hq1]; exact ⟨by linarith, by linarith⟩
    intro p s'; dsimp only [kernel, p0, p1]
    split_ifs
    · exact hmk (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s'
    · exact hmk (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s'
  have hr_bounds : ∀ p : Fin 2 × Fin 2, 0 ≤ r p ∧ r p ≤ 1 := fun p ↦ by
    dsimp only [r]; split_ifs <;> norm_num
  have hN_ge : c₀ * Real.log W / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (c₀ * Real.log W / ((1 - γ) ^ 3 * ε ^ 2))]
  have hk_ge : c₂ / (1 - γ) * Real.log W ≤ (k : ℝ) := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (c₂ / (1 - γ) * Real.log W)]
  have hprob := hmain kernel hr_bounds (by norm_num [γ]) (by norm_num [γ])
    (by norm_num [δ]) (by norm_num [ε]) (by norm_num [ε, γ]) hN_pos hN_ge
  have _ : IsProbabilityMeasure (jointMeasure kernel N ξ) :=
    isProbabilityMeasure_jointMeasure kernel N hξ_pos
  refine ⟨kernel, r, γ, δ, ε, ξ, N, k, hN_pos, inferInstance, hstoch, hr_bounds, by simp [r],
    by norm_num [γ], by norm_num [γ], by norm_num [δ], by norm_num [δ],
    by norm_num [ε], by norm_num [ε, γ], hξ_pos, Nat.succ_pos _,
    hprob.trans (measureReal_mono (fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2 k hk_ge⟩)
      (measure_ne_top _ _))⟩

end CounterexamplesAndWitness

end Papers.arxiv_2005_12900

end
