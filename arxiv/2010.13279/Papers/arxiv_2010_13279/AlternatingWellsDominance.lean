module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_13279.AlternatingWellsLimit
public import Papers.arxiv_2010_13279.TwoPointBoundaryLaplace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2010_13279.LaplaceDominance

/-!
# Emerging Dominance for Alternating-Wells SSERWs

This module formalizes the Section 3.5 emerging-dominance classification (lines 1097–1117) for the
alternating-wells self-switching environment random walk (SSERW) of Gallo, Iacobelli, Ost, and
Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA
2022), under standard Lean axioms:

1. **Strict Monotonicity, Continuity, and Positivity**:
   - `strictAntiOn_awLimitPotential` on `(0, 1 / 2]` and `strictMonoOn_awLimitPotential` on
     `[1 / 2, 1)`.
   - `continuousOn_awMean` and `awMean_pos_of_mem_Ioo` on `(0, 1)` for `N ≥ 1`.
2. **Asymmetric Support `a* ≠ 1 - b*` (line 1110)**:
   - `aw_emergingDominance_of_lt_symm` (`a* < 1 - b*`, concentration at `{a*}`).
   - `aw_emergingDominance_of_gt_symm` (`1 - b* < a*`, concentration at `{b*}`).
3. **Symmetric Support `a* = 1 - b*` and Real-Line Lift (lines 1111–1117)**:
   - `awMeanReal` and `awLimitPotentialReal` with rewriting and symmetry APIs.
   - `awLimitPotentialReal_not_differentiableAt_half`: `h` fails differentiability at `1 / 2`.
   - `aw_emergingDominance_two_point`: emerging dominance at `![a, b]` with weights
     `![g_μ a / (g_μ a + g_μ b), g_μ b / (g_μ a + g_μ b)]` via
     `emergingDominance_Icc_of_two_maxima` and exact reflection symmetry of `awMeanReal`.
   - `aw_emergingDominance_uniform`: uniform-density specialization with weights
     `![1 / 2, 1 / 2]`.

## Main declarations

* `Papers.arxiv_2010_13279.strictAntiOn_awLimitPotential`
* `Papers.arxiv_2010_13279.strictMonoOn_awLimitPotential`
* `Papers.arxiv_2010_13279.continuousOn_awMean`
* `Papers.arxiv_2010_13279.awMean_pos_of_mem_Ioo`
* `Papers.arxiv_2010_13279.aw_emergingDominance_of_lt_symm`
* `Papers.arxiv_2010_13279.aw_emergingDominance_of_gt_symm`
* `Papers.arxiv_2010_13279.awMeanReal`
* `Papers.arxiv_2010_13279.awLimitPotentialReal`
* `Papers.arxiv_2010_13279.awLimitPotentialReal_not_differentiableAt_half`
* `Papers.arxiv_2010_13279.aw_emergingDominance_two_point`
* `Papers.arxiv_2010_13279.aw_emergingDominance_uniform`

## Source correspondence

* Section 3.5 (lines 1097–1117) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.5: Strict Monotonicity, Continuity, and Positivity -/

section AlternatingWellsRegularity

/-- `awLimitPotential` is strictly decreasing on
`{θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) ≤ 1 / 2}`. -/
theorem strictAntiOn_awLimitPotential :
    StrictAntiOn awLimitPotential {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) ≤ 1 / 2} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h12 : (θ₁ : ℝ) < (θ₂ : ℝ) := hlt
  have hr2_ge1 : 1 ≤ (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) := (one_le_div hθ₂.1).mpr (by linarith [hθ₂.2])
  have hr_div : (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) < (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := by
    rw [div_lt_div_iff₀ hθ₂.1 hθ₁.1]; nlinarith
  have hr1_ge1 : 1 ≤ (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := hr2_ge1.trans hr_div.le
  rw [awLimitPotential_def, awLimitPotential_def,
    abs_of_nonneg (Real.log_nonneg hr2_ge1), abs_of_nonneg (Real.log_nonneg hr1_ge1)]
  exact Real.log_lt_log (zero_lt_one.trans_le hr2_ge1) hr_div

/-- `awLimitPotential` is strictly increasing on
`{θ : unitInterval | 1 / 2 ≤ (θ : ℝ) ∧ (θ : ℝ) < 1}`. -/
theorem strictMonoOn_awLimitPotential :
    StrictMonoOn awLimitPotential {θ : unitInterval | 1 / 2 ≤ (θ : ℝ) ∧ (θ : ℝ) < 1} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 : 0 < (θ₁ : ℝ) := by linarith [hθ₁.1]
  have h2 : 0 < (θ₂ : ℝ) := by linarith [hθ₂.1]
  rw [← awLimitPotential_symm h1 hθ₁.2, ← awLimitPotential_symm h2 hθ₂.2]
  refine strictAntiOn_awLimitPotential ?_ ?_ ?_
  · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
    exact ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
    exact ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
  · change ((unitInterval.symm θ₂ : unitInterval) : ℝ) <
      ((unitInterval.symm θ₁ : unitInterval) : ℝ)
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith [show (θ₁ : ℝ) < (θ₂ : ℝ) from hlt]

/-- For every `1 ≤ N`, `awMean N` is continuous on `(0, 1)`. -/
theorem continuousOn_awMean {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (awMean N) {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) < 1} := by
  let S : Set unitInterval := {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) < 1}
  let r : unitInterval → ℝ := fun θ ↦ (1 - (θ : ℝ)) / (θ : ℝ)
  have hr_cont : ContinuousOn r S :=
    (continuous_const.sub continuous_subtype_val).continuousOn.div
      continuous_subtype_val.continuousOn fun _ hθ ↦ ne_of_gt hθ.1
  have hsum_cont_gen : ∀ M : ℕ, ContinuousOn (fun θ ↦ ∑ j ∈ Finset.range M, r θ ^ j) S := by
    intro M
    induction M with
    | zero => simp [continuousOn_const]
    | succ k ih => simp only [Finset.sum_range_succ]; exact ih.add (hr_cont.pow k)
  have hsum_cont := hsum_cont_gen N
  have hnum_cont : ContinuousOn (fun θ ↦ 2 * (∑ j ∈ Finset.range N, r θ ^ j) ^ 2 *
      (r θ ^ (N + 1) + r θ ^ N + r θ + 1)) S :=
    (continuousOn_const.mul (hsum_cont.pow 2)).mul
      ((((hr_cont.pow (N + 1)).add (hr_cont.pow N)).add hr_cont).add continuousOn_const)
  have hden_cont : ContinuousOn (fun θ ↦ r θ ^ (2 * N) + r θ ^ (N - 1)) S :=
    (hr_cont.pow (2 * N)).add (hr_cont.pow (N - 1))
  refine (hnum_cont.div hden_cont fun θ hθ ↦ ?_).congr fun θ hθ ↦
    aw_meanSwitchingTime_poly_ratio hN hθ.1 hθ.2
  have hr0 : 0 < r θ := div_pos (sub_pos.mpr hθ.2) hθ.1
  positivity

/-- For every `1 ≤ N` and `θ ∈ (0, 1)`, `0 < awMean N θ`. -/
theorem awMean_pos_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) : 0 < awMean N θ := by
  rw [aw_meanSwitchingTime_poly_ratio hN hθ0 hθ1]
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr0 : 0 < r := div_pos (sub_pos.mpr hθ1) hθ0
  have hsum_ge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range N, r ^ j := by
    simpa only [pow_zero] using Finset.single_le_sum (f := fun j ↦ r ^ j)
      (fun _ _ ↦ pow_nonneg hr0.le _) (Finset.mem_range.mpr (by omega : 0 < N))
  have hsum_pos : 0 < ∑ j ∈ Finset.range N, r ^ j := zero_lt_one.trans_le hsum_ge1
  have hnum_pos : 0 < 2 * (∑ j ∈ Finset.range N, r ^ j) ^ 2 *
      (r ^ (N + 1) + r ^ N + r + 1) := by positivity
  have hden_pos : 0 < r ^ (2 * N) + r ^ (N - 1) := by positivity
  exact div_pos hnum_pos hden_pos

end AlternatingWellsRegularity

/-! ### Section 3.5 Case `a* ≠ 1 - b*`: Unique Global Maximizer on `[a*, b*]` -/

section AsymmetricSupport

private lemma aw_support_assumptions (μ : Measure unitInterval)
    {aStar bStar : unitInterval} (ha0 : 0 < (aStar : ℝ)) (hb1 : (bStar : ℝ) < 1)
    (hsub : Measure.support μ ⊆ Set.Icc aStar bStar) :
    (∀ᶠ N in atTop, AEMeasurable (awMean N) μ ∧ ∀ θ ∈ Measure.support μ, 0 < awMean N θ) ∧
      TendstoUniformlyOn (fun N ↦ scaledLogMean N (awMean N)) awLimitPotential atTop
        (Measure.support μ) ∧
      ContinuousOn awLimitPotential (Measure.support μ) := by
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hIcc_ae : ∀ᵐ θ ∂μ, θ ∈ Set.Icc aStar bStar := hsupp_ae.mono fun _ h ↦ hsub h
  have hμ_eq : μ.restrict (Set.Icc aStar bStar) = μ :=
    Measure.restrict_eq_self_of_ae_mem hIcc_ae
  have hIcc_sub : Set.Icc aStar bStar ⊆ {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) < 1} :=
    fun _ hθ ↦ ⟨lt_of_lt_of_le ha0 hθ.1, lt_of_le_of_lt hθ.2 hb1⟩
  have hsupp_Ioo : Measure.support μ ⊆ Set.Ioo (0 : unitInterval) 1 := fun θ hθ ↦
    ⟨Subtype.coe_lt_coe.mp (lt_of_lt_of_le ha0 (hsub hθ).1),
      Subtype.coe_lt_coe.mp (lt_of_le_of_lt (hsub hθ).2 hb1)⟩
  refine ⟨(eventually_ge_atTop 1).mono fun N hN ↦ ⟨?_, fun θ hθ ↦ ?_⟩,
    (tendstoUniformlyOn_aw_scaledLogMean ha0 hb1).mono hsub,
    continuousOn_awLimitPotential.mono hsupp_Ioo⟩
  · rw [← hμ_eq]
    exact ((continuousOn_awMean hN).mono hIcc_sub).aemeasurable measurableSet_Icc
  · exact awMean_pos_of_mem_Ioo hN (lt_of_lt_of_le ha0 (hsub hθ).1)
      (lt_of_le_of_lt (hsub hθ).2 hb1)

/-- **Section 3.5 Case `a* < 1 - b*`** (line 1110): when `supp(μ) ⊆ [a*, b*]` is nontrivial,
`a* ∈ supp(μ)`, `0 < a*`, `b* < 1`, and `a* < 1 - b*`, emerging dominance holds at `{a*}` with
weight `1`. -/
theorem aw_emergingDominance_of_lt_symm (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (aStar bStar : unitInterval) (ha0 : 0 < (aStar : ℝ)) (hb1 : (bStar : ℝ) < 1)
    (hmem : aStar ∈ Measure.support μ)
    (hsub : Measure.support μ ⊆ Set.Icc aStar bStar)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hlt : (aStar : ℝ) < 1 - (bStar : ℝ)) :
    IsEmergingDominance μ awMean (fun _ : Fin 1 ↦ aStar) (fun _ ↦ 1) := by
  obtain ⟨hm, hunif, hcont⟩ := aw_support_assumptions μ ha0 hb1 hsub
  have ha_le_b : (aStar : ℝ) ≤ (bStar : ℝ) := (hsub hmem).2
  have ha_half : (aStar : ℝ) ≤ 1 / 2 := by linarith
  refine emergingDominance_of_unique_max_on_support μ awMean awLimitPotential
    hm hunif hcont aStar hmem hnontriv ?_
  intro θ hθ hne
  have hθ_cc : θ ∈ Set.Icc aStar bStar := hsub hθ
  have ha_lt_θ : (aStar : ℝ) < (θ : ℝ) :=
    lt_of_le_of_ne hθ_cc.1 (fun h ↦ hne (Subtype.ext h.symm))
  rcases le_total (θ : ℝ) (1 / 2) with hle | hge
  · exact strictAntiOn_awLimitPotential ⟨ha0, ha_half⟩
      ⟨lt_of_lt_of_le ha0 hθ_cc.1, hle⟩ ha_lt_θ
  · have hθ0 : 0 < (θ : ℝ) := lt_of_lt_of_le ha0 hθ_cc.1
    have hθ1 : (θ : ℝ) < 1 := lt_of_le_of_lt hθ_cc.2 hb1
    rw [← awLimitPotential_symm hθ0 hθ1]
    refine strictAntiOn_awLimitPotential ⟨ha0, ha_half⟩ ?_ ?_
    · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
      exact ⟨by linarith, by linarith⟩
    · change (aStar : ℝ) < ((unitInterval.symm θ : unitInterval) : ℝ)
      rw [unitInterval.coe_symm_eq]
      have hθ_le_b : (θ : ℝ) ≤ (bStar : ℝ) := hθ_cc.2
      linarith

/-- **Section 3.5 Case `a* > 1 - b*`** (line 1110): when `supp(μ) ⊆ [a*, b*]` is nontrivial,
`b* ∈ supp(μ)`, `0 < a*`, `b* < 1`, and `1 - b* < a*`, emerging dominance holds at `{b*}` with
weight `1`. -/
theorem aw_emergingDominance_of_gt_symm (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (aStar bStar : unitInterval) (ha0 : 0 < (aStar : ℝ)) (hb1 : (bStar : ℝ) < 1)
    (hmem : bStar ∈ Measure.support μ)
    (hsub : Measure.support μ ⊆ Set.Icc aStar bStar)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hgt : 1 - (bStar : ℝ) < (aStar : ℝ)) :
    IsEmergingDominance μ awMean (fun _ : Fin 1 ↦ bStar) (fun _ ↦ 1) := by
  obtain ⟨hm, hunif, hcont⟩ := aw_support_assumptions μ ha0 hb1 hsub
  have ha_le_b : (aStar : ℝ) ≤ (bStar : ℝ) := (hsub hmem).1
  have hb_half : 1 / 2 ≤ (bStar : ℝ) := by linarith
  refine emergingDominance_of_unique_max_on_support μ awMean awLimitPotential
    hm hunif hcont bStar hmem hnontriv ?_
  intro θ hθ hne
  have hθ_cc : θ ∈ Set.Icc aStar bStar := hsub hθ
  have hθ_lt_b : (θ : ℝ) < (bStar : ℝ) :=
    lt_of_le_of_ne hθ_cc.2 (fun h ↦ hne (Subtype.ext h))
  rcases le_total (1 / 2) (θ : ℝ) with hge | hle
  · exact strictMonoOn_awLimitPotential ⟨hge, lt_of_le_of_lt hθ_cc.2 hb1⟩
      ⟨hb_half, hb1⟩ hθ_lt_b
  · have hθ0 : 0 < (θ : ℝ) := lt_of_lt_of_le ha0 hθ_cc.1
    have hθ1 : (θ : ℝ) < 1 := lt_of_le_of_lt hθ_cc.2 hb1
    rw [← awLimitPotential_symm hθ0 hθ1]
    refine strictMonoOn_awLimitPotential ?_ ⟨hb_half, hb1⟩ ?_
    · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
      exact ⟨by linarith, by linarith⟩
    · change ((unitInterval.symm θ : unitInterval) : ℝ) < (bStar : ℝ)
      rw [unitInterval.coe_symm_eq]
      have ha_le_θ : (aStar : ℝ) ≤ (θ : ℝ) := hθ_cc.1
      linarith

end AsymmetricSupport

/-! ### Section 3.5 Case `a* = 1 - b*`: Two-Point Boundary Dominance on `ℝ` -/

section SymmetricTwoPoint

/-- Real-line lift of `awMean N` via projection onto `[0, 1]`. -/
noncomputable def awMeanReal (N : ℕ) (θ : ℝ) : ℝ :=
  awMean N (Set.projIcc (0 : ℝ) 1 zero_le_one θ)

theorem awMeanReal_def (N : ℕ) (θ : ℝ) :
    awMeanReal N θ = awMean N (Set.projIcc (0 : ℝ) 1 zero_le_one θ) := by rfl

@[simp, grind =]
theorem awMeanReal_apply (N : ℕ) (θ : ℝ) :
    awMeanReal N θ = awMean N (Set.projIcc (0 : ℝ) 1 zero_le_one θ) := by rfl

theorem awMeanReal_of_mem (N : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    awMeanReal N θ = awMean N ⟨θ, hθ⟩ := by
  rw [awMeanReal_def, Set.projIcc_of_mem zero_le_one hθ]

/-- Reflection symmetry `awMeanReal N (1 - θ) = awMeanReal N θ` on `(0, 1)`. -/
theorem awMeanReal_symm (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    awMeanReal N (1 - θ) = awMeanReal N θ := by
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
  have h1θ : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [awMeanReal_of_mem N h1θ, awMeanReal_of_mem N hθ]
  have hsymm : (⟨1 - θ, h1θ⟩ : unitInterval) = unitInterval.symm ⟨θ, hθ⟩ := by
    ext; simp [unitInterval.coe_symm_eq]
  rw [hsymm]
  exact awMean_symm N hθ0 hθ1

/-- Real-line limiting exponential growth rate `h(θ) = |log ((1 - θ) / θ)|`. -/
noncomputable def awLimitPotentialReal (θ : ℝ) : ℝ :=
  |Real.log ((1 - θ) / θ)|

theorem awLimitPotentialReal_def (θ : ℝ) :
    awLimitPotentialReal θ = |Real.log ((1 - θ) / θ)| := by rfl

@[simp, grind =]
theorem awLimitPotentialReal_apply (θ : ℝ) :
    awLimitPotentialReal θ = |Real.log ((1 - θ) / θ)| := by rfl

/-- `awLimitPotentialReal` is not differentiable at `1 / 2`, so the `C^1` hypothesis of Theorem 3
does not apply verbatim across `[a*, b*]` containing `1 / 2` without exploiting reflection
symmetry. -/
theorem awLimitPotentialReal_not_differentiableAt_half :
    ¬ DifferentiableAt ℝ awLimitPotentialReal (1 / 2) := by
  intro hdiff
  set d := deriv awLimitPotentialReal (1 / 2)
  have hd : HasDerivAt awLimitPotentialReal d (1 / 2) := hdiff.hasDerivAt
  have hg : HasDerivAt (fun θ : ℝ ↦ (1 - θ) / θ) (-4) (1 / 2) := by
    convert (((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2))).div
      (hasDerivAt_id' (1 / 2)) (by norm_num : (1 / 2 : ℝ) ≠ 0)) using 1
    norm_num
  have hf : HasDerivAt (fun θ : ℝ ↦ Real.log ((1 - θ) / θ)) (-4) (1 / 2) := by
    convert hg.log (by norm_num : (1 - (1 / 2 : ℝ)) / (1 / 2) ≠ 0) using 1
    norm_num
  have h_half : awLimitPotentialReal (1 / 2) = Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2)) := by
    norm_num [awLimitPotentialReal_apply]
  have h_lt : awLimitPotentialReal =ᶠ[𝓝[Iio (1 / 2)] (1 / 2)]
      fun θ ↦ Real.log ((1 - θ) / θ) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθ
    have hge1 : 1 ≤ (1 - θ) / θ := (one_le_div hθ.1).mpr (by linarith [hθ.2])
    rw [awLimitPotentialReal_apply, abs_of_nonneg (Real.log_nonneg hge1)]
  have h_gt : awLimitPotentialReal =ᶠ[𝓝[Ioi (1 / 2)] (1 / 2)]
      fun θ ↦ -Real.log ((1 - θ) / θ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with θ hθ
    have h0 : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ.2) (by linarith [hθ.1])
    have hle1 : (1 - θ) / θ ≤ 1 := (div_le_one (by linarith [hθ.1])).mpr (by linarith [hθ.1])
    rw [awLimitPotentialReal_apply, abs_of_nonpos (Real.log_nonpos h0.le hle1)]
  have hd_left : HasDerivWithinAt awLimitPotentialReal (-4) (Iio (1 / 2)) (1 / 2) :=
    hf.hasDerivWithinAt.congr_of_eventuallyEq h_lt h_half
  have hd_right : HasDerivWithinAt awLimitPotentialReal 4 (Ioi (1 / 2)) (1 / 2) := by
    have hnf : HasDerivWithinAt (-fun θ : ℝ ↦ Real.log ((1 - θ) / θ))
        4 (Ioi (1 / 2)) (1 / 2) := by
      simpa only [neg_neg] using (hf.neg.hasDerivWithinAt (s := Ioi (1 / 2)))
    exact hnf.congr_of_eventuallyEq h_gt (by norm_num [awLimitPotentialReal_apply])
  have h1 : d = -4 := by
    have heq := (uniqueDiffWithinAt_Iio (1 / 2 : ℝ)).eq hd.hasDerivWithinAt hd_left
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  have h2 : d = 4 := by
    have heq := (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)).eq hd.hasDerivWithinAt hd_right
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  linarith

/-- **Section 3.5 Case `a* = 1 - b*`** (lines 1111–1115): when `μ` has continuous density `g_μ`
on `[a, b]` with `0 < a < 1 / 2`, `a + b = 1`, `g_μ ≥ 0`, and `g_μ(a), g_μ(b) > 0`, emerging
dominance holds at `{a, b}` with weights `g_μ(a) / (g_μ(a) + g_μ(b))` and
`g_μ(b) / (g_μ(a) + g_μ(b))`. -/
theorem aw_emergingDominance_two_point {a b : ℝ} (ha0 : 0 < a) (ha_half : a < 1 / 2)
    (hab_symm : a + b = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    (hga_pos : 0 < g_μ a) (hgb_pos : 0 < g_μ b) :
    IsEmergingDominance μ awMeanReal ![a, b]
      ![g_μ a / (g_μ a + g_μ b), g_μ b / (g_μ a + g_μ b)] := by
  have hb1 : b < 1 := by linarith
  have hab : a < b := by linarith
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  let aI : unitInterval := ⟨a, ⟨ha0.le, by linarith⟩⟩
  let bI : unitInterval := ⟨b, ⟨by linarith, hb1.le⟩⟩
  have hmem_unit : ∀ {θ : ℝ}, θ ∈ Icc a b → θ ∈ Icc (0 : ℝ) 1 := fun hθ ↦
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have haw_eq : ∀ x : unitInterval, awLimitPotentialReal (x : ℝ) = awLimitPotential x :=
    fun x ↦ by rw [awLimitPotentialReal_apply, awLimitPotential_def]
  have hm : ∀ᶠ N in atTop, ContinuousOn (awMeanReal N) (Icc a b) ∧
      ∀ θ ∈ Icc a b, 0 < awMeanReal N θ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine ⟨?_, fun θ hθ ↦ ?_⟩
    · refine (continuousOn_awMean hN).comp continuous_projIcc.continuousOn fun θ hθ ↦ ?_
      rw [Set.mem_ofPred_eq, Set.projIcc_of_mem zero_le_one (hmem_unit hθ)]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · rw [awMeanReal_of_mem N (hmem_unit hθ)]
      exact awMean_pos_of_mem_Ioo hN (by linarith [hθ.1]) (by linarith [hθ.2])
  have hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (awMeanReal N))
      awLimitPotentialReal atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_aw_scaledLogMean (a := aI) (b := bI) ha0 hb1) ε hε
    filter_upwards [hu] with N hN θ hθ
    have h1 := hN ⟨θ, hmem_unit hθ⟩ ⟨hθ.1, hθ.2⟩
    have h_eq : scaledLogMean N (awMeanReal N) θ =
        scaledLogMean N (awMean N) ⟨θ, hmem_unit hθ⟩ := by
      simp only [scaledLogMean_apply, awMeanReal_of_mem N (hmem_unit hθ)]
    rw [h_eq, haw_eq ⟨θ, hmem_unit hθ⟩]
    exact h1
  have hh_cont : ContinuousOn awLimitPotentialReal (Icc a b) := by
    have hcomp : ContinuousOn
        (fun θ : ℝ ↦ awLimitPotential (Set.projIcc (0 : ℝ) 1 zero_le_one θ)) (Icc a b) := by
      refine continuousOn_awLimitPotential.comp continuous_projIcc.continuousOn fun θ hθ ↦ ?_
      rw [Set.projIcc_of_mem zero_le_one (hmem_unit hθ), Set.mem_Ioo, ← Subtype.coe_lt_coe,
        ← Subtype.coe_lt_coe]
      exact ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
    refine hcomp.congr fun θ hθ ↦ ?_
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one (hmem_unit hθ), ← haw_eq ⟨θ, hmem_unit hθ⟩]
  have hsupp_sub : Measure.support μ ⊆ Icc a b :=
    (compl_Icc_measure_zero_and_support_subset hμ_dens).2
  have hh_eq : awLimitPotentialReal a = awLimitPotentialReal b := by
    have ha_symm : bI = unitInterval.symm aI := by
      ext; simp [unitInterval.coe_symm_eq, aI, bI]; linarith
    calc awLimitPotentialReal a = awLimitPotential aI := haw_eq aI
      _ = awLimitPotential (unitInterval.symm aI) :=
          (awLimitPotential_symm ha0 (by linarith)).symm
      _ = awLimitPotential bI := by rw [ha_symm]
      _ = awLimitPotentialReal b := (haw_eq bI).symm
  have hmax : ∀ θ ∈ Measure.support μ, θ ≠ a → θ ≠ b →
      awLimitPotentialReal θ < awLimitPotentialReal a := by
    intro θ hθ hnea hneb
    have hθ_cc := hsupp_sub hθ
    let θI : unitInterval := ⟨θ, hmem_unit hθ_cc⟩
    rw [haw_eq θI, haw_eq aI]
    rcases le_total θ (1 / 2) with hle | hge
    · refine strictAntiOn_awLimitPotential ⟨ha0, ha_half.le⟩ ⟨by linarith [hθ_cc.1], hle⟩ ?_
      change (aI : ℝ) < (θI : ℝ)
      exact lt_of_le_of_ne hθ_cc.1 hnea.symm
    · have hlt_b : awLimitPotential θI < awLimitPotential bI := by
        refine strictMonoOn_awLimitPotential ⟨hge, by linarith [hθ_cc.2]⟩ ⟨by linarith, hb1⟩ ?_
        change (θI : ℝ) < (bI : ℝ)
        exact lt_of_le_of_ne hθ_cc.2 hneb
      have ha_eq_b : awLimitPotential aI = awLimitPotential bI := by
        rw [← haw_eq aI, ← haw_eq bI, hh_eq]
      rwa [ha_eq_b]
  set c₀ : ℝ := g_μ b / g_μ a
  have hc₀_pos : 0 < c₀ := div_pos hgb_pos hga_pos
  have hB01 : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (awMeanReal N)
          (Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ) /
        occupationIntegral μ (awMeanReal N)
          (Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ) -
        c₀| ≤ ε := by
    intro ε hε
    let F : ℝ → ℝ := fun s ↦ (g_μ b + s) / (g_μ a - s)
    have hF0 : F 0 = c₀ := by simp [F, c₀]
    have hF_cont : ContinuousAt F 0 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by linarith)
    obtain ⟨t₁, ht₁_pos, ht₁⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
    set t := min (t₁ / 2) (min (g_μ a / 2) (g_μ b / 2))
    have ht_pos : 0 < t := by positivity
    have ht_t₁ : t ≤ t₁ / 2 := min_le_left _ _
    have ht_ga : t ≤ g_μ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_gb : t ≤ g_μ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hFt_hi : |F t - c₀| < ε := by
      have h1 := ht₁ (show dist t 0 < t₁ by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
      rwa [Real.dist_eq, hF0] at h1
    have hFt_lo : |F (-t) - c₀| < ε := by
      have h1 := ht₁ (show dist (-t) 0 < t₁ by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; linarith)
      rwa [Real.dist_eq, hF0] at h1
    obtain ⟨δg_a, hδg_a_pos, hδg_a⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont a ha_mem) t ht_pos
    obtain ⟨δg_b, hδg_b_pos, hδg_b⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont b hb_mem) t ht_pos
    have hδ_lim_pos : 0 < min ((b - a) / 2) (min δg_a δg_b) := by
      have : 0 < (b - a) / 2 := by linarith
      positivity
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ_lim_pos] with
      δ (hδ_pos : 0 < δ) hδ_Ioo
    have hδ_lt : δ < min ((b - a) / 2) (min δg_a δg_b) := hδ_Ioo.2
    have hδ_ba : δ < (b - a) / 2 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_ga : δ < δg_a := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_gb : δ < δg_b := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _))
    have hball_a_eq : Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ = Ico a (a + δ) := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ico]
      refine ⟨fun ⟨x, hd, hx⟩ ↦ hx ▸ ?_, fun ⟨hay, hyd⟩ ↦ ⟨⟨y, ⟨hay, by linarith⟩⟩, ?_, rfl⟩⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr x.2.1)] at hd; exact ⟨x.2.1, by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hay)]; linarith
    have hball_b_eq : Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ = Ioc (b - δ) b := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ioc]
      refine ⟨fun ⟨x, hd, hx⟩ ↦ hx ▸ ?_, fun ⟨hdy, hyb⟩ ↦ ⟨⟨y, ⟨by linarith, hyb⟩⟩, ?_, rfl⟩⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr x.2.2)] at hd; exact ⟨by linarith, x.2.2⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyb)]; linarith
    have hIco_sub : Ico a (a + δ) ⊆ Icc a b := fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2]⟩
    have hIoc_sub : Ioc (b - δ) b ⊆ Icc a b := fun θ hθ ↦ ⟨by linarith [hθ.1], hθ.2⟩
    have hga_bnd : ∀ θ ∈ Ico a (a + δ), g_μ a - t ≤ g_μ θ ∧ g_μ θ ≤ g_μ a + t := fun θ hθ ↦ by
      have h1 := hδg_a (hIco_sub hθ) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]; linarith [hθ.2])
      rw [Real.dist_eq] at h1
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    have hgb_bnd : ∀ θ ∈ Ioc (b - δ) b, g_μ b - t ≤ g_μ θ ∧ g_μ θ ≤ g_μ b + t := fun θ hθ ↦ by
      have h1 := hδg_b (hIoc_sub hθ) (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith [hθ.1])
      rw [Real.dist_eq] at h1
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    filter_upwards [hm] with N ⟨hcontN, hposN⟩
    have hint_m : IntegrableOn (awMeanReal N) (Ico a (a + δ)) :=
      (hcontN.integrableOn_Icc).mono_set hIco_sub
    have hint_m_b : IntegrableOn (awMeanReal N) (Ioc (b - δ) b) :=
      (hcontN.integrableOn_Icc).mono_set hIoc_sub
    have hint_gm_a : IntegrableOn (fun θ ↦ g_μ θ * awMeanReal N θ) (Ico a (a + δ)) :=
      ((hg_cont.mul hcontN).integrableOn_Icc).mono_set hIco_sub
    have hint_gm_b : IntegrableOn (fun θ ↦ g_μ θ * awMeanReal N θ) (Ioc (b - δ) b) :=
      ((hg_cont.mul hcontN).integrableOn_Icc).mono_set hIoc_sub
    have hint_symm : ∫ θ in Ioc (b - δ) b, awMeanReal N θ =
        ∫ θ in Ico a (a + δ), awMeanReal N θ := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : b - δ ≤ b),
        ← intervalIntegral.integral_of_le (by linarith : a ≤ a + δ)]
      have hcongr : ∫ θ in (b - δ)..b, awMeanReal N θ =
          ∫ θ in (b - δ)..b, awMeanReal N (1 - θ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by linarith : b - δ ≤ b)] at hθ
        exact (awMeanReal_symm N (by linarith [hθ.1]) (by linarith [hθ.2])).symm
      rw [hcongr, intervalIntegral.integral_comp_sub_left (awMeanReal N) 1,
        show (1 : ℝ) - b = a by linarith, show (1 : ℝ) - (b - δ) = a + δ by linarith]
    set Ia := ∫ θ in Ico a (a + δ), awMeanReal N θ
    have hIa_pos : 0 < Ia := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ico fun θ hθ ↦ (hposN θ (hIco_sub hθ)).le)
        hint_m).mpr ?_
      refine lt_of_lt_of_le ?_ (measure_mono fun θ hθ ↦
        ⟨Function.mem_support.mpr (hposN θ (hIco_sub hθ)).ne', hθ⟩)
      rw [Real.volume_Ico, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    rw [hball_a_eq, hball_b_eq,
      occupationIntegral_eq_setIntegral_mul hμ_dens hg_cont hg_nn hIco_sub measurableSet_Ico,
      occupationIntegral_eq_setIntegral_mul hμ_dens hg_cont hg_nn hIoc_sub measurableSet_Ioc]
    have hden_lo : (g_μ a - t) * Ia ≤ ∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_m.const_mul _) hint_gm_a measurableSet_Ico fun θ hθ ↦
        mul_le_mul_of_nonneg_right (hga_bnd θ hθ).1 (hposN θ (hIco_sub hθ)).le
    have hden_hi : ∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ ≤ (g_μ a + t) * Ia := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_gm_a (hint_m.const_mul _) measurableSet_Ico fun θ hθ ↦
        mul_le_mul_of_nonneg_right (hga_bnd θ hθ).2 (hposN θ (hIco_sub hθ)).le
    have hnum_lo : (g_μ b - t) * Ia ≤ ∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ := by
      rw [← hint_symm, ← integral_const_mul]
      exact setIntegral_mono_on (hint_m_b.const_mul _) hint_gm_b measurableSet_Ioc
        fun θ hθ ↦ mul_le_mul_of_nonneg_right (hgb_bnd θ hθ).1 (hposN θ (hIoc_sub hθ)).le
    have hnum_hi : ∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ ≤ (g_μ b + t) * Ia := by
      rw [← hint_symm, ← integral_const_mul]
      exact setIntegral_mono_on hint_gm_b (hint_m_b.const_mul _) measurableSet_Ioc
        fun θ hθ ↦ mul_le_mul_of_nonneg_right (hgb_bnd θ hθ).2 (hposN θ (hIoc_sub hθ)).le
    have h1 : (∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ) /
        (∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ) ≤ F t := by
      have hden_pos : 0 < (g_μ a - t) * Ia := mul_pos (by linarith) hIa_pos
      calc (∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ) /
            (∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ)
          ≤ ((g_μ b + t) * Ia) / ((g_μ a - t) * Ia) :=
            div_le_div₀ (by positivity) hnum_hi hden_pos hden_lo
        _ = F t := by dsimp only [F]; field_simp [hIa_pos.ne']
    have h2 : F (-t) ≤ (∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ) /
        (∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ) := by
      have hden_pos : 0 < ∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ :=
        lt_of_lt_of_le (mul_pos (by linarith) hIa_pos) hden_lo
      have hbt_nn : 0 ≤ (g_μ b - t) * Ia := mul_nonneg (by linarith) hIa_pos.le
      have hFneg : F (-t) = (g_μ b - t) / (g_μ a + t) := by dsimp only [F]; ring
      calc F (-t) = ((g_μ b - t) * Ia) / ((g_μ a + t) * Ia) := by
            rw [hFneg]; field_simp [hIa_pos.ne']
        _ ≤ (∫ θ in Ioc (b - δ) b, g_μ θ * awMeanReal N θ) /
              (∫ θ in Ico a (a + δ), g_μ θ * awMeanReal N θ) :=
            div_le_div₀ (hbt_nn.trans hnum_lo) hnum_lo hden_pos hden_hi
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hFt_lo).1], by linarith [(abs_lt.mp hFt_hi).2]⟩
  have hdom := emergingDominance_Icc_of_two_maxima hab μ g_μ hμ_dens hg_cont ha_mem hb_mem
    hab.ne hga_pos hgb_pos awMeanReal hm awLimitPotentialReal hunif hh_cont hmax hh_eq
    hc₀_pos hB01
  have hw_eq : ![1 / (1 + c₀), c₀ / (1 + c₀)] =
      ![g_μ a / (g_μ a + g_μ b), g_μ b / (g_μ a + g_μ b)] := by
    have hga_ne : g_μ a ≠ 0 := hga_pos.ne'
    have hsum_ne : g_μ a + g_μ b ≠ 0 := (add_pos hga_pos hgb_pos).ne'
    have hc1_ne : 1 + c₀ ≠ 0 := by positivity
    ext i
    fin_cases i
    · change 1 / (1 + g_μ b / g_μ a) = g_μ a / (g_μ a + g_μ b); field_simp
    · change (g_μ b / g_μ a) / (1 + g_μ b / g_μ a) = g_μ b / (g_μ a + g_μ b); field_simp
  rwa [← hw_eq]

/-- **Section 3.5 Uniform Case `a* = 1 - b*`** (line 1117): when `μ` has constant density
`(b - a)⁻¹` on `[a, b]` with `0 < a < 1 / 2` and `a + b = 1`, emerging dominance holds at
`![a, b]` with equal weights `![1 / 2, 1 / 2]`. -/
theorem aw_emergingDominance_uniform {a b : ℝ} (ha0 : 0 < a) (ha_half : a < 1 / 2)
    (hab_symm : a + b = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity
      (fun _ ↦ ENNReal.ofReal ((b - a)⁻¹))) :
    IsEmergingDominance μ awMeanReal ![a, b] ![1 / 2, 1 / 2] := by
  have hab_pos : 0 < b - a := by linarith
  have hinv_pos : 0 < (b - a)⁻¹ := inv_pos.mpr hab_pos
  have hdom := aw_emergingDominance_two_point ha0 ha_half hab_symm μ (fun _ ↦ (b - a)⁻¹)
    hμ_dens continuousOn_const (fun _ _ ↦ hinv_pos.le) hinv_pos hinv_pos
  have hw_eq : ![(b - a)⁻¹ / ((b - a)⁻¹ + (b - a)⁻¹),
      (b - a)⁻¹ / ((b - a)⁻¹ + (b - a)⁻¹)] = ![1 / 2, 1 / 2] := by
    have hne : (b - a)⁻¹ ≠ 0 := hinv_pos.ne'
    ext i; fin_cases i <;> · change (b - a)⁻¹ / ((b - a)⁻¹ + (b - a)⁻¹) = 1 / 2; field_simp; ring
  rwa [← hw_eq]

end SymmetricTwoPoint

end Papers.arxiv_2010_13279
