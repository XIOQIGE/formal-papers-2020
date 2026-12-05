module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.ContactTime
public import TauCeti.Probability.StochasticOrder

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Dominance of Threshold Policies

This module formalizes pathwise and first-order stochastic dominance of effort-matched threshold
policies (`arXiv:2009.02053v1`).

## Main declarations

- `matchingThreshold` ($\theta := s + \frac{1}{\beta^i} \int_s^T a_k^i(t)\,dt$): effort-matched
  threshold associated to an admissible open-loop control `a` on $[s, T]$.
- `stochasticDominance_matchingThreshold`: pathwise dominance
  $\tau_\theta(\omega) \le \tau_a(\omega)$ and first-order stochastic dominance on cumulative
  distribution functions.
- `integral_antitone_le_matchingThreshold`, `expectedCost_matchingThreshold_eq`,
  `successProb_le_matchingThreshold`, `lemma_earlier_control`: antitone expectation comparison,
  expected effort invariance, and success-probability / immediate-utility improvement under the
  matched threshold control.
- `integral_antitone_mul_exp_neg_cumRate_le`: layer-cake Fubini comparison comparing general
  admissible controls against full-intensity controls for any nonnegative antitone weight.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Lemma 1 (`CDC_Partial_2M_Locks.tex:405-416`) and
  `Appendix_2M_locks.tex`: effort-matched threshold dominance (`lemma_earlier_control`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Effort-Matched Threshold Construction and Cumulative Rate Dominance -/

/-- Effort-matched threshold $\theta = s + \frac{1}{\beta} \int_s^T a(t)\,dt$ for an open-loop
control `a` starting at `s` with maximum rate `β`. -/
noncomputable def matchingThreshold (β s T : ℝ) (a : OpenLoopPolicy) : ℝ :=
  s + cumRate a s T / β

/-- Definitional unfolding of `matchingThreshold`. -/
theorem matchingThreshold_def (β s T : ℝ) (a : OpenLoopPolicy) :
    matchingThreshold β s T a = s + cumRate a s T / β :=
  rfl

private lemma intervalIntegrable_of_bounds {s T β : ℝ} (hsT : s ≤ T)
    {a : OpenLoopPolicy} (ha_meas : Measurable a)
    (ha_bounds : ∀ t ∈ Set.Icc s T, 0 ≤ a t ∧ a t ≤ β) :
    IntervalIntegrable a volume s T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsT]
  refine IntegrableOn.of_bound measure_Icc_lt_top ha_meas.aestronglyMeasurable β ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (ha_bounds t ht).1]
  exact (ha_bounds t ht).2

/-- Under nonnegative control rates `0 ≤ a ≤ β` on `[s, T]` with `0 < β`, the effort-matched
threshold `matchingThreshold β s T a` lies in `[s, T]`. -/
theorem matchingThreshold_mem_Icc {β s T : ℝ} (hβ : 0 < β) (hsT : s ≤ T)
    {a : OpenLoopPolicy} (ha_meas : Measurable a)
    (ha : ∀ t ∈ Set.Icc s T, 0 ≤ a t ∧ a t ≤ β) :
    matchingThreshold β s T a ∈ Set.Icc s T := by
  have hint := intervalIntegrable_of_bounds hsT ha_meas ha
  have h0 : 0 ≤ cumRate a s T := cumRate_nonneg hsT fun t ht ↦ (ha t ht).1
  have h1 : cumRate a s T ≤ β * (T - s) := by
    have hsub := cumRate_sub_le le_rfl hsT hint (fun t ht ↦ (ha t ht).2)
    rwa [cumRate_self, sub_zero] at hsub
  refine ⟨le_add_of_nonneg_right (div_nonneg h0 hβ.le), ?_⟩
  rw [matchingThreshold_def, ← le_sub_iff_add_le', div_le_iff₀ hβ]
  linarith

/-- For any admissible control `a`, `matchingThreshold (p.maxRate i) s p.horizon a` lies in
`[s, p.horizon]`. -/
theorem matchingThreshold_mem_Icc_of_admissible {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) :
    matchingThreshold (p.maxRate i) s p.horizon a ∈ Set.Icc s p.horizon :=
  matchingThreshold_mem_Icc (hp.maxRate_pos i) hsT ha.measurable
    fun _ ht ↦ ⟨ha.nonneg ht, ha.le_maxRate ht⟩

/-- The effort-matched threshold control $\Gamma_{\theta; s}$ is admissible whenever `a` is
admissible on `[s, p.horizon]`. -/
theorem isAdmissibleControl_matchingThreshold {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (s : ℝ)
    (a : OpenLoopPolicy) :
    IsAdmissibleControl p i s
      (thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)) :=
  isAdmissibleControl_thresholdControl hp i s _

/-- On `[s, T]`, the cumulative effort of `a` is pointwise dominated by that of the effort-matched
threshold control $\Gamma_{\theta; s}$, with equality at $t = T$. -/
theorem cumRate_le_cumRate_matchingThreshold {β s T : ℝ} (hβ : 0 < β) (hsT : s ≤ T)
    {a : OpenLoopPolicy} (ha_meas : Measurable a)
    (ha : ∀ t ∈ Set.Icc s T, 0 ≤ a t ∧ a t ≤ β) :
    (∀ t ∈ Set.Icc s T,
      cumRate a s t ≤ cumRate (thresholdControl β s (matchingThreshold β s T a)) s t) ∧
      cumRate (thresholdControl β s (matchingThreshold β s T a)) s T = cumRate a s T := by
  set θ := matchingThreshold β s T a
  have hint := intervalIntegrable_of_bounds hsT ha_meas ha
  have hmem : θ ∈ Set.Icc s T := matchingThreshold_mem_Icc hβ hsT ha_meas ha
  have hT : cumRate (thresholdControl β s θ) s T = cumRate a s T := by
    rw [cumRate_thresholdControl_of_le hsT hmem.1, min_eq_right hmem.2]
    dsimp only [θ]
    rw [matchingThreshold_def, add_sub_cancel_left, mul_div_cancel₀ _ hβ.ne']
  refine ⟨fun t ht ↦ ?_, hT⟩
  rw [cumRate_thresholdControl_of_le ht.1 hmem.1]
  have hint_t : IntervalIntegrable a volume s t :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))
  rcases le_total t θ with htθ | hθt
  · rw [min_eq_left htθ]
    have hsub := cumRate_sub_le le_rfl ht.1 hint_t
      (fun r hr ↦ (ha r ⟨hr.1, hr.2.trans ht.2⟩).2)
    rwa [cumRate_self, sub_zero] at hsub
  · rw [min_eq_right hθt]
    have heq : β * (θ - s) = cumRate a s T := by
      dsimp only [θ]
      rw [matchingThreshold_def, add_sub_cancel_left, mul_div_cancel₀ _ hβ.ne']
    rw [heq]
    exact cumRate_mono ht.1 ht.2 hint fun r hr ↦ (ha r ⟨ht.1.trans hr.1, hr.2⟩).1

/-! ### Pathwise, Distributional, and Expectation Dominance (Lemma 1) -/

/-- Pathwise contact-time dominance: if $\bar{a}_1(t) \le \bar{a}_2(t)$ for all $t \in [s, T]$,
then $\tau_{a_2}(\omega) \le \tau_{a_1}(\omega)$ for every sample $\omega \in \mathbb{R}$. -/
theorem contactTime_le_of_cumRate_le {T s : ℝ} (hsT : s ≤ T) {a₁ a₂ : OpenLoopPolicy}
    (hle : ∀ t ∈ Set.Icc s T, cumRate a₁ s t ≤ cumRate a₂ s t) (ω : ℝ) :
    contactTime T s a₂ ω ≤ contactTime T s a₁ ω := by
  by_cases hex₁ : ∃ t ∈ Set.Icc s T, ω < cumRate a₁ s t
  · obtain ⟨t₁, ht₁, hlt₁⟩ := hex₁
    have hex₁' : ∃ t ∈ Set.Icc s T, ω < cumRate a₁ s t := ⟨t₁, ht₁, hlt₁⟩
    have hex₂ : ∃ t ∈ Set.Icc s T, ω < cumRate a₂ s t :=
      ⟨t₁, ht₁, hlt₁.trans_le (hle t₁ ht₁)⟩
    rw [contactTime_of_exists hex₁', contactTime_of_exists hex₂]
    exact csInf_le_csInf ⟨s, fun _ ht ↦ ht.1.1⟩ hex₁'
      fun t ht ↦ ⟨ht.1, ht.2.trans_le (hle t ht.1)⟩
  · have heq₁ : contactTime T s a₁ ω = T + 1 := contactTime_of_not_exists hex₁
    rw [heq₁]
    exact contactTime_le_horizon_add_one hsT a₂

/-- Pathwise and first-order stochastic dominance: for any admissible control $a$ on $[s, T]$,
the contact epoch $\tau_\theta$ under the effort-matched threshold control $\Gamma_{\theta; s}$
is pathwise earlier ($\tau_\theta(\omega) \le \tau_a(\omega)$ for all $\omega$) and first-order
stochastically smaller ($\mathrm{cdf}(\tau_a)(x) \le \mathrm{cdf}(\tau_\theta)(x)$) than
$\tau_a$. -/
theorem stochasticDominance_matchingThreshold {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) :
    let θ := matchingThreshold (p.maxRate i) s p.horizon a
    let Γ := thresholdControl (p.maxRate i) s θ
    (∀ ω : ℝ, contactTime p.horizon s Γ ω ≤ contactTime p.horizon s a ω) ∧
    (∀ x : ℝ, (expMeasure 1).real { ω : ℝ | contactTime p.horizon s a ω ≤ x } ≤
      (expMeasure 1).real { ω : ℝ | contactTime p.horizon s Γ ω ≤ x }) ∧
    (∀ x : ℝ,
      ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon s a)) x ≤
        ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon s Γ)) x) := by
  intro θ Γ
  have hdom := (cumRate_le_cumRate_matchingThreshold (hp.maxRate_pos i) hsT ha.measurable
    fun _ ht ↦ ⟨ha.nonneg ht, ha.le_maxRate ht⟩).1
  have hpath : ∀ ω : ℝ, contactTime p.horizon s Γ ω ≤ contactTime p.horizon s a ω :=
    contactTime_le_of_cumRate_le hsT hdom
  have hprob : ∀ x : ℝ, (expMeasure 1).real { ω : ℝ | contactTime p.horizon s a ω ≤ x } ≤
      (expMeasure 1).real { ω : ℝ | contactTime p.horizon s Γ ω ≤ x } := by
    intro x
    have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    exact measureReal_mono (fun ω (hω : contactTime p.horizon s a ω ≤ x) ↦ (hpath ω).trans hω)
  have hcdf : ∀ x : ℝ,
      ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon s a)) x ≤
        ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon s Γ)) x := by
    intro x
    have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hlawΓ : HasLaw (contactTime p.horizon s Γ)
        ((expMeasure 1).map (contactTime p.horizon s Γ)) (expMeasure 1) :=
      { aemeasurable := (measurable_contactTime p.horizon s Γ).aemeasurable
        map_eq := rfl }
    have hlawa : HasLaw (contactTime p.horizon s a)
        ((expMeasure 1).map (contactTime p.horizon s a)) (expMeasure 1) :=
      { aemeasurable := (measurable_contactTime p.horizon s a).aemeasurable
        map_eq := rfl }
    exact hlawΓ.cdf_le_of_ae_le hlawa (ae_of_all _ hpath) x
  exact ⟨hpath, hprob, hcdf⟩

/-- Antitone expectation inequality: for every bounded measurable antitone function
$f : \mathbb{R} \to \mathbb{R}$, $\mathbb{E}[f(\tau_a)] \le \mathbb{E}[f(\tau_\theta)]$. -/
theorem integral_antitone_le_matchingThreshold {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {f : ℝ → ℝ} (hf_anti : Antitone f) (hf_meas : Measurable f)
    {M : ℝ} (hf_bound : ∀ x, |f x| ≤ M) :
    ∫ ω, f (contactTime p.horizon s a ω) ∂(expMeasure 1) ≤
      ∫ ω, f (contactTime p.horizon s
        (thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)) ω)
        ∂(expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  set Γ := thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)
  have hpath := (stochasticDominance_matchingThreshold hp i hsT ha).1
  refine integral_mono ?_ ?_ fun ω ↦ hf_anti (hpath ω)
  · exact Integrable.of_bound
      (hf_meas.comp (measurable_contactTime p.horizon s a)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hf_bound _)
  · exact Integrable.of_bound
      (hf_meas.comp (measurable_contactTime p.horizon s Γ)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hf_bound _)

/-- Expected cost invariance: the expected control effort cost (`expectedCost`) is identical under
`a` and under the effort-matched threshold control $\Gamma_{\theta; s}$. -/
theorem expectedCost_matchingThreshold_eq {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) {s : ℝ} (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) :
    expectedCost p s
        (thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)) =
      expectedCost p s a := by
  have hΓ := isAdmissibleControl_matchingThreshold hp i s a
  have hT := (cumRate_le_cumRate_matchingThreshold (hp.maxRate_pos i) hsT ha.measurable
    fun _ ht ↦ ⟨ha.nonneg ht, ha.le_maxRate ht⟩).2
  rw [expectedCost_eq_one_sub_exp hsT hΓ, expectedCost_eq_one_sub_exp hsT ha, hT]

/-- Success probability improvement: against any admissible opponent strategy profile $\pi$, the
probability of successful contact $P_k^i(z_k^i; a; \pi^j)$ is no greater than under the matched
threshold control $\Gamma_{\theta; s}$. -/
theorem successProb_le_matchingThreshold {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : ℕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    successProb p i k s a π ≤
      successProb p i k s
        (thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)) π := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  set Γ := thresholdControl (p.maxRate i) s (matchingThreshold (p.maxRate i) s p.horizon a)
  have hΓ := isAdmissibleControl_matchingThreshold hp i s a
  obtain ⟨K, hK⟩ := lipschitzOnWith_opponentSurvival hp i k hπ
  have hK_sub : LipschitzOnWith K (opponentSurvival p i k π) (Set.Icc s p.horizon) :=
    hK.mono (fun _ ht ↦ ⟨hs0.trans ht.1, ht.2⟩)
  have heq_a := integral_indicator_contactTime_of_lipschitz hp hsT ha hK_sub
  have heq_Γ := integral_indicator_contactTime_of_lipschitz hp hsT hΓ hK_sub
  have heq_sp_a : successProb p i k s a π =
      ∫ t in s..p.horizon, opponentSurvival p i k π t * Real.exp (-cumRate a s t) * a t := rfl
  have heq_sp_Γ : successProb p i k s Γ π =
      ∫ t in s..p.horizon, opponentSurvival p i k π t * Real.exp (-cumRate Γ s t) * Γ t := rfl
  rw [heq_sp_a, heq_sp_Γ, ← heq_a, ← heq_Γ]
  have hpath := (stochasticDominance_matchingThreshold hp i hsT ha).1
  have hcont_proj : Continuous (fun t : ℝ ↦
      opponentSurvival p i k π (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hK.continuousOn).comp continuous_projIcc
  have hint : ∀ (b : OpenLoopPolicy),
      Integrable (fun ω ↦ if contactTime p.horizon s b ω ≤ p.horizon then
        opponentSurvival p i k π (contactTime p.horizon s b ω) else 0) (expMeasure 1) := by
    intro b
    have hset : MeasurableSet { ω : ℝ | contactTime p.horizon s b ω ≤ p.horizon } :=
      (measurable_contactTime p.horizon s b) measurableSet_Iic
    have heq_proj : (fun ω ↦ if contactTime p.horizon s b ω ≤ p.horizon then
        opponentSurvival p i k π (contactTime p.horizon s b ω) else 0) =
        fun ω ↦ if contactTime p.horizon s b ω ≤ p.horizon then
          opponentSurvival p i k π (Set.projIcc 0 p.horizon hp.horizon_nonneg
            (contactTime p.horizon s b ω)) else 0 := by
      ext ω
      by_cases hle : contactTime p.horizon s b ω ≤ p.horizon
      · have hmem : contactTime p.horizon s b ω ∈ Set.Icc 0 p.horizon :=
          ⟨hs0.trans (contactTime_ge_of_nonneg hsT b), hle⟩
        rw [ite_eq_left hle, ite_eq_left hle, Set.projIcc_of_mem hp.horizon_nonneg hmem]
      · rw [ite_eq_right hle, ite_eq_right hle]
    rw [heq_proj]
    have hmeas : Measurable (fun ω ↦ if contactTime p.horizon s b ω ≤ p.horizon then
        opponentSurvival p i k π (Set.projIcc 0 p.horizon hp.horizon_nonneg
          (contactTime p.horizon s b ω)) else 0) :=
      Measurable.ite hset
        (hcont_proj.measurable.comp (measurable_contactTime p.horizon s b))
        measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases hle : contactTime p.horizon s b ω ≤ p.horizon
    · rw [ite_eq_left hle, Real.norm_of_nonneg (opponentSurvival_pos p i k π _).le]
      have hmem := (Set.projIcc 0 p.horizon hp.horizon_nonneg (contactTime p.horizon s b ω)).2
      exact opponentSurvival_le_one hp i k hπ hmem.1 hmem.2
    · rw [ite_eq_right hle, norm_zero]
      exact zero_le_one
  refine integral_mono (hint a) (hint Γ) fun ω ↦ ?_
  by_cases hle : contactTime p.horizon s a ω ≤ p.horizon
  · have hle_Γ : contactTime p.horizon s Γ ω ≤ p.horizon := (hpath ω).trans hle
    rw [ite_eq_left hle, ite_eq_left hle_Γ]
    exact opponentSurvival_antitone hp i k hπ
      (hs0.trans (contactTime_ge_of_nonneg hsT Γ)) (hpath ω) hle
  · rw [ite_eq_right hle]
    by_cases hle_Γ : contactTime p.horizon s Γ ω ≤ p.horizon
    · rw [ite_eq_left hle_Γ]
      exact (opponentSurvival_pos p i k π _).le
    · rw [ite_eq_right hle_Γ]

/-- Effort-matched threshold dominance: for any lock $k$, state $z$ with
$0 \le z.\mathrm{prevContact} \le T$, admissible control $a$, and admissible opponent strategy
profile $\pi$, the effort-matched threshold policy $\Gamma_{\theta; s}$ dominates $a$ in pathwise
and first-order stochastic order on contact time, preserves expected control cost, increases
success probability, and increases immediate stage utility
$r_k^i(z, a; \pi^{-i}) \le r_k^i(z, \Gamma_{\theta; s}; \pi^{-i})$. -/
theorem lemma_earlier_control {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : ℕ)
    {z : DecisionState} (hz0 : 0 ≤ z.prevContact) (hzT : z.prevContact ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i z.prevContact a)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    let θ := matchingThreshold (p.maxRate i) z.prevContact p.horizon a
    let Γ := thresholdControl (p.maxRate i) z.prevContact θ
    IsAdmissibleControl p i z.prevContact Γ ∧
    (∀ ω : ℝ, contactTime p.horizon z.prevContact Γ ω ≤
      contactTime p.horizon z.prevContact a ω) ∧
    (∀ x : ℝ,
      ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon z.prevContact a)) x ≤
        ProbabilityTheory.cdf ((expMeasure 1).map (contactTime p.horizon z.prevContact Γ)) x) ∧
    expectedCost p z.prevContact Γ = expectedCost p z.prevContact a ∧
    successProb p i k z.prevContact a π ≤ successProb p i k z.prevContact Γ π ∧
    stageUtility p i k z a π ≤ stageUtility p i k z Γ π := by
  intro θ Γ
  have hΓ := isAdmissibleControl_matchingThreshold hp i z.prevContact a
  have hdom := stochasticDominance_matchingThreshold hp i hzT ha
  have hcost := expectedCost_matchingThreshold_eq hp i hzT ha
  have hsucc := successProb_le_matchingThreshold hp i k hz0 hzT ha hπ
  have hutil : stageUtility p i k z a π ≤ stageUtility p i k z Γ π := by
    rw [stageUtility_def, stageUtility_def]
    split_ifs
    · rw [hcost]
      gcongr
      exact lockReward_nonneg hp i k
    · exact le_rfl
  exact ⟨hΓ, hdom.1, hdom.2.2, hcost, hsucc, hutil⟩

/-! ### Layer-Cake Fubini Comparison for Nonnegative Antitone Weights -/

private lemma integrable_uncurry_ite_lt {s θ M β : ℝ} (hβ : 0 ≤ β)
    {Φ g : ℝ → ℝ} (hΦ : Measurable Φ) (hg : Measurable g)
    (hgb : ∀ t ∈ Set.Icc s θ, ‖g t‖ ≤ β) :
    Integrable (fun q : ℝ × ℝ ↦ if q.2 < Φ q.1 then g q.1 else 0)
      ((volume.restrict (Set.Ioc s θ)).prod (volume.restrict (Set.Ioc 0 M))) := by
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ if q.2 < Φ q.1 then g q.1 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd (hΦ.comp measurable_fst))
      (hg.comp measurable_fst) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable β ?_
  rw [Measure.prod_restrict (Set.Ioc s θ) (Set.Ioc 0 M)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  split_ifs
  · exact hgb q.1 (Set.Ioc_subset_Icc_self hq.1)
  · simp [hβ]

/-- **Layer-cake Fubini comparison**: for any $s \le \theta$, any continuous antitone function
$\varphi : \mathbb{R} \to \mathbb{R}$ with $0 \le \varphi(\theta)$, and any measurable control
$a : \mathbb{R} \to \mathbb{R}$ satisfying $0 \le a(t) \le \beta$ on $[s, \theta]$,
$$\int_s^\theta \varphi(t)\,a(t)\,e^{-\bar{a}(t)}\,dt \le
  \int_s^\theta \varphi(t)\,\beta\,e^{-\beta(t - s)}\,dt.$$
This yields immediate global optimality of full-intensity threshold controls on positive-drift
intervals $[s, \theta^*]$. -/
theorem integral_antitone_mul_exp_neg_cumRate_le {s θ β : ℝ} (hsθ : s ≤ θ) (hβ : 0 ≤ β)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc s θ))
    (hφ_anti : AntitoneOn φ (Set.Icc s θ)) (hφ_nonneg : 0 ≤ φ θ)
    {a : OpenLoopPolicy} (ha_meas : Measurable a)
    (ha_bounds : ∀ t ∈ Set.Icc s θ, 0 ≤ a t ∧ a t ≤ β) :
    ∫ t in s..θ, φ t * (a t * Real.exp (-cumRate a s t)) ≤
      ∫ t in s..θ, φ t * (β * Real.exp (-β * (t - s))) := by
  rcases eq_or_lt_of_le hsθ with rfl | _
  · simp
  set aT : OpenLoopPolicy := fun t ↦ if t ∈ Set.Icc s θ then a t else 0
  have haT_meas : Measurable aT :=
    Measurable.ite measurableSet_Icc ha_meas measurable_const
  have haT_bound : ∀ t : ℝ, ‖aT t‖ ≤ β := fun t ↦ by
    dsimp only [aT]
    split_ifs with ht
    · rw [Real.norm_of_nonneg (ha_bounds t ht).1]
      exact (ha_bounds t ht).2
    · simp [hβ]
  have haT_int : ∀ u v : ℝ, IntervalIntegrable aT volume u v := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top haT_meas.aestronglyMeasurable β
          (ae_of_all _ haT_bound))
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hvu).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top haT_meas.aestronglyMeasurable β
          (ae_of_all _ haT_bound))).symm
  have hcumT_meas : Measurable (cumRate aT s) :=
    (intervalIntegral.continuous_primitive haT_int s).measurable
  have hcumT_eq : ∀ t ∈ Set.Icc s θ, cumRate aT s t = cumRate a s t := fun t ht ↦ by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hr
    exact ite_eq_left ⟨hr.1, hr.2.trans ht.2⟩
  set Φ : ℝ → ℝ := fun t ↦ φ (Set.projIcc s θ hsθ t)
  have hΦ_meas : Measurable Φ :=
    ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).comp continuous_projIcc).measurable
  have hΦ_eq : ∀ t ∈ Set.Icc s θ, Φ t = φ t := fun t ht ↦ by
    dsimp only [Φ]
    rw [Set.projIcc_of_mem hsθ ht]
  have hφ_max : ∀ t ∈ Set.Icc s θ, 0 ≤ φ t ∧ φ t ≤ φ s := fun t ht ↦
    ⟨hφ_nonneg.trans (hφ_anti ht (right_mem_Icc.mpr hsθ) ht.2),
      hφ_anti (left_mem_Icc.mpr hsθ) ht ht.1⟩
  have h0M : 0 ≤ φ s := (hφ_max s (left_mem_Icc.mpr hsθ)).1
  set g₁ : ℝ → ℝ := fun t ↦ aT t * Real.exp (-cumRate aT s t)
  set g₂ : ℝ → ℝ := fun t ↦ β * Real.exp (-β * (t - s))
  have hg₁_meas : Measurable g₁ := haT_meas.mul hcumT_meas.neg.exp
  have hg₂_meas : Measurable g₂ :=
    measurable_const.mul ((measurable_const.mul (measurable_id.sub_const s)).exp)
  have hg₁_bound : ∀ t ∈ Set.Icc s θ, ‖g₁ t‖ ≤ β := fun t ht ↦ by
    have haT_eq : aT t = a t := ite_eq_left ht
    have hnn : 0 ≤ g₁ t := by
      dsimp only [g₁]
      rw [haT_eq]
      exact mul_nonneg (ha_bounds t ht).1 (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hcn : 0 ≤ cumRate aT s t := by
      rw [hcumT_eq t ht]
      exact cumRate_nonneg ht.1 fun r hr ↦ (ha_bounds r ⟨hr.1, hr.2.trans ht.2⟩).1
    have hexp1 : Real.exp (-cumRate aT s t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcn)
    dsimp only [g₁]
    rw [haT_eq]
    calc a t * Real.exp (-cumRate aT s t)
        ≤ a t * 1 := mul_le_mul_of_nonneg_left hexp1 (ha_bounds t ht).1
      _ = a t := mul_one _
      _ ≤ β := (ha_bounds t ht).2
  have hg₂_bound : ∀ t ∈ Set.Icc s θ, ‖g₂ t‖ ≤ β := fun t ht ↦ by
    have hnn : 0 ≤ g₂ t := mul_nonneg hβ (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hneg : -β * (t - s) ≤ 0 := by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hβ (sub_nonneg.mpr ht.1))
    have hexp1 : Real.exp (-β * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
    calc β * Real.exp (-β * (t - s))
        ≤ β * 1 := mul_le_mul_of_nonneg_left hexp1 hβ
      _ = β := mul_one _
  have hcongr_lhs : ∫ t in s..θ, φ t * (a t * Real.exp (-cumRate a s t)) =
      ∫ t in s..θ, φ t * g₁ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hsθ] at ht
    dsimp only [g₁, aT]
    rw [ite_eq_left ht, hcumT_eq t ht]
  rw [hcongr_lhs]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc s θ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (φ s))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hlayer : ∀ (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ t ∈ Set.Icc s θ, ‖g t‖ ≤ β),
      ∫ t in s..θ, φ t * g t =
        ∫ y in (0 : ℝ)..φ s, ∫ t in s..θ, if y < Φ t then g t else 0 := by
    intro g hg_meas hg_bound
    have h_inner_t : ∀ t ∈ Set.Ioc s θ,
        (∫ y in (0 : ℝ)..φ s, if y < Φ t then g t else 0) = φ t * g t := by
      intro t ht
      have ht_cc : t ∈ Set.Icc s θ := Set.Ioc_subset_Icc_self ht
      rw [hΦ_eq t ht_cc]
      have h0φ : 0 ≤ φ t := (hφ_max t ht_cc).1
      have hφs : φ t ≤ φ s := (hφ_max t ht_cc).2
      have hint_y : ∀ u v : ℝ, u ≤ v →
          IntervalIntegrable (fun y ↦ if y < φ t then g t else 0) volume u v := by
        intro u v huv
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
        refine IntegrableOn.of_bound measure_Ioc_lt_top
          (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const).aestronglyMeasurable β
          (ae_of_all _ fun y ↦ ?_)
        split_ifs
        · exact hg_bound t ht_cc
        · simp [hβ]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_y 0 (φ t) h0φ) (hint_y (φ t) (φ s) hφs)
      have h1 : (∫ y in (0 : ℝ)..φ t, if y < φ t then g t else 0) = φ t * g t := by
        rw [intervalIntegral.integral_of_le h0φ]
        have hae : ∀ᵐ y ∂volume, y ∈ Set.Ioc (0 : ℝ) (φ t) →
            (if y < φ t then g t else 0) = g t := by
          have hne : ∀ᵐ y ∂volume, y ≠ φ t := ae_iff.2 (by simp)
          filter_upwards [hne] with y hy_ne hy
          exact ite_eq_left (hy.2.lt_of_ne hy_ne)
        rw [setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le h0φ, sub_zero]
      have h2 : (∫ y in φ t..φ s, if y < φ t then g t else 0) = 0 := by
        have hae : ∀ y ∈ Set.uIcc (φ t) (φ s),
            (if y < φ t then g t else 0) = 0 := by
          intro y hy
          rw [Set.uIcc_of_le hφs] at hy
          exact ite_eq_right (not_lt.mpr hy.1)
        rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_zero]
      rw [← hsplit, h1, h2, add_zero]
    rw [intervalIntegral.integral_of_le hsθ]
    have hcongr_t : ∫ t in Set.Ioc s θ, φ t * g t =
        ∫ t in Set.Ioc s θ, ∫ y in (0 : ℝ)..φ s, if y < Φ t then g t else 0 :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (h_inner_t t ht).symm
    rw [hcongr_t]
    simp_rw [intervalIntegral.integral_of_le h0M, intervalIntegral.integral_of_le hsθ]
    exact integral_integral_swap (integrable_uncurry_ite_lt hβ hΦ_meas hg_meas hg_bound)
  rw [hlayer g₁ hg₁_meas hg₁_bound, hlayer g₂ hg₂_meas hg₂_bound]
  rw [intervalIntegral.integral_of_le h0M, intervalIntegral.integral_of_le h0M]
  simp_rw [intervalIntegral.integral_of_le hsθ]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun y _ ↦ ?_
  · exact (integrable_uncurry_ite_lt (M := φ s) hβ hΦ_meas hg₁_meas hg₁_bound).integral_prod_right
  · exact (integrable_uncurry_ite_lt (M := φ s) hβ hΦ_meas hg₂_meas hg₂_bound).integral_prod_right
  · rw [← intervalIntegral.integral_of_le hsθ, ← intervalIntegral.integral_of_le hsθ]
    set A : Set ℝ := { t ∈ Set.Icc s θ | y < φ t }
    by_cases hA : A.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hA
      have hA' : A.Nonempty := ⟨t₀, ht₀⟩
      have hbddA : BddAbove A := ⟨θ, fun _ ht ↦ ht.1.2⟩
      set τ := sSup A
      have hsτ : s ≤ τ := ht₀.1.1.trans (le_csSup hbddA ht₀)
      have hτθ : τ ≤ θ := csSup_le hA' fun _ ht ↦ ht.1.2
      have h_slice : ∀ (g : ℝ → ℝ),
          (∫ t in s..θ, if y < Φ t then g t else 0) = ∫ t in s..τ, g t := by
        intro g
        rw [intervalIntegral.integral_of_le hsθ, intervalIntegral.integral_of_le hsτ]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc s θ →
            (if y < Φ t then g t else 0) = (Set.Ioc s τ).indicator g t := by
          have hne_τ : ∀ᵐ t ∂volume, t ≠ τ := ae_iff.2 (by simp)
          filter_upwards [hne_τ] with t ht_ne ht_mem
          have ht_cc : t ∈ Set.Icc s θ := Set.Ioc_subset_Icc_self ht_mem
          rw [hΦ_eq t ht_cc]
          rcases lt_or_gt_of_ne ht_ne with htτ | hτt
          · obtain ⟨t', ht'A, htt'⟩ := exists_lt_of_lt_csSup hA' htτ
            have hlt_y : y < φ t := ht'A.2.trans_le (hφ_anti ht_cc ht'A.1 htt'.le)
            rw [ite_eq_left hlt_y, Set.indicator_of_mem (s := Set.Ioc s τ) ⟨ht_mem.1, htτ.le⟩]
          · have hnot : ¬ (y < φ t) := fun hlt_y ↦
              not_le.mpr hτt (le_csSup hbddA ⟨ht_cc, hlt_y⟩)
            rw [ite_eq_right hnot,
              Set.indicator_of_notMem (s := Set.Ioc s τ) (fun hm ↦ not_le.mpr hτt hm.2)]
        rw [setIntegral_congr_ae measurableSet_Ioc hae,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hτθ)]
      rw [h_slice g₁, h_slice g₂]
      let pτ : AcquisitionGameParams := ⟨1, 1, τ, 1, fun _ ↦ β, fun _ _ ↦ 0⟩
      have haT_adm : IsAdmissibleControl pτ 0 s aT := by
        refine ⟨haT_meas, fun t ht ↦ ?_⟩
        by_cases ht' : t ∈ Set.Icc s θ
        · dsimp only [aT]
          rw [ite_eq_left ht']
          exact ha_bounds t ht'
        · dsimp only [aT]
          rw [ite_eq_right ht']
          exact ⟨le_rfl, hβ⟩
      have hg₁_val : ∫ t in s..τ, g₁ t = 1 - Real.exp (-cumRate aT s τ) := by
        have heq1 := integral_exp_neg_cumRate_mul (p := pτ) (i := 0) hsτ haT_adm
        have hcomm : ∫ t in s..τ, g₁ t =
            ∫ t in s..τ, Real.exp (-cumRate aT s t) * aT t :=
          intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g₁]; ring
        rw [hcomm]
        exact heq1
      have hg₂_val : ∫ t in s..τ, g₂ t = 1 - Real.exp (-β * (τ - s)) := by
        let fβ : OpenLoopPolicy := fun _ ↦ β
        have hfβ_adm : IsAdmissibleControl pτ 0 s fβ :=
          ⟨measurable_const, fun _ _ ↦ ⟨hβ, le_rfl⟩⟩
        have heq2 := integral_exp_neg_cumRate_mul (p := pτ) (i := 0) hsτ hfβ_adm
        have hcum_fβ : ∀ t, cumRate fβ s t = β * (t - s) := fun t ↦ by
          simp [fβ, cumRate_def, smul_eq_mul, mul_comm]
        have hcomm : ∫ t in s..τ, g₂ t =
            ∫ t in s..τ, Real.exp (-cumRate fβ s t) * fβ t :=
          intervalIntegral.integral_congr fun t _ ↦ by
            dsimp only [g₂, fβ]
            rw [hcum_fβ t, neg_mul]
            ring
        rw [hcomm, heq2, hcum_fβ τ, neg_mul]
      rw [hg₁_val, hg₂_val]
      have hcum_le : cumRate aT s τ ≤ β * (τ - s) := by
        have hsub := cumRate_sub_le le_rfl hsτ (haT_int s τ)
          (fun r hr ↦ by
            have hr' : r ∈ Set.Icc s θ := ⟨hr.1, hr.2.trans hτθ⟩
            dsimp only [aT]
            rw [ite_eq_left hr']
            exact (ha_bounds r hr').2)
        rwa [cumRate_self, sub_zero] at hsub
      have hexp : Real.exp (-β * (τ - s)) ≤ Real.exp (-cumRate aT s τ) := by
        rw [neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg hcum_le)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      have h_zero : ∀ (g : ℝ → ℝ), (∫ t in s..θ, if y < Φ t then g t else 0) = 0 := by
        intro g
        have hae : ∀ t ∈ Set.uIcc s θ, (if y < Φ t then g t else 0) = 0 := by
          intro t ht
          rw [Set.uIcc_of_le hsθ] at ht
          rw [hΦ_eq t ht]
          have hnot : ¬ (y < φ t) := fun hlt_y ↦ by
            have hmem : t ∈ A := ⟨ht, hlt_y⟩
            rw [hA] at hmem
            exact hmem
          exact ite_eq_right hnot
        rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_zero]
      rw [h_zero g₁, h_zero g₂]

end Papers.arxiv_2009_02053

end
