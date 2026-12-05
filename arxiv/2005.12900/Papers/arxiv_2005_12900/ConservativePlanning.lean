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
import Papers.arxiv_2005_12900.AbsorbingMDP
import Papers.arxiv_2005_12900.PolicyEvaluation

/-!
# Conservative Model-Based Planning Without Reward Perturbation

Formalization under standard Lean axioms of the conservative model-based planning algorithm and
guarantees from Li, Wei, Chi, and Chen (`arXiv:2005.12900v8`), Section 3 (Theorem 2), Section 6.4
(Lemmas 7 and 8), and Appendix B.6–B.7:

- `approxOptActions`, `conservativePolicy`, and `conservativeJointMeasure`: the approximate-optimal
  action sets `{a ∈ A | Q(s, a) > V(s) - ς}`, minimum-index conservative policy `π_c`, and joint
  sample-threshold product measure `genModelMeasure kernel N × Unif(0, ξ)`.
- `lem_upper_bound_picon_Vhat_Vstar` (Lemma 7): deterministic value-gap bound
  `V̂^{π}(s) - V̂^{π_c}(s) ≤ ξ / (1 - γ)` for any policy `π` whenever `0 < ς ≤ ξ`.
- `lem_picon_is_stable` (Lemma 8): with `Unif(0, ξ)`-probability at least `1 - δ`, the
  approximate-optimal action sets `{a | Q̂(s, a) > V̂(s) - ς}` remain unchanged under every
  perturbation `Q` obeying `‖Q - Q̂‖_∞ ≤ ξ δ / (8 |S| |A|)`.
- `thm_sample_compl_conservative_alpha` and `thm_sample_compl_conservative` (Theorem 2):
  high-probability `ε`-optimal value and `γ ε`-optimal Q-value guarantees for conservative
  model-based planning over the full range `0 < ε ≤ 1 / (1 - γ)` with
  `log(|S| |A| / ((1 - γ)² ε δ))`, and `thm_sample_compl_conservative_subhorizon` recovering the
  verbatim `log(|S| |A| / ((1 - γ) ε δ))` factor on `0 < ε ≤ 1 / √(1 - γ)`.

## Source correspondence

`main-results.tex:43-59, 117-129` (Theorem 2), `decouple-no-perturb.tex:1-141` (Lemmas 7 and 8),
and `proof-auxiliary-conservative.tex:1-156` in `arXiv:2005.12900v8`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section ConservativeDefinitions

/-- Set of `ς`-approximately optimal actions `{a ∈ A | Q(s, a) > V(s) - ς}` at state `s`,
where `V(s) = sup_b Q(s, b)`. -/
def approxOptActions {S A : Type*} [Fintype A]
    (Q : S × A → ℝ) (ς : ℝ) (s : S) : Finset A :=
  @Finset.filter A (fun a : A ↦ (⨆ b : A, Q (s, b)) - ς < Q (s, a))
    (Classical.decPred _) Finset.univ

lemma mem_approxOptActions_iff {S A : Type*} [Fintype A]
    (Q : S × A → ℝ) (ς : ℝ) (s : S) (a : A) :
    a ∈ approxOptActions Q ς s ↔ (⨆ b : A, Q (s, b)) - ς < Q (s, a) := by
  classical
  simp [approxOptActions]

lemma approxOptActions_nonempty {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) {ς : ℝ} (hς : 0 < ς) (s : S) :
    (approxOptActions Q ς s).Nonempty := by
  obtain ⟨a₀, _, ha₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset A) (fun a ↦ Q (s, a)) Finset.univ_nonempty
  have hsup : (⨆ b : A, Q (s, b)) = Q (s, a₀) :=
    le_antisymm (ciSup_le fun b ↦ ha₀ b (Finset.mem_univ b))
      (le_ciSup (Finite.bddAbove_range fun b : A ↦ Q (s, b)) a₀)
  refine ⟨a₀, (mem_approxOptActions_iff Q ς s a₀).mpr ?_⟩
  linarith

/-- Conservative policy `π_c(s) = min {a ∈ A | Q(s, a) > V(s) - ς}` with respect to a pre-specified
linear order on `A` (`main-results.tex:53`). For `ς > 0`, the filtered set is always nonempty. -/
def conservativePolicy {S A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    (Q : S × A → ℝ) (ς : ℝ) (s : S) : A :=
  if h : (approxOptActions Q ς s).Nonempty then
    (approxOptActions Q ς s).min' h
  else
    Finset.univ.min' Finset.univ_nonempty

lemma conservativePolicy_mem_approxOptActions {S A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    (Q : S × A → ℝ) {ς : ℝ} (hς : 0 < ς) (s : S) :
    conservativePolicy Q ς s ∈ approxOptActions Q ς s := by
  have hne := approxOptActions_nonempty Q hς s
  simp only [conservativePolicy, hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

lemma conservativePolicy_gap_lt {S A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    (Q : S × A → ℝ) {ς : ℝ} (hς : 0 < ς) (s : S) :
    (⨆ b : A, Q (s, b)) - Q (s, conservativePolicy Q ς s) < ς := by
  have hmem := (mem_approxOptActions_iff Q ς s _).mp
    (conservativePolicy_mem_approxOptActions Q hς s)
  linarith

lemma conservativePolicy_eq_iff_of_pos {S A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    (Q : S × A → ℝ) {ς : ℝ} (hς : 0 < ς) (s : S) (a : A) :
    conservativePolicy Q ς s = a ↔
      (⨆ b : A, Q (s, b)) - ς < Q (s, a) ∧
      ∀ a' : A, a' < a → Q (s, a') ≤ (⨆ b : A, Q (s, b)) - ς := by
  have hne := approxOptActions_nonempty Q hς s
  simp only [conservativePolicy, hne, ↓reduceDIte]
  constructor
  · intro heq
    subst heq
    refine ⟨(mem_approxOptActions_iff Q ς s _).mp (Finset.min'_mem _ hne), fun a' ha' ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem' : a' ∈ approxOptActions Q ς s := (mem_approxOptActions_iff Q ς s a').mpr hlt
    exact (not_le_of_gt ha') (Finset.min'_le _ a' hmem')
  · rintro ⟨ha, hmin⟩
    have ha_mem : a ∈ approxOptActions Q ς s := (mem_approxOptActions_iff Q ς s a).mpr ha
    refine le_antisymm (Finset.min'_le _ a ha_mem) ?_
    by_contra hlt
    push Not at hlt
    have hmem_min : (approxOptActions Q ς s).min' hne ∈ approxOptActions Q ς s :=
      Finset.min'_mem _ hne
    have hgt := (mem_approxOptActions_iff Q ς s _).mp hmem_min
    linarith [hmin _ hlt]

lemma conservativePolicy_congr {S A : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    {Q₁ Q₂ : S × A → ℝ} {ς : ℝ}
    (h : ∀ s : S, approxOptActions Q₁ ς s = approxOptActions Q₂ ς s) :
    conservativePolicy Q₁ ς = conservativePolicy Q₂ ς := by
  ext s
  simp only [conservativePolicy, h s]

/-- Joint probability measure over generative-model samples `ω : GenSample S A N` and the
conservative threshold draw `ς ~ Unif(0, ξ)`. -/
def conservativeJointMeasure {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (ξ : ℝ) :
    Measure (GenSample S A N × ℝ) :=
  (genModelMeasure kernel N).prod (TauCeti.Probability.uniformMeasure 0 ξ)

lemma isProbabilityMeasure_conservativeJointMeasure {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    IsProbabilityMeasure (conservativeJointMeasure kernel N ξ) := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  dsimp only [conservativeJointMeasure]
  infer_instance

end ConservativeDefinitions

section ConservativeValueBound

/-- Deterministic suboptimality of the conservative policy `π_c` inside its own MDP
`M̂ = (S, A, kernelHat, r, γ)`: for any `0 ≤ γ < 1` and `0 < ς`,
`V̂^*(s) - V̂^{π_c}(s) ≤ ς / (1 - γ)`. -/
lemma optValueFn_sub_valueFn_conservativePolicy_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [LinearOrder A] [DecidableEq S]
    (kernelHat : S × A → PMF S) (r : S × A → ℝ) {γ ς : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hς : 0 < ς) (s : S) :
    let πc := conservativePolicy (optQFn kernelHat r γ) ς
    optValueFn kernelHat r γ s - valueFn kernelHat r γ πc s ≤ ς / (1 - γ) := by
  intro πc
  let Pπ := stateMatrix kernelHat πc
  let Vstar := optValueFn kernelHat r γ
  let Vc := valueFn kernelHat r γ πc
  let Δ : S → ℝ := fun s' ↦ Vstar s' - optQFn kernelHat r γ (s', πc s')
  have hPπ : IsStochasticMatrix Pπ := isStochasticMatrix_stateMatrix kernelHat πc
  have hst := hPπ.isSubstochastic
  have hΔ_abs : ∀ s' : S, |Δ s'| ≤ ς := by
    intro s'
    have hnn : 0 ≤ Δ s' :=
      sub_nonneg.mpr (optQFn_le_optValueFn kernelHat r hγ0 hγ1 s' (πc s'))
    have hlt : Δ s' < ς := by
      have hgap := conservativePolicy_gap_lt (optQFn kernelHat r γ) hς s'
      rwa [← optValueFn_eq_iSup_optQFn kernelHat r hγ0 hγ1 s'] at hgap
    rw [abs_of_nonneg hnn]
    exact hlt.le
  have hres_star : (1 - γ • Pπ) *ᵥ Vstar = policyReward r πc + Δ := by
    ext s'
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, policyReward_apply]
    have hQ : optQFn kernelHat r γ (s', πc s') = r (s', πc s') + γ * (Pπ *ᵥ Vstar) s' := by
      rw [optQFn_apply]
      rfl
    dsimp only [Δ, Vstar]
    linarith
  have hres_c : (1 - γ • Pπ) *ᵥ Vc = policyReward r πc := by
    change (1 - γ • Pπ) *ᵥ (neumannSeriesMatrix Pπ γ *ᵥ policyReward r πc) = policyReward r πc
    rw [mulVec_mulVec, one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic hst hγ0 hγ1,
      one_mulVec]
  have hdiff_eq : Vstar - Vc = neumannSeriesMatrix Pπ γ *ᵥ Δ := by
    calc
      Vstar - Vc = 1 *ᵥ (Vstar - Vc) := (one_mulVec _).symm
      _ = (neumannSeriesMatrix Pπ γ * (1 - γ • Pπ)) *ᵥ (Vstar - Vc) := by
            rw [neumannSeriesMatrix_mul_one_sub_smul_of_isSubstochastic hst hγ0 hγ1]
      _ = neumannSeriesMatrix Pπ γ *ᵥ ((1 - γ • Pπ) *ᵥ (Vstar - Vc)) := (mulVec_mulVec _ _ _).symm
      _ = neumannSeriesMatrix Pπ γ *ᵥ Δ := by
            rw [mulVec_sub, hres_star, hres_c, add_sub_cancel_left]
  have habs := abs_neumannSeriesMatrix_mulVec_le hst hγ0 hγ1 hς.le hΔ_abs s
  rw [← hdiff_eq] at habs
  exact (le_abs_self _).trans habs

/-- **Lemma 7 (`arXiv:2005.12900v8`, `decouple-no-perturb.tex:21-31`)**:
for any empirical transition kernel `kernelHat`, reward `r`, discount `0 ≤ γ < 1`, threshold
`0 < ς ≤ ξ`, and any policy `π` (in particular the true optimal policy `π⋆`), the conservative
policy `π_c := conservativePolicy (optQFn kernelHat r γ) ς` satisfies
`V̂^{π}(s) - V̂^{π_c}(s) ≤ ξ / (1 - γ)` for every state `s ∈ S`. -/
theorem lem_upper_bound_picon_Vhat_Vstar {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [LinearOrder A] [DecidableEq S]
    (kernelHat : S × A → PMF S) (r : S × A → ℝ) (π : S → A) {γ ς ξ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hς0 : 0 < ς) (hςξ : ς ≤ ξ) (s : S) :
    let πc := conservativePolicy (optQFn kernelHat r γ) ς
    valueFn kernelHat r γ π s - valueFn kernelHat r γ πc s ≤ ξ / (1 - γ) := by
  intro πc
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hle_star : valueFn kernelHat r γ π s ≤ optValueFn kernelHat r γ s :=
    valueFn_le_optValueFn kernelHat r hγ0 hγ1 π s
  have hsub := optValueFn_sub_valueFn_conservativePolicy_le kernelHat r hγ0 hγ1 hς0 s
  have hdiv : ς / (1 - γ) ≤ ξ / (1 - γ) := div_le_div_of_nonneg_right hςξ h1γ.le
  linarith

end ConservativeValueBound

section ConservativeStability

/-- Stability event for threshold `ς ∈ ℝ` relative to `Qhat`: every gap
`V̂(s) - Q̂(s, a)` stays at distance strictly exceeding `gap` from `ς`. -/
def stableThresholdSet {S A : Type*} [Fintype A] (Qhat : S × A → ℝ) (gap : ℝ) : Set ℝ :=
  {ς : ℝ | ∀ s : S, ∀ a : A, gap < |(⨆ b : A, Qhat (s, b)) - Qhat (s, a) - ς|}

lemma measurableSet_stableThresholdSet {S A : Type*} [Finite S] [Fintype A]
    (Qhat : S × A → ℝ) (gap : ℝ) :
    MeasurableSet (stableThresholdSet Qhat gap) := by
  have heq : stableThresholdSet Qhat gap =
      ⋂ s : S, ⋂ a : A, {ς : ℝ | gap < |(⨆ b : A, Qhat (s, b)) - Qhat (s, a) - ς|} := by
    ext ς
    simp [stableThresholdSet]
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun a ↦ ?_
  have hcont : Continuous (fun ς : ℝ ↦ |(⨆ b : A, Qhat (s, b)) - Qhat (s, a) - ς|) :=
    (continuous_const.sub continuous_id).abs
  exact (isOpen_Ioi.preimage hcont).measurableSet

private lemma abs_ciSup_sub_ciSup_le {A : Type*} [Finite A] [Nonempty A]
    {f g : A → ℝ} {M : ℝ} (hfg : ∀ a : A, |f a - g a| ≤ M) :
    |(⨆ a : A, f a) - (⨆ a : A, g a)| ≤ M := by
  have h1 : (⨆ a : A, f a) ≤ (⨆ a : A, g a) + M :=
    ciSup_le fun a ↦ by
      have ha := (abs_le.mp (hfg a)).2
      have hg : g a ≤ ⨆ b : A, g b := le_ciSup (Finite.bddAbove_range g) a
      linarith
  have h2 : (⨆ a : A, g a) ≤ (⨆ a : A, f a) + M :=
    ciSup_le fun a ↦ by
      have ha := (abs_le.mp (hfg a)).1
      have hf : f a ≤ ⨆ b : A, f b := le_ciSup (Finite.bddAbove_range f) a
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma approxOptActions_eq_of_stableThreshold {S A : Type*} [Fintype A] [Nonempty A]
    {Qhat Q : S × A → ℝ} {ς gap : ℝ}
    (hstab : ς ∈ stableThresholdSet Qhat gap)
    (hclose : ∀ s : S, ∀ a : A, |Q (s, a) - Qhat (s, a)| ≤ gap / 4) (s : S) :
    approxOptActions Qhat ς s = approxOptActions Q ς s := by
  have hV_close : |(⨆ b : A, Q (s, b)) - (⨆ b : A, Qhat (s, b))| ≤ gap / 4 :=
    abs_ciSup_sub_ciSup_le (fun a ↦ hclose s a)
  ext a
  rw [mem_approxOptActions_iff, mem_approxOptActions_iff]
  have hdist := hstab s a
  have hQ_a := hclose s a
  have hV_a := abs_le.mp hV_close
  have hQa := abs_le.mp hQ_a
  rcases lt_or_ge ((⨆ b : A, Qhat (s, b)) - Qhat (s, a) - ς) 0 with hneg | hpos
  · rw [abs_of_neg hneg] at hdist
    constructor <;> intro _ <;> linarith
  · rw [abs_of_nonneg hpos] at hdist
    constructor <;> intro h <;> linarith

private lemma measureReal_biUnion_finset_le_cons {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

lemma uniformMeasure_stableThresholdSet_compl_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A]
    (Qhat : S × A → ℝ) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let gap := ξ * δ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
    (TauCeti.Probability.uniformMeasure 0 ξ).real (stableThresholdSet Qhat gap)ᶜ ≤ δ := by
  intro gap
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgap_pos : 0 < gap := by dsimp only [gap]; positivity
  let Bad : S × A → Set ℝ := fun p ↦
    {ς : ℝ | |(⨆ b : A, Qhat (p.1, b)) - Qhat p - ς| ≤ gap}
  have hsub : (stableThresholdSet Qhat gap)ᶜ ⊆ ⋃ p ∈ (Finset.univ : Finset (S × A)), Bad p := by
    intro ς hς
    simp only [stableThresholdSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_lt] at hς
    rcases hς with ⟨s, a, hle⟩
    exact Set.mem_iUnion₂.mpr ⟨(s, a), Finset.mem_univ _, hle⟩
  have hBad_le : ∀ p : S × A,
      (TauCeti.Probability.uniformMeasure 0 ξ).real (Bad p) ≤
        δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
    intro p
    let c : ℝ := (⨆ b : A, Qhat (p.1, b)) - Qhat p
    have hBad_eq : Bad p = {ς : ℝ | 0 + ς ∈ Set.Icc (c - gap) (c + gap)} := by
      ext ς
      simp only [Bad, Set.mem_ofPred_eq, Set.mem_Icc, zero_add, c]
      rw [abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hBad_eq]
    have hvol : volume (Set.Icc (c - gap) (c + gap)) ≤ ENNReal.ofReal (2 * gap) := by
      rw [Real.volume_Icc]
      ring_nf
      exact le_rfl
    have hpre := uniformMeasure_real_preimage_add_le hξ 0 (Set.Icc (c - gap) (c + gap))
      (by positivity) hvol
    have hrate : (2 * gap) / ξ = δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
      dsimp only [gap]
      field_simp [hξ.ne', hS_pos.ne', hA_pos.ne']
    exact hpre.trans_eq hrate
  calc
    (TauCeti.Probability.uniformMeasure 0 ξ).real (stableThresholdSet Qhat gap)ᶜ
      ≤ (TauCeti.Probability.uniformMeasure 0 ξ).real
          (⋃ p ∈ (Finset.univ : Finset (S × A)), Bad p) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (S × A)),
          (TauCeti.Probability.uniformMeasure 0 ξ).real (Bad p) :=
          measureReal_biUnion_finset_le_cons Finset.univ Bad
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (S × A)),
          (δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ))) :=
          Finset.sum_le_sum fun p _ ↦ hBad_le p
    _ = ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
          (δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ))) := by
          simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]
    _ = δ := by field_simp [hS_pos.ne', hA_pos.ne']

/-- **Lemma 8 (`arXiv:2005.12900v8`, `decouple-no-perturb.tex:85-103`)**:
for any fixed Q-function `Qhat : S × A → ℝ`, `ξ > 0`, and `δ > 0`, drawing `ς ~ Unif(0, ξ)`
ensures with probability at least `1 - δ` that the approximate-optimal action sets
`{a ∈ A | Q̂(s, a) > V̂(s) - ς}` equal `{a ∈ A | Q(s, a) > V(s) - ς}` simultaneously for all
`Q : S × A → ℝ` obeying `max_{s,a} |Q(s, a) - Q̂(s, a)| ≤ ξ δ / (8 |S| |A|)`. -/
theorem lem_picon_is_stable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (Qhat : S × A → ℝ) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    1 - δ ≤ (TauCeti.Probability.uniformMeasure 0 ξ).real
      {ς : ℝ | ∀ Q : S × A → ℝ,
        (∀ s : S, ∀ a : A, |Q (s, a) - Qhat (s, a)| ≤
          ξ * δ / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) →
        ∀ s : S, approxOptActions Qhat ς s = approxOptActions Q ς s} := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  let gap : ℝ := ξ * δ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
  have hcompl := uniformMeasure_stableThresholdSet_compl_le Qhat hξ hδ
  have hgood_ge : 1 - δ ≤ (TauCeti.Probability.uniformMeasure 0 ξ).real
      (stableThresholdSet Qhat gap) := by
    have hmeas := measurableSet_stableThresholdSet Qhat gap
    have heq : (TauCeti.Probability.uniformMeasure 0 ξ).real (stableThresholdSet Qhat gap)ᶜ =
        1 - (TauCeti.Probability.uniformMeasure 0 ξ).real (stableThresholdSet Qhat gap) := by
      rw [measureReal_compl hmeas]
      simp [measureReal_def]
    linarith
  refine hgood_ge.trans (measureReal_mono (fun ς hς Q hQ s ↦ ?_) (measure_ne_top _ _))
  have hQ' : ∀ s' : S, ∀ a' : A, |Q (s', a') - Qhat (s', a')| ≤ gap / 4 := fun s' a' ↦ by
    have hdiv : gap / 4 = ξ * δ / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
      dsimp only [gap]; ring
    rw [hdiv]
    exact hQ s' a'
  exact approxOptActions_eq_of_stableThreshold hς hQ' s

end ConservativeStability

section ConservativePlanningMain

private lemma uniformMeasure_Ioo_eq_one_cons {ξ : ℝ} (hξ : 0 < ξ) :
    TauCeti.Probability.uniformMeasure 0 ξ (Set.Ioo 0 ξ) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hξ).ne' ENNReal.ofReal_ne_top

private lemma conservativeJointMeasure_Ioo_compl_eq_zero {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (conservativeJointMeasure kernel N ξ).real
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) ξ : Set (GenSample S A N × ℝ))ᶜ = 0 := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  have hcompl_eq : (Set.univ ×ˢ Set.Ioo (0 : ℝ) ξ : Set (GenSample S A N × ℝ))ᶜ =
      Set.univ ×ˢ (Set.Ioo (0 : ℝ) ξ)ᶜ := by ext ⟨ω, ς⟩; simp
  have hioo : TauCeti.Probability.uniformMeasure 0 ξ (Set.Ioo 0 ξ)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ,
      uniformMeasure_Ioo_eq_one_cons hξ, tsub_self]
  rw [hcompl_eq, measureReal_def]
  change (((genModelMeasure kernel N).prod (TauCeti.Probability.uniformMeasure 0 ξ))
    (Set.univ ×ˢ (Set.Ioo 0 ξ)ᶜ)).toReal = 0
  rw [Measure.prod_prod, hioo, mul_zero, ENNReal.toReal_zero]

private lemma measurableSet_conservativePolicy_eq {S A : Type*} [Finite S] [Fintype A]
    [Nonempty A] [LinearOrder A] (Q : S × A → ℝ) (ξ : ℝ) (π : S → A) :
    MeasurableSet {ς : ℝ | ς ∈ Set.Ioo 0 ξ ∧ conservativePolicy Q ς = π} := by
  have heq : {ς : ℝ | ς ∈ Set.Ioo 0 ξ ∧ conservativePolicy Q ς = π} =
      Set.Ioo 0 ξ ∩ ⋂ s : S,
        ({ς : ℝ | (⨆ b : A, Q (s, b)) - ς < Q (s, π s)} ∩
          ⋂ a' : A, ⋂ (_ : a' < π s), {ς : ℝ | Q (s, a') ≤ (⨆ b : A, Q (s, b)) - ς}) := by
    ext ς
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hς, hπ⟩
      refine ⟨hς, fun s ↦ ?_⟩
      have hs := (conservativePolicy_eq_iff_of_pos Q hς.1 s (π s)).mp (congr_fun hπ s)
      exact ⟨hs.1, fun a' ha' ↦ hs.2 a' ha'⟩
    · rintro ⟨hς, hall⟩
      refine ⟨hς, funext fun s ↦ ?_⟩
      exact (conservativePolicy_eq_iff_of_pos Q hς.1 s (π s)).mpr
        ⟨(hall s).1, fun a' ha' ↦ (hall s).2 a' ha'⟩
  rw [heq]
  refine measurableSet_Ioo.inter (MeasurableSet.iInter fun s ↦ ?_)
  have h1 : MeasurableSet {ς : ℝ | (⨆ b : A, Q (s, b)) - ς < Q (s, π s)} :=
    (isOpen_Iio.preimage (continuous_const.sub continuous_id)).measurableSet
  have h2 : MeasurableSet
      (⋂ a' : A, ⋂ (_ : a' < π s), {ς : ℝ | Q (s, a') ≤ (⨆ b : A, Q (s, b)) - ς}) :=
    MeasurableSet.iInter fun a' ↦ MeasurableSet.iInter fun _ ↦
      (isClosed_Ici.preimage (continuous_const.sub continuous_id)).measurableSet
  exact h1.inter h2

/-- Existence of a covering-net absorbing MDP `M̂_{s,a,u₀}` whose optimal Q-function approximates
`Q̂^*` within `ω` (`decouple-no-perturb.tex:109-117`). -/
lemma exists_mem_coverNet_abs_optQFn_sub_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernelHat : S × A → PMF S) {r : S × A → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {γ ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hω : 0 < ω) (s : S) (a : A) :
    ∃ u₀ ∈ coverNet ((1 - γ) * ω) γ,
      ∀ p : S × A,
        |optQFn (absKernel kernelHat s a) (absReward r s a u₀) γ p -
          optQFn kernelHat r γ p| ≤ ω := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hε : 0 < (1 - γ) * ω := mul_pos h1γ hω
  let uStar :=
    r (s, a) + γ * ∑ s' : S, (kernelHat (s, a) s').toReal * optValueFn kernelHat r γ s' -
      γ * optValueFn kernelHat r γ s
  have huStar : |uStar| ≤ 1 / (1 - γ) :=
    abs_uStar_le kernelHat zero_le_one hr0 hr1 hγ0 hγ1 s a
  rcases exists_mem_coverNet_abs_sub_le hε hγ1 huStar with ⟨u₀, hu₀_mem, hu₀_close⟩
  refine ⟨u₀, hu₀_mem, fun p ↦ ?_⟩
  have hQ_eq := (lem_abs_to_normal_QV kernelHat r hγ0 hγ1 s a).2
  rw [← hQ_eq]
  calc
    |optQFn (absKernel kernelHat s a) (absReward r s a u₀) γ p -
        optQFn (absKernel kernelHat s a) (absReward r s a uStar) γ p|
      ≤ |u₀ - uStar| / (1 - γ) := abs_optQFn_sub_abs_le kernelHat r hγ0 hγ1 s a u₀ uStar p
    _ = |uStar - u₀| / (1 - γ) := by rw [abs_sub_comm]
    _ ≤ ((1 - γ) * ω) / (1 - γ) := div_le_div_of_nonneg_right hu₀_close h1γ.le
    _ = ω := by field_simp [h1γ.ne']

private lemma conservativeJointMeasure_real_le_of_forall_thresh_slice_le {S A : Type*}
    [Fintype S] [Fintype A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    {E : Set (GenSample S A N × ℝ)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ς : ℝ, (genModelMeasure kernel N).real {ω | (ω, ς) ∈ E} ≤ c) :
    (conservativeJointMeasure kernel N ξ).real E ≤ c := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  let E' : Set (ℝ × GenSample S A N) := Prod.swap ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage measurable_swap
  have hswap : ((TauCeti.Probability.uniformMeasure 0 ξ).prod (genModelMeasure kernel N)) E' =
      conservativeJointMeasure kernel N ξ E := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hE']
    rfl
  rw [measureReal_def, ← hswap, ← measureReal_def]
  exact measureReal_prod_le_of_forall_slice_le (TauCeti.Probability.uniformMeasure 0 ξ)
    (genModelMeasure kernel N) hE' hc fun ς ↦ hslice ς

private lemma conservative_param_bounds {α sCard aCard γ δ ε N_real mCard uCard : ℝ}
    (hα : 1 ≤ α) (hs : 1 ≤ sCard) (ha : 2 ≤ aCard)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε_max : ε ≤ 1 / (1 - γ)) (hN_pos : 0 < N_real)
    (hm2 : 2 ≤ mCard) (hm_le : mCard ≤ 2 / (1 - γ))
    (hu1 : 1 ≤ uCard)
    (hu_le :
      let ξ := (1 / 3) * (1 - γ) * ε / (sCard ^ α * aCard ^ α)
      let ω := ξ * (δ / 3) / (8 * sCard * aCard)
      uCard ≤ 3 / ((1 - γ) ^ 2 * ω))
    (hN :
      let W := sCard * aCard / ((1 - γ) ^ 2 * ε * δ)
      288 * (α + 20) * Real.log W / ((1 - γ) ^ 3 * ε ^ 2) ≤ N_real) :
    let ξ := (1 / 3) * (1 - γ) * ε / (sCard ^ α * aCard ^ α)
    let δ' := δ / 3
    let β₁ := 2 * Real.log (4 * mCard * uCard * sCard * aCard / δ')
    let β_fix := 2 * Real.log (4 * mCard * sCard / δ')
    0 < ξ ∧ ξ / (1 - γ) ≤ ε / 6 ∧
    0 < β₁ ∧ 0 < β_fix ∧
    16 * Real.exp 2 * β₁ / (1 - γ) ≤ N_real ∧
    16 * Real.exp 2 * β_fix / (1 - γ) ≤ N_real ∧
    3 * Real.sqrt (β₁ / (N_real * (1 - γ) ^ 3)) ≤ ε / 4 ∧
    3 * Real.sqrt (β_fix / (N_real * (1 - γ) ^ 3)) ≤ ε / 4 := by
  intro ξ δ' β₁ β_fix
  let W := sCard * aCard / ((1 - γ) ^ 2 * ε * δ)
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
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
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
  have hs_pos : 0 < sCard := by positivity
  have ha_pos : 0 < aCard := by positivity
  have hs_rpow : 1 ≤ sCard ^ α := Real.one_le_rpow hs (by linarith)
  have ha_rpow : 2 ≤ aCard ^ α := ((Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα)).trans
      (Real.rpow_le_rpow (by norm_num) ha (by linarith))
  have hSA_rpow_ge2 : 2 ≤ sCard ^ α * aCard ^ α := by nlinarith
  have hξ_pos : 0 < ξ := by
    have hs_rp : 0 < sCard ^ α := Real.rpow_pos_of_pos hs_pos α
    have ha_rp : 0 < aCard ^ α := Real.rpow_pos_of_pos ha_pos α
    dsimp only [ξ]; positivity
  have hξ_div : ξ / (1 - γ) ≤ ε / 6 := by
    have heq : ξ / (1 - γ) = (ε / 3) / (sCard ^ α * aCard ^ α) := by
      dsimp only [ξ]
      have hs_ne : sCard ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
      have ha_ne : aCard ^ α ≠ 0 := (Real.rpow_pos_of_pos ha_pos α).ne'
      field_simp [h1γ.ne', hs_ne, ha_ne]
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith
  let ω : ℝ := ξ * δ' / (8 * sCard * aCard)
  have hω_pos : 0 < ω := by dsimp only [ω, δ']; positivity
  have hinvω_le : 1 / ω ≤ W ^ (α + 8) := by
    have hinv_eq : 1 / ω = 72 * (sCard * aCard) ^ α * (1 - γ) * W := by
      dsimp only [ω, ξ, δ', W]
      rw [← Real.mul_rpow hs_pos.le ha_pos.le]
      have hpow_ne : (sCard * aCard) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
      field_simp [h1γ.ne', hε0.ne', hδ0.ne', hs_pos.ne', ha_pos.ne', hpow_ne]; ring
    have h72 : (72 : ℝ) ≤ W ^ (7 : ℕ) := (by norm_num : (72 : ℝ) ≤ 2 ^ 7).trans (by gcongr)
    have hSA_α : (sCard * aCard) ^ α ≤ W ^ α :=
      Real.rpow_le_rpow (by positivity) hSA_le_W (by linarith)
    calc
      1 / ω = 72 * (sCard * aCard) ^ α * (1 - γ) * W := hinv_eq
      _ ≤ W ^ (7 : ℕ) * W ^ α * 1 * W := by
            have h1 : 72 * (sCard * aCard) ^ α * (1 - γ) ≤ W ^ (7 : ℕ) * W ^ α * 1 := by
              have h1a : 72 * (sCard * aCard) ^ α ≤ W ^ (7 : ℕ) * W ^ α :=
                mul_le_mul h72 hSA_α (by positivity) (by positivity)
              exact mul_le_mul h1a h1γ_lt.le h1γ.le (by positivity)
            exact mul_le_mul_of_nonneg_right h1 hW_pos.le
      _ = W ^ (7 : ℝ) * W ^ α * W ^ (1 : ℝ) := by
            rw [← Real.rpow_natCast W 7, Real.rpow_one]; norm_num
      _ = W ^ (α + 8) := by
            rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]; congr 1; ring
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  let A_fix : ℝ := 4 * mCard * sCard / δ'
  let A₁ : ℝ := 4 * mCard * uCard * sCard * aCard / δ'
  have hA_fix_gt1 : 1 < A_fix := by
    dsimp only [A_fix, δ']
    rw [one_lt_div (by positivity)]
    have h1 : 1 ≤ mCard * sCard := one_le_mul_of_one_le_of_one_le (by linarith) hs
    have h4 : 4 ≤ 4 * mCard * sCard := by linarith
    linarith
  have hA_fix_le_A₁ : A_fix ≤ A₁ := by
    have hUA : 1 ≤ uCard * aCard := one_le_mul_of_one_le_of_one_le hu1 (by linarith)
    dsimp only [A_fix, A₁]
    refine div_le_div_of_nonneg_right ?_ hδ'_pos.le
    calc
      4 * mCard * sCard = (4 * mCard * sCard) * 1 := (mul_one _).symm
      _ ≤ (4 * mCard * sCard) * (uCard * aCard) :=
            mul_le_mul_of_nonneg_left hUA (by positivity)
      _ = 4 * mCard * uCard * sCard * aCard := by ring
  have hβ_fix_pos : 0 < β_fix := mul_pos two_pos (Real.log_pos hA_fix_gt1)
  have hβ_fix_le_β₁ : β_fix ≤ β₁ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hA_fix_le_A₁) zero_le_two
  have hβ₁_pos : 0 < β₁ := hβ_fix_pos.trans_le hβ_fix_le_β₁
  have hA₁_le_W20 : A₁ ≤ W ^ (α + 20) := by
    have h72 : (72 : ℝ) ≤ W ^ (7 : ℕ) := (by norm_num : (72 : ℝ) ≤ 2 ^ 7).trans (by gcongr)
    have hprod_le : mCard * uCard ≤ (2 / (1 - γ)) * (3 / ((1 - γ) ^ 2 * ω)) :=
      mul_le_mul hm_le hu_le (by positivity) (by positivity)
    calc
      A₁ = 4 * (mCard * uCard) * (sCard * aCard) / (δ / 3) := by
            dsimp only [A₁, δ']; ring
      _ ≤ 4 * ((2 / (1 - γ)) * (3 / ((1 - γ) ^ 2 * ω))) * (sCard * aCard) / (δ / 3) := by gcongr
      _ = 72 * (sCard * aCard) * (1 / (1 - γ)) ^ 3 * (1 / δ) * (1 / ω) := by
            field_simp [h1γ.ne', hω_pos.ne', hδ0.ne']; ring
      _ ≤ W ^ (7 : ℕ) * W * W ^ (3 : ℕ) * W * W ^ (α + 8) := by gcongr
      _ = W ^ (12 : ℕ) * W ^ (α + 8) := by ring
      _ = W ^ (α + 20) := by
            rw [← Real.rpow_natCast W 12, ← Real.rpow_add hW_pos]; congr 1; norm_num; ring
  have hβ₁_le : β₁ ≤ 2 * (α + 20) * Real.log W := by
    have hlog := (Real.log_le_log (by linarith) hA₁_le_W20).trans_eq (Real.log_rpow hW_pos (α + 20))
    change 2 * Real.log A₁ ≤ 2 * (α + 20) * Real.log W
    linarith
  have hexp2_lt : Real.exp 2 < 7.5 := by
    have h := Real.exp_nat_mul 1 2; rw [Nat.cast_ofNat, mul_one] at h; rw [h]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le two_ne_zero).trans (by norm_num)
  have hN_β₁ : 16 * Real.exp 2 * β₁ / (1 - γ) ≤ N_real := by
    have h1 : 16 * Real.exp 2 * β₁ ≤ 288 * (α + 20) * Real.log W := by
      have h16 : 16 * Real.exp 2 * β₁ ≤ (16 * 7.5) * (2 * (α + 20) * Real.log W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp2_lt.le (by norm_num))
          hβ₁_le hβ₁_pos.le (by norm_num)
      linarith [mul_pos (by linarith : 0 < α + 20) hlogW_pos]
    have hden_le : (1 - γ) ^ 3 * ε ^ 2 ≤ 1 - γ := by
      have hsq : ((1 - γ) * ε) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1γε_le
      calc
        (1 - γ) ^ 3 * ε ^ 2 = (1 - γ) * ((1 - γ) * ε) ^ 2 := by ring
        _ ≤ (1 - γ) * 1 := mul_le_mul_of_nonneg_left hsq h1γ.le
        _ = 1 - γ := mul_one _
    exact ((div_le_div_of_nonneg_right h1 h1γ.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)).trans hN
  have hN_β_fix : 16 * Real.exp 2 * β_fix / (1 - γ) ≤ N_real :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ_fix_le_β₁ (by positivity)) h1γ.le).trans hN_β₁
  have h3_β₁ : 3 * Real.sqrt (β₁ / (N_real * (1 - γ) ^ 3)) ≤ ε / 4 := by
    have hsq : Real.sqrt (β₁ / (N_real * (1 - γ) ^ 3)) ≤ ε / 12 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hN_mul : 288 * (α + 20) * Real.log W ≤ N_real * ((1 - γ) ^ 3 * ε ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hN
      linarith [show (ε / 12) ^ 2 * (N_real * (1 - γ) ^ 3) =
        N_real * ((1 - γ) ^ 3 * ε ^ 2) / 144 by ring]
    linarith
  have h3_β_fix : 3 * Real.sqrt (β_fix / (N_real * (1 - γ) ^ 3)) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hβ_fix_le_β₁ (by positivity)))
      (by norm_num)).trans h3_β₁
  exact ⟨hξ_pos, hξ_div, hβ₁_pos, hβ_fix_pos, hN_β₁, hN_β_fix, h3_β₁, h3_β_fix⟩

private lemma conservative_fixed_policy_bad_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN_pos : 0 < N) {β_fix : ℝ}
    (hβ_def : β_fix = 2 * Real.log (4 * ((logCutoff γ : ℝ) + 1) * (Fintype.card S : ℝ) / δ))
    (hN : 16 * Real.exp 2 * β_fix / (1 - γ) ≤ (N : ℝ)) :
    (genModelMeasure kernel N).real
      {ω : GenSample S A N |
        3 * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
          vecInfNorm (valueFn (empKernel hN_pos ω) r γ π - valueFn kernel r γ π)} ≤ δ := by
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let m : ℕ := logCutoff γ
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (logCutoff_pos hγ0.le hγ1)
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let K : ℝ := ((m : ℝ) + 1) * (Fintype.card S : ℝ)
  have hK_ge : 2 ≤ K := by nlinarith
  have hK_pos : 0 < K := by positivity
  let t : ℝ := Real.log (4 * K / δ)
  have h4K : 8 ≤ 4 * K / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
  have ht_pos : 0 < t := (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) h4K)
  have hβ_eq : β_fix = 2 * t := by rw [hβ_def]; dsimp only [t, K, m]; congr 2; ring
  have hβ_pos : 0 < β_fix := by rw [hβ_eq]; positivity
  let V : ℕ → S → ℝ := fun l ↦ iterValue kernel r γ π l
  let bad : ℕ × S → Set (GenSample S A N) := fun ⟨l, s⟩ ↦
    {ω : GenSample S A N |
      Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) +
        vecInfNorm (V l) * t / (N : ℝ) <
        |((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s|}
  have hbad_le : ∀ x : ℕ × S, (genModelMeasure kernel N).real (bad x) ≤ δ / (2 * K) := by
    rintro ⟨l, s⟩
    have hdiff_eq : ∀ ω : GenSample S A N,
        ((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s =
          ∑ s' : S, (empiricalProb (fun i (_ : Unit) ↦ ω (s, π s) i) () s' -
            (kernel (s, π s) s').toReal) * V l s' := fun ω ↦ by
      simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, empKernel_toReal]
    have hbern := measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg hN_pos (kernel (s, π s))
      (iIndepFun_genModelMeasure_row kernel N (s, π s))
      (fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply (s, π s)))
      (fun i ↦ genModelMeasure_eval_law kernel N (s, π s) i) (vecInfNorm_nonneg (V l))
      (fun s' ↦ iterValue_nonneg kernel hr0 hγ0.le π l s')
      (fun s' ↦ (le_abs_self _).trans (abs_apply_le_vecInfNorm (V l) s')) ht_pos.le
    have hexp : 2 * Real.exp (-t) = δ / (2 * K) := by
      rw [show -t = -Real.log (4 * K / δ) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hK_pos.ne', hδ0.ne']; ring
    refine ((measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hbern).trans_eq hexp
    simp only [bad, Set.mem_ofPred_eq] at hω; rwa [hdiff_eq ω] at hω
  let idx : Finset (ℕ × S) := Finset.range (m + 1) ×ˢ (Finset.univ : Finset S)
  let BadTarget : Set (GenSample S A N) :=
    {ω : GenSample S A N |
      3 * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
        vecInfNorm (valueFn (empKernel hN_pos ω) r γ π - valueFn kernel r γ π)}
  have hsub : BadTarget ⊆ ⋃ x ∈ idx, bad x := by
    intro ω hω; by_contra hnot
    have hbern_ω : ∀ l ≤ m, ∀ s : S,
        |((stateMatrix (empKernel hN_pos ω) π - stateMatrix kernel π) *ᵥ V l) s| ≤
          Real.sqrt (β_fix / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) (V l) s) +
          β_fix * vecInfNorm (V l) / (N : ℝ) := by
      intro l hl s
      have hx_mem : (l, s) ∈ idx :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), Finset.mem_univ s⟩
      have hnot_ls : ω ∉ bad (l, s) := fun hb ↦ hnot (Set.mem_iUnion₂.mpr ⟨(l, s), hx_mem, hb⟩)
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot_ls
      have hvar_eq : pmfVar (kernel (s, π s)) (V l) = varVec (stateMatrix kernel π) (V l) s := by
        rw [varVec_stateMatrix_eq, varVec_eq_pmfVar]
      have hsqrt_eq : Real.sqrt (2 * pmfVar (kernel (s, π s)) (V l) * t / (N : ℝ)) =
          Real.sqrt (β_fix / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) (V l) s) := by
        rw [hvar_eq, hβ_eq, ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hlin_le : vecInfNorm (V l) * t / (N : ℝ) ≤ β_fix * vecInfNorm (V l) / (N : ℝ) := by
        rw [hβ_eq, div_le_div_iff_of_pos_right hN_real]
        linarith [mul_le_mul_of_nonneg_left (by linarith : t ≤ 2 * t) (vecInfNorm_nonneg (V l))]
      linarith
    have hval_le := lemma_dependent_policy_error_of_bound kernel (empKernel hN_pos ω) zero_le_one
      hr0 hr1 hγ0 hγ1 π hβ_pos hN hbern_ω
    simp only [BadTarget, Set.mem_ofPred_eq] at hω
    linarith [show 3 * 1 * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) =
      3 * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) by ring]
  have hcard : (idx.card : ℝ) = K := by
    simp only [idx, Finset.card_product, Finset.card_range, Finset.card_univ, K]; push_cast; ring
  calc
    (genModelMeasure kernel N).real BadTarget
      ≤ (genModelMeasure kernel N).real (⋃ x ∈ idx, bad x) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ idx, (genModelMeasure kernel N).real (bad x) :=
          measureReal_biUnion_finset_le_cons idx bad
    _ ≤ ∑ _x ∈ idx, (δ / (2 * K)) := Finset.sum_le_sum fun x _ ↦ hbad_le x
    _ = K * (δ / (2 * K)) := by simp [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = δ / 2 := by field_simp [hK_pos.ne']
    _ ≤ δ := by linarith

private lemma logCutoff_add_one_le_two_div_cons {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ((logCutoff γ : ℝ) + 1) ≤ 2 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlog_le_inv : Real.log (Real.exp 1 / (1 - γ)) ≤ 1 / (1 - γ) := by
    rw [div_eq_mul_one_div, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr h1γ)]
  have hm_le : (logCutoff γ : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) := by
    have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    exact Nat.floor_le
      (Real.log_nonneg (h1_le_e.trans (le_div_self (Real.exp_pos 1).le h1γ (sub_le_self 1 hγ0))))
  have h1_le_inv : 1 ≤ 1 / (1 - γ) := (one_le_div h1γ).mpr (sub_le_self 1 hγ0)
  linarith [show 2 * (1 / (1 - γ)) = 2 / (1 - γ) by ring]

/-- Conservative model-based planning sample complexity for general threshold exponent `α ≥ 1`:
for any `α ≥ 1`, there exist positive constants `c₀, c₁` such that on any finite MDP
`(S, A, kernel, r, γ)` with `0 ≤ r ≤ 1`, `0 < γ < 1`, `δ > 0`, `0 < ε ≤ 1 / (1 - γ)`, and
sample size `N ≥ c₀ log(|S| |A| / ((1 - γ)² ε δ)) / ((1 - γ)³ ε²)`, under threshold
`ς ~ Unif(0, ξ)` with `ξ = c₁ (1 - γ) ε / (|S|^α |A|^α)` the conservative empirical policy
`π_c(s) = min {a ∈ A | Q̂^*(s, a) > V̂^*(s) - ς}` is `ε`-optimal in value and `γ ε`-optimal in
action-value with joint probability at least `1 - δ`. -/
theorem thm_sample_compl_conservative_alpha.{u, v} {α : ℝ} (hα : 1 ≤ α) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [LinearOrder A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
        [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) ^ 2 * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ α * (Fintype.card A : ℝ) ^ α)
          1 - δ ≤ (conservativeJointMeasure kernel N ξ).real
            {x : GenSample S A N × ℝ |
              let πc := conservativePolicy (optQFn (empKernel hN_pos x.1) r γ) x.2
              (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πc s) ∧
              (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤
                qFn kernel r γ πc (s, a))} := by
  refine ⟨288 * (α + 20), 1 / 3, by linarith, by norm_num, ?_⟩
  intro S A _ _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_max N hN_pos hN ξ
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  push Not at hδ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hs_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hξ_pos_all : 0 < ξ := by
    have hs_rp : 0 < (Fintype.card S : ℝ) ^ α := Real.rpow_pos_of_pos hs_pos α
    have ha_rp : 0 < (Fintype.card A : ℝ) ^ α := Real.rpow_pos_of_pos ha_pos α
    dsimp only [ξ]; positivity
  have _ : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ_pos_all
  have _ : IsProbabilityMeasure (conservativeJointMeasure kernel N ξ) :=
    isProbabilityMeasure_conservativeJointMeasure kernel N hξ_pos_all
  by_cases hA_sub : Subsingleton A
  · have huniv : {x : GenSample S A N × ℝ |
        let πc := conservativePolicy (optQFn (empKernel hN_pos x.1) r γ) x.2
        (∀ s : S, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πc s) ∧
        (∀ s : S, ∀ a : A, optQFn kernel r γ (s, a) - γ * ε ≤
          qFn kernel r γ πc (s, a))} = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hpol : conservativePolicy (optQFn (empKernel hN_pos x.1) r γ) x.2 =
          optPolicy kernel r γ := funext fun _ ↦ Subsingleton.elim _ _
      refine ⟨fun s ↦ ?_, fun s a ↦ ?_⟩
      · rw [hpol, valueFn_optPolicy_eq_optValueFn kernel r hγ0.le hγ1]; linarith
      · rw [hpol, qFn_optPolicy_eq_optQFn kernel r hγ0.le hγ1]; linarith [mul_pos hγ0 hε0]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have ha_ge2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt
      (Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hA_sub))
  have hs_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let S_r : ℝ := (Fintype.card S : ℝ)
  let A_r : ℝ := (Fintype.card A : ℝ)
  let δ' : ℝ := δ / 3
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'_le1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let ω_c : ℝ := ξ * δ' / (8 * S_r * A_r)
  have hω_pos : 0 < ω_c := by dsimp only [ω_c]; positivity
  have hω_lt1 : ω_c < 1 := by
    have h1γε_le : (1 - γ) * ε ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hε_max h1γ.le
      rwa [mul_one_div_cancel h1γ.ne'] at h
    have hs_rp : 1 ≤ S_r ^ α := Real.one_le_rpow hs_ge1 (by linarith)
    have ha_rp : 2 ≤ A_r ^ α := ((Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα)).trans
        (Real.rpow_le_rpow (by norm_num) ha_ge2 (by linarith))
    have hξ_le : ξ ≤ 1 / 3 := by
      dsimp only [ξ]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ S_r ^ α * A_r ^ α by nlinarith]
    dsimp only [ω_c, δ']
    rw [div_lt_one (by positivity)]
    nlinarith
  let m : ℕ := logCutoff γ
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (logCutoff_pos hγ0.le hγ1)
  have hm_div : (m : ℝ) + 1 ≤ 2 / (1 - γ) := logCutoff_add_one_le_two_div_cons hγ0.le hγ1
  let U : Finset ℝ := coverNet ((1 - γ) * ω_c) γ
  have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) :=
    Nat.one_le_cast.mpr (coverNet_nonempty _ _).card_pos
  have hU_le : (U.card : ℝ) ≤ 3 / ((1 - γ) ^ 2 * ω_c) := by
    have hcov := coverNet_card_le (mul_pos h1γ hω_pos) hγ1
    have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
    have h1_le : 1 ≤ 1 / ((1 - γ) ^ 2 * ω_c) := by
      rw [one_le_div (by positivity)]
      have hsq : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ h1γ.le h1γ_lt.le
      nlinarith
    have hdiv_eq : 2 / ((1 - γ) * ((1 - γ) * ω_c)) = 2 / ((1 - γ) ^ 2 * ω_c) := by ring
    calc
      (U.card : ℝ) ≤ 2 / ((1 - γ) * ((1 - γ) * ω_c)) + 1 := hcov
      _ = 2 / ((1 - γ) ^ 2 * ω_c) + 1 := by rw [hdiv_eq]
      _ ≤ 2 / ((1 - γ) ^ 2 * ω_c) + 1 / ((1 - γ) ^ 2 * ω_c) := add_le_add_right h1_le _
      _ = 3 / ((1 - γ) ^ 2 * ω_c) := by ring
  rcases conservative_param_bounds hα hs_ge1 ha_ge2 hγ0 hγ1 hδ0 hδ1 hε0 hε_max
      (Nat.cast_pos.mpr hN_pos) (by linarith : 2 ≤ (m : ℝ) + 1) hm_div hU_ge1 hU_le hN with
    ⟨_, hξ_div, hβ₁_pos, _, hN_β₁, hN_β_fix, h3_β₁, h3_β_fix⟩
  let β₁ : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * (U.card : ℝ) * S_r * A_r / δ')
  let β_fix : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * S_r / δ')
  let gap : ℝ := ξ * δ' / (2 * S_r * A_r)
  let Box_joint : Set (GenSample S A N × ℝ) := Set.univ ×ˢ Set.Ioo 0 ξ
  have hBox_meas : MeasurableSet Box_joint := MeasurableSet.univ.prod measurableSet_Ioo
  have hBox_compl : (conservativeJointMeasure kernel N ξ).real Box_jointᶜ = 0 :=
    conservativeJointMeasure_Ioo_compl_eq_zero kernel N hξ_pos_all
  let E_stab : Set (GenSample S A N × ℝ) :=
    ⋃ ω_gen : GenSample S A N,
      ({ω_gen} ×ˢ stableThresholdSet (optQFn (empKernel hN_pos ω_gen) r γ) gap)
  have hE_stab_meas : MeasurableSet E_stab :=
    MeasurableSet.iUnion fun ω_gen ↦ (MeasurableSet.singleton ω_gen).prod
      (measurableSet_stableThresholdSet _ gap)
  have hE_stab_compl_le : (conservativeJointMeasure kernel N ξ).real E_stabᶜ ≤ δ' := by
    refine measureReal_prod_le_of_forall_slice_le (genModelMeasure kernel N)
      (TauCeti.Probability.uniformMeasure 0 ξ) hE_stab_meas.compl hδ'_pos.le fun ω_gen ↦ ?_
    have hslice_eq : Prod.mk ω_gen ⁻¹' E_stabᶜ =
        (stableThresholdSet (optQFn (empKernel hN_pos ω_gen) r γ) gap)ᶜ := by
      ext ς
      simp [E_stab]
    rw [hslice_eq]
    exact uniformMeasure_stableThresholdSet_compl_le (optQFn (empKernel hN_pos ω_gen) r γ)
      hξ_pos_all hδ'_pos
  let πstar : S → A := optPolicy kernel r γ
  let Bad_c : Set (GenSample S A N × ℝ) :=
    ⋃ ω_gen : GenSample S A N, ⋃ π : S → A,
      ({ω_gen} ×ˢ
        (({ς : ℝ | ς ∈ Set.Ioo 0 ξ ∧
            conservativePolicy (optQFn (empKernel hN_pos ω_gen) r γ) ς = π} ∩
          stableThresholdSet (optQFn (empKernel hN_pos ω_gen) r γ) gap) ∩
          if vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ π - valueFn kernel r γ π) ≤ ε / 4 ∧
             vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) ≤
               ε / 4
          then (∅ : Set ℝ) else Set.univ))
  have hBad_c_meas : MeasurableSet Bad_c := by
    refine MeasurableSet.iUnion fun ω_gen ↦ MeasurableSet.iUnion fun π ↦
      (MeasurableSet.singleton ω_gen).prod (((measurableSet_conservativePolicy_eq _ ξ π).inter
        (measurableSet_stableThresholdSet _ gap)).inter ?_)
    split_ifs
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ
  have hBad_c_le : (conservativeJointMeasure kernel N ξ).real Bad_c ≤ 2 * δ' := by
    refine conservativeJointMeasure_real_le_of_forall_thresh_slice_le kernel N hξ_pos_all
      hBad_c_meas (by positivity) fun ς ↦ ?_
    let sel : (S × A → PMF S) → (S × A → ℝ) → S → A :=
      fun k' r' ↦ conservativePolicy (optQFn k' r' γ) ς
    let Good_bern : Set (GenSample S A N) :=
      {ω_gen : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
          let π := sel (absKernel (empKernel hN_pos ω_gen) s₀ a₀) (absReward r s₀ a₀ u)
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN_pos ω_gen (s₀, a₀) s').toReal -
            (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)}
    have hGood_bern_ge : 1 - δ' ≤ (genModelMeasure kernel N).real Good_bern :=
      genModelMeasure_absNet_bernstein_bound_of_selector kernel (fun p ↦ (hr p).1) hγ0.le
        hN_pos hδ'_pos U sel
    have hBad_bern_le : (genModelMeasure kernel N).real Good_bernᶜ ≤ δ' := by
      have hcompl : (genModelMeasure kernel N).real Good_bernᶜ =
          1 - (genModelMeasure kernel N).real Good_bern := by
        rw [measureReal_compl MeasurableSet.of_discrete]
        simp [measureReal_def]
      linarith
    let Bad_fix : Set (GenSample S A N) :=
      {ω_gen : GenSample S A N |
        3 * Real.sqrt (β_fix / ((N : ℝ) * (1 - γ) ^ 3)) <
          vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar)}
    have hBad_fix_le : (genModelMeasure kernel N).real Bad_fix ≤ δ' :=
      conservative_fixed_policy_bad_le kernel (fun p ↦ (hr p).1) (fun p ↦ (hr p).2) hγ0 hγ1
        πstar hδ'_pos hδ'_le1 hN_pos rfl hN_β_fix
    have hslice_sub : {ω_gen : GenSample S A N | (ω_gen, ς) ∈ Bad_c} ⊆ Good_bernᶜ ∪ Bad_fix := by
      intro ω_gen hmem
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, Classical.not_not] at hnot
      rcases hnot with ⟨hbern_mem, hnot_fix⟩
      simp only [Bad_fix, Set.mem_ofPred_eq, not_lt] at hnot_fix
      simp only [Bad_c, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_inter_iff] at hmem
      rcases hmem with ⟨_, π, rfl, ⟨⟨_, hπ_eq⟩, hstab⟩, hfail⟩
      have hfix_ok :
          vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) ≤
            ε / 4 := hnot_fix.trans h3_β_fix
      have hbern_π : ∀ l ≤ m, ∀ s₀ : S,
          |((stateMatrix (empKernel hN_pos ω_gen) π - stateMatrix kernel π) *ᵥ
            iterValue kernel r γ π l) s₀| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π)
              (iterValue kernel r γ π l) s₀) +
            β₁ * vecInfNorm (iterValue kernel r γ π l) / (N : ℝ) := by
        intro l hl s₀
        rcases exists_mem_coverNet_abs_optQFn_sub_le (empKernel hN_pos ω_gen) (fun p ↦ (hr p).1)
            (fun p ↦ (hr p).2) hγ0.le hγ1 hω_pos s₀ (π s₀) with ⟨u₀, hu₀_mem, hu₀_close⟩
        have hclose' : ∀ s' : S, ∀ a' : A,
            |optQFn (absKernel (empKernel hN_pos ω_gen) s₀ (π s₀))
                (absReward r s₀ (π s₀) u₀) γ (s', a') -
              optQFn (empKernel hN_pos ω_gen) r γ (s', a')| ≤ gap / 4 := fun s' a' ↦ by
          have hdiv : gap / 4 = ω_c := by dsimp only [gap, ω_c]; ring
          rw [hdiv]
          exact hu₀_close (s', a')
        have hpol_eq : π = sel (absKernel (empKernel hN_pos ω_gen) s₀ (π s₀))
            (absReward r s₀ (π s₀) u₀) :=
          hπ_eq.symm.trans (conservativePolicy_congr fun s' ↦
            approxOptActions_eq_of_stableThreshold hstab hclose' s')
        have hb := hbern_mem s₀ (π s₀) u₀ hu₀_mem l hl
        dsimp only at hb
        rw [← hpol_eq] at hb
        have hrow : ((stateMatrix (empKernel hN_pos ω_gen) π - stateMatrix kernel π) *ᵥ
            iterValue kernel r γ π l) s₀ =
            ∑ s' : S, ((empKernel hN_pos ω_gen (s₀, π s₀) s').toReal -
              (kernel (s₀, π s₀) s').toReal) * iterValue kernel r γ π l s' := by
          simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, sub_mul]
        rw [hrow, varVec_stateMatrix_eq kernel π (iterValue kernel r γ π l) s₀]
        exact hb
      have hπ_ok :
          vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ π - valueFn kernel r γ π) ≤ ε / 4 := by
        have hdep := lemma_dependent_policy_error_of_bound kernel (empKernel hN_pos ω_gen)
          zero_le_one (fun p ↦ (hr p).1) (fun p ↦ (hr p).2) hγ0 hγ1 π hβ₁_pos hN_β₁ hbern_π
        have h31 : 3 * 1 * Real.sqrt (β₁ / ((N : ℝ) * (1 - γ) ^ 3)) =
            3 * Real.sqrt (β₁ / ((N : ℝ) * (1 - γ) ^ 3)) := by ring
        rw [h31] at hdep
        exact hdep.trans h3_β₁
      have hcond :
          vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ π - valueFn kernel r γ π) ≤ ε / 4 ∧
          vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) ≤
            ε / 4 := ⟨hπ_ok, hfix_ok⟩
      simp [hcond] at hfail
    calc
      (genModelMeasure kernel N).real {ω_gen : GenSample S A N | (ω_gen, ς) ∈ Bad_c}
        ≤ (genModelMeasure kernel N).real (Good_bernᶜ ∪ Bad_fix) :=
            measureReal_mono hslice_sub (measure_ne_top _ _)
      _ ≤ (genModelMeasure kernel N).real Good_bernᶜ +
            (genModelMeasure kernel N).real Bad_fix := measureReal_union_le _ _
      _ ≤ δ' + δ' := add_le_add hBad_bern_le hBad_fix_le
      _ = 2 * δ' := by ring
  let Good_core : Set (GenSample S A N × ℝ) := Box_joint ∩ E_stab ∩ Bad_cᶜ
  have hGood_core_meas : MeasurableSet Good_core :=
    (hBox_meas.inter hE_stab_meas).inter hBad_c_meas.compl
  have hGood_core_ge : 1 - δ ≤ (conservativeJointMeasure kernel N ξ).real Good_core := by
    have hcompl_sub : Good_coreᶜ ⊆ Box_jointᶜ ∪ (E_stabᶜ ∪ Bad_c) := fun x hx ↦ by
      by_cases h1 : x ∈ Box_joint
      · by_cases h2 : x ∈ E_stab
        · exact Or.inr (Or.inr (by by_contra h3; exact hx ⟨⟨h1, h2⟩, h3⟩))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    have hcompl_le : (conservativeJointMeasure kernel N ξ).real Good_coreᶜ ≤ δ := calc
      (conservativeJointMeasure kernel N ξ).real Good_coreᶜ
        ≤ (conservativeJointMeasure kernel N ξ).real (Box_jointᶜ ∪ (E_stabᶜ ∪ Bad_c)) :=
            measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (conservativeJointMeasure kernel N ξ).real Box_jointᶜ +
            ((conservativeJointMeasure kernel N ξ).real E_stabᶜ +
              (conservativeJointMeasure kernel N ξ).real Bad_c) :=
            (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ ≤ 0 + (δ' + 2 * δ') :=
            add_le_add hBox_compl.le (add_le_add hE_stab_compl_le hBad_c_le)
      _ = δ := by dsimp only [δ']; ring
    have heq : (conservativeJointMeasure kernel N ξ).real Good_coreᶜ =
        1 - (conservativeJointMeasure kernel N ξ).real Good_core := by
      rw [measureReal_compl hGood_core_meas]
      simp [measureReal_def]
    linarith
  refine hGood_core_ge.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ⟨ω_gen, ς⟩ ⟨⟨hBox_mem, hStab_mem⟩, hNot_bad⟩
  have hς_ioo : ς ∈ Set.Ioo 0 ξ := hBox_mem.2
  have hStab_slice : ς ∈ stableThresholdSet (optQFn (empKernel hN_pos ω_gen) r γ) gap := by
    simp only [E_stab, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at hStab_mem
    rcases hStab_mem with ⟨_, rfl, h⟩
    exact h
  let πc := conservativePolicy (optQFn (empKernel hN_pos ω_gen) r γ) ς
  have hbounds :
      vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πc - valueFn kernel r γ πc) ≤ ε / 4 ∧
      vecInfNorm (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) ≤
        ε / 4 := by
    by_contra hfail
    exact hNot_bad (Set.mem_iUnion.mpr ⟨ω_gen, Set.mem_iUnion.mpr ⟨πc,
      ⟨rfl, ⟨⟨hς_ioo, rfl⟩, hStab_slice⟩, by simp [hfail]⟩⟩⟩)
  have hval : ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ πc s ≤ ε := by
    intro s
    have hopt_true : optValueFn kernel r γ s = valueFn kernel r γ πstar s :=
      congr_fun (valueFn_optPolicy_eq_optValueFn kernel r hγ0.le hγ1).symm s
    have h1 : valueFn kernel r γ πstar s - valueFn (empKernel hN_pos ω_gen) r γ πstar s ≤
        ε / 4 := by
      have habs := abs_apply_le_vecInfNorm
        (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) s
      have hneg := (abs_le.mp habs).1
      have hsub : (valueFn (empKernel hN_pos ω_gen) r γ πstar - valueFn kernel r γ πstar) s =
          valueFn (empKernel hN_pos ω_gen) r γ πstar s - valueFn kernel r γ πstar s := rfl
      rw [hsub] at hneg
      linarith [hbounds.2]
    have h2 : valueFn (empKernel hN_pos ω_gen) r γ πstar s -
        valueFn (empKernel hN_pos ω_gen) r γ πc s ≤ ξ / (1 - γ) :=
      lem_upper_bound_picon_Vhat_Vstar (empKernel hN_pos ω_gen) r πstar hγ0.le hγ1
        hς_ioo.1 hς_ioo.2.le s
    have h3 : valueFn (empKernel hN_pos ω_gen) r γ πc s - valueFn kernel r γ πc s ≤ ε / 4 := by
      have habs := abs_apply_le_vecInfNorm
        (valueFn (empKernel hN_pos ω_gen) r γ πc - valueFn kernel r γ πc) s
      have hpos := (abs_le.mp habs).2
      have hsub : (valueFn (empKernel hN_pos ω_gen) r γ πc - valueFn kernel r γ πc) s =
          valueFn (empKernel hN_pos ω_gen) r γ πc s - valueFn kernel r γ πc s := rfl
      rw [hsub] at hpos
      linarith [hbounds.1]
    rw [hopt_true]
    linarith
  refine ⟨fun s ↦ by linarith [hval s], fun s a ↦ ?_⟩
  have hq_diff : optQFn kernel r γ (s, a) - qFn kernel r γ πc (s, a) =
      γ * ∑ s' : S, (kernel (s, a) s').toReal *
        (optValueFn kernel r γ s' - valueFn kernel r γ πc s') := by
    rw [optQFn_apply, qFn_apply kernel r hγ0.le hγ1 πc s a]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hsum_le :
      ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r γ s' - valueFn kernel r γ πc s') ≤ ε := calc
    _ ≤ ∑ s' : S, (kernel (s, a) s').toReal * ε :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hval s') ENNReal.toReal_nonneg
    _ = (∑ s' : S, (kernel (s, a) s').toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [sum_pmf_toReal, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum_le hγ0.le]

/-- **Theorem 2 (`arXiv:2005.12900v8`, `main-results.tex:117-129`, `α = 5`)**:
there exist universal constants `c₀, c₁ > 0` such that on any finite MDP `(S, A, kernel, r, γ)`
with `0 ≤ r ≤ 1`, `0 < γ < 1`, `δ > 0`, `0 < ε ≤ 1 / (1 - γ)`, and sample size
`N ≥ c₀ log(|S| |A| / ((1 - γ)² ε δ)) / ((1 - γ)³ ε²)`, under threshold `ς ~ Unif(0, ξ)` with
`ξ = c₁ (1 - γ) ε / (|S|⁵ |A|⁵)` the conservative empirical policy `π_c` achieves `ε`-optimal
value and `γ ε`-optimal action-value with joint probability at least `1 - δ`. -/
theorem thm_sample_compl_conservative.{u, v} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [LinearOrder A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
        [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) ^ 2 * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ 5 * (Fintype.card A : ℝ) ^ 5)
          1 - δ ≤ (conservativeJointMeasure kernel N ξ).real {x : GenSample S A N × ℝ |
            let πc := conservativePolicy (optQFn (empKernel hN_pos x.1) r γ) x.2
            (∀ s, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πc s) ∧
            (∀ s a, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πc (s, a))} := by
  rcases thm_sample_compl_conservative_alpha.{u, v} (α := 5) (by norm_num) with
    ⟨c₀, c₁, hc₀, hc₁, hmain⟩
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro S A _ _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_max N hN_pos hN
  have hres := hmain kernel hr hγ0 hγ1 hδ0 hε0 hε_max hN_pos hN
  have h5_S : (Fintype.card S : ℝ) ^ (5 : ℝ) = (Fintype.card S : ℝ) ^ (5 : ℕ) := by simp
  have h5_A : (Fintype.card A : ℝ) ^ (5 : ℝ) = (Fintype.card A : ℝ) ^ (5 : ℕ) := by simp
  simpa only [h5_S, h5_A] using hres

/-- Sub-horizon corollary of Theorem 2 (`0 < ε ≤ 1 / √(1 - γ)`) recovering the verbatim
logarithmic factor `log(|S| |A| / ((1 - γ) ε δ))`. -/
theorem thm_sample_compl_conservative_subhorizon.{u, v} :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [LinearOrder A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
        [DiscreteMeasurableSpace S]
        (kernel : S × A → PMF S) {r : S × A → ℝ}, (∀ p, 0 ≤ r p ∧ r p ≤ 1) →
        ∀ {γ : ℝ}, 0 < γ → γ < 1 →
        ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ 1 / Real.sqrt (1 - γ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * Real.log ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
            ((1 - γ) * ε * δ)) / ((1 - γ) ^ 3 * ε ^ 2) ≤ (N : ℝ) →
          let ξ := c₁ * (1 - γ) * ε / ((Fintype.card S : ℝ) ^ 5 * (Fintype.card A : ℝ) ^ 5)
          1 - δ ≤ (conservativeJointMeasure kernel N ξ).real {x : GenSample S A N × ℝ |
            let πc := conservativePolicy (optQFn (empKernel hN_pos x.1) r γ) x.2
            (∀ s, optValueFn kernel r γ s - ε ≤ valueFn kernel r γ πc s) ∧
            (∀ s a, optQFn kernel r γ (s, a) - γ * ε ≤ qFn kernel r γ πc (s, a))} := by
  rcases thm_sample_compl_conservative.{u, v} with ⟨c₀, c₁, hc₀, hc₁, hmain⟩
  refine ⟨3 * c₀, c₁, by positivity, hc₁, ?_⟩
  intro S A _ _ _ _ _ _ _ _ _ kernel r hr γ hγ0 hγ1 δ ε hδ0 hε0 hε_sqrt N hN_pos hN ξ
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  push Not at hδ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ0
  have hs_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have ha_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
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
  exact hmain kernel hr hγ0 hγ1 hδ0 hε0 hε_max hN_pos hN_W

end ConservativePlanningMain

end Papers.arxiv_2005_12900

end
