module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.SupSupportLogRatio

import Mathlib.Probability.Independence.Integration

/-!
# Condensation Criterion and Invariant Measure Properties
(`Theorem 3`, `Lemma 3`)

This module formalizes `Theorem 3` (Section 3.2 and Section 4.5) and `Lemma 3`
(Section 4.6) of Linglong Yuan, *Kingman's model with random mutation probabilities: convergence
and condensation I* (`arXiv:2001.07033`):

- `Theorem 3` & `Remark 3`:
  - When there is no condensation at `h`, `\mathcal{I}_{0, h} = \mathcal{I}_Q` almost surely
    (`quenchedLimit_ae_eq_of_not_hasCondensation`) and `\mathcal{I} \stackrel{d}{=} \mathcal{I}_Q`
    (`quenchedLimit_identDistrib_of_not_hasCondensation`).
  - When `h = S_Q`, `\E[\ln(S_Q(1 - \beta_1)/\int y \mathcal{I}_Q(dy))] < 0` implies no
    condensation at `h` (`not_hasCondensation_of_eq_supSupport_of_lt`).
  - When `h > S_Q`, there is no condensation at `h` if and only if
    `\E[\ln(h(1 - \beta_1)/\int y \mathcal{I}_Q(dy))] \le 0`
    (`not_hasCondensation_iff_of_gt_supSupport`).
- `Lemma 3`: for any invariant measure `\nu` with `0 < \E[\beta]`, `\int y Q(dy) \le
  \E[\int y \nu(dy)] \le 1` (`meanFitness_invariantMeasure_bounds`), and
  `\E[\ln((1 - \beta)/\int y \nu(dy))]` is well defined in `[-\infty, -\ln \int y Q(dy)]` and
  depends only on the marginal laws of `\beta` and `\nu`
  (`expectation_log_ratio_invariantMeasure_bounds`).

## Main declarations

- `Papers.arxiv_2001_07033.quenchedLimit_ae_eq_of_not_hasCondensation`: `Remark 3`.
- `Papers.arxiv_2001_07033.quenchedLimit_identDistrib_of_not_hasCondensation`:
  `Theorem 3` distributional identity.
- `Papers.arxiv_2001_07033.not_hasCondensation_of_eq_supSupport_of_lt`:
  `Theorem 3`-1.
- `Papers.arxiv_2001_07033.not_hasCondensation_iff_of_gt_supSupport`: `Theorem 3`-2.
- `Papers.arxiv_2001_07033.meanFitness_invariantMeasure_bounds`,
  `Papers.arxiv_2001_07033.expectation_log_ratio_invariantMeasure_bounds`: `Lemma 3`.

## Source correspondence

- Section 3.2 & Section 4.5 (`Theorem 3`, `Eq. (6)`, `Eq. (7)`,
  `Remark 3`): `quenchedLimit_ae_eq_of_not_hasCondensation`,
  `quenchedLimit_identDistrib_of_not_hasCondensation`,
  `not_hasCondensation_of_eq_supSupport_of_lt`,
  `not_hasCondensation_iff_of_gt_supSupport`.
- Section 4.6 (`Lemma 3`): `meanFitness_invariantMeasure_bounds`,
  `expectation_log_ratio_invariantMeasure_bounds`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `Theorem 3` and `Remark 3`: Condensation Criterion -/

/-- `Remark 3`: if there is no condensation at `h`, then `\mathcal{I}_{0, h}` and
`\mathcal{I}_Q` agree almost surely. -/
theorem quenchedLimit_ae_eq_of_not_hasCondensation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hnocond : ¬ HasCondensation μ Q h (randomQuenchedLimit β Q h 0)) :
    randomQuenchedLimit β Q h 0 =ᵐ[μ] randomQuenchedLimit β Q (supSupport Q) 0 := by
  rcases eq_or_lt_of_le hQh with h_eq | h_lt
  · subst h_eq; exact EventuallyEq.rfl
  · have hQ_atom : (Q : Measure Fitness) {h} = 0 :=
      measure_mono_null
        (fun x (hx : x = h) ↦
          Set.mem_Ioi.mpr (Eq.subst (motive := fun z ↦ supSupport Q < z) hx.symm h_lt))
        (supSupport_le_iff.mp (le_rfl : supSupport Q ≤ supSupport Q))
    have hnot_pos : ¬ ∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} :=
      fun hpos ↦ hnocond ⟨hQ_atom, hpos⟩
    have hae_zero : ∀ᵐ ω ∂μ, (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} = 0 := by
      rcases randomQuenchedLimit_singleton_zero_or_pos_ae hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh
        with hp | hz
      · exact absurd hp hnot_pos
      · exact hz
    filter_upwards [hae_zero] with ω hω
    have hmass0 : quenchedMass (fun m ↦ β m ω) Q h 0 = 0 := by
      have hm := randomQuenchedMass_eq_singleton β Q hQ0 hQh hβ_lt hQ_atom 0 ω
      rw [randomQuenchedMass_def] at hm
      rw [hm, Measure.real, hω, ENNReal.toReal_zero]
    exact (quenchedLimit_eq_of_quenchedMass_eq_zero (fun m ↦ β m ω) Q hQ0
      le_rfl h_lt (fun m ↦ hβ_lt _ ω) hmass0 0).1.symm

/-- `Theorem 3` (distributional identity): if there is no condensation at `h`, then
`\mathcal{I}_{0, h} \stackrel{d}{=} \mathcal{I}_Q`. -/
theorem quenchedLimit_identDistrib_of_not_hasCondensation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hnocond : ¬ HasCondensation μ Q h (randomQuenchedLimit β Q h 0)) :
    IdentDistrib (randomQuenchedLimit β Q h 0) (randomQuenchedLimit β Q (supSupport Q) 0) μ μ :=
  IdentDistrib.of_ae_eq (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable
    (quenchedLimit_ae_eq_of_not_hasCondensation hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh hnocond)

/-- Theorem 3 (part 1, Eq. (6)): when `h = S_Q`,
`\E[\ln(S_Q(1 - \beta_1) / \int y \mathcal{I}_Q(dy))] < 0` implies there is no condensation at
`S_Q`. -/
theorem not_hasCondensation_of_eq_supSupport_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) (hQ0 : Q ≠ diracLaw 0) :
    let h := supSupport Q
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 0 ω))
    upperBoundedExpectation μ C f < 0 →
      ¬ HasCondensation μ Q h (randomQuenchedLimit β Q h 0) := by
  intro h C f hlt hcond
  have heq := expectation_scaledLog_eq_zero_of_condensation hβ_meas hβ_indep hβ_law hβ_lt Q hQ0
    le_rfl hcond.1 hcond.2
  exact lt_irrefl (0 : EReal) (heq ▸ hlt)

private lemma meanFitness_quenchedLimit_lt_of_singleton_pos {b : ℕ → Fitness}
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q < h)
    (hb : ∀ m, b (m + 1) < 1)
    (hpos : 0 < (quenchedLimit b Q h 0 : Measure Fitness) {h}) :
    meanFitness (quenchedLimit b Q (supSupport Q) 0) < meanFitness (quenchedLimit b Q h 0) := by
  let uSQ := quenchedLimit b Q (supSupport Q) 0
  let uh := quenchedLimit b Q h 0
  have hcomp : CompOrder (supSupport Q) (uh : Measure Fitness) (uSQ : Measure Fitness) :=
    quenchedLimit_compOrder_of_lt b Q hQ0 le_rfl hQh hb 0
  have huSQ_supp : supSupport uSQ ≤ supSupport Q :=
    (quenchedLimit_spec b Q (supSupport Q) hQ0 le_rfl hb 0).1
  have huh_supp : supSupport uh ≤ h :=
    (quenchedLimit_spec b Q h hQ0 hQh.le hb 0).1
  have hdiff : ∫ x : Fitness, (x : ℝ) ∂(uh : Measure Fitness) -
      ∫ x : Fitness, (x : ℝ) ∂(uSQ : Measure Fitness) =
      ∫ x : Fitness, ((h : ℝ) - (x : ℝ)) ∂(uSQ : Measure Fitness) -
        ∫ x : Fitness, ((h : ℝ) - (x : ℝ)) ∂(uh : Measure Fitness) := by
    rw [integral_sub (integrable_const _) (integrable_coe_fitness uSQ),
      integral_sub (integrable_const _) (integrable_coe_fitness uh),
      integral_const, integral_const, measureReal_def, measureReal_def,
      measure_univ, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [meanFitness_def, meanFitness_def, ← sub_pos, hdiff, sub_pos]
  have hle_lint :
      ∫⁻ x : Fitness, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(uh : Measure Fitness) <
        ∫⁻ x : Fitness, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(uSQ : Measure Fitness) := by
    have hrestrict_uh :
        ∫⁻ x : Fitness, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(uh : Measure Fitness) =
          ∫⁻ x in Set.Iic (supSupport Q), ENNReal.ofReal ((h : ℝ) - (x : ℝ))
            ∂(uh : Measure Fitness) := by
      have hdecomp :=
        lintegral_add_compl (f := fun x : Fitness ↦ ENNReal.ofReal ((h : ℝ) - (x : ℝ)))
          (s := Set.Iic (supSupport Q)) measurableSet_Iic (μ := (uh : Measure Fitness))
      have hcompl_eq : (Set.Iic (supSupport Q))ᶜ =
          ((Set.Iic (supSupport Q))ᶜ \ {h}) ∪ {h} := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_union, Set.mem_sdiff,
          Set.mem_singleton_iff]; constructor
        · intro hx
          by_cases hxh : x = h
          · exact Or.inr hxh
          · exact Or.inl ⟨hx, hxh⟩
        · rintro (⟨hx, _⟩ | rfl)
          · exact hx
          · exact hQh
      have hnull1 : (uh : Measure Fitness) ((Set.Iic (supSupport Q))ᶜ \ {h}) = 0 := by
        have hsub : (Set.Iic (supSupport Q))ᶜ \ {h} ⊆ (Set.Iic (supSupport Q) ∪ {h})ᶜ := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Iic, not_le,
            Set.mem_singleton_iff, Set.mem_union] at hx ⊢
          push Not; exact hx
        exact measure_mono_null hsub (quenchedLimit_support b Q h 0)
      have hcompl_lint :
          ∫⁻ x in (Set.Iic (supSupport Q))ᶜ, ENNReal.ofReal ((h : ℝ) - (x : ℝ))
            ∂(uh : Measure Fitness) = 0 := by
        rw [hcompl_eq, lintegral_union (measurableSet_singleton h) disjoint_sdiff_self_left,
          setLIntegral_measure_zero _ _ hnull1, Measure.restrict_singleton,
          lintegral_smul_measure, lintegral_dirac,
          sub_self, ENNReal.ofReal_zero, smul_eq_mul, mul_zero, add_zero]
      rw [hcompl_lint, add_zero] at hdecomp
      exact hdecomp.symm
    have hrestrict_uSQ :
        ∫⁻ x : Fitness, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(uSQ : Measure Fitness) =
          ∫⁻ x in Set.Iic (supSupport Q), ENNReal.ofReal ((h : ℝ) - (x : ℝ))
            ∂(uSQ : Measure Fitness) := by
      have hdecomp :=
        lintegral_add_compl (f := fun x : Fitness ↦ ENNReal.ofReal ((h : ℝ) - (x : ℝ)))
          (s := Set.Iic (supSupport Q)) measurableSet_Iic (μ := (uSQ : Measure Fitness))
      rw [Set.compl_Iic, setLIntegral_measure_zero _ _ (supSupport_le_iff.mp huSQ_supp),
        add_zero] at hdecomp
      exact hdecomp.symm
    rw [hrestrict_uh, hrestrict_uSQ]
    have hmass_strict : (uh : Measure Fitness) (Set.Iic (supSupport Q)) <
        (uSQ : Measure Fitness) (Set.Iic (supSupport Q)) := by
      have huSQ_one : (uSQ : Measure Fitness) (Set.Iic (supSupport Q)) = 1 := by
        have hsum := measure_add_measure_compl (s := Set.Iic (supSupport Q)) measurableSet_Iic
          (μ := (uSQ : Measure Fitness))
        rw [Set.compl_Iic, supSupport_le_iff.mp huSQ_supp, add_zero, measure_univ] at hsum
        exact hsum
      rw [huSQ_one]
      have hsum_uh := measure_add_measure_compl (s := Set.Iic (supSupport Q)) measurableSet_Iic
        (μ := (uh : Measure Fitness))
      rw [measure_univ] at hsum_uh
      have hcompl_pos : 0 < (uh : Measure Fitness) ((Set.Iic (supSupport Q))ᶜ) :=
        lt_of_lt_of_le hpos (measure_mono fun x (hx : x = h) ↦
          Set.mem_compl (Set.notMem_Iic.mpr
            (Eq.subst (motive := fun z ↦ supSupport Q < z) hx.symm hQh)))
      have hlt_top : (uh : Measure Fitness) (Set.Iic (supSupport Q)) < ⊤ := measure_lt_top _ _
      by_contra hge
      rw [not_lt] at hge
      have h1 : 1 + 0 < (uh : Measure Fitness) (Set.Iic (supSupport Q)) +
          (uh : Measure Fitness) ((Set.Iic (supSupport Q))ᶜ) :=
        ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hcompl_pos
      rw [add_zero, hsum_uh] at h1
      exact lt_irrefl 1 h1
    have hδ : 0 < (h : ℝ) - (supSupport Q : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hQh)
    have hle_Iic : (uh : Measure Fitness).restrict (Set.Iic (supSupport Q)) ≤
        (uSQ : Measure Fitness).restrict (Set.Iic (supSupport Q)) :=
      compOrder_iff_restrict_le.mp hcomp
    let ν : Measure Fitness := (uSQ : Measure Fitness).restrict (Set.Iic (supSupport Q)) -
      (uh : Measure Fitness).restrict (Set.Iic (supSupport Q))
    have hν_pos : 0 < ν (Set.Iic (supSupport Q)) := by
      dsimp only [ν]
      rw [Measure.sub_apply measurableSet_Iic hle_Iic]
      exact tsub_pos_of_lt (by simpa [Measure.restrict_apply measurableSet_Iic] using hmass_strict)
    have hν_eq : (uSQ : Measure Fitness).restrict (Set.Iic (supSupport Q)) =
        (uh : Measure Fitness).restrict (Set.Iic (supSupport Q)) + ν :=
      (Measure.sub_add_cancel_of_le hle_Iic).symm.trans (add_comm _ _)
    rw [hν_eq, lintegral_add_measure]
    have hpos_term : 0 < ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
      have hlb : ENNReal.ofReal ((h : ℝ) - (supSupport Q : ℝ)) * ν (Set.Iic (supSupport Q)) ≤
          ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
        calc ENNReal.ofReal ((h : ℝ) - (supSupport Q : ℝ)) * ν (Set.Iic (supSupport Q))
            = ∫⁻ _ in Set.Iic (supSupport Q),
                ENNReal.ofReal ((h : ℝ) - (supSupport Q : ℝ)) ∂ν := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Set.Iic (supSupport Q), ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
              refine setLIntegral_mono (ENNReal.measurable_ofReal.comp
                (measurable_const.sub measurable_coe_fitness)) fun x hx ↦ ?_
              exact ENNReal.ofReal_le_ofReal (by linarith [Subtype.coe_le_coe.mpr hx])
          _ ≤ ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := setLIntegral_le_lintegral _ _
      exact lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hδ) hν_pos.ne') hlb
    have hfin_uh :
        (∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂((uh : Measure Fitness).restrict
          (Set.Iic (supSupport Q)))) ≠ ⊤ := by
      have hbound :
          (∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂((uh : Measure Fitness).restrict
            (Set.Iic (supSupport Q)))) ≤
          ∫⁻ _, ENNReal.ofReal (h : ℝ) ∂((uh : Measure Fitness).restrict
            (Set.Iic (supSupport Q))) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by linarith [unitInterval.nonneg x])
      refine (hbound.trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_lt_top ((uh : Measure Fitness).restrict (Set.Iic (supSupport Q))) Set.univ)
    exact ENNReal.lt_add_right hfin_uh hpos_term.ne'
  have hae_uh : ∀ᵐ (x : Fitness) ∂(uh : Measure Fitness), 0 ≤ (h : ℝ) - (x : ℝ) := by
    filter_upwards [ae_le_supSupport uh] with (x : Fitness) hx
    exact sub_nonneg.mpr (hx.trans (Subtype.coe_le_coe.mpr huh_supp))
  have hae_uSQ : ∀ᵐ (x : Fitness) ∂(uSQ : Measure Fitness), 0 ≤ (h : ℝ) - (x : ℝ) := by
    filter_upwards [ae_le_supSupport uSQ] with (x : Fitness) hx
    exact sub_nonneg.mpr (hx.trans (Subtype.coe_le_coe.mpr (huSQ_supp.trans hQh.le)))
  have hof_uh := ofReal_integral_eq_lintegral_ofReal
    ((integrable_const (h : ℝ)).sub (integrable_coe_fitness uh)) hae_uh
  have hof_uSQ := ofReal_integral_eq_lintegral_ofReal
    ((integrable_const (h : ℝ)).sub (integrable_coe_fitness uSQ)) hae_uSQ
  by_contra hge
  rw [not_lt] at hge
  exact not_le_of_gt hle_lint (hof_uSQ ▸ hof_uh ▸ ENNReal.ofReal_le_ofReal hge)

/-- `Theorem 3` (part 2, `Eq. (7)`): when `h > S_Q`, there is no condensation at
`h` if and only if `\E[\ln(h(1 - \beta_1) / \int y \mathcal{I}_Q(dy))] \le 0`. -/
theorem not_hasCondensation_iff_of_gt_supSupport {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q < h) :
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f_SQ := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q (supSupport Q) 0 ω))
    ¬ HasCondensation μ Q h (randomQuenchedLimit β Q h 0) ↔
      upperBoundedExpectation μ C f_SQ ≤ 0 := by
  intro C f_SQ
  have hQ_atom : (Q : Measure Fitness) {h} = 0 :=
    measure_mono_null
      (fun x (hx : x = h) ↦
        Set.mem_Ioi.mpr (Eq.subst (motive := fun z ↦ supSupport Q < z) hx.symm hQh))
      (supSupport_le_iff.mp (le_rfl : supSupport Q ≤ supSupport Q))
  let f_h := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
    meanFitness (randomQuenchedLimit β Q h 0 ω))
  constructor
  · intro hnocond
    have hae_lim := quenchedLimit_ae_eq_of_not_hasCondensation hβ_meas hβ_indep hβ_law hβ_lt
      Q hQ0 hQh.le hnocond
    have hae_f : f_SQ =ᵐ[μ] f_h := by
      filter_upwards [hae_lim] with ω hω
      dsimp only [f_SQ, f_h]
      rw [hω]
    have hcongr : upperBoundedExpectation μ C f_SQ = upperBoundedExpectation μ C f_h := by
      rw [upperBoundedExpectation_def, upperBoundedExpectation_def]
      congr 2
      refine lintegral_congr_ae ?_
      filter_upwards [hae_f] with ω hω
      rw [hω]
    rw [hcongr]
    exact expectation_scaledLog_nonpos hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh.le hQ_atom
  · intro hle hcond
    have hzero := expectation_scaledLog_eq_zero_of_condensation hβ_meas hβ_indep hβ_law hβ_lt
      Q hQ0 hQh.le hcond.1 hcond.2
    have hlt_ae : ∀ᵐ ω ∂μ, f_h ω < f_SQ ω := by
      filter_upwards [hcond.2] with ω hpos
      have hm_lt := meanFitness_quenchedLimit_lt_of_singleton_pos Q hQ0 hQh
        (fun m ↦ hβ_lt _ ω) hpos
      have hm_SQ_pos : 0 < meanFitness (randomQuenchedLimit β Q (supSupport Q) 0 ω) :=
        meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt 0 ω
      have hnum_pos : 0 < (h : ℝ) * (1 - (β 1 ω : ℝ)) :=
        mul_pos (lt_of_le_of_lt (unitInterval.nonneg _) (Subtype.coe_lt_coe.mpr hQh))
          (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))
      exact Real.log_lt_log (div_pos hnum_pos (hm_SQ_pos.trans hm_lt))
        (div_lt_div_of_pos_left hnum_pos hm_SQ_pos hm_lt)
    have hf_h_meas : Measurable f_h :=
      Real.measurable_log.comp (((measurable_const.mul (measurable_const.sub
        (measurable_coe_fitness.comp (hβ_meas 1))))).div
        (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 0)))
    have hf_SQ_meas : Measurable f_SQ :=
      Real.measurable_log.comp (((measurable_const.mul (measurable_const.sub
        (measurable_coe_fitness.comp (hβ_meas 1))))).div
        (measurable_meanFitness.comp
          (measurable_randomQuenchedLimit hβ_meas Q (supSupport Q) 0)))
    have hf_h_le : ∀ ω, f_h ω ≤ C := fun ω ↦ by
      have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh.le hβ_lt 0 ω
      have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
      have hh_pos : 0 < (h : ℝ) :=
        lt_of_le_of_lt (unitInterval.nonneg _) (Subtype.coe_lt_coe.mpr hQh)
      have hnum_pos : 0 < (h : ℝ) * (1 - (β 1 ω : ℝ)) :=
        mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))
      exact Real.log_le_log (div_pos hnum_pos (hmQ_pos.trans_le hm_ge))
        (div_le_div₀ (by positivity)
          (mul_le_of_le_one_right hh_pos.le (unitInterval.one_sub_le_one (β 1 ω))) hmQ_pos hm_ge)
    have hf_SQ_le : ∀ ω, f_SQ ω ≤ C := fun ω ↦ by
      have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 0 ω
      have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
      have hh_pos : 0 < (h : ℝ) :=
        lt_of_le_of_lt (unitInterval.nonneg _) (Subtype.coe_lt_coe.mpr hQh)
      have hnum_pos : 0 < (h : ℝ) * (1 - (β 1 ω : ℝ)) :=
        mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))
      exact Real.log_le_log (div_pos hnum_pos (hmQ_pos.trans_le hm_ge))
        (div_le_div₀ (by positivity)
          (mul_le_of_le_one_right hh_pos.le (unitInterval.one_sub_le_one (β 1 ω))) hmQ_pos hm_ge)
    have hf_h_int : Integrable f_h μ :=
      integrable_of_bot_lt_upperBoundedExpectation hf_h_meas hf_h_le
        (by rw [hzero]; exact EReal.bot_lt_coe 0)
    have hf_SQ_int : Integrable f_SQ μ := by
      refine Integrable.mono' ((integrable_const (2 * |C|)).add hf_h_int.abs)
        hf_SQ_meas.aestronglyMeasurable ?_
      filter_upwards [hlt_ae] with ω hlt
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hf_SQ_le ω
      exact ⟨by linarith [neg_abs_le C, neg_abs_le (f_h ω), abs_nonneg C, hlt],
        by linarith [h1, le_abs_self C, abs_nonneg C, abs_nonneg (f_h ω)]⟩
    dsimp only at hzero
    rw [upperBoundedExpectation_eq_integral hf_h_le hf_h_int] at hzero
    rw [upperBoundedExpectation_eq_integral hf_SQ_le hf_SQ_int] at hle
    have hint_h0 : ∫ ω, f_h ω ∂μ = 0 := EReal.coe_eq_coe_iff.mp hzero
    have hint_SQ_le0 : ∫ ω, f_SQ ω ∂μ ≤ 0 := EReal.coe_le_coe_iff.mp hle
    have hsub_pos : 0 < ∫ ω, (fun ω ↦ f_SQ ω - f_h ω) ω ∂μ := by
      change 0 < ∫ ω, (f_SQ - f_h) ω ∂μ
      rw [integral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [hlt_ae] with ω hlt; exact sub_nonneg.mpr hlt.le)
        (hf_SQ_int.sub hf_h_int)]
      have hsub_univ : Set.univ \ Function.support (fun ω ↦ f_SQ ω - f_h ω) ⊆
          {ω | ¬ f_h ω < f_SQ ω} := by
        intro ω hω hlt
        exact hω.2 (Function.mem_support.mpr (sub_ne_zero.mpr hlt.ne'))
      have hnull_compl : μ (Set.univ \ Function.support (fun ω ↦ f_SQ ω - f_h ω)) = 0 :=
        measure_mono_null hsub_univ (ae_iff.mp hlt_ae)
      have huniv_eq : μ (Function.support (fun ω ↦ f_SQ ω - f_h ω)) = 1 := by
        have h1 := measure_add_measure_compl (s := Function.support (fun ω ↦ f_SQ ω - f_h ω))
          ((hf_SQ_meas.sub hf_h_meas) (measurableSet_singleton 0).compl) (μ := μ)
        rw [Set.compl_eq_univ_sdiff, hnull_compl, add_zero, measure_univ] at h1
        exact h1
      change 0 < μ (Function.support (fun ω ↦ f_SQ ω - f_h ω))
      rw [huniv_eq]
      exact zero_lt_one
    dsimp only at hsub_pos
    rw [integral_sub hf_SQ_int hf_h_int] at hsub_pos
    linarith

/-! ### `Lemma 3`: Mean Fitness and Log-Ratio Bounds for Invariant Measures -/

/-- `Lemma 3` (mean fitness bounds): if `\nu` is an invariant measure for `Q` with
`0 < \E[\beta]` (i.e. `\mathcal{L} \neq \delta_0`), then
`\int y Q(dy) \le \E[\int y \nu(dy)] \le 1`. -/
theorem meanFitness_invariantMeasure_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : Ω → Fitness} {ℒ Q : FitnessLaw}
    {ν : Ω → FitnessLaw}
    (hβ_meas : Measurable β) (hν_meas : Measurable ν)
    (hindep : IndepFun β ν μ)
    (hβ_law : μ.map β = (ℒ : Measure Fitness)) (hℒ0 : ℒ ≠ diracLaw 0)
    (hinv : IdentDistrib ν (fun ω ↦ kingmanStep (β ω) Q (ν ω)) μ μ) :
    meanFitness Q ≤ ∫ ω, meanFitness (ν ω) ∂μ ∧ ∫ ω, meanFitness (ν ω) ∂μ ≤ 1 := by
  have hmν_meas : Measurable (fun ω ↦ meanFitness (ν ω)) :=
    measurable_meanFitness.comp hν_meas
  have hmν_int : Integrable (fun ω ↦ meanFitness (ν ω)) μ :=
    Integrable.mono' (integrable_const 1) hmν_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (meanFitness_nonneg _)]
        exact meanFitness_le_one _)
  have hupper : ∫ ω, meanFitness (ν ω) ∂μ ≤ 1 := by
    calc ∫ ω, meanFitness (ν ω) ∂μ
        ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono hmν_int (integrable_const 1)
            fun ω ↦ meanFitness_le_one _
      _ = 1 := by simp
  have hβ_int : Integrable (fun ω ↦ (β ω : ℝ)) μ :=
    Integrable.mono' (integrable_const 1)
      (measurable_coe_fitness.comp hβ_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (unitInterval.nonneg _)]; exact unitInterval.le_one _)
  have hmean_β : ∫ ω, (β ω : ℝ) ∂μ = meanFitness ℒ := by
    rw [meanFitness_def, ← hβ_law,
      integral_map hβ_meas.aemeasurable measurable_coe_fitness.aestronglyMeasurable]
  have hindep_prod : IndepFun (fun ω ↦ 1 - (β ω : ℝ)) (fun ω ↦ meanFitness (ν ω)) μ :=
    hindep.comp (measurable_const.sub measurable_coe_fitness) measurable_meanFitness
  have h1m_int : Integrable (fun ω ↦ 1 - (β ω : ℝ)) μ := (integrable_const 1).sub hβ_int
  have hmul_int : Integrable (fun ω ↦ (1 - (β ω : ℝ)) * meanFitness (ν ω)) μ :=
    hmν_int.bdd_mul h1m_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (unitInterval.one_sub_nonneg _)]; exact unitInterval.one_sub_le_one _)
  have hstep_int : Integrable (fun ω ↦ meanFitness (kingmanStep (β ω) Q (ν ω))) μ := by
    have heq : (fun ω ↦ meanFitness (kingmanStep (β ω) Q (ν ω))) =
        fun ω ↦ (1 - (β ω : ℝ)) * meanFitness (sizeBiased (ν ω)) +
          (β ω : ℝ) * meanFitness Q := funext fun ω ↦ meanFitness_kingmanStep _ _ _
    rw [heq]
    refine (Integrable.mono' (integrable_const 1)
      (((measurable_const.sub (measurable_coe_fitness.comp hβ_meas)).mul
        (measurable_meanFitness.comp (measurable_sizeBiased.comp hν_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)).add (hβ_int.mul_const _)
    change ‖(1 - (β ω : ℝ)) * meanFitness (sizeBiased (ν ω))‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (unitInterval.one_sub_nonneg _) (meanFitness_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (meanFitness_le_one _)
      (unitInterval.one_sub_nonneg _)).trans (by simpa using unitInterval.one_sub_le_one _)
  have hid_eq : ∫ ω, meanFitness (ν ω) ∂μ =
      ∫ ω, meanFitness (kingmanStep (β ω) Q (ν ω)) ∂μ :=
    (hinv.comp measurable_meanFitness).integral_eq
  have hge : ∫ ω, ((1 - (β ω : ℝ)) * meanFitness (ν ω) + (β ω : ℝ) * meanFitness Q) ∂μ ≤
      ∫ ω, meanFitness (kingmanStep (β ω) Q (ν ω)) ∂μ := by
    refine integral_mono (hmul_int.add (hβ_int.mul_const _)) hstep_int fun ω ↦ ?_
    rw [meanFitness_kingmanStep]
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (meanFitness_le_meanFitness_sizeBiased _)
        (unitInterval.one_sub_nonneg _)) _
  rw [integral_add hmul_int (hβ_int.mul_const _),
    hindep_prod.integral_fun_mul_eq_mul_integral
      h1m_int.aestronglyMeasurable hmν_int.aestronglyMeasurable,
    integral_sub (integrable_const 1) hβ_int, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_mul_const, hmean_β, ← hid_eq] at hge
  have hmℒ_pos : 0 < meanFitness ℒ := (meanFitness_pos_iff ℒ).mpr hℒ0
  refine ⟨?_, hupper⟩
  nlinarith

/-- `Lemma 3` (log-ratio bounds): for any invariant measure `\nu` with `Q \neq \delta_0`,
`\mathcal{L} \neq \delta_0`, and `\beta < 1`, `\ln \int y \nu(dy)` is integrable with
`\ln \int y Q(dy) \le \E[\ln \int y \nu(dy)] \le 0`, and
`\E[\ln((1 - \beta)/\int y \nu(dy))] = \E[\ln(1 - \beta)] - \E[\ln \int y \nu(dy)]` is well
defined in `[-\infty, -\ln \int y Q(dy)]` and depends only on the marginal laws of `\beta` and
`\nu`. -/
theorem expectation_log_ratio_invariantMeasure_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : Ω → Fitness} {ℒ Q : FitnessLaw}
    {ν : Ω → FitnessLaw}
    (hβ_meas : Measurable β) (hν_meas : Measurable ν)
    (hindep : IndepFun β ν μ)
    (hβ_law : μ.map β = (ℒ : Measure Fitness)) (hℒ0 : ℒ ≠ diracLaw 0)
    (hβ_lt : ∀ ω, β ω < 1)
    (hQ0 : Q ≠ diracLaw 0)
    (hinv : IdentDistrib ν (fun ω ↦ kingmanStep (β ω) Q (ν ω)) μ μ) :
    let E_log := upperBoundedExpectation μ 0 (fun ω ↦ Real.log (1 - (β ω : ℝ))) -
      ((∫ ω, Real.log (meanFitness (ν ω)) ∂μ : ℝ) : EReal)
    Integrable (fun ω ↦ Real.log (meanFitness (ν ω))) μ ∧
      Real.log (meanFitness Q) ≤ ∫ ω, Real.log (meanFitness (ν ω)) ∂μ ∧
      ∫ ω, Real.log (meanFitness (ν ω)) ∂μ ≤ 0 ∧
      E_log ≤ ((-Real.log (meanFitness Q) : ℝ) : EReal) ∧
      E_log =
        upperBoundedExpectation (μ.map β) 0 (fun b : Fitness ↦ Real.log (1 - (b : ℝ))) -
          ((∫ u : FitnessLaw, Real.log (meanFitness u) ∂(μ.map ν) : ℝ) : EReal) := by
  intro E_log
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  have hmℒ_pos : 0 < meanFitness ℒ := (meanFitness_pos_iff ℒ).mpr hℒ0
  have hβ_int : Integrable (fun ω ↦ (β ω : ℝ)) μ :=
    Integrable.mono' (integrable_const 1)
      (measurable_coe_fitness.comp hβ_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (unitInterval.nonneg _)]; exact unitInterval.le_one _)
  have hmean_β : ∫ ω, (β ω : ℝ) ∂μ = meanFitness ℒ := by
    rw [meanFitness_def, ← hβ_law,
      integral_map hβ_meas.aemeasurable measurable_coe_fitness.aestronglyMeasurable]
  have hmν_pos_ae : ∀ᵐ ω ∂μ, 0 < meanFitness (ν ω) := by
    let S₀ : Set Ω := {ω | meanFitness (ν ω) = 0}
    have hS₀_meas : MeasurableSet S₀ :=
      (measurable_meanFitness.comp hν_meas) (measurableSet_singleton 0)
    let B₀ : Set Ω := {ω | β ω = 0}
    have hB₀_meas : MeasurableSet B₀ := hβ_meas (measurableSet_singleton 0)
    have hstep_sub : {ω | meanFitness (kingmanStep (β ω) Q (ν ω)) = 0} ⊆ B₀ ∩ S₀ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, meanFitness_kingmanStep] at hω
      have h1 : 0 ≤ (1 - (β ω : ℝ)) * meanFitness (sizeBiased (ν ω)) :=
        mul_nonneg (unitInterval.one_sub_nonneg _) (meanFitness_nonneg _)
      have h2 : 0 ≤ (β ω : ℝ) * meanFitness Q :=
        mul_nonneg (unitInterval.nonneg _) hmQ_pos.le
      have h2_zero : (β ω : ℝ) * meanFitness Q = 0 := by linarith
      have h1_zero : (1 - (β ω : ℝ)) * meanFitness (sizeBiased (ν ω)) = 0 := by linarith
      have hβ0 : β ω = 0 := Subtype.ext ((mul_eq_zero.mp h2_zero).resolve_right hmQ_pos.ne')
      have h1m_pos : 0 < 1 - (β ω : ℝ) := by simp [hβ0]
      have hsb0 : meanFitness (sizeBiased (ν ω)) = 0 :=
        (mul_eq_zero.mp h1_zero).resolve_left h1m_pos.ne'
      have hm0 : meanFitness (ν ω) = 0 :=
        le_antisymm (hsb0 ▸ meanFitness_le_meanFitness_sizeBiased (ν ω)) (meanFitness_nonneg _)
      exact ⟨hβ0, hm0⟩
    have hid_prob : μ S₀ = μ {ω | meanFitness (kingmanStep (β ω) Q (ν ω)) = 0} := by
      have hm_id : IdentDistrib (fun ω ↦ meanFitness (ν ω))
          (fun ω ↦ meanFitness (kingmanStep (β ω) Q (ν ω))) μ μ :=
        hinv.comp measurable_meanFitness
      exact hm_id.measure_mem_eq (measurableSet_singleton 0)
    have h_indep_inter : μ (B₀ ∩ S₀) = μ B₀ * μ S₀ := by
      have hB_eq : B₀ = β ⁻¹' {0} := rfl
      have hS_eq : S₀ = (fun ω ↦ meanFitness (ν ω)) ⁻¹' {0} := rfl
      have hindep_m : IndepFun β (fun ω ↦ meanFitness (ν ω)) μ :=
        hindep.comp measurable_id measurable_meanFitness
      rw [hB_eq, hS_eq]
      exact hindep_m.measure_inter_preimage_eq_mul (s := {0}) (t := {0})
        (measurableSet_singleton 0) (measurableSet_singleton 0)
    have hle_mul : μ S₀ ≤ μ B₀ * μ S₀ := by
      rw [← h_indep_inter, hid_prob]
      exact measure_mono hstep_sub
    have hB₀_lt_one : μ B₀ < 1 := by
      by_contra hge1
      rw [not_lt] at hge1
      have hB₀_one : μ B₀ = 1 := le_antisymm prob_le_one hge1
      have hae_β0 : ∀ᵐ ω ∂μ, β ω = 0 := by
        rw [ae_iff]
        have hcomp := measure_add_measure_compl hB₀_meas (μ := μ)
        rw [hB₀_one, measure_univ] at hcomp
        have hzero : μ B₀ᶜ = 0 := by
          have := congrArg ENNReal.toReal hcomp
          rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one]
            at this
          by_contra hne0
          have hpos := ENNReal.toReal_pos hne0 (measure_ne_top _ _)
          linarith
        convert hzero using 2
      have hmβ0 : ∫ ω, (β ω : ℝ) ∂μ = 0 := by
        have hae_r : (fun ω ↦ (β ω : ℝ)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae_β0] with ω hω; simp [hω]
        rw [integral_congr_ae hae_r, integral_zero]
      linarith [hmean_β, hmℒ_pos]
    have hS₀_zero : μ S₀ = 0 := by
      by_contra hne0
      have hlt : μ B₀ * μ S₀ < 1 * μ S₀ :=
        ENNReal.mul_lt_mul_left hne0 (measure_ne_top _ _) hB₀_lt_one
      rw [one_mul] at hlt
      exact not_le_of_gt hlt hle_mul
    rw [ae_iff]
    have heq : {ω | ¬ 0 < meanFitness (ν ω)} = S₀ := by
      ext ω; simp only [Set.mem_ofPred_eq, not_lt, S₀]
      exact ⟨fun h ↦ le_antisymm h (meanFitness_nonneg _), le_of_eq⟩
    rwa [heq]
  have heps_lb : ∀ ε : ℝ, 0 < ε →
      Real.log (meanFitness Q + ε) ≤ ∫ ω, Real.log (meanFitness (ν ω) + ε) ∂μ := by
    intro ε hε
    have hlog_meas : Measurable (fun u : FitnessLaw ↦ Real.log (meanFitness u + ε)) :=
      Real.measurable_log.comp (measurable_meanFitness.add_const ε)
    have hlog_int : Integrable (fun ω ↦ Real.log (meanFitness (ν ω) + ε)) μ := by
      refine Integrable.mono' (integrable_const (max |Real.log ε| |Real.log (1 + ε)|))
        (hlog_meas.comp hν_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hle1 : Real.log (meanFitness (ν ω) + ε) ≤ Real.log (1 + ε) :=
        Real.log_le_log (by linarith [meanFitness_nonneg (ν ω)])
          (by linarith [meanFitness_le_one (ν ω)])
      have hgeε : Real.log ε ≤ Real.log (meanFitness (ν ω) + ε) :=
        Real.log_le_log hε (by linarith [meanFitness_nonneg (ν ω)])
      exact ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (1 + ε)|],
        by linarith [hle1, le_abs_self (Real.log (1 + ε)),
          le_max_right |Real.log ε| |Real.log (1 + ε)|]⟩
    have hstep_log_int :
        Integrable (fun ω ↦ Real.log (meanFitness (kingmanStep (β ω) Q (ν ω)) + ε)) μ := by
      refine Integrable.mono' (integrable_const (max |Real.log ε| |Real.log (1 + ε)|))
        ((hlog_meas.comp (measurable_kingmanStep.comp
          (hβ_meas.prodMk (measurable_const.prodMk hν_meas)))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hle1 : Real.log (meanFitness (kingmanStep (β ω) Q (ν ω)) + ε) ≤ Real.log (1 + ε) :=
        Real.log_le_log (by linarith [meanFitness_nonneg (kingmanStep (β ω) Q (ν ω))])
          (by linarith [meanFitness_le_one (kingmanStep (β ω) Q (ν ω))])
      have hgeε : Real.log ε ≤ Real.log (meanFitness (kingmanStep (β ω) Q (ν ω)) + ε) :=
        Real.log_le_log hε (by linarith [meanFitness_nonneg (kingmanStep (β ω) Q (ν ω))])
      exact ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (1 + ε)|],
        by linarith [hle1, le_abs_self (Real.log (1 + ε)),
          le_max_right |Real.log ε| |Real.log (1 + ε)|]⟩
    have hid_log : ∫ ω, Real.log (meanFitness (ν ω) + ε) ∂μ =
        ∫ ω, Real.log (meanFitness (kingmanStep (β ω) Q (ν ω)) + ε) ∂μ :=
      (hinv.comp hlog_meas).integral_eq
    have hindep_log :
        IndepFun (fun ω ↦ 1 - (β ω : ℝ)) (fun ω ↦ Real.log (meanFitness (ν ω) + ε)) μ :=
      hindep.comp (measurable_const.sub measurable_coe_fitness) hlog_meas
    have h1m_int : Integrable (fun ω ↦ 1 - (β ω : ℝ)) μ := (integrable_const 1).sub hβ_int
    have hmul_int :
        Integrable (fun ω ↦ (1 - (β ω : ℝ)) * Real.log (meanFitness (ν ω) + ε)) μ :=
      hlog_int.bdd_mul h1m_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (unitInterval.one_sub_nonneg _)]
        exact unitInterval.one_sub_le_one _)
    have hpw : ∀ ω, (1 - (β ω : ℝ)) * Real.log (meanFitness (ν ω) + ε) +
        (β ω : ℝ) * Real.log (meanFitness Q + ε) ≤
          Real.log (meanFitness (kingmanStep (β ω) Q (ν ω)) + ε) := by
      intro ω
      let b : ℝ := (β ω : ℝ)
      let x : ℝ := meanFitness (ν ω) + ε
      let y : ℝ := meanFitness Q + ε
      let A : ℝ := (1 - b) * x + b * y
      have hb0 : 0 ≤ b := unitInterval.nonneg _
      have hb1_pos : 0 < 1 - b := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt ω))
      have hx_pos : 0 < x := by dsimp only [x]; linarith [meanFitness_nonneg (ν ω)]
      have hy_pos : 0 < y := by dsimp only [y]; linarith
      have hA_pos : 0 < A := by
        dsimp only [A]
        exact add_pos_of_pos_of_nonneg (mul_pos hb1_pos hx_pos) (mul_nonneg hb0 hy_pos.le)
      have hconc : (1 - b) * Real.log x + b * Real.log y ≤ Real.log A := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hA_pos)
        have h2 := Real.log_le_sub_one_of_pos (div_pos hy_pos hA_pos)
        rw [Real.log_div hx_pos.ne' hA_pos.ne'] at h1
        rw [Real.log_div hy_pos.ne' hA_pos.ne'] at h2
        have hsum : (1 - b) * (Real.log x - Real.log A) + b * (Real.log y - Real.log A) ≤
            (1 - b) * (x / A - 1) + b * (y / A - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hb1_pos.le) (mul_le_mul_of_nonneg_left h2 hb0)
        have hrhs : (1 - b) * (x / A - 1) + b * (y / A - 1) = 0 := by
          field_simp [hA_pos.ne']
          dsimp only [A]
          ring
        have hlhs : (1 - b) * (Real.log x - Real.log A) + b * (Real.log y - Real.log A) =
            ((1 - b) * Real.log x + b * Real.log y) - Real.log A := by ring
        linarith
      have hA_le : A ≤ meanFitness (kingmanStep (β ω) Q (ν ω)) + ε := by
        rw [meanFitness_kingmanStep]
        have hsb := meanFitness_le_meanFitness_sizeBiased (ν ω)
        dsimp only [A, x, y, b]
        nlinarith
      exact hconc.trans (Real.log_le_log hA_pos hA_le)
    have hge := integral_mono (hmul_int.add (hβ_int.mul_const _)) hstep_log_int hpw
    change (∫ x : Ω, ((1 - (β x : ℝ)) * Real.log (meanFitness (ν x) + ε) +
        (β x : ℝ) * Real.log (meanFitness Q + ε)) ∂μ) ≤
      ∫ x : Ω, Real.log (meanFitness (kingmanStep (β x) Q (ν x)) + ε) ∂μ at hge
    rw [integral_add hmul_int (hβ_int.mul_const _),
      hindep_log.integral_fun_mul_eq_mul_integral
        h1m_int.aestronglyMeasurable hlog_int.aestronglyMeasurable,
      integral_sub (integrable_const 1) hβ_int, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, integral_mul_const, hmean_β, ← hid_log] at hge
    nlinarith
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (-Real.log (meanFitness (ν ω) + 1 / ((n : ℝ) + 1)))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ENNReal.measurable_ofReal.comp (measurable_neg.comp
      (Real.measurable_log.comp ((measurable_meanFitness.comp hν_meas).add_const _)))
  have hg_mono : Monotone g := fun m n hmn ω ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hm_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hlog_le : Real.log (meanFitness (ν ω) + 1 / ((n : ℝ) + 1)) ≤
        Real.log (meanFitness (ν ω) + 1 / ((m : ℝ) + 1)) :=
      Real.log_le_log
        (by linarith [meanFitness_nonneg (ν ω), show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        (by linarith)
    linarith
  have hlint_gn : ∀ n : ℕ, ∫⁻ ω, g n ω ∂μ ≤
      ENNReal.ofReal (-Real.log (meanFitness Q) + Real.log (1 + 1 / ((n : ℝ) + 1))) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hlog_int : Integrable (fun ω ↦ Real.log (meanFitness (ν ω) + ε)) μ := by
      refine Integrable.mono' (integrable_const (max |Real.log ε| |Real.log (1 + ε)|))
        ((Real.measurable_log.comp
          ((measurable_meanFitness.comp hν_meas).add_const ε)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hgeε := Real.log_le_log hε
        (by linarith [meanFitness_nonneg (ν ω)] : ε ≤ meanFitness (ν ω) + ε)
      have hle1 := Real.log_le_log (by linarith [meanFitness_nonneg (ν ω)])
        (by linarith [meanFitness_le_one (ν ω)] : meanFitness (ν ω) + ε ≤ 1 + ε)
      exact ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (1 + ε)|],
        by linarith [hle1, le_abs_self (Real.log (1 + ε)),
          le_max_right |Real.log ε| |Real.log (1 + ε)|]⟩
    have hshift_nonneg : ∀ ω, 0 ≤ -Real.log (meanFitness (ν ω) + ε) + Real.log (1 + ε) := fun ω ↦ by
      have hle1 := Real.log_le_log (by linarith [meanFitness_nonneg (ν ω)])
        (by linarith [meanFitness_le_one (ν ω)] : meanFitness (ν ω) + ε ≤ 1 + ε)
      linarith
    have hof := ofReal_integral_eq_lintegral_ofReal (hlog_int.neg.add (integrable_const _))
      (Eventually.of_forall hshift_nonneg)
    have hfn_eq :
        ((-fun ω ↦ Real.log (meanFitness (ν ω) + ε)) + fun _ : Ω ↦ Real.log (1 + ε)) =
          fun ω ↦ -Real.log (meanFitness (ν ω) + ε) + Real.log (1 + ε) := rfl
    rw [hfn_eq] at hof
    have hgn_le :
        (∫⁻ ω, g n ω ∂μ) ≤
          ∫⁻ ω, ENNReal.ofReal (-Real.log (meanFitness (ν ω) + ε) + Real.log (1 + ε)) ∂μ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      have hlog_pos : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
      linarith
    rw [← hof, ← hfn_eq] at hgn_le
    refine hgn_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_int := integral_add hlog_int.neg (integrable_const (Real.log (1 + ε)))
    change (∫ a : Ω, (-fun ω ↦ Real.log (meanFitness (ν ω) + ε)) a + Real.log (1 + ε) ∂μ) ≤ _
    rw [hsum_int]
    dsimp only [Pi.neg_apply]
    rw [integral_neg, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change (-∫ ω, Real.log (meanFitness (ν ω) + ε) ∂μ) + Real.log (1 + ε) ≤
      -Real.log (meanFitness Q) + Real.log (1 + 1 / ((n : ℝ) + 1))
    have h1 := heps_lb ε hε
    have h2 : Real.log (meanFitness Q) ≤ Real.log (meanFitness Q + ε) :=
      Real.log_le_log hmQ_pos (by linarith)
    linarith
  have hsup_lint : ∫⁻ ω, ENNReal.ofReal (-Real.log (meanFitness (ν ω))) ∂μ ≤
      ENNReal.ofReal (-Real.log (meanFitness Q)) := by
    have hae_eq : (fun ω ↦ ENNReal.ofReal (-Real.log (meanFitness (ν ω)))) =ᵐ[μ]
        fun ω ↦ ⨆ n : ℕ, g n ω := by
      filter_upwards [hmν_pos_ae] with ω hω
      apply le_antisymm
      · refine le_of_tendsto' (x := atTop) (f := fun n : ℕ ↦ g n ω)
          (b := ⨆ m : ℕ, g m ω) ?_ (fun m ↦ le_iSup (fun n : ℕ ↦ g n ω) m)
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (continuous_neg.continuousAt.tendsto.comp ?_)
        have hcont : ContinuousAt Real.log (meanFitness (ν ω)) :=
          Real.continuousAt_log hω.ne'
        refine hcont.tendsto.comp ?_
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact iSup_le fun n ↦ by
          apply ENNReal.ofReal_le_ofReal
          have hlog_le : Real.log (meanFitness (ν ω)) ≤
              Real.log (meanFitness (ν ω) + 1 / ((n : ℝ) + 1)) :=
            Real.log_le_log hω (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          linarith
    rw [lintegral_congr_ae hae_eq, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun n ↦ ?_
    let u : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (-Real.log (meanFitness Q) + Real.log (1 + 1 / ((k : ℝ) + 1)))
    have hu_tend : Tendsto u atTop (𝓝 (ENNReal.ofReal (-Real.log (meanFitness Q)))) := by
      have hlim : Tendsto (fun k : ℕ ↦ -Real.log (meanFitness Q) + Real.log (1 + 1 / ((k : ℝ) + 1)))
          atTop (𝓝 (-Real.log (meanFitness Q) + Real.log (1 + 0))) :=
        tendsto_const_nhds.add ((Real.continuousAt_log (by norm_num)).tendsto.comp
          (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
      rw [add_zero, Real.log_one, add_zero] at hlim
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    refine ge_of_tendsto' hu_tend fun k ↦ ?_
    calc ∫⁻ ω, g n ω ∂μ
        ≤ ∫⁻ ω, g (max n k) ω ∂μ := lintegral_mono fun ω ↦ hg_mono (le_max_left n k) ω
      _ ≤ u (max n k) := hlint_gn (max n k)
      _ ≤ u k := ENNReal.ofReal_le_ofReal (by
          have hk_le : (1 : ℝ) / ((max n k : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_right n k) 1)
          have hlog_le : Real.log (1 + 1 / ((max n k : ℕ) + 1 : ℝ)) ≤
              Real.log (1 + 1 / ((k : ℝ) + 1)) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith)
  have hmν_log_meas : Measurable (fun ω ↦ Real.log (meanFitness (ν ω))) :=
    Real.measurable_log.comp (measurable_meanFitness.comp hν_meas)
  have hmν_neg_int : Integrable (fun ω ↦ -Real.log (meanFitness (ν ω))) μ := by
    refine ⟨hmν_log_meas.neg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ neg_nonneg.mpr (Real.log_nonpos (meanFitness_nonneg _)
        (meanFitness_le_one _)))]
    exact lt_of_le_of_lt hsup_lint ENNReal.ofReal_lt_top
  have hmν_log_int : Integrable (fun ω ↦ Real.log (meanFitness (ν ω))) μ := by
    simpa using hmν_neg_int.neg
  have hlog_lb : Real.log (meanFitness Q) ≤ ∫ ω, Real.log (meanFitness (ν ω)) ∂μ := by
    have hof := ofReal_integral_eq_lintegral_ofReal hmν_neg_int
      (Eventually.of_forall fun ω ↦ neg_nonneg.mpr (Real.log_nonpos (meanFitness_nonneg _)
        (meanFitness_le_one _)))
    rw [← hof] at hsup_lint
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_lint
    rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ neg_nonneg.mpr (Real.log_nonpos
        (meanFitness_nonneg _) (meanFitness_le_one _))),
      ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hmQ_pos.le (meanFitness_le_one Q))),
      integral_neg] at hreal
    linarith
  have hlog_ub : ∫ ω, Real.log (meanFitness (ν ω)) ∂μ ≤ 0 :=
    integral_nonpos_of_ae (Eventually.of_forall fun ω ↦
      Real.log_nonpos (meanFitness_nonneg _) (meanFitness_le_one _))
  have hE_ub : E_log ≤ ((-Real.log (meanFitness Q) : ℝ) : EReal) := by
    dsimp only [E_log]
    have h0_le : upperBoundedExpectation μ 0 (fun ω ↦ Real.log (1 - (β ω : ℝ))) ≤ (0 : EReal) :=
      upperBoundedExpectation_le_coe μ 0 _
    calc upperBoundedExpectation μ 0 (fun ω ↦ Real.log (1 - (β ω : ℝ))) -
            ((∫ ω, Real.log (meanFitness (ν ω)) ∂μ : ℝ) : EReal)
        ≤ (0 : EReal) - ((∫ ω, Real.log (meanFitness (ν ω)) ∂μ : ℝ) : EReal) :=
          EReal.sub_le_sub h0_le le_rfl
      _ = ((-∫ ω, Real.log (meanFitness (ν ω)) ∂μ : ℝ) : EReal) := by norm_cast; ring
      _ ≤ ((-Real.log (meanFitness Q) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
  have hE_marg : E_log =
      upperBoundedExpectation (μ.map β) 0 (fun b : Fitness ↦ Real.log (1 - (b : ℝ))) -
        ((∫ u : FitnessLaw, Real.log (meanFitness u) ∂(μ.map ν) : ℝ) : EReal) := by
    dsimp only [E_log]
    congr 1
    · exact (upperBoundedExpectation_map hβ_meas.aemeasurable
        (Real.measurable_log.comp (measurable_const.sub measurable_coe_fitness))).symm
    · congr 1
      exact (integral_map hν_meas.aemeasurable
        (Real.measurable_log.comp measurable_meanFitness).aestronglyMeasurable).symm
  exact ⟨hmν_log_int, hlog_lb, hlog_ub, hE_ub, hE_marg⟩

end Papers.arxiv_2001_07033
